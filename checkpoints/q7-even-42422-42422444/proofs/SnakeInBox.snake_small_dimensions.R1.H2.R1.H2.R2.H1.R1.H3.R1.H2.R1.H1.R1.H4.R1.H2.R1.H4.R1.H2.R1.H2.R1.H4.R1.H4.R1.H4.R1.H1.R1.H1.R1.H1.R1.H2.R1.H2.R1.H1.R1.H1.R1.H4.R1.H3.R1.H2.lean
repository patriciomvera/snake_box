import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s39166 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3522861) (lf 792714904183635988) (lf 286725)) (node (lf 6778363941) (lf 136347495776267) (lf 6778363941) (lf 6778363941)) (node (lf 117111478853765) (lf 1117015860944044084) (lf 117111478853765) (lf 117111478853765)) (node (lf 15638257891) (lf 1130517866014703642) (lf 15638257891) (lf 15638257891))) (node (node (lf 1155085) (lf 3162463) (lf 999883785980543002) (lf 1155085)) (node (lf 130304007577771) (lf 1035940071326973976) (lf 130304007577771) (lf 130304007577771)) (node (lf 100344827885064449117683724) (lf 954865382295502906) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 15906480301) (lf 1130511271360757822) (lf 15906480301) (lf 15906480301))) (node (node (lf 10403111059) (lf 85771235328024) (lf 8781559999676346351658) (lf 10403111059)) (node (lf 12550824083) (lf 8486421093999130017820) (lf 12550824083) (lf 12550824083)) (node (lf 6107603027) (lf 9150566957436944203852) (lf 6107603027) (lf 6107603027)) (node (lf 2007253) (lf 7674584199774221926408) (lf 2007253) (lf 2007253))) (node (node (lf 1279038238836817932) (lf 136348770959412) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 4228341807) (lf 981879283881033772) (lf 4228341807) (lf 4228341807)) (node (lf 9224371956933029675162) (lf 1103489669972656136) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3449251) (lf 7453160222693544607756) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1597579) (lf 3522875) (lf 1044916484390453268) (lf 1597579)) (node (lf 127005875298467) (lf 837764092583575576) (lf 127005875298467) (lf 127005875298467)) (node (lf 48933703852101) (lf 8043645207327418089526) (lf 48933703852101) (lf 48933703852101)) (node (lf 1908841) (lf 1103509463061299236) (lf 1908841) (lf 1908841))) (node (node (lf 7527046286980976582794) (lf 3539301) (lf 7674638258362913259556) (lf 7527046286980976582794)) (node (lf 1433647) (lf 136347495727128) (lf 1433647) (lf 1433647)) (node (lf 121509793800333) (lf 7822338327135587500096) (lf 121509793800333) (lf 121509793800333)) (node (lf 131407076245678) (lf 138002668650576) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 117108525670533) (lf 85765396856843) (lf 8560226095687728234544) (lf 117108525670533)) (node (lf 105015642841255) (lf 900814488306352172) (lf 105015642841255) (lf 105015642841255)) (node (lf 48933972254741) (lf 9150593983432754987092) (lf 48933972254741) (lf 48933972254741)) (node (lf 1693419988264583272) (lf 7010555456314998652936) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 2080595991) (lf 918836587893719098) (lf 2080595991) (lf 2080595991)) (node (lf 860289795624386718) (lf 100062269456436) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 6510338079) (lf 1130488178260787212) (lf 6510338079) (lf 6510338079)) (node (lf 3211535) (lf 792710506137124876) (lf 3211535) (lf 3211535)))) (node (node (node (lf 10000343173) (lf 3342661) (lf 792716003695263766) (lf 10000343173)) (node (lf 1333122667527847972) (lf 123151745187864) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 14027399305) (lf 954863183674900534) (lf 14027399305) (lf 14027399305)) (node (lf 991337) (lf 138001058709546) (lf 991337) (lf 991337))) (node (node (lf 1433759) (lf 3457393) (lf 1071946878650351652) (lf 1433759)) (node (lf 12819226795) (lf 954848888547082268) (lf 12819226795) (lf 12819226795)) (node (lf 1712335) (lf 1035933474257403968) (lf 1712335) (lf 1712335)) (node (lf 974965) (lf 630578720528236552) (lf 974965) (lf 974965))) (node (node (lf 13745439023113) (lf 837764092583575559) (lf 1071971072872398928) (lf 13745439023113)) (node (lf 136352328261814) (lf 819749697295401004) (lf 136352328261814) (lf 136352328261814)) (node (lf 1826967) (lf 1117015860944076896) (lf 1826967) (lf 1826967)) (node (lf 2056381) (lf 7453367386077380771848) (lf 2056381) (lf 2056381))) (node (node (lf 15100797085) (lf 105562445217856) (lf 15100797085) (lf 15100797085)) (node (lf 12953559217) (lf 105559827677236) (lf 12953559217) (lf 12953559217)) (node (lf 193520556769360) (lf 1130496974890811412) (lf 193520556769360) (lf 193520556769360)) (node (lf 3326231) (lf 6493929535256949604372) (lf 3326231) (lf 3326231)))) (node (node (node (lf 4899151881) (lf 3375445) (lf 7453250302382673575962) (lf 4899151881)) (node (lf 837765199679471754) (lf 102261695397912) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 113813212455107) (lf 7527136375461634375738) (lf 113813212455107) (lf 113813212455107)) (node (lf 58830516477995) (lf 1130525564072607792) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 1187977) (lf 3187075) (lf 1071957877524906022) (lf 1187977)) (node (lf 4362477585) (lf 8486340029205837201436) (lf 4362477585) (lf 4362477585)) (node (lf 5436416017) (lf 981894677043822664) (lf 5436416017) (lf 5436416017)) (node (lf 2023651) (lf 6493929528659879837704) (lf 2023651) (lf 2023651))) (node (node (lf 120407194837147) (lf 109955995041803) (lf 1071964470836396100) (lf 120407194837147)) (node (lf 9224218816401005428890) (lf 8265042159511796252716) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 103972048137830297449857048) (lf 1130485978969063432) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 210014640652382) (lf 5682263784414951669772) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 3422904355) (lf 1117009263874179079) (lf 3422904355) (lf 3422904355)) (node (lf 1859779) (lf 112157300195380) (lf 1859779) (lf 1859779)) (node (lf 15504007331) (lf 134702523662358) (lf 15504007331) (lf 15504007331)) (node (lf 3211559) (lf 7674584206371291693076) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 155659) (lf 3473717) (lf 936849887495585812) (lf 155659)) (node (lf 11544076450) (lf 819740897712504856) (lf 11544076450) (lf 11544076450)) (node (lf 918844288368394372) (lf 126450951569460) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 131407277777063) (lf 1130534358689366042) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 81000833945388945089052676) (lf 3342687) (lf 828753601907441700) (lf 81000833945388945089052676)) (node (lf 130303739125901) (lf 1035944469373550616) (lf 130303739125901) (lf 130303739125901)) (node (lf 121510062301387) (lf 981886980462428218) (lf 121510062301387) (lf 121510062301387)) (node (lf 909419) (lf 1130525565012131902) (lf 909419) (lf 909419))) (node (node (lf 14161240211) (lf 100064886702104) (lf 936849889374634032) (lf 14161240211)) (node (lf 11363716796102272647188) (lf 8486457122796149047324) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1745107) (lf 1035940071327170636) (lf 1745107) (lf 1745107)) (node (lf 8121147447) (lf 6494001586253917896712) (lf 8121147447) (lf 8121147447))) (node (node (lf 12684861595) (lf 918834388870463542) (lf 12684861595) (lf 12684861595)) (node (lf 106115691405495) (lf 1008900881645305900) (lf 106115691405495) (lf 106115691405495)) (node (lf 14832853205) (lf 1130517864806744072) (lf 14832853205) (lf 14832853205)) (node (lf 3383707) (lf 7010456379322219577356) (lf 3383707) (lf 3383707)))) (node (node (node (lf 873787397950750852) (lf 3350935) (lf 8191048005539336503318) (lf 873787397950750852)) (node (lf 126456052433063) (lf 981879282806915096) (lf 126456052433063) (lf 126456052433063)) (node (lf 48933166948361) (lf 7527172402059630149686) (lf 48933166948361) (lf 48933166948361)) (node (lf 8121032807) (lf 1130500274633703462) (lf 8121032807) (lf 8121032807))) (node (node (lf 647185) (lf 3457383) (lf 8781442902787499622436) (lf 647185)) (node (lf 7449485359) (lf 774704901304713244) (lf 7449485359) (lf 7449485359)) (node (lf 8707800064226900869260) (lf 9150503900445091135552) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7449944145) (lf 138003608223832) (lf 7449944145) (lf 7449944145))) (node (node (lf 116558232961156) (lf 837755301926486044) (lf 104465953390654) (lf 116558232961156)) (node (lf 135802505322647) (lf 1008900880973856812) (lf 135802505322647) (lf 135802505322647)) (node (lf 12544308434414017740820) (lf 1035944469642133588) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 141303956185273) (lf 8560081958509419560968) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 6375596055) (lf 981886982677020730) (lf 6375596055) (lf 6375596055)) (node (lf 175926223028272) (lf 954865381221548084) (lf 175926223028272) (lf 175926223028272)) (node (lf 15101321435) (lf 1130500272888872972) (lf 15101321435) (lf 15101321435)) (node (lf 3326223) (lf 7453340366678639755276) (lf 3326223) (lf 3326223)))) (node (node (node (lf 11074117765) (lf 3162443) (lf 8191210135125922136086) (lf 11074117765)) (node (lf 90067113590792198824411146) (lf 136347495333912) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 128106595131529) (lf 8486484158687564480566) (lf 128106595131529) (lf 128106595131529)) (node (lf 136355080093896) (lf 1130517867088445482) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 1187857) (lf 3359091) (lf 828759099599880230) (lf 1187857)) (node (lf 16040583343) (lf 85769020932124) (lf 16040583343) (lf 16040583343)) (node (lf 14966972619) (lf 9150620994035402981440) (lf 14966972619) (lf 14966972619)) (node (lf 974931) (lf 6124985639985762959368) (lf 974931) (lf 974931))) (node (node (lf 1261021641035644936) (lf 954857688331354156) (lf 1071984267011932264) (lf 1261021641035644936)) (node (lf 32439015923739) (lf 8043618180232095678508) (lf 32439015923739) (lf 32439015923739)) (node (lf 66526963769429) (lf 1117019159478976612) (lf 66526963769429) (lf 66526963769429)) (node (lf 2105533) (lf 8781532959386884407304) (lf 2105533) (lf 2105533))) (node (node (lf 15101075613) (lf 109958276907019) (lf 15101075613) (lf 15101075613)) (node (lf 17248559281) (lf 918844280247222324) (lf 17248559281) (lf 17248559281)) (node (lf 15101321425) (lf 1130507970007253012) (lf 15101321425) (lf 15101321425)) (node (lf 3522841) (lf 675621313871790100) (lf 3522841) (lf 3522841)))) (node (node (node (lf 109960827576452) (lf 3490133) (lf 882806692369694746) (lf 109960827576452)) (node (lf 24741897609229) (lf 105559827677208) (lf 24741897609229) (lf 24741897609229)) (node (lf 927853687049044106) (lf 8486367067296275890234) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 13355929156955920744490) (lf 1130534360165761072) (lf 13355929156955920744490) (lf 13355929156955920744490))) (node (node (lf 1712273) (lf 3416479) (lf 936839987864404006) (lf 1712273)) (node (lf 105564995961004) (lf 7527136358968959959068) (lf 105564995961004) (lf 105564995961004)) (node (lf 123709085573321) (lf 109958277136456) (lf 123709085573321) (lf 123709085573321)) (node (lf 2056403) (lf 7674521149379438624776) (lf 2056403) (lf 2056403))) (node (node (lf 120409073868947) (lf 116553870114827) (lf 999913472794493008) (lf 120409073868947)) (node (lf 12685107357) (lf 8265060173910305767468) (lf 12685107357) (lf 12685107357)) (node (lf 52232909840411) (lf 1130493675550572552) (lf 52232909840411) (lf 52232909840411)) (node (lf 17249018081) (lf 6493920523659648335884) (lf 17249018081) (lf 17249018081))) (node (node (lf 12013838499) (lf 119853881704459) (lf 12013838499) (lf 12013838499)) (node (lf 46734412161093) (lf 116554944118836) (lf 46734412161093) (lf 46734412161093)) (node (lf 59930162274341) (lf 1130517865746268182) (lf 59930162274341) (lf 59930162274341)) (node (lf 3408169) (lf 7010510426915794632724) (lf 3408169) (lf 3408169))))) (node (node (node (node (lf 548899) (lf 3408183) (lf 882786896731209748) (lf 548899)) (node (lf 11544076420) (lf 954848888546885656) (lf 11544076420) (lf 11544076420)) (node (lf 1646787) (lf 7379535399074901999670) (lf 1646787) (lf 1646787)) (node (lf 16040911075) (lf 134702523777060) (lf 16040911075) (lf 16040911075))) (node (node (lf 112711552868493) (lf 3490145) (lf 8560036937906308562980) (lf 112711552868493)) (node (lf 103915460010125) (lf 119853479051288) (lf 103915460010125) (lf 103915460010125)) (node (lf 112713566560397) (lf 1116994970223149114) (lf 112713566560397) (lf 112713566560397)) (node (lf 909359) (lf 134703328460868) (lf 909359) (lf 909359))) (node (node (lf 46732801122323) (lf 112159514787864) (lf 1071957878195994672) (lf 46732801122323)) (node (lf 11437512784544503578662) (lf 8486484144393913319452) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1794259) (lf 9150621000632472748108) (lf 1794259) (lf 1794259)) (node (lf 16712130791) (lf 747672310840082440) (lf 16712130791) (lf 16712130791))) (node (node (lf 10537312397) (lf 1008906381418037302) (lf 10537312397) (lf 10537312397)) (node (lf 106115691372703) (lf 1116987273641754668) (lf 106115691372703) (lf 106115691372703)) (node (lf 15101305037) (lf 1103509461182251016) (lf 15101305037) (lf 15101305037)) (node (lf 3260681) (lf 8781343810401557757964) (lf 3260681) (lf 3260681)))) (node (node (node (lf 2483101701) (lf 3473729) (lf 7674584207470803320854) (lf 2483101701)) (node (lf 7046750245) (lf 1116987273641295896) (lf 7046750245) (lf 7046750245)) (node (lf 57729796874249) (lf 8043699250522946633782) (lf 57729796874249) (lf 57729796874249)) (node (lf 7047274569) (lf 1130514568285077542) (lf 7047274569) (lf 7047274569))) (node (node (lf 81605370723245044590002182) (lf 3441003) (lf 1044936279626416164) (lf 81605370723245044590002182)) (node (lf 4228243495) (lf 8043555121041219354652) (lf 4228243495) (lf 4228243495)) (node (lf 1695823) (lf 9150539929242110165056) (lf 1695823) (lf 1695823)) (node (lf 7315726385) (lf 1103512766159634536) (lf 7315726385) (lf 7315726385))) (node (node (lf 84022336846697872777953286) (lf 954848892238331932) (lf 107764488273988) (lf 84022336846697872777953286)) (node (lf 9076626847213796245654) (lf 1116987273641361452) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1098999269653364932) (lf 8486511200076538052698) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1121531563521933496) (lf 909828288926007304) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1564831) (lf 102261695397899) (lf 1564831) (lf 1564831)) (node (lf 106115691389105) (lf 1035930175722176564) (lf 106115691389105) (lf 106115691389105)) (node (lf 14967070927) (lf 1130517865075179532) (lf 14967070927) (lf 14967070927)) (node (lf 3227925) (lf 936825694213242892) (lf 3227925) (lf 3227925)))) (node (node (node (lf 13221798021) (lf 3342667) (lf 909809594007109654) (lf 13221798021)) (node (lf 96218878664867) (lf 981884780365135896) (lf 96218878664867) (lf 96218878664867)) (node (lf 50032947060803) (lf 1008906379203444790) (lf 50032947060803) (lf 50032947060803)) (node (lf 16644907208) (lf 1130534359763107882) (lf 16644907208) (lf 16644907208))) (node (node (lf 3288473609) (lf 3252619) (lf 8781442903887011250214) (lf 3288473609)) (node (lf 4362477615) (lf 8043600157037493141532) (lf 4362477615) (lf 4362477615)) (node (lf 16040845519) (lf 918844281857867848) (lf 16040845519) (lf 16040845519)) (node (lf 679987) (lf 7010429355525432049672) (lf 679987) (lf 679987))) (node (node (lf 50029725442067) (lf 1035922479140667403) (lf 936853182003937342) (lf 50029725442067)) (node (lf 1414162721943142426) (lf 7379562415175108132908) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 66526426865689) (lf 137998105485324) (lf 66526426865689) (lf 66526426865689)) (node (lf 1941725) (lf 8191291192222633558024) (lf 1941725) (lf 1941725))) (node (node (lf 123158188507292) (lf 981896878281670732) (lf 123158188507292) (lf 123158188507292)) (node (lf 5570650179) (lf 109957874253876) (lf 5570650179) (lf 5570650179)) (node (lf 1153045214564942032) (lf 1103509461987557396) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3277083) (lf 828747003763834900) (lf 3277083) (lf 3277083)))) (node (node (node (lf 106507) (lf 3277145) (lf 855768597501820954) (lf 106507)) (node (lf 59926403915789) (lf 954873077803057176) (lf 59926403915789) (lf 59926403915789)) (node (lf 44535388921925) (lf 8043681238323460374586) (lf 44535388921925) (lf 44535388921925)) (node (lf 7315742797) (lf 138002266783818) (lf 7315742797) (lf 7315742797))) (node (node (lf 1812111379) (lf 3539325) (lf 8781695105466144456742) (lf 1812111379)) (node (lf 1466419) (lf 8486367050803601473564) (lf 1466419) (lf 1466419)) (node (lf 123709085524113) (lf 1117002666804592712) (lf 123709085524113) (lf 123709085524113)) (node (lf 1728691) (lf 7674539163777948139528) (lf 1728691) (lf 1728691))) (node (node (lf 8043618171440365453450) (lf 123154631229492) (lf 1071984262045827160) (lf 8043618171440365453450)) (node (lf 864795044787617948) (lf 9150503889449974857772) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 1558297154224209946) (lf 1130496974085505032) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3162371) (lf 7453151215494289850380) (lf 3162371) (lf 3162371))) (node (node (lf 15235080355) (lf 123152416636939) (lf 15235080355) (lf 15235080355)) (node (lf 55531042021381) (lf 1008926169741606964) (lf 55531042021381) (lf 55531042021381)) (node (lf 107598678076771388835266596) (lf 1130493676758532122) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3162411) (lf 747678907909849108) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1335429) (lf 3391803) (lf 8191291198819703324692) (lf 1335429)) (node (lf 6912663591) (lf 85769020735512) (lf 6912663591) (lf 6912663591)) (node (lf 1892547) (lf 837769592960401462) (lf 1892547) (lf 1892547)) (node (lf 135805726941351) (lf 1130514568150859812) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 112711552966797) (lf 3391845) (lf 828759099465662500) (lf 112711552966797)) (node (lf 8707655931444491223180) (lf 1035951066443415576) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 130306155323589) (lf 900825485301841984) (lf 130306155323589) (lf 130306155323589)) (node (lf 16040902830) (lf 138002265997386) (lf 16040902830) (lf 16040902830))) (node (node (lf 46732801187861) (lf 9328951320) (lf 882802289893998640) (lf 46732801187861)) (node (lf 105015777091751) (lf 1116978477548732444) (lf 105015777091751) (lf 105015777091751)) (node (lf 14698569875) (lf 981901274113589332) (lf 14698569875) (lf 14698569875)) (node (lf 16577781943) (lf 7231889363602151653384) (lf 16577781943) (lf 16577781943))) (node (node (lf 14832345229) (lf 864793387331960843) (lf 14832345229) (lf 14832345229)) (node (lf 864796144299327662) (lf 918834384642424884) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 14832738461) (lf 1103463281961631756) (lf 14832738461) (lf 14832738461)) (node (lf 3244301) (lf 7010528436916257636364) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4630618117) (lf 3178821) (lf 747680007421476886) (lf 4630618117)) (node (lf 3288637449) (lf 109955995041816) (lf 3288637449) (lf 3288637449)) (node (lf 14027399365) (lf 9150503894947532996662) (lf 14027399365) (lf 14027399365)) (node (lf 66527500738633) (lf 1103509463195516966) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1695889) (lf 3285391) (lf 909817290588504100) (lf 1695889)) (node (lf 11879702695) (lf 837755296490618908) (lf 11879702695) (lf 11879702695)) (node (lf 6375989323) (lf 981890278997311552) (lf 6375989323) (lf 6375989323)) (node (lf 1657385143260479536) (lf 6493884492663606050824) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 10256632915856606773254) (lf 1035913683047514123) (lf 999910180299456586) (lf 10256632915856606773254)) (node (lf 12886417590) (lf 7822239236948668891180) (lf 12886417590) (lf 12886417590)) (node (lf 1098999269653250196) (lf 9150621008329054142554) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 25502318700) (lf 1071957875511640072) (lf 25502318700) (lf 25502318700))) (node (node (lf 14966579355) (lf 954868679756480523) (lf 14966579355) (lf 14966579355)) (node (lf 141300197744817) (lf 918839882200645684) (lf 141300197744817) (lf 141300197744817)) (node (lf 53332690018385) (lf 1130488178797658132) (lf 53332690018385) (lf 53332690018385)) (node (lf 3211543) (lf 5682272796012252938260) (lf 3211543) (lf 3211543)))) (node (node (node (lf 319495) (lf 3178833) (lf 6125057707475405668378) (lf 319495)) (node (lf 6862972516324592599178) (lf 864793387331960856) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 99739700883462732043010058) (lf 1116992771199893558) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 59930564976683) (lf 1130514568956166192) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 9731940489) (lf 3449251) (lf 936849888703545382) (lf 9731940489)) (node (lf 4362477613) (lf 7084387479601361141788) (lf 4362477613) (lf 4362477613)) (node (lf 5436448841) (lf 954873079279550536) (lf 5436448841) (lf 5436448841)) (node (lf 2007267) (lf 8781316786604770230280) (lf 2007267) (lf 2007267))) (node (node (lf 85232590831888008332066826) (lf 1116987274916986924) (lf 936856480538820676) (lf 85232590831888008332066826)) (node (lf 102816351084699) (lf 864785693166534700) (lf 102816351084699) (lf 102816351084699)) (node (lf 66526426767385) (lf 138003608412254) (lf 66526426767385) (lf 66526426767385)) (node (lf 7986864223) (lf 1044909887320686600) (lf 7986864223) (lf 7986864223))) (node (node (lf 1335331) (lf 981901276328181844) (lf 1335331) (lf 1335331)) (node (lf 14161584323) (lf 981896874993221684) (lf 14161584323) (lf 14161584323)) (node (lf 6778806339) (lf 1130493676490096662) (lf 6778806339) (lf 6778806339)) (node (lf 3440925) (lf 6493992585651732906004) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1155211) (lf 3440987) (lf 8781559990880253329434) (lf 1155211)) (node (lf 11068532859376786243596) (lf 1117002666804314136) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 59928820162629) (lf 8043699252721969889338) (lf 59928820162629) (lf 59928820162629)) (node (lf 892973) (lf 134705745166440) (lf 892973) (lf 892973))) (node (node (lf 10134659219) (lf 3441023) (lf 1044936280029069354) (lf 10134659219)) (node (lf 12550856883) (lf 900805694092541980) (lf 12550856883) (lf 12550856883)) (node (lf 1008921229322190992) (lf 9150539935839179931724) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 958565) (lf 828752500516749320) (lf 958565) (lf 958565))) (node (node (lf 1279038238836817932) (lf 7113965575) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 4362592311) (lf 954857686116761644) (lf 4362592311) (lf 4362592311)) (node (lf 121510733373595) (lf 134702523547656) (lf 121510733373595) (lf 121510733373595)) (node (lf 3252619) (lf 8559955859918876213260) (lf 3252619) (lf 3252619))) (node (node (lf 1351717) (lf 126450951569419) (lf 1351717) (lf 1351717)) (node (lf 117111478853827) (lf 1117012562409111604) (lf 117111478853827) (lf 117111478853827)) (node (lf 13208400242012188368994) (lf 138001058578458) (lf 13208400242012188368994) (lf 13208400242012188368994)) (node (lf 3309867) (lf 765693306419363860) (lf 3309867) (lf 3309867)))))) (node (node (node (node (node (lf 548869) (lf 3375413) (lf 8781442893991406600212) (lf 548869)) (node (lf 6778429477) (lf 136348770959466) (lf 6778429477) (lf 6778429477)) (node (lf 117111747289221) (lf 126450683117620) (lf 117111747289221) (lf 117111747289221)) (node (lf 128108608643239) (lf 137999044771866) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 24740152582149) (lf 3211615) (lf 1071941381092212762) (lf 24740152582149)) (node (lf 95119232770189) (lf 981901273039798296) (lf 95119232770189) (lf 95119232770189)) (node (lf 12249124497688531386380) (lf 954865382698156090) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 15906472108) (lf 1130514569895690302) (lf 15906472108) (lf 15906472108))) (node (node (lf 12013723795) (lf 94560952975371) (lf 999892582073565226) (lf 12013723795)) (node (lf 837769598262853778) (lf 8043735265026314502172) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 5704933395) (lf 1008918473428697164) (lf 5704933395) (lf 5704933395)) (node (lf 2023543) (lf 738665111585325064) (lf 2023543) (lf 2023543))) (node (node (lf 156132597465100) (lf 837769590141796359) (lf 156132597465100) (lf 156132597465100)) (node (lf 4228341791) (lf 9150566939844758159404) (lf 4228341791) (lf 4228341791)) (node (lf 9224371956933029609626) (lf 1130511267736879112) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3482023) (lf 7674521151578461880332) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1335443) (lf 3211583) (lf 1071938082557329428) (lf 1335443)) (node (lf 100067236438178) (lf 864785690750451736) (lf 100067236438178) (lf 100067236438178)) (node (lf 57729796874309) (lf 864791190724673590) (lf 57729796874309) (lf 57729796874309)) (node (lf 7047274597) (lf 1130534359360454692) (lf 7047274597) (lf 7047274597))) (node (node (lf 7527046286980775231620) (lf 3359079) (lf 792723700276658212) (lf 7527046286980775231620)) (node (lf 3288719403) (lf 126450951569432) (lf 3288719403) (lf 3288719403)) (node (lf 130305886822541) (lf 8043699256020504772672) (lf 130305886822541) (lf 130305886822541)) (node (lf 7449976937) (lf 1130525566220091472) (lf 7449976937) (lf 7449976937))) (node (node (lf 85771907383428) (lf 85771235524636) (lf 1044931877553242160) (lf 85771907383428)) (node (lf 105015642841239) (lf 918828887084269612) (lf 105015642841239) (lf 105015642841239)) (node (lf 12544308436063486623812) (lf 1035944469373681748) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 1693419988264583256) (lf 7231916385199915925512) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 4228112411) (lf 954865381221548043) (lf 4228112411) (lf 4228112411)) (node (lf 1581121) (lf 100062672109620) (lf 1581121) (lf 1581121)) (node (lf 6376087631) (lf 1130493675819008012) (lf 6376087631) (lf 6376087631)) (node (lf 3244303) (lf 882806691430170636) (lf 3244303) (lf 3244303)))) (node (node (node (lf 11074084997) (lf 3408201) (lf 855785094336987158) (lf 11074084997)) (node (lf 1333122667527831560) (lf 6711312408) (lf 1333122667527831560) (lf 1333122667527831560)) (node (lf 15638012041) (lf 9150539923744552026166) (lf 15638012041) (lf 15638012041)) (node (lf 860233) (lf 1130507971483648042) (lf 860233) (lf 860233))) (node (node (lf 1695903) (lf 3482023) (lf 8781650068370359042084) (lf 1695903)) (node (lf 16040452267) (lf 981870486713958428) (lf 16040452267) (lf 16040452267)) (node (lf 14966989007) (lf 105560230625344) (lf 14966989007) (lf 14966989007)) (node (lf 958563) (lf 5534689829625983565832) (lf 958563) (lf 958563))) (node (node (lf 48929945346069) (lf 837764092583575563) (lf 127555697705048) (lf 48929945346069)) (node (lf 16644571321) (lf 9150404810258172526636) (lf 16644571321) (lf 16644571321)) (node (lf 2023575) (lf 9150621011627589025888) (lf 2023575) (lf 2023575)) (node (lf 2105589) (lf 7674728314962298044424) (lf 2105589) (lf 2105589))) (node (node (lf 15101075615) (lf 1035933474257109003) (lf 15101075615) (lf 15101075615)) (node (lf 12953526449) (lf 1035933474257109044) (lf 12953526449) (lf 12953526449)) (node (lf 123710025212113) (lf 1130500273425743892) (lf 123710025212113) (lf 123710025212113)) (node (lf 3408153) (lf 7010438369321756573716) (lf 3408153) (lf 3408153)))) (node (node (node (lf 79791760533807327459983364) (lf 3391829) (lf 7674611231267590848538) (lf 79791760533807327459983364)) (node (lf 1417261) (lf 954868679756480536) (lf 1417261) (lf 1417261)) (node (lf 120410416455883) (lf 7822284280641524072506) (lf 120410416455883) (lf 120410416455883)) (node (lf 13355938164705535475786) (lf 1103509463866605616) (lf 13355938164705535475786) (lf 13355938164705535475786))) (node (node (lf 11879456905) (lf 3219847) (lf 7674728331454972461094) (lf 11879456905)) (node (lf 106114751783085) (lf 837755299711893532) (lf 106114751783085) (lf 106114751783085)) (node (lf 101553310987325458780586000) (lf 9150566955237920948296) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2023635) (lf 7010438362724686807048) (lf 2023635) (lf 2023635))) (node (node (lf 102814874558611) (lf 109960491499572) (lf 936859779073704010) (lf 102814874558611)) (node (lf 9224227823600260169882) (lf 900814490185564204) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1794139) (lf 1103466580228128776) (lf 1794139) (lf 1794139)) (node (lf 210014640652350) (lf 6051198665889813790732) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 6644129827) (lf 1008926169741606923) (lf 6644129827) (lf 6644129827)) (node (lf 14161633475) (lf 1117004865827602484) (lf 14161633475) (lf 14161633475)) (node (lf 126459072495778) (lf 138001058545686) (lf 126459072495778) (lf 126459072495778)) (node (lf 3227943) (lf 738671708655091732) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 286731) (lf 3506485) (lf 855765298966937620) (lf 286731)) (node (lf 94569074278532) (lf 837755296490422296) (lf 94569074278532) (lf 94569074278532)) (node (lf 954873085387358340) (lf 1117019159478976564) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 16577798375) (lf 1130494776941264932) (lf 16577798375) (lf 16577798375))) (node (node (lf 81000834017446539126980612) (lf 3375457) (lf 7010510435711887654948) (lf 81000834017446539126980612)) (node (lf 103915728511141) (lf 116555346771992) (lf 103915728511141) (lf 103915728511141)) (node (lf 130306155323595) (lf 9150566947541339553850) (lf 130306155323595) (lf 130306155323595)) (node (lf 7449960527) (lf 1130531062570352702) (lf 7449960527) (lf 7449960527))) (node (node (lf 7748434236364146507923) (lf 102258473893899) (lf 101166881636400) (lf 7748434236364146507923)) (node (lf 1387172460461588500) (lf 954848890023739420) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 14698586323) (lf 112157300392012) (lf 14698586323) (lf 14698586323)) (node (lf 974951) (lf 828753600028393480) (lf 974951) (lf 974951))) (node (node (lf 14832345243) (lf 954863185889493046) (lf 14832345243) (lf 14832345243)) (node (lf 106115691405487) (lf 9150593961442522431532) (lf 106115691405487) (lf 106115691405487)) (node (lf 14832853197) (lf 74774643146760) (lf 14832853197) (lf 14832853197)) (node (lf 3178761) (lf 7453178237092054122508) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1089541) (lf 3375425) (lf 6125057705276382412822) (lf 1089541)) (node (lf 1035927981531652258) (lf 1008900880973791256) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 57729259970569) (lf 900819987743703094) (lf 57729259970569) (lf 57729259970569)) (node (lf 7047274569) (lf 134702523793446) (lf 7047274569) (lf 7047274569))) (node (node (lf 253963) (lf 3539303) (lf 882806693040783396) (lf 253963)) (node (lf 3154468903) (lf 6862963500321660567580) (lf 3154468903) (lf 3154468903)) (node (lf 8707854109071898132620) (lf 8043735284817523802176) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7449944113) (lf 134705744511064) (lf 7449944113) (lf 7449944113))) (node (node (lf 954848892909928580) (lf 864776894657298443) (lf 1044939579503476798) (lf 954848892909928580)) (node (lf 7010591510958326464662) (lf 94564711301164) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12544308436063486509076) (lf 9150621005030519259220) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 1153058410315284712) (lf 8781442887394336833544) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 6375858207) (lf 1008908580441292858) (lf 6375858207) (lf 6375858207)) (node (lf 21475369008) (lf 981886979388424244) (lf 21475369008) (lf 21475369008)) (node (lf 123710025195727) (lf 138001058463756) (lf 123710025195727) (lf 123710025195727)) (node (lf 3457297) (lf 855760900920426508) (lf 3457297) (lf 3457297)))) (node (node (node (lf 13221601413) (lf 3195211) (lf 7453367393773962166294) (lf 13221601413)) (node (lf 90068884478223274941366282) (lf 837769590141796376) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 128107132035209) (lf 981884781439172662) (lf 128107132035209) (lf 128107132035209)) (node (lf 16644907238) (lf 138000118513706) (lf 16644907238) (lf 16644907238))) (node (node (lf 1140957193) (lf 3391859) (lf 7674638259462424887334) (lf 1140957193)) (node (lf 8781505959783715651750) (lf 1116978477548339228) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 16040714443) (lf 1116998268758081600) (lf 16040714443) (lf 16040714443)) (node (lf 974899) (lf 6272559592575707807752) (lf 974899) (lf 974899))) (node (node (lf 1261056275853262868) (lf 981879286095626284) (lf 7674728344649111994430) (lf 1261056275853262868)) (node (lf 1414164371814629418) (lf 837764095402262572) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 53332287332377) (lf 136347495776356) (lf 53332287332377) (lf 53332287332377)) (node (lf 2007277) (lf 7674755336560062316552) (lf 2007277) (lf 2007277))) (node (node (lf 15101075601) (lf 1117002668079775816) (lf 15101075601) (lf 15101075601)) (node (lf 9445602264933595545776) (lf 954873077803057204) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 17248821471) (lf 1130514567077117972) (lf 17248821471) (lf 17248821471)) (node (lf 3162395) (lf 8781325800401094754324) (lf 3162395) (lf 3162395)))) (node (node (node (lf 13422952585) (lf 3539285) (lf 936849887898239002) (lf 13422952585)) (node (lf 26941055082509) (lf 105560230330392) (lf 26941055082509) (lf 26941055082509)) (node (lf 981897982156300426) (lf 864793390150582330) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 1941613) (lf 134702926594110) (lf 1941613) (lf 1941613))) (node (node (lf 14027202705) (lf 3441021) (lf 8560226090190170095654) (lf 14027202705)) (node (lf 97318457409680) (lf 7822284264148849655836) (lf 97318457409680) (lf 97318457409680)) (node (lf 123709085556937) (lf 1117002666804543560) (lf 123709085556937) (lf 123709085556937)) (node (lf 2056371) (lf 675614716802023432) (lf 2056371) (lf 2056371))) (node (node (lf 6862900449933387776138) (lf 116557561364532) (lf 1044949469739286608) (lf 6862900449933387776138)) (node (lf 12953559213) (lf 918828888695078956) (lf 12953559213) (lf 12953559213)) (node (lf 50033349713947) (lf 1103473177297993736) (lf 50033349713947) (lf 50033349713947)) (node (lf 17249018049) (lf 828743704692031500) (lf 17249018049) (lf 17249018049))) (node (node (lf 15235063971) (lf 119856096428122) (lf 15235063971) (lf 15235063971)) (node (lf 55530505183301) (lf 1035944469373550644) (lf 55530505183301) (lf 55530505183301)) (node (lf 107598678076773038304280644) (lf 137998776336406) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3424553) (lf 7231871355800711905300) (lf 3424553) (lf 3424553))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424567) (lf 7674755343157132083220) (lf 77978150488493595035746308)) (node (lf 1368103) (lf 981870486713761816) (lf 1368103) (lf 1368103)) (node (lf 1695945) (lf 7527109351664846848054) (lf 1695945) (lf 1695945)) (node (lf 131407143526567) (lf 138001058660388) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 95118293049477) (lf 3514795) (lf 8781397866791225835556) (lf 95118293049477)) (node (lf 130303739076749) (lf 119853881704472) (lf 130303739076749) (lf 130303739076749)) (node (lf 121509793849485) (lf 1035930175990972474) (lf 121509793849485) (lf 121509793849485)) (node (lf 7449960551) (lf 1103509465208782916) (lf 7449960551) (lf 7449960551))) (node (node (lf 29139004497941) (lf 116557561364504) (lf 7674701315354766327856) (lf 29139004497941)) (node (lf 11437512784544503578646) (lf 9150566931048665137180) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1728707) (lf 1117004865827848268) (lf 1728707) (lf 1728707)) (node (lf 2040055) (lf 8560036922513145774088) (lf 2040055) (lf 2040055))) (node (node (lf 12684861589) (lf 100064887078966) (lf 12684861589) (lf 12684861589)) (node (lf 105015911309487) (lf 1116987273641803820) (lf 105015911309487) (lf 105015911309487)) (node (lf 15101304989) (lf 1130531058946473992) (lf 15101304989) (lf 15101304989)) (node (lf 3326217) (lf 6493992581253686394892) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4630585349) (lf 3506497) (lf 8560027923010472411158) (lf 4630585349)) (node (lf 3288653833) (lf 100059182432280) (lf 3288653833) (lf 3288653833)) (node (lf 57730333745161) (lf 918834386253217846) (lf 57730333745161) (lf 57730333745161)) (node (lf 8121032805) (lf 1130517866820010022) (lf 8121032805) (lf 8121032805))) (node (node (lf 1187979) (lf 3457387) (lf 7674701308757696561188) (lf 1187979)) (node (lf 7449468967) (lf 774704904525938716) (lf 7449468967) (lf 7449468967)) (node (lf 5436465227) (lf 8265123235300205346880) (lf 5436465227) (lf 5436465227)) (node (lf 7315529777) (lf 1130534363923857512) (lf 7315529777) (lf 7315529777))) (node (node (lf 10256524826167014998022) (lf 981870486713761803) (lf 999906881764573252) (lf 10256524826167014998022)) (node (lf 9076653869361651826838) (lf 6863008545114027376684) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1098999269653364884) (lf 1035947767908565082) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1153058410180968632) (lf 936849886690279432) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 1826975) (lf 102263910383674) (lf 1826975) (lf 1826975)) (node (lf 12953575609) (lf 102261695397940) (lf 12953575609) (lf 12953575609)) (node (lf 14967070879) (lf 1130525561656688652) (lf 14967070879) (lf 14967070879)) (node (lf 3277077) (lf 999876089399148556) (lf 3277077) (lf 3277077)))) (node (node (node (lf 7231862348606289805445) (lf 3375437) (lf 936831191771381782) (lf 7231862348606289805445)) (node (lf 102816082665643) (lf 100062269456408) (lf 102816082665643) (lf 102816082665643)) (node (lf 58829979623499) (lf 9150593966940080570422) (lf 58829979623499) (lf 58829979623499)) (node (lf 61030211084363) (lf 138001058758704) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 5435957257) (lf 3375481) (lf 855785095410728998) (lf 5435957257)) (node (lf 4362477613) (lf 819740900799725596) (lf 4362477613) (lf 4362477613)) (node (lf 1712209) (lf 9150503904843137646664) (lf 1712209) (lf 1712209)) (node (lf 13651122103079349665842) (lf 7231790284410349322248) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 50031738724379) (lf 94565113888775) (lf 8781695118660283990078) (lf 50031738724379)) (node (lf 105015911276715) (lf 7822284272944942678060) (lf 105015911276715) (lf 105015911276715)) (node (lf 66526963769417) (lf 137999045009434) (lf 66526963769417) (lf 66526963769417)) (node (lf 1941693) (lf 8560226073697495678984) (lf 1941693) (lf 1941693))) (node (node (lf 1008911880251736208) (lf 1008918473160097803) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 6644392003) (lf 109958276907060) (lf 6644392003) (lf 6644392003)) (node (lf 1859683) (lf 1130531059751780372) (lf 1859683) (lf 1859683)) (node (lf 3293467) (lf 693635712381304852) (lf 3293467) (lf 3293467)))) (node (node (node (lf 221195) (lf 3342681) (lf 8191210137324945391642) (lf 221195)) (node (lf 11068532859376786292772) (lf 1008916274136809496) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 59928820162635) (lf 900822186766958650) (lf 59928820162635) (lf 59928820162635)) (node (lf 7315742765) (lf 138002669437008) (lf 7315742765) (lf 7315742765))) (node (node (lf 1812127763) (lf 3359103) (lf 828759099868315690) (lf 1812127763)) (node (lf 3691421747) (lf 864776897476165660) (lf 3691421747) (lf 3691421747)) (node (lf 1008921229322191048) (lf 8043735291414593568844) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 9224480056518695862450) (lf 693629115311538184) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 8043618172539877081226) (lf 6711312395) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1564735) (lf 8043735273822407524396) (lf 1564735) (lf 1564735)) (node (lf 1558295504352788506) (lf 792708309060026376) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3195139) (lf 7674512144379207122956) (lf 3195139) (lf 3195139))) (node (node (lf 12013887651) (lf 126450683117579) (lf 12013887651) (lf 12013887651)) (node (lf 97926090784102505085681668) (lf 119853479051316) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 107598678076773038304034852) (lf 1130494776270176282) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3195179) (lf 8191102047635353419796) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 1597573) (lf 3440955) (lf 8560226080294565445652) (lf 1597573)) (node (lf 88859811120685952352403462) (lf 1116978477548142616) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1892559) (lf 837769593363054646) (lf 1892559) (lf 1892559)) (node (lf 16040911015) (lf 1130517866685792292) (lf 16040911015) (lf 16040911015))) (node (node (lf 6346382602072256233604) (lf 3424613) (lf 7010555471708161441828) (lf 6346382602072256233604)) (node (lf 8707709976289488486540) (lf 1117015860944044056) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 114912724033677) (lf 8486403099391829803072) (lf 114912724033677) (lf 114912724033677)) (node (lf 131407076245678) (lf 1130525565817438282) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 83418980732527781374738436) (lf 7113736203) (lf 909823887658270768) (lf 83418980732527781374738436)) (node (lf 105015777091735) (lf 819749693805723692) (lf 105015777091735) (lf 105015777091735)) (node (lf 1744981) (lf 9150566961834990714964) (lf 1744981) (lf 1744981)) (node (lf 2023607) (lf 7674611221371986198536) (lf 2023607) (lf 2023607))) (node (node (lf 121506572181645) (lf 864793392365174842) (lf 121506572181645) (lf 121506572181645)) (node (lf 864796144299327646) (lf 954863182198259764) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1826911) (lf 1130484879725854732) (lf 1826911) (lf 1826911)) (node (lf 3293453) (lf 7453250294686092181516) (lf 3293453) (lf 3293453)))) (node (node (node (lf 4630683653) (lf 3195205) (lf 8781397859094644441110) (lf 4630683653)) (node (lf 7046832165) (lf 112155286732824) (lf 7046832165) (lf 7046832165)) (node (lf 15638012101) (lf 8043735279319965663286) (lf 15638012101) (lf 15638012101)) (node (lf 8121032805) (lf 1130531060959739942) (lf 8121032805) (lf 8121032805))) (node (node (lf 1302667) (lf 3375473) (lf 936838888352776228) (lf 1302667)) (node (lf 12819243183) (lf 864776894657495068) (lf 12819243183) (lf 12819243183)) (node (lf 7449731147) (lf 9150566950839874437184) (lf 7449731147) (lf 7449731147)) (node (lf 1657385143260282928) (lf 7231754255613330292744) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 12282159251) (lf 85769020735499) (lf 1044946176573243466) (lf 12282159251)) (node (lf 136352328261814) (lf 8043600165833586163756) (lf 136352328261814) (lf 136352328261814)) (node (lf 1827027) (lf 1117012562409242714) (lf 1827027) (lf 1827027)) (node (lf 2105595) (lf 7231979435594699227144) (lf 2105595) (lf 2105595))) (node (node (lf 12819095703) (lf 981890277923356679) (lf 12819095703) (lf 12819095703)) (node (lf 17248559295) (lf 954868679756480564) (lf 17248559295) (lf 17248559295)) (node (lf 1585320401457315920) (lf 1103472078591655956) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3227927) (lf 6051207677487115059220) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1122313) (lf 3211601) (lf 6272631660065350516762) (lf 1122313)) (node (lf 783720904639398026) (lf 954865381221548056) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 99740291179273090748661770) (lf 1035927976967716918) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 61030076801099) (lf 1103496269726875696) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 1187981) (lf 3473785) (lf 101166210547750) (lf 1187981)) (node (lf 4362477585) (lf 7822257242551085383708) (lf 4362477585) (lf 4362477585)) (node (lf 6510223437) (lf 9150539933640156676168) (lf 6510223437) (lf 6510223437)) (node (lf 2007251) (lf 6051207670890045292552) (lf 2007251) (lf 2007251))) (node (node (lf 85232590957989897477251082) (lf 100064886702132) (lf 8560226106682844512324) (lf 85232590957989897477251082)) (node (lf 9224227824150620029098) (lf 8486367059599694495788) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 12691792317210304249880) (lf 1130480481410842632) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 7986864191) (lf 1071931485487562760) (lf 7986864191) (lf 7986864191))) (node (node (lf 2617548835) (lf 1008922874092453972) (lf 2617548835) (lf 2617548835)) (node (lf 15235326147) (lf 1008918473160097844) (lf 15235326147) (lf 15235326147)) (node (lf 6778806307) (lf 1130494776001740822) (lf 6778806307) (lf 6778806307)) (node (lf 3473693) (lf 7010501419716539875348) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1269899) (lf 3473755) (lf 936833390794637338) (lf 1269899)) (node (lf 97318390292645) (lf 954875276826345496) (lf 97318390292645) (lf 97318390292645)) (node (lf 44535388872717) (lf 8486421110491804434490) (lf 44535388872717) (lf 44535388872717)) (node (lf 7315693645) (lf 138004280049768) (lf 7315693645) (lf 7315693645))) (node (node (lf 10403094675) (lf 3473791) (lf 855777393594843178) (lf 10403094675)) (node (lf 12282388643) (lf 9150485866255372320796) (lf 12282388643) (lf 12282388643)) (node (lf 1008921229322158224) (lf 981896875664425036) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 958549) (lf 7010501413119470108680) (lf 958549) (lf 958549))) (node (node (lf 1279038238836817932) (lf 7113965579) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 4362592303) (lf 9150539918246993887276) (lf 4362592303) (lf 4362592303)) (node (lf 122610245066955) (lf 138001058430984) (lf 122610245066955) (lf 122610245066955)) (node (lf 3260675) (lf 8781316788803793485836) (lf 3260675) (lf 3260675))) (node (node (lf 3557072931) (lf 126453166194790) (lf 3557072931) (lf 3557072931)) (node (lf 117111747289283) (lf 123152013983796) (lf 117111747289283) (lf 117111747289283)) (node (lf 108203214782563847118798886) (lf 1130507970409906202) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3391789) (lf 828759098391920660) (lf 3391789) (lf 3391789)))))) (node (node (node (node (node (lf 155655) (lf 3391797) (lf 855785094202769428) (lf 155655)) (node (lf 55528894341157) (lf 774704900767711256) (lf 55528894341157) (lf 55528894341157)) (node (lf 954875284611965122) (lf 7114358836) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 135805726957799) (lf 1130525562596212762) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 42334217805837) (lf 3277151) (lf 6272640672762163413028) (lf 42334217805837)) (node (lf 130303739125925) (lf 1008922871206674456) (lf 130303739125925) (lf 130303739125925)) (node (lf 12249124496039062568972) (lf 9150539925943575281722) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1957999) (lf 1130517868430622782) (lf 1957999) (lf 1957999))) (node (node (lf 14161207443) (lf 94567328481304) (lf 1071950177185234986) (lf 14161207443)) (node (lf 1387172460461703204) (lf 8265096193911231774748) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 6107586627) (lf 8486511192379956658252) (lf 6107586627) (lf 6107586627)) (node (lf 991351) (lf 8560027915313891016712) (lf 991351) (lf 991351))) (node (node (lf 10537361557) (lf 837769595577647158) (lf 10537361557) (lf 10537361557)) (node (lf 4228309023) (lf 1008900881242652716) (lf 4228309023) (lf 4228309023)) (node (lf 9224362949183415074970) (lf 1130514566271811592) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3514795) (lf 6051225687487578062860) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1597587) (lf 3277119) (lf 7010456384819777716246) (lf 1597587)) (node (lf 126455515504802) (lf 918828887084204056) (lf 126455515504802) (lf 126455515504802)) (node (lf 44535120437257) (lf 864791191127326774) (lf 44535120437257) (lf 44535120437257)) (node (lf 66527500755045) (lf 1130496976098770982) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 139275) (lf 3408231) (lf 8191147092427720228900) (lf 139275)) (node (lf 3288719399) (lf 1117019159478976536) (lf 3288719399) (lf 3288719399)) (node (lf 8707854109071898132676) (lf 918839883811356736) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7449976913) (lf 1103509466014089296) (lf 7449976913) (lf 7449976913))) (node (node (lf 954848892909928580) (lf 819740903416971292) (lf 1071953475720118320) (lf 954848892909928580)) (node (lf 105015642742935) (lf 954857684640104492) (lf 105015642742935) (lf 105015642742935)) (node (lf 12544308436063486623764) (lf 116555346903124) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 1693419988130267224) (lf 7674638242969750470664) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 6375596059) (lf 954865384912748602) (lf 6375596059) (lf 6375596059)) (node (lf 175926223028272) (lf 1116992771199516724) (lf 175926223028272) (lf 175926223028272)) (node (lf 6376087583) (lf 1130494775330652172) (lf 6376087583) (lf 6376087583)) (node (lf 3260687) (lf 909828289194442764) (lf 3260687) (lf 3260687)))) (node (node (node (lf 13221568645) (lf 3424585) (lf 936849887629803542) (lf 13221568645)) (node (lf 1400875) (lf 126450682724376) (lf 1400875) (lf 1400875)) (node (lf 128107132035269) (lf 8265123229802647207990) (lf 128107132035269) (lf 128107132035269)) (node (lf 8121032777) (lf 1130511270018580522) (lf 8121032777) (lf 8121032777))) (node (node (lf 1695919) (lf 3506545) (lf 8781695104366632828964) (lf 1695919)) (node (lf 12819226791) (lf 85768618278940) (lf 12819226791) (lf 12819226791)) (node (lf 16040730831) (lf 1116998268758032448) (lf 16040730831) (lf 16040730831)) (node (lf 958547) (lf 5682263782215928414216) (lf 958547) (lf 958547))) (node (node (lf 48929945346057) (lf 864785690750451723) (lf 130854232637528) (lf 48929945346057)) (node (lf 1531963) (lf 7379535393577343860780) (lf 1531963) (lf 1531963)) (node (lf 135254830104726) (lf 1117015860944126048) (lf 135254830104726) (lf 135254830104726)) (node (lf 2105581) (lf 882780299661443080) (lf 2105581) (lf 2105581))) (node (node (lf 12953297041) (lf 105560230330379) (lf 12953297041) (lf 12953297041)) (node (lf 141300197695665) (lf 105560230330420) (lf 141300197695665) (lf 141300197695665)) (node (lf 15101321437) (lf 134702523645972) (lf 15101321437) (lf 15101321437)) (node (lf 3424537) (lf 7453160227091591118868) (lf 3424537) (lf 3424537)))) (node (node (node (lf 9664798852) (lf 3424597) (lf 7674638252865355120666) (lf 9664798852)) (node (lf 26941055131685) (lf 981890277923356696) (lf 26941055131685) (lf 26941055131685)) (node (lf 120410282221763) (lf 8043645209526441345082) (lf 120410282221763) (lf 120410282221763)) (node (lf 13355938164705535475754) (lf 1130531061630828592) (lf 13355938164705535475754) (lf 13355938164705535475754))) (node (node (lf 14026940553) (lf 3375485) (lf 882796792335859750) (lf 14026940553)) (node (lf 106114751766673) (lf 9150422815860589019164) (lf 106114751766673) (lf 106114751766673)) (node (lf 114912858317001) (lf 1008916274405441608) (lf 114912858317001) (lf 114912858317001)) (node (lf 2023603) (lf 7231799291609604079624) (lf 2023603) (lf 2023603))) (node (node (lf 120407060603027) (lf 112155286732807) (lf 999910174259609674) (lf 120407060603027)) (node (lf 12953559227) (lf 9150485875051465343020) (lf 12953559227) (lf 12953559227)) (node (lf 52232909905995) (lf 1130488177992351752) (lf 52232909905995) (lf 52232909905995)) (node (lf 210014640521278) (lf 6124985642184786214924) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 11208532131) (lf 119853479051275) (lf 11208532131) (lf 11208532131)) (node (lf 15235375299) (lf 981901273039798324) (lf 15235375299) (lf 15235375299)) (node (lf 59930430971941) (lf 1130507970141470742) (lf 59930430971941) (lf 59930430971941)) (node (lf 3260711) (lf 6494001592850987663380) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 286739) (lf 3522869) (lf 7453367392674450538516) (lf 286739)) (node (lf 11074289796) (lf 864776894657298456) (lf 11074289796) (lf 11074289796)) (node (lf 954875284410613892) (lf 136347495776308) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 135805324288167) (lf 1130496975964553252) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 95118293082253) (lf 3408225) (lf 7674593222366639472676) (lf 95118293082253)) (node (lf 97318390243469) (lf 1117009263874179096) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912724082829) (lf 1008908577824047162) (lf 114912724082829) (lf 114912724082829)) (node (lf 909415) (lf 1130534361105285182) (lf 909415) (lf 909415))) (node (node (lf 1220629) (lf 102263909990424) (lf 999900284157935664) (lf 1220629)) (node (lf 1499191) (lf 9150539909450900865052) (lf 1499191) (lf 1499191)) (node (lf 14295916739) (lf 1117004865827799116) (lf 14295916739) (lf 14295916739)) (node (lf 974903) (lf 7231871349203642138632) (lf 974903) (lf 974903))) (node (node (lf 86322065875085) (lf 981884783653765174) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115691405471) (lf 1035922479141126188) (lf 106115691405471) (lf 106115691405471)) (node (lf 14832853149) (lf 137997836812296) (lf 14832853149) (lf 14832853149)) (node (lf 3211529) (lf 693631314334793740) (lf 3211529) (lf 3211529)))) (node (node (node (lf 872488965) (lf 3408193) (lf 6272631657866327261206) (lf 872488965)) (node (lf 3288653861) (lf 94564711235608) (lf 3288653861) (lf 3288653861)) (node (lf 57730333810761) (lf 900819988146356278) (lf 57730333810761) (lf 57730333810761)) (node (lf 860263) (lf 138001058676774) (lf 860263) (lf 860263))) (node (node (lf 647179) (lf 3359083) (lf 936849888569327652) (lf 647179)) (node (lf 4228243499) (lf 7527046286976412385308) (lf 4228243499) (lf 4228243499)) (node (lf 8707854107422429315212) (lf 954868680830386240) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7449747505) (lf 138004682096728) (lf 7449747505) (lf 7449747505))) (node (node (lf 116558702747780) (lf 918820090991050763) (lf 909834889216999492) (lf 116558702747780)) (node (lf 9076653869361651925158) (lf 1035922479140732972) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 117112149942421) (lf 1117009263874359380) (lf 117112149942421) (lf 117112149942421)) (node (lf 9445854497302812360888) (lf 855785093397463048) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1302683) (lf 102263910334522) (lf 1302683) (lf 1302683)) (node (lf 106115691421881) (lf 1008908577555300404) (lf 106115691421881) (lf 106115691421881)) (node (lf 15101321423) (lf 1130507969470382092) (lf 15101321423) (lf 15101321423)) (node (lf 3178773) (lf 8191264172823892541452) (lf 3178773) (lf 3178773)))) (node (node (node (lf 11074183301) (lf 3244363) (lf 7674728322658879438870) (lf 11074183301)) (node (lf 90068884532267570048622602) (lf 864791188308672536) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1044949476249731208) (lf 9150566945342316298294) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 15638249672) (lf 1130525563669954602) (lf 15638249672) (lf 15638249672))) (node (node (lf 3288473613) (lf 3424627) (lf 792724799788285990) (lf 3288473613)) (node (lf 1450033) (lf 6863008536317934354460) (lf 1450033) (lf 1450033)) (node (lf 1827023) (lf 7822338331533634011208) (lf 1827023) (lf 1827023)) (node (lf 811091) (lf 6493920521460625080328) (lf 811091) (lf 811091))) (node (node (lf 1261056275853246472) (lf 1008900883859898412) (lf 882809986475393086) (lf 1261056275853246472)) (node (lf 1414164371814629402) (lf 837764095804915756) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 66526426865737) (lf 1117019159479009382) (lf 66526426865737) (lf 66526426865737)) (node (lf 2007261) (lf 909801897425715208) (lf 2007261) (lf 2007261))) (node (node (lf 105563720745104) (lf 954875280517398604) (lf 105563720745104) (lf 105563720745104)) (node (lf 1597507) (lf 981894675969933364) (lf 1597507) (lf 1597507)) (node (lf 15101305041) (lf 1130517865612050452) (lf 15101305041) (lf 15101305041)) (node (lf 3195163) (lf 6125012668180596998164) (lf 3195163) (lf 3195163)))) (node (node (node (lf 109960827576452) (lf 3178841) (lf 1044936278955327514) (lf 109960827576452)) (node (lf 59926672416805) (lf 1116998268757737496) (lf 59926672416805) (lf 59926672416805)) (node (lf 981897982089117834) (lf 9150449853951027707962) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 893035) (lf 138001461477438) (lf 893035) (lf 893035))) (node (node (lf 1204243) (lf 3473789) (lf 8781587019075087368230) (lf 1204243)) (node (lf 105564995960976) (lf 8043645193033766928412) (lf 105564995960976) (lf 105564995960976)) (node (lf 114912724066449) (lf 1035937872572366920) (lf 114912724066449) (lf 114912724066449)) (node (lf 1859795) (lf 8781325793804024987656) (lf 1859795) (lf 1859795))) (node (node (lf 8043492070650799079562) (lf 119852807651339) (lf 1071971067906162768) (lf 8043492070650799079562)) (node (lf 12953559197) (lf 8486421102795223040044) (lf 12953559197) (lf 12953559197)) (node (lf 1558297154224275530) (lf 1130494775062216712) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 17248821441) (lf 7010429357724455305228) (lf 17248821441) (lf 17248821441))) (node (node (lf 11476983971) (lf 123154631262304) (lf 11476983971) (lf 11476983971)) (node (lf 55531042054213) (lf 116555346772020) (lf 55531042054213) (lf 55531042054213)) (node (lf 107598678076773038304280612) (lf 1130525562327777302) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3457321) (lf 7453232284685629177876) (lf 3457321) (lf 3457321))))) (node (node (node (node (lf 1138821) (lf 3522871) (lf 909808494495481876) (lf 1138821)) (node (lf 6912532515) (lf 85768618082328) (lf 6912532515) (lf 6912532515)) (node (lf 15503843529) (lf 7822257256844736544822) (lf 15503843529) (lf 15503843529)) (node (lf 15504007335) (lf 1130507971080994852) (lf 15504007335) (lf 15504007335))) (node (node (lf 112710479093893) (lf 3539297) (lf 7010528450110397169700) (lf 112710479093893)) (node (lf 6936768500368374268044) (lf 1117012562409111576) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 130305886871693) (lf 7822320312737077985344) (lf 130305886871693) (lf 130305886871693)) (node (lf 7449960527) (lf 1130534361507938372) (lf 7449960527) (lf 7449960527))) (node (node (lf 46731190542357) (lf 119856096296984) (lf 855780692129726512) (lf 46731190542357)) (node (lf 101717107957927) (lf 1008892085149630492) (lf 101717107957927) (lf 101717107957927)) (node (lf 1728659) (lf 8265123246295321624660) (lf 1728659) (lf 1728659)) (node (lf 16712130743) (lf 8781397851398063046664) (lf 16712130743) (lf 16712130743))) (node (node (lf 14832345237) (lf 100062672109579) (lf 14832345237) (lf 14832345237)) (node (lf 105015911309471) (lf 837769590141796404) (lf 105015911309471) (lf 105015911309471)) (node (lf 14832804045) (lf 1103512759717183496) (lf 14832804045) (lf 14832804045)) (node (lf 3178765) (lf 828753600296828940) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1409392645) (lf 3522881) (lf 828753600967917590) (lf 1409392645)) (node (lf 7046832167) (lf 102258474123288) (lf 7046832167) (lf 7046832167)) (node (lf 12101532535098593320968) (lf 8486421108292781178934) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 7047258185) (lf 137999850078246) (lf 7047258185) (lf 7047258185))) (node (node (lf 1302673) (lf 3506539) (lf 855774095059959844) (lf 1302673)) (node (lf 7449600047) (lf 9150359765465805717532) (lf 7449600047) (lf 7449600047)) (node (lf 6376005711) (lf 981890278594658368) (lf 6376005711) (lf 6376005711)) (node (lf 7047094321) (lf 5460866824533992112136) (lf 7047094321) (lf 7047094321))) (node (node (lf 10256632912558071889926) (lf 1008892084880637963) (lf 936859785516154954) (lf 10256632912558071889926)) (node (lf 9076653868811560468630) (lf 7084369473998944649260) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1098995421161226388) (lf 119853881786458) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2056411) (lf 101164197281800) (lf 2056411) (lf 2056411))) (node (node (lf 10671579287) (lf 1116994971498381370) (lf 10671579287) (lf 10671579287)) (node (lf 141300197744825) (lf 1116994970222805044) (lf 141300197744825) (lf 141300197744825)) (node (lf 1008928926708908190) (lf 1130534357749841932) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3326229) (lf 1044912086343942156) (lf 3326229) (lf 3326229)))) (node (node (node (lf 73735) (lf 3457357) (lf 8191291199919214952470) (lf 73735)) (node (lf 102815948431523) (lf 100062672109592) (lf 102815948431523) (lf 102815948431523)) (node (lf 58829979639883) (lf 1035927976699265078) (lf 58829979639883) (lf 58829979639883)) (node (lf 61030211084331) (lf 1130507971886301232) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 5436219409) (lf 3408249) (lf 882806693175001126) (lf 5436219409)) (node (lf 3288702993) (lf 8486322014807327686684) (lf 3288702993) (lf 3288702993)) (node (lf 44535523156041) (lf 8265096218100487585864) (lf 44535523156041) (lf 44535523156041)) (node (lf 2023669) (lf 7674512142180183867400) (lf 2023669) (lf 2023669))) (node (node (lf 50031738740763) (lf 94565113888779) (lf 7674755369545411149892) (lf 50031738740763)) (node (lf 105015911276699) (lf 8043645201829859950636) (lf 105015911276699) (lf 105015911276699)) (node (lf 53332287234073) (lf 137999716098084) (lf 53332287234073) (lf 53332287234073)) (node (lf 1810621) (lf 8781587002582412951560) (lf 1810621) (lf 1810621))) (node (node (lf 123158188507280) (lf 1035940071326973963) (lf 123158188507280) (lf 123158188507280)) (node (lf 1614019) (lf 1117002666804314164) (lf 1614019) (lf 1614019)) (node (lf 6913040483) (lf 1130534358286712852) (lf 6913040483) (lf 6913040483)) (node (lf 3375389) (lf 6125057704176870785044) (lf 3375389) (lf 3375389)))) (node (node (node (lf 352267) (lf 3359067) (lf 7674755346455666966554) (lf 352267)) (node (lf 11068532859376786292748) (lf 109957874253848) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 44535388921869) (lf 900822187169611834) (lf 44535388921869) (lf 44535388921869)) (node (lf 893029) (lf 16443179096) (lf 893029) (lf 893029))) (node (node (lf 3422773267) (lf 3383707) (lf 7674638261661448142890) (lf 3422773267)) (node (lf 3959857203) (lf 9150449837458353291292) (lf 3959857203) (lf 3959857203)) (node (lf 8265082710607389065360) (lf 954875277900152908) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2007157) (lf 6125057697579801018376) (lf 2007157) (lf 2007157))) (node (node (lf 1286173) (lf 9328951348) (lf 1286173) (lf 1286173)) (node (lf 35738356244535) (lf 8265096202707324796972) (lf 35738356244535) (lf 35738356244535)) (node (lf 12765570287405265141786) (lf 1103478674856214536) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3219847) (lf 666609716570521612) (lf 3219847) (lf 3219847))) (node (node (lf 15235113123) (lf 7114358795) (lf 15235113123) (lf 15235113123)) (node (lf 97926681079912863791333380) (lf 1035947767908483124) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892455) (lf 1130496975293464602) (lf 1892455) (lf 1892455)) (node (lf 3244331) (lf 8781397857995132813332) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1204363) (lf 3473723) (lf 8781587009179482718228) (lf 1204363)) (node (lf 100617059360931) (lf 94561490010136) (lf 100617059360931) (lf 100617059360931)) (node (lf 126457663258818) (lf 9150422830154240180278) (lf 126457663258818) (lf 126457663258818)) (node (lf 16577781927) (lf 134701180977188) (lf 16577781927) (lf 16577781927))) (node (node (lf 7526974222789667537028) (lf 3457381) (lf 7231916400593078714404) (lf 7526974222789667537028)) (node (lf 8707709974640019669132) (lf 126450683117592) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 121510062301325) (lf 900825485704495168) (lf 121510062301325) (lf 121510062301325)) (node (lf 16040706222) (lf 1130531063375659082) (lf 16040706222) (lf 16040706222))) (node (node (lf 83418980840614172431630340) (lf 9329000472) (lf 8781560002974881234992) (lf 83418980840614172431630340)) (node (lf 101717107859607) (lf 837764092583641132) (lf 101717107859607) (lf 101717107859607)) (node (lf 48933972369429) (lf 1008922871475208276) (lf 48933972369429) (lf 48933972369429)) (node (lf 2039929) (lf 765686709349597192) (lf 2039929) (lf 2039929))) (node (node (lf 8117414155484147122316) (lf 900822184887795723) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 864796144299262110) (lf 981884780365135924) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 6510338139) (lf 1130485979237498892) (lf 6510338139) (lf 6510338139)) (node (lf 3326221) (lf 8191120057635816423436) (lf 3326221) (lf 3326221)))) (node (node (node (lf 4630814725) (lf 3227973) (lf 765694405930991638) (lf 4630814725)) (node (lf 7046733833) (lf 116553870114840) (lf 7046733833) (lf 7046733833)) (node (lf 13490495625) (lf 8265096208204882935862) (lf 13490495625) (lf 13490495625)) (node (lf 7047258185) (lf 1130534359494672422) (lf 7047258185) (lf 7047258185))) (node (node (lf 1433739) (lf 3408241) (lf 8560226089090658467876) (lf 1433739)) (node (lf 16040468655) (lf 900805692213329948) (lf 16040468655) (lf 16040468655)) (node (lf 7449862223) (lf 1008911876358930496) (lf 7449862223) (lf 7449862223)) (node (lf 1657385142991847472) (lf 7453115184498247565320) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 12282224791) (lf 94561490010123) (lf 114361558040656) (lf 12282224791)) (node (lf 136352328261814) (lf 8264961094718503436332) (lf 136352328261814) (lf 136352328261814)) (node (lf 1728663) (lf 1035951066443448416) (lf 1728663) (lf 1728663)) (node (lf 2056429) (lf 855758701897170952) (lf 2056429) (lf 2056429))) (node (node (lf 14966841503) (lf 981890281211904064) (lf 14966841503) (lf 14966841503)) (node (lf 106115557171377) (lf 981890277923356724) (lf 106115557171377) (lf 106115557171377)) (node (lf 193520556818520) (lf 1130493676355878932) (lf 193520556818520) (lf 193520556818520)) (node (lf 3277079) (lf 6124994653782087483412) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1677860873) (lf 3244369) (lf 6493992588950267789338) (lf 1677860873)) (node (lf 837765199746654346) (lf 981886979388424216) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 99740291233317385855918090) (lf 1116992771199942710) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 61030076801067) (lf 1130517867491098672) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 11879456909) (lf 3506553) (lf 999900283486847014) (lf 11879456909)) (node (lf 532529) (lf 8043618171436002656284) (lf 532529) (lf 532529)) (node (lf 5436448785) (lf 8265123239698251857992) (lf 5436448785) (lf 5436448785)) (node (lf 2007219) (lf 6124994647185017716744) (lf 2007219) (lf 2007219))) (node (node (lf 85232590957989897410068490) (lf 102263909990452) (lf 8781587035567761784900) (lf 85232590957989897410068490)) (node (lf 9224227824150620029082) (lf 864785693569187884) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 12691900403601361141784) (lf 1130484879457419272) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 7986733119) (lf 8781695088973470040072) (lf 7986733119) (lf 7986733119))) (node (node (lf 2885984291) (lf 1035944469373550603) (lf 2885984291) (lf 2885984291)) (node (lf 1663171) (lf 112156897542196) (lf 1663171) (lf 1663171)) (node (lf 7181492323) (lf 1130496975025029142) (lf 7181492323) (lf 7181492323)) (node (lf 3490077) (lf 7231862348601457147924) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1400971) (lf 3490139) (lf 8560226083593100328986) (lf 1400971)) (node (lf 103915728511147) (lf 1008918473160097816) (lf 103915728511147) (lf 103915728511147)) (node (lf 59928820162573) (lf 9150503897146556252218) (lf 59928820162573) (lf 59928820162573)) (node (lf 7315693613) (lf 134706147819630) (lf 7315693613) (lf 7315693613))) (node (node (lf 12013707411) (lf 3506559) (lf 7674728333653995716650) (lf 12013707411)) (node (lf 12282388627) (lf 8043699236229295472668) (lf 12282388627) (lf 12282388627)) (node (lf 1008921229187940496) (lf 8486484170782192386124) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 958517) (lf 7231862342004387381256) (lf 958517) (lf 958517))) (node (node (lf 156132597514260) (lf 9329000500) (lf 156132597514260) (lf 156132597514260)) (node (lf 4362592287) (lf 8265123224305089069100) (lf 4362592287) (lf 4362592287)) (node (lf 122610245001371) (lf 1103486371437723656) (lf 122610245001371) (lf 122610245001371)) (node (lf 3318163) (lf 6051207673089068548108) (lf 3318163) (lf 3318163))) (node (node (lf 6778298403) (lf 1117019159478976523) (lf 6778298403) (lf 6778298403)) (node (lf 117111747322053) (lf 1035951066443415604) (lf 117111747322053) (lf 117111747322053)) (node (lf 13208400242012188368934) (lf 909811794976522266) (lf 13208400242012188368934) (lf 13208400242012188368934)) (node (lf 3440941) (lf 7231916391796985692180) (lf 3440941) (lf 3440941)))))) (node (node (node (node (node (lf 548871) (lf 3424565) (lf 909828289731313684) (lf 548871)) (node (lf 94569074278532) (lf 85765396856856) (lf 94569074278532) (lf 94569074278532)) (node (lf 7822338331541218279556) (lf 136347495727156) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16040927463) (lf 1071941381562155034) (lf 16040927463) (lf 16040927463))) (node (node (lf 80999653353768227677749252) (lf 3318163) (lf 6494001601647080685604) (lf 80999653353768227677749252)) (node (lf 103915460059277) (lf 116554944118808) (lf 103915460059277) (lf 103915460059277)) (node (lf 114912724082885) (lf 981886980059775034) (lf 114912724082885) (lf 114912724082885)) (node (lf 7449960551) (lf 138001460691006) (lf 7449960551) (lf 7449960551))) (node (node (lf 12013756563) (lf 9328558104) (lf 909828291610361904) (lf 12013756563)) (node (lf 1387172460461703188) (lf 954848889621086236) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 6107586579) (lf 9150593979034708475980) (lf 6107586579) (lf 6107586579)) (node (lf 8121147495) (lf 8781388844198808289288) (lf 8121147495) (lf 8121147495))) (node (node (lf 10537361549) (lf 918834384642424843) (lf 10537361549) (lf 10537361549)) (node (lf 96111964126363120197550110) (lf 8486511174787770613804) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15101305051) (lf 1103496267042521096) (lf 15101305051) (lf 15101305051)) (node (lf 3547567) (lf 6272586616372495335436) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1597603) (lf 3309887) (lf 693636811892932630) (lf 1597603)) (node (lf 126456052375714) (lf 954857684640038936) (lf 126456052375714) (lf 126456052375714)) (node (lf 57730333745221) (lf 9150449851752004452406) (lf 57730333745221) (lf 57730333745221)) (node (lf 7047274597) (lf 1103478676869480486) (lf 7047274597) (lf 7047274597))) (node (node (lf 139271) (lf 3424615) (lf 8560081973902582349860) (lf 139271)) (node (lf 4228259887) (lf 136347495776280) (lf 4228259887) (lf 4228259887)) (node (lf 8117504253868195217548) (lf 918839884214009920) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7449976881) (lf 1130534362313244752) (lf 7449976881) (lf 7449976881))) (node (node (lf 116558702747794) (lf 837755296490422283) (lf 936853188446388286) (lf 116558702747794)) (node (lf 135802505322663) (lf 981879282806980652) (lf 135802505322663) (lf 135802505322663)) (node (lf 102762974708232082422267924) (lf 1117009263874310228) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 136905775456441) (lf 792708307113869320) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 4228112407) (lf 981886979388424203) (lf 4228112407) (lf 4228112407)) (node (lf 21475369022) (lf 900822184887795764) (lf 21475369022) (lf 21475369022)) (node (lf 12913153249393756454942) (lf 1130496974353940492) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3293455) (lf 936849886958714892) (lf 3293455) (lf 3293455)))) (node (node (node (lf 10000375941) (lf 3490121) (lf 855766398478565398) (lf 10000375941)) (node (lf 58827831877675) (lf 7113965592) (lf 58827831877675) (lf 58827831877675)) (node (lf 114912455598217) (lf 981884781036519478) (lf 114912455598217) (lf 114912455598217)) (node (lf 136904835915977) (lf 1130514568553513002) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 927837191354318986) (lf 3539313) (lf 828755801064947750) (lf 927837191354318986)) (node (lf 16040452263) (lf 1035913683047710748) (lf 16040452263) (lf 16040452263)) (node (lf 1695947) (lf 1035933474525855808) (lf 1695947) (lf 1695947)) (node (lf 974947) (lf 6051198663690790535176) (lf 974947) (lf 974947))) (node (node (lf 48929945329673) (lf 954857684640038923) (lf 1071978769453793374) (lf 48929945329673)) (node (lf 34638576050203) (lf 7527109346167288709164) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332287332425) (lf 126450951569508) (lf 53332287332425) (lf 53332287332425)) (node (lf 2105565) (lf 8560172030501967134728) (lf 2105565) (lf 2105565))) (node (node (lf 15100780689) (lf 918844284475113544) (lf 15100780689) (lf 15100780689)) (node (lf 17248559289) (lf 1116998268757737524) (lf 17248559289) (lf 17248559289)) (node (lf 141302345490641) (lf 138001058529300) (lf 141302345490641) (lf 141302345490641)) (node (lf 3490073) (lf 7674521155976508391444) (lf 3490073) (lf 3490073)))) (node (node (node (lf 109960827576452) (lf 3473749) (lf 792718202718519322) (lf 109960827576452)) (node (lf 26941055131661) (lf 1008911876090232856) (lf 26941055131661) (lf 26941055131661)) (node (lf 8043708269824413548682) (lf 864793389747929146) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 13355938164705535279146) (lf 1103512762401538096) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 1450129) (lf 3391869) (lf 8781559997477323096102) (lf 1450129)) (node (lf 864788446912544912) (lf 7379562406379015110684) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 123709085573325) (lf 9150593976835685220424) (lf 123709085573325) (lf 123709085573325)) (node (lf 2056419) (lf 7453160220494521352200) (lf 2056419) (lf 2056419))) (node (node (lf 120409073885339) (lf 112155286732811) (lf 1071967769371279434) (lf 120409073885339)) (node (lf 12685107373) (lf 8043699245025388494892) (lf 12685107373) (lf 12685107373)) (node (lf 52232909905947) (lf 1103472077786349576) (lf 52232909905947) (lf 52232909905947)) (node (lf 210014103650366) (lf 6272559594774731063308) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 11476967587) (lf 1035947767908483083) (lf 11476967587) (lf 11476967587)) (node (lf 1613893) (lf 1008922871206674484) (lf 1613893) (lf 1613893)) (node (lf 57731139018789) (lf 1130514567211335702) (lf 57731139018789) (lf 57731139018789)) (node (lf 3309863) (lf 828753600833699860) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 548883) (lf 3359031) (lf 7674728321559367811092) (lf 548883)) (node (lf 94569074278532) (lf 900805692213133336) (lf 94569074278532) (lf 94569074278532)) (node (lf 954875284611965060) (lf 7084387493895012302902) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 15638257831) (lf 1130500274499485732) (lf 15638257831) (lf 15638257831))) (node (node (lf 112710479126669) (lf 3440993) (lf 747687704002871332) (lf 112710479126669)) (node (lf 130304007577765) (lf 1008926169741606936) (lf 130304007577765) (lf 130304007577765)) (node (lf 130305886871749) (lf 1008908578226700346) (lf 130305886871749) (lf 130305886871749)) (node (lf 909391) (lf 1130514570298343492) (lf 909391) (lf 909391))) (node (node (lf 29139004465171) (lf 105557411430411) (lf 1044936280431722544) (lf 29139004465171)) (node (lf 34638307581975) (lf 981870487385358364) (lf 34638307581975) (lf 34638307581975)) (node (lf 14295916691) (lf 1035940071595622476) (lf 14295916691) (lf 14295916691)) (node (lf 7986798647) (lf 7674593206973476683784) (lf 7986798647) (lf 7986798647))) (node (node (lf 121506572230805) (lf 1008906378532012043) (lf 121506572230805) (lf 121506572230805)) (node (lf 106115691372719) (lf 94565114347564) (lf 106115691372719) (lf 106115691372719)) (node (lf 15101305045) (lf 1130525561388253192) (lf 15101305045) (lf 15101305045)) (node (lf 3227913) (lf 8191048000041778364428) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1409359877) (lf 3440961) (lf 6493992586751244533782) (lf 1409359877)) (node (lf 2617548809) (lf 94565113888792) (lf 2617548809) (lf 2617548809)) (node (lf 48933703852041) (lf 9150485880549023481910) (lf 48933703852041) (lf 48933703852041)) (node (lf 8121032807) (lf 1130507971215212582) (lf 8121032807) (lf 8121032807))) (node (node (lf 647215) (lf 3391851) (lf 101166076330020) (lf 647215)) (node (lf 7449468971) (lf 7822194192156302082076) (lf 7449468971) (lf 7449468971)) (node (lf 8707854109071898083468) (lf 954868681233039424) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7315726417) (lf 1130534363252768862) (lf 7315726417) (lf 7315726417))) (node (node (lf 1237015) (lf 954848888546885643) (lf 936856486981271620) (lf 1237015)) (node (lf 9076653869361651925142) (lf 94565113954348) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 121510330671253) (lf 1008926170010091610) (lf 121510330671253) (lf 121510330671253)) (node (lf 1153058410315284664) (lf 882806691161735176) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1302679) (lf 1035930175722176523) (lf 1302679) (lf 1302679)) (node (lf 12953575613) (lf 102261292744756) (lf 12953575613) (lf 12953575613)) (node (lf 15101321375) (lf 1130514566540247052) (lf 15101321375) (lf 15101321375)) (node (lf 3195157) (lf 8781559983183671934988) (lf 3195157) (lf 3195157)))) (node (node (node (lf 13221666949) (lf 3293515) (lf 7674755344256643710998) (lf 13221666949)) (node (lf 90068884532267569981440010) (lf 954863182198259736) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1663051) (lf 1008906378800791606) (lf 1663051) (lf 1663051)) (node (lf 136355080093896) (lf 1130531061228175402) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 5435957261) (lf 3473779) (lf 8560081975002093977638) (lf 5435957261)) (node (lf 3288719405) (lf 7822239228152575868956) (lf 3288719405) (lf 3288719405)) (node (lf 1958095) (lf 8265060189303468556360) (lf 1958095) (lf 1958095)) (node (lf 811059) (lf 828743704423596040) (lf 811059) (lf 811059))) (node (node (lf 1269787) (lf 94567328940076) (lf 909831584239665214) (lf 1269787)) (node (lf 1414164371814563866) (lf 9150422824656682041388) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 48933972287513) (lf 137997837049864) (lf 48933972287513) (lf 48933972287513)) (node (lf 2007229) (lf 936823495189987336) (lf 2007229) (lf 2007229))) (node (node (lf 123155906789520) (lf 981896874993221643) (lf 123155906789520) (lf 123155906789520)) (node (lf 5033730115) (lf 1008916274136809524) (lf 5033730115) (lf 5033730115)) (node (lf 17248821457) (lf 1130525562193559572) (lf 17248821457) (lf 17248821457)) (node (lf 3244315) (lf 6493947549655459119124) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1138699) (lf 3227993) (lf 7674701303260138422298) (lf 1138699)) (node (lf 59926672416781) (lf 918844280247222296) (lf 59926672416781) (lf 59926672416781)) (node (lf 1679437) (lf 7527172404258653405242) (lf 1679437) (lf 1679437)) (node (lf 7315742821) (lf 134703329247300) (lf 7315742821) (lf 7315742821))) (node (node (lf 1543675923) (lf 3506557) (lf 1071947978161979430) (lf 1543675923)) (node (lf 105564995944592) (lf 864776897073512476) (lf 105564995944592) (lf 105564995944592)) (node (lf 123709085556881) (lf 9150620998433449492552) (lf 123709085556881) (lf 123709085556881)) (node (lf 1859763) (lf 6051225685288554807304) (lf 1859763) (lf 1859763))) (node (node (lf 8043618172539944263818) (lf 123151745187851) (lf 1071978764487606360) (lf 8043618172539944263818)) (node (lf 12684992669) (lf 918828889097732140) (lf 12684992669) (lf 12684992669)) (node (lf 1558297154224275482) (lf 1103475376321282056) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 141303889002688) (lf 7231790286609372577804) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 12013854883) (lf 1035951066443415563) (lf 12013854883) (lf 12013854883)) (node (lf 55531042086981) (lf 1117009263874179124) (lf 55531042086981) (lf 55531042086981)) (node (lf 107598678058756990325784612) (lf 1130534358420930582) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3522857) (lf 7674593213570546450452) (lf 3522857) (lf 3522857))))) (node (node (node (node (lf 1204357) (lf 3359035) (lf 936830092259754004) (lf 1204357)) (node (lf 6912598055) (lf 1035913683047514136) (lf 6912598055) (lf 6912598055)) (node (lf 1892553) (lf 8043618185729653817398) (lf 1892553) (lf 1892553)) (node (lf 16577847527) (lf 1103489671851704356) (lf 16577847527) (lf 16577847527))) (node (node (lf 112711552835717) (lf 3375461) (lf 765702102512386084) (lf 112711552835717)) (node (lf 8707709976289488486564) (lf 123152013983768) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 121510062301381) (lf 8043681241621995257920) (lf 121510062301381) (lf 121510062301381)) (node (lf 16040902862) (lf 1130517869235929162) (lf 16040902862) (lf 16040902862))) (node (node (lf 46732801155093) (lf 123154631229464) (lf 7674728336952530599984) (lf 46732801155093)) (node (lf 101717107957911) (lf 85769021325340) (lf 101717107957911) (lf 101717107957911)) (node (lf 14698569923) (lf 981901273710936148) (lf 14698569923) (lf 14698569923)) (node (lf 2023655) (lf 828755799051681800) (lf 2023655) (lf 2023655))) (node (node (lf 12684861581) (lf 100064887128118) (lf 12684861581) (lf 12684861581)) (node (lf 7084410014100092207262) (lf 900819985864507444) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 14832803997) (lf 1130534357481406472) (lf 14832803997) (lf 14832803997)) (node (lf 3195149) (lf 7453232280287582666764) (lf 3195149) (lf 3195149)))) (node (node (node (lf 2483134469) (lf 3547567) (lf 7674593214670058078230) (lf 2483134469)) (node (lf 7046750217) (lf 105557411659800) (lf 7046750217) (lf 7046750217)) (node (lf 99135754527527676485861384) (lf 918834386655871030) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 860261) (lf 1130525563401519142) (lf 860261) (lf 860261))) (node (node (lf 1433745) (lf 3539307) (lf 7674728330355460833316) (lf 1433745)) (node (lf 11879702699) (lf 819740897712701468) (lf 11879702699) (lf 11879702699)) (node (lf 7449747535) (lf 8486484164185122619456) (lf 7449747535) (lf 7449747535)) (node (lf 1657385143260479568) (lf 6051162634893771505672) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 10256632915856673923078) (lf 85768618082315) (lf 111063023157322) (lf 10256632915856673923078)) (node (lf 136902151184567) (lf 7527091331768779194412) (lf 136902151184567) (lf 136902151184567)) (node (lf 9003002017000365523092) (lf 1117012562409193562) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2056379) (lf 1044936277747367944) (lf 2056379) (lf 2056379))) (node (node (lf 12819095707) (lf 918839882200645643) (lf 12819095707) (lf 12819095707)) (node (lf 12953575601) (lf 900825483422728244) (lf 12953575601) (lf 12953575601)) (node (lf 1843297) (lf 1130485979774369812) (lf 1843297) (lf 1843297)) (node (lf 3162391) (lf 1071933684510818316) (lf 3162391) (lf 3162391)))) (node (node (node (lf 188423) (lf 3490125) (lf 1071939182068957206) (lf 188423)) (node (lf 102816082649251) (lf 1116992771199516696) (lf 102816082649251) (lf 102816082649251)) (node (lf 58829979607107) (lf 100062672486454) (lf 58829979607107) (lf 58829979607107)) (node (lf 59930565173323) (lf 1130511270421233712) (lf 59930565173323) (lf 59930565173323))) (node (node (lf 10035389090457605734408) (lf 3424633) (lf 909828290939273254) (lf 10035389090457605734408)) (node (lf 401453) (lf 9150404801462079504412) (lf 401453) (lf 401453)) (node (lf 5436465225) (lf 954873078876897352) (lf 5436465225) (lf 5436465225)) (node (lf 2056437) (lf 666607517547266056) (lf 2056437) (lf 2056437))) (node (node (lf 85231410240267290920763402) (lf 94567328989228) (lf 909834882774548548) (lf 85231410240267290920763402)) (node (lf 105015911211163) (lf 8265006130714777223212) (lf 105015911211163) (lf 105015911211163)) (node (lf 66526963769369) (lf 138001460928574) (lf 66526963769369) (lf 66526963769369)) (node (lf 9445858999802391134396) (lf 999873890375893000) (lf 9445858999802391134396) (lf 9445858999802391134396))) (node (node (lf 123158188490896) (lf 112157300195339) (lf 123158188490896) (lf 123158188490896)) (node (lf 13624713411) (lf 954875276826345524) (lf 13624713411) (lf 13624713411)) (node (lf 7181475939) (lf 1130488178931875862) (lf 7181475939) (lf 7181475939)) (node (lf 3391773) (lf 6272631656766815633428) (lf 3391773) (lf 3391773)))) (node (node (node (lf 614411) (lf 3391835) (lf 909811793030365210) (lf 614411)) (node (lf 11068532857727317475340) (lf 109958276907032) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 42336231399437) (lf 9150485882748046737466) (lf 42336231399437) (lf 42336231399437)) (node (lf 893005) (lf 138003608961118) (lf 893005) (lf 893005))) (node (node (lf 5570256915) (lf 3408255) (lf 999900283755282474) (lf 5570256915)) (node (lf 3959873587) (lf 7822320292945868685340) (lf 3959873587) (lf 3959873587)) (node (lf 941365585509941392) (lf 8486457149184428113996) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 991349) (lf 6493992579054663139336) (lf 991349) (lf 991349))) (node (node (lf 15944730714125) (lf 126450682724363) (lf 15944730714125) (lf 15944730714125)) (node (lf 4362592315) (lf 954857685714108460) (lf 4362592315) (lf 4362592315)) (node (lf 122610379350171) (lf 1130500272620437512) (lf 122610379350171) (lf 122610379350171)) (node (lf 3227907) (lf 8191020978444014092300) (lf 3227907) (lf 3227907))) (node (node (lf 8338730055520019054755) (lf 136348770959460) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 97926681115943860034904068) (lf 119853881704500) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 61029942616103) (lf 1130500273828397082) (lf 61029942616103) (lf 61029942616103)) (node (lf 3260715) (lf 6494019607249497178132) (lf 3260715) (lf 3260715))))) (node (node (node (node (lf 1335435) (lf 3506491) (lf 999880487445659668) (lf 1335435)) (node (lf 127005338427555) (lf 819749693805658136) (lf 127005338427555) (lf 127005338427555)) (node (lf 1646665) (lf 7527136373262611120182) (lf 1646665) (lf 1646665)) (node (lf 9076870068535266394278) (lf 1130525563267301412) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 7527046280383705464964) (lf 3506533) (lf 7453277329477995986980) (lf 7527046280383705464964)) (node (lf 8707709976289488437388) (lf 7114358808) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 130306155323533) (lf 9150485886046581620800) (lf 130306155323533) (lf 130306155323533)) (node (lf 131407076245678) (lf 1130534361910591562) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 117108525670547) (lf 774704900767711243) (lf 936845485422542896) (lf 117108525670547)) (node (lf 135802102669479) (lf 864785690750517292) (lf 135802102669479) (lf 135802102669479)) (node (lf 46734814781461) (lf 8486511196778003169364) (lf 46734814781461) (lf 46734814781461)) (node (lf 13872496543863466164312) (lf 828759097586614280) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1302559) (lf 918836583665713163) (lf 1302559) (lf 1302559)) (node (lf 864796144030826654) (lf 1008906378532012084) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 6510338127) (lf 693631316280950796) (lf 6510338127) (lf 6510338127)) (node (lf 3162383) (lf 8781415867995595816972) (lf 3162383) (lf 3162383)))) (node (node (node (lf 9463472261) (lf 3260741) (lf 7674638250666331865110) (lf 9463472261)) (node (lf 7046832137) (lf 119852807651352) (lf 7046832137) (lf 7046832137)) (node (lf 15638077641) (lf 954863183272247350) (lf 15638077641) (lf 15638077641)) (node (lf 8121032777) (lf 1130500274902138922) (lf 8121032777) (lf 8121032777))) (node (node (lf 1695883) (lf 3441009) (lf 1044925280483475492) (lf 1695883)) (node (lf 11745452199) (lf 918820090991247388) (lf 11745452199) (lf 11745452199)) (node (lf 14027448523) (lf 1008911876761583680) (lf 14027448523) (lf 14027448523)) (node (lf 1657384043480219696) (lf 7674476113383164837896) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 100066162565266) (lf 94567328546860) (lf 1044949475108126800) (lf 100066162565266)) (node (lf 16644513974) (lf 819749696892747820) (lf 16644513974) (lf 16644513974)) (node (lf 2023647) (lf 123152416669792) (lf 2023647) (lf 2023647)) (node (lf 2056413) (lf 8781505937789120135176) (lf 2056413) (lf 2056413))) (node (node (lf 12953313437) (lf 1008911876090232843) (lf 12953313437) (lf 12953313437)) (node (lf 12953559225) (lf 1008911876090232884) (lf 12953559225) (lf 12953559225)) (node (lf 193520556818512) (lf 1130494775867523092) (lf 193520556818512) (lf 193520556818512)) (node (lf 3293463) (lf 6272568606372032331796) (lf 3293463) (lf 3293463)))) (node (node (node (lf 4899086345) (lf 3342673) (lf 828753601236353050) (lf 4899086345)) (node (lf 837764100167843978) (lf 102261292744728) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 99740291233317385788735498) (lf 7379562422871689527354) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 61030076604459) (lf 138000521166896) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 14026940557) (lf 3539321) (lf 1044936279760633894) (lf 14026940557)) (node (lf 401425) (lf 837755299309240348) (lf 401425) (lf 401425)) (node (lf 6510223433) (lf 981894676641169480) (lf 6510223433) (lf 6510223433)) (node (lf 2056439) (lf 6272568599774962565128) (lf 2056439) (lf 2056439))) (node (node (lf 102815008792731) (lf 105557411659787) (lf 1044942872669519940) (lf 102815008792731)) (node (lf 9224227824150619963546) (lf 9150449846254446313516) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 12691900407449987383320) (lf 1103464381204840456) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 7449862207) (lf 5534689831825006821388) (lf 7449862207) (lf 7449862207))) (node (node (lf 2886000675) (lf 116555346771979) (lf 2886000675) (lf 2886000675)) (node (lf 1728707) (lf 1035940071326974004) (lf 1728707) (lf 1728707)) (node (lf 15504007363) (lf 1130500273559961622) (lf 15504007363) (lf 15504007363)) (node (lf 3522845) (lf 7453223277486374420500) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1663115) (lf 3539291) (lf 8781587012478017601562) (lf 1663115)) (node (lf 97318390292621) (lf 112156897542168) (lf 97318390292621) (lf 97318390292621)) (node (lf 12249124497688531386436) (lf 8043735281518988918842) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 7315497005) (lf 138004682702958) (lf 7315497005) (lf 7315497005))) (node (node (lf 14161191059) (lf 3539327) (lf 882798991359115306) (lf 14161191059)) (node (lf 12550824099) (lf 918820092602056732) (lf 12550824099) (lf 12550824099)) (node (lf 1728595) (lf 981896876067078220) (lf 1728595) (lf 1728595)) (node (lf 2040053) (lf 7453223270889304653832) (lf 2040053) (lf 2040053))) (node (node (lf 156132597514252) (lf 136347495333899) (lf 156132597514252) (lf 156132597514252)) (node (lf 4228341815) (lf 981879283478380588) (lf 4228341815) (lf 4228341815)) (node (lf 9224371956933029675210) (lf 1130507969201946632) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3416479) (lf 7231799293808627335180) (lf 3416479) (lf 3416479))) (node (node (lf 3557138469) (lf 1117019160754192486) (lf 3557138469) (lf 3557138469)) (node (lf 112713432342661) (lf 123152416636980) (lf 112713432342661) (lf 112713432342661)) (node (lf 131407277777123) (lf 1130514567479771162) (lf 131407277777123) (lf 131407277777123)) (node (lf 3457325) (lf 7674638249566820237332) (lf 3457325) (lf 3457325)))))))
set_option maxRecDepth 524288 in
private def p39166 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e7c4708794a5fb01e401f809aa5f71d0439f803f00820672949c4bf25254be63d180b0a52701e439a9292a5ef06440e652f5a4ce0b04978c02304c14bae39b830d25d60e62977c1c90b694bae1d98e52a59b1cd425d92c5a412396293fc07b24fd0c9696292bb252a4bac1928e409b5703b407992a11be90c96977928b258a4bac95d82c50e6e06c41ce83a1061a0c949668daaa38b010c8e252cd9bc64b340d080f300ae033413382af00ea4bc497a80c709624b9297ac0e925e71ab473952f180fe255c32f8e70a59b37e493392af002e008c0e28065040e4b32977d2eb1ca54bb60208064a5d70b1495552cfa59e02c2974c8d10f754b9e3dd88d10f454b3e3d291f302614b1696292cea5cb02c43d187790f7604e2971c6ad1b114b863568de8a5bf1ab470052dd80e601d46fa52db81aa03446c452cf83624b3a96ccdf70342377a96bcdf50342377293dc079032249ea96ac8e10f6d4b3e162873707420c64967803f25994aa602b92a8a4fb02c493e878aa5a70b1418c8222a5a322e43e852cf858a1cdc1d0831901b60194966ce13258f394c11c8d7aa52f1cdc1d8831907314a2e94592b31cd14a2e94592970e821cf4166829705824aac73f528b83624a2a960c2c506614a2e9609297051a39a49638d970e6e4a2c1ce82c5259708cc71e52c9830e4aba963d2c10092472a962c0492587079410652c1a52e4afe95992baa57b238c3e652bb8e821cf439b829b053e01f416092b6a5730a7c95bc1e704c14ad647187a0a56706c439b92b185760edc1ce52af8e6e1cd4956c07b02dd4aae39b81b107660e72954c0f3254f02c4952c7a30ef21eec09952a381b20192950c1b724cd4a7e07c813ea53b1ef445c87e4a5371edc470878aa533238c3d75297a53239fc1d88e6903621cdc1048e23045a38f494b831907414a660d88737073a4a5e16282bb1c7a39a411682091c454a5639b928780fa4a1a949c48d08d5476e03f91da8efb1df43f35291807e0192947c8f7251b23a4457528b876639fa944c31b027d49fe39b873524fd4a1e160825c842346b475742098412006410852858e6e0c6c941c3b307314a0603d927f820205ca93ec8e10f3d49ee023809aa4f31cd425c9277a4123a7a93ac0b5016e0e82939c1e5044549c6162926f83ca0892460c6b90f071e0c460526da30a1c7a935c045088d49a63b1878991e61e24472c8e50e71499e39b8735231301ec0b9439b8e0a46221ccc39b01820e6240ac70107fa165429847878f0e2052918d231102d4996380872ea4c707bc0f886f2a4c31bfc92fc6470e551c8e29288690e461e163c288dca4bb023c257525b87ce12ba92cc15302f9495e469878911e649563828764a4a72354928c8e910091e0646b8781105e0e92927c39d249b02dc0ea52358e7216fc91a88e6a4971c5437f876b066e1cba924c6c90ec9491e41983a6a48b0dcc1d35243a3c200a2920c789105548fe3868764a47b1e2441583a6a47720ac407c8f5101d48e62dd923790c648d6474888c900f201c1d38781105d48ce479923191ea200a90ac30723c71ce48f188068eff1dfc4739214a45f1bdc39148cd919a1b4a916c7d910cb2364432487590ea23d43ea47c78f0a1f1a915c04d041548a6430922791ea21d2912c73706ba0d7c17f825aa4471f64910c8d9100d487e01180250bc548760fa82c304b520e615f825a8ee3140428383f3002620e44708770a4371d8435b921991e623d445d44fd91ae236444744f389e602e427e52178e1a0de418852158cee1ce2909c35d23fe01f40f382c104b548462a0853b0215483e0718064a41b03f4091520b87ba46da904c07f098e0f74236520781f2048a902c6010de5480e90186230c663442901cd0d0c523422399c7690e654806091802304190d8639b836706c147fe39b8360a3fb1c4c39851fb86d61d5a8fcc0b90186073a8fbc717083947d60708066a3e722e43de51f1898e47be20e91ed8c02182c37951eb817e00a28f4c67523cf1be42f991e58e72226c8f1c8d911d547860f481eb0de5477e38b84c70839477603f8d8f23b7132423651d98e261caa8ebc0e1035e07328eac5910955474e37086ed0a8947463888730a39f16742df51cd81c206bc0e751cb81c201928e4c563235a46ca440c8e11101049607c812483af164425741d183ae02d40e851c796be0d9c63651c5889601a28e1c5c92383130c27d51bf889201a28dec0e723770f0c17651b9857a1a7a8dbc07f098e119a2e3c5cf0b9a1d5a2e1c5c70b861d5a8dac4c309f602d42da51b39b0a15a46c745c5836607340e7876d0b8a1d5a8d8c5450e2e46c28d4c07f07ae46a28d8c4c1087246be1ea841ca35b06cc2e484c30b6946ae26084410839111e072844700cd46a624384bf08cd469e39c83a511ce23a441651a58d021ba436d91a38b320dbc3ab51a18b321d5a8cfc73910ea467647a88e4a33719c42298666a3331bdc39085ed232f235444cc8e91131465633f827323271ce43ff88c311d9464637486db231f1a042c88756a31b168c2ba84bb0ec1462e229857289e313a427880c6a3131c848c3c763230b234c8c1c8f511e54606084816ca2ff1bdc38487228a1f14342878028a2fb19e416c86bea2f707b415f822aa2f319dc23f517785b219e413951758432090238fc6f70e3d45ce26c84df1a0d) (ReplayFast.packedGroup 6 0x16d46df80c504452b8e408881715c649cc9a493530282051c9ac83c31c06265c39a8c4b0e6e49fc0d692671bbe05bc01182330392376c62882230b3a03142da8deca4e749cc408881707060e044cb8735189626549a493530e6e359493f81ad24ce4b246b0816f01da356c0e48c510b3a35ec6c783c30b6a35dc25880cd25c949ce72988171022038439f86d70dd22b8c0328043008a14dc62b8ba31882080c08b8dbc9ca71cd439b927300f6394a939c8171022323c6eb8ae324e64bbe6b292df8082472a939c1451c052b8e1bf8a54902f205c9398dd715c6323e07c8c83835e04fa571d27310224d249a9873f0dae1cdc3748db915c6323c2998e031906152c5304ae38e6e298496f81c91906045457152df8e7e1b5c3748532a4e749fc40b881124e603ec93380c1018606e46f6875f0d3a37ba939c73f0dae1ba42998737190649fc40b8db717661cdc08b8a608e471bdc28085510e451e163c28868984b0ae493944fd89fa16f240bc73718362044187934926a6205c6128df91b7237cc1e192df1bee0b1c99382231aca079411c8df0984b1cdc4d98735184a394e07d818502e1309640b8dbf0e6e26cc39a8c89035a05cc0b780230392088c64780c50b3a16d46e748178e6e2ecc530873f0dae1ba408681170a66320a408c811102e37ec736833907861cdc5d987410e7a39549bc81ad2592385414f81ff1699205e39b839926c606dc1d082c50576205c9be8e2d1ca608b470948178e6e4a0a408c81726d6204497783b318494bbe40b936b1022309439b93591bf204bc0db936d07420314977481790222e8c6ab881105ea0d3440b88f510060c141018c56a6ff1c14390537d9bf206c495992a12592008c00b92bb040d4dee011801704194de603d87410e6a1cf439b82cd035a05cc0b792c90046005c0e2820700ca0a6c6bf826104660afc71752f5a5ea38a29bbc8e910ed4dd636f86e90a894dce342861e90234dd49b98810a6eb0bdc3868313025e4db491f88f726e723a440c933aa6e310fc27b536f8c7630129b5d36b26cf0bdc9b3536d8dbe1ba42cd8544a6d72e8c9b4c2f526cf48f41a6536585ba0e9291ed23d102d4d8e1d98df8a6c305140a18d5ca49349242b7535f91b2235a9aec7a701614d6e6fd927f1bc94d666f19357a4fe37e2431c8e910c54d5637e82f5060d4d3607192eca6930e8c39b934d26914d4e39b9352a5bf38246fb87350ebe38148d692dea6a74d3463553519be637ec37586df0e6e375c19a830f269a306a9a7c3b11bf14d361bf837718494d2e1d29241a482205a9a4c37918354d1e17a8304a68b3a0c25d8e8ca68701ec39b825f04ba008c0609266a68309141e192c91b4636a41348e0ea67f06b4964527f836a49fa99ec07b0e6a1cdc07d818d02e14cee17b837f069949ee06d927aa643131434e47af8f5e238c3c652f38dee0bd41a6881711ea234c3904e7b9bea197c6ff420b859a4c84192928b041638b41168233046a384c6bd8e7b01c24714979532184160b2499d8e2d045a08cc7098d7b00864c828d9d1b31ac94cee164861b0d314cc6268869ca65f1314063532780824c8297ec4b9264d382e11c8e0aa557036497e420b84160b3495592f4a64b0b2434e52d78dfa4b5a990c06501721a72944c1bb25114b6e258869c8417082c955c2c92555082e3ba819f04164b6c9339317802e472a96dc19f23964bec1d980e103994b5e17a932084171dd40cf87350e6e4b5c5c08b4d04664ccc0aa8d6524ce008c00b820aa5af1a249454775859a1dd295ac13101e603bc6dc5285849602c495a87f28fe323843f84da3a662368c6d351c98e6a36ae9048e468eeb4bd4945932f250a0aa439b873503624aac1d980b7017a03141608399039a0c346d5877525760264964846b262e4b5c06892db1ae235948e4865f05b632e296bd2dd25ad4c5e96e8dff1bce361407980d125c936ae39a84b7097612f498c87e39d2e46b474d47758eea113c99247758eea08cc6c2477991a21f8a3bac73707660e6418692ab058206c49428059055201dc3ba92c90ef2197c6d592d7846635846b280f325c936ae39a80d125b635948e482d517011de66ee8dab262e4b5a3bac07700b20aa499a80b10f421e8c3ba87790fe61eec99d8ddd1b564b5c0c29338a67701dc15481df0cbe08cc12582671ab54ce66ee8dc11ae24cde0a08130a66b03440668d5aa66708b41198d68a66309ac1338e0ca65f06c41d980e1039a019497d801724cd1e3e468878ea64b08cc98ec7352412361297ad285064a4bd4992928b0e6a376c98e81a91c6e46b4996c6ad1c654bd639b806f00e601d46f98e25036e4bd2992c0c926494c761928ddb263a4a2c99482a90e6e0ecc1cc830d25c94cae02b8132a6531cd425d9327a41238c2972c05725c94c9606880cd1ada4a446d2531d81da03cc98e532381aa02c2990c30524620d3298fc8f5102d4c769508df2a637030c1d053198e6a482296bc07725ae4b9298bd2950192035406880cd1c9235c46d381b1076600fc0338079013e13ac0ea52ef8e6a37e49778e769b4709946d15315808247d2989c68d18b54bbe97792aea6231cdc37586df03624aac19883a0a61f238c3cb519d8da61ce48ce88c8a61b1e243b2530ba306225a984c5411d454c1e2a08db2a60b012404d53038fc24c0647187f2a5ff)) (q (ReplayFast.packedGroup 6 0x39729f9ce5927e308cc71853ef899e1a729f6d2b31cb14f963a0873d0e6e01f412e8261018e079c9f253eb84ca082a70fc2611c6e079c1178e1ea7d3132c34e53e781b6031a9f2c0df053d4f8e161869ca7c31d7c7265375836606bc9ba53dd9bde4f7474653df9c9a1d7c72853dd81e60d1c0ae53db9bca379c9dd845ea72f1d7c9cb47a98f5202c29dfc75f1d3535661a3865f0ad215ac9dd824d049e116c6ac875b277d4f666f685691bcd4f5e757856924ed4f566f784bb1bcd4f46963939927a14f4e9e982ad055e4e6474653d3a58e390c9cc9392a7a3472425d8e50a79b4e4c9e652778e6a49da9e7c7351d1248242b48e82a79b390c1578e8ca797050409953c9816a4f1e06082ea9b9f37b46e78db301e605dc0ab53c582de4f0e73d8e0888bf197c22f5393855a4e4a9e0c30d04454a5e94b8e76a77f078c0f093bd8cfe46729ddc2ad068e003c008815d08ae093a9dcc79f01614ede9cd82a71c854ed63038e64a767482474153b1a7620acc15a8e2ea76338f41588e8ca75f482474d53ad8ebe390a720c65f1912092c22e845f06921d6472053ab8cbe3222720c67f07a20f4c8ce4e139c82383470953a98cbe390a465c8e911961b4a3f3c7e7110e1efc09c53a7836638129c8c37927214e9639a873718420dfc63253a3809a048a345c68b18954e861a38386a73f030c060869ca73b39447068e229b571cd403a80771b554e6e15682a31ca94e6630d86a0a72f197c74d533d805a00bc6d2933d1b7d4e5602a80330856018a97ec73525f94e4e15a8e50a4f312f493c53918e6a1cdc1bb8c16a71f02d406082eca71b39541878ddea7174ba43e75389a69231aa3d3c7a704921fe644387f8a56f1cdc7078e3f00fa4ada9c3d3871c1138360f38e0ca70f0d1c728483d91a220f29c2c1e705354e0e07c9288a6ff01e439b827f04b94de615e869ca6db0644903534fa5fe02c29a5c04905064d060f38206a60b1e8405852d39c7e0d1c72a52c780fa1dda8c6ce030755383639b807d04f6097a6ecc1e525a536f602a80cb010e018c479c78f0f31235e1a382488fdb039c3f64877836e0aec1ce47eda4fe1bac36f92b3260a0cd21c1c075049105be4088805070605ba283c2410fda236a1c1d27f00f61d0437586df0e7a06b496492bf07060cba0fdc6f726fd05be28381fb1c26201493f81fb0a0e376403d87350e6e06b40b781851b7a050440281ad268638345238a2f26824de2283c8051022141c103927f0dd61b7c01181e525420cd240cc147028a36da3fac2d30755141e03d87350e6e005c0d6817287070cd43bb829b01ce0f0c982438186ee0e920fdc23d0fea1bdc9bf88d711b220bc11c81f9100a49fc03d881100b606b48c692672592008c977934303f607fc1d58bc526820f0c71f41fb900a01ec0fc81ad2592499c01192ef0e6a1cdc11e87f50dee4dfc46988f511e62354474887710321c140188055165e2e044aa8b4d03f60bd41a6835107060e04125850700ba28ba3fac23903f2201493f807b1022016c39b81ad24ce4b24011918d258e07fc9778b4d17261fd419b8b5ca5df1d0439e8737053e0a7496bc2b704c14b1e402927f10221cdc6068bb326da0cdc5e283ab06ee20b441a88e9106e206447f834d256b1b2c3b2518d8dd61b7c19792b3258d1fd61bb92d68eef1cdc95a45078fea1fcc46888e30eee1e84058918d0a0a141c00952d785ea4b5c1a6823926954b0e47488189beb22e43fb4db9809a0832402c8051b724bbc6fa8df7100a36e411c82331be237cc6fcc04d258537d64028db9269a35946fa934f1bea204437586df1bf20f0c1974df99bea204437586df1bf24e061e1832ca64f03749934df990220c746fc537d81ce0bb29a8c85f10521e726facdf50dbe1cdc37482bb073a06ec0de85449beb20146dc8dfb01ce4c146f99351045e0ac407c8df1009a048c0ba8209041a098c146827b03b236846fa92dd019600b412580870f371fe4443879aa60b0ae41764d5380f203741469304900b37e46a98df1100a35949b1c0432395380e9af882e900b380c40288110e6e2ecc5e28a4706ee05046fd831b1bad380e70193631ac9380e6a9880526f2051c70153798e6e2984535936b86ee4b5a6a9c80510221cdc6a98df926c6359411c822f1bee37cc94b831d1bf6375c0a08a6106ee29aa9b1c10d0e7e1b5c37493630a6628629b1c7410e7e06749a9d2fb2545354e40288110e6e2ecc5e28a471bf20ddc6fd831b1aa520164088df926a6201452353539bf220449a98805900a37c41e18df7045a37cc18e8d539bae050c7014805900a354c6b25353900a35949a98d531be14d4e1018a9ea56b07b415f82609aa74d4c8e54805902237e419b810d1aa61cdc9b18a611236291c553880511d22354320937e900b0bd402a8d5310220c344028819060a0d341a881fb03fe08bc1c08383049637cc3fa831d11a2375c3dd92b4a6c705046eb831d07864d666f982331bed4d4e08687410e7e1b5c3748051009214dc0ce8b0b9432291c5f681151591286650c8113022e2c2a50cca8b02322862993c28d05d549ce15c82229ca71c84571c73911aa23a4473481790121fb646187ec90232b8c40b837f10212b8e93989970e6a312c729881126924d4c39b8ae31b7206b4933816f004607246e38c51078616746e18dcf0466) (q (ReplayFast.packedGroup 6 0x212c0a88073287a4e72709c7a111c61f340d1815100e64dd4007815d02b208bc1a381751c26510607392eaa77b039c0e74c7182a201cc02a8735017e03142588c711d12355c0d29209099e3a0c9d88e8d01621e7c3d088e111c61e543e687f3109650fc001800f00220f441e9815d2882390c1a4865f049611743ac93bca8831cdc3b9825d1b5a098c23a808aa87f117c22c8e4308ea1dcc6d643cd8e6a4824741815100e61cfc39e83cd001e0f3c0ac8e81046e08bc0ba8e8b1c2a10ec0288d5309561022a1ec75f1d36393422c877308ea36ca638c055099e12c403981a3276202c470f940d18e210bc3af8ea89c3f1e8447187f30f9a068c0399277273a4eec70f540d9c6e1d7c71e4c71a81a31c270fc7a111c6212c3e681a3096202e405f815100e649dc9ce8459068e11bc238847502b63a546da817500960272638c73524121e84471884b02a21cdc70f939d068e104c6384e1f8962031405f815100e61d7c70f8e9b08be3932a06c7a111c61f340d180b902a201cc9ba800f02ba0564117834702ea384c975c3c3039907866d687731c8505460a881e125d603440699439256650a2975c15125d650f4a0682c526620c92975d2eb0e6a05449fa943da5d605440f09412a85f4c94746540d82a20784a1c92eba85e078497593ff1d1a12dca0683251caa0aa4a1e540da5d60ae495981e1285e4bac9ff8e8d096e4f4ca1e52eb82a20784a068e8d096e50fc959942b0a821ab4039814f25b2377c07992eb25c950fe9d8943d82a207840398055287715046f28e8701e606840a292a6a81b50bc9bc932503c25032a1cc735235a3a12a1bc0dd2859504e39a91ad282550d639a943380fe11b2a17c4cd02a150ae15482b31c5107860a893750e6a078406480d10196034ca149427068e50ac03c84cd285a4c648d6942ea8630c3c32f8c1aa85f13341b9859b0dd61b7c39b8e97261235447198335061e4de460d865f1d4d50b615c80c6a8571cd48d68db0a8531cd48d68e5ca84f1cd48d694259b621dcc72454239ca21dcc6da40a38f9a1fcc42580a283c31cd490481e0a83f12dca01d3ff24ed4fd68d693f4a76b10942714a6180fe1cd423683d708d61cf415c940f018e03740eb41e1a8060d1c0d1815100e6015439a81e1096229842a08de71d3203cc0a281330f7a22e43fb93b527fe3a7c25b941ea76b12c41568e3103be093c34a82331d3e4de472c4a6182a2500c0f08347096611542cd87350e6e46b45308d51028a3a820f0d403055a068c0a8807300aa02c43d087a311c623443e687f310961eec0f080a30a82379c0798133028a3a620f0d403055a01cc0d1805501621e8c46887bb02a213342b593ff03c115ae02a856b01e604cc0a28eac9aab0ae434e41e182a21334a0182ad00e6068c02a80b10f4623443dd83471c6a078c2b581e118eb31d434b4d51a61237a263ac2330eb708dc9da41e1857a07822b5c5411bdd078e0d1807318e90786266837326ea1bac36f87370d3a1504a0c83351bde0c3c4c240a3868e0ab40d180730e6e15ac9dd865f08b6093c4d9824d08de19fc00681dd03c60784131875b02ae05d4042919d1aa2355402480a2a84313449ff48af915e23a447b8760a837130c2688ea6a8071cd490481510e6a500ca0d84b70976507e8d68e96a837500c15a81a302a201cc02a80b10f4623443dd941b258e392e2a08ddd01e604cc0a28e4aa837500c0a88d59283605440d182b500e6015405887a311a21eeca0f8e3580aa15046ed80f30266051471a541f856a015405887a311a21eec1b985410466507602a938d1cbe377c0a28136a83701f40a89375056e5066266941781ce031a6acc2b500e6068c71285411ab1500e0a893f70e6a3a7ca0184b3282b46b475354039ca201f43bb8e3d06e64ec40d180730a8231d46f7539d9ca201f43bb8e3d045e4e729fbc4d127ee4ffe163869ca7ef134464993e327f54dfe15382b11c514a5e26881a300e615049f18e251ab331d46ee4c9389a24de263ac0f3061e4b920a8d31927ee500c7578e9b02a203440658e611b664acc74487731c9a197c1a38c75057246f473b4c7581a63a8c757868d0dce1b7c39b8c9300be187c21f8c748ee70adc9bf4151a7ee500c74d81511d121dcc71b929706491dcea01877326ea1cdc15d93ff073905469fb94031d5e12ec039805503460ad405887a111c61f343f9884b02a24b1c6ac8e4c82a34fdca018eaf097601cc0d18055056a02c43d088e30fe638dc0a88e4d0cbe0d1c0ef824e82a3500c71b93f71d5e12ec03981a300aa0ad405881510ee708cc73044518cb646720a8c07d0f42238c3b9879f11c21e54a01807300aa1cdc15b937f04ba09846d9826303b200b4a02808708a205440095413a5663a1297ad2f51c59503e03f940ea8230f5c06e84aea81f12fc07580c6a8071cd49049402a81b38bca03c2331ca93a369458e8ca80b00b404554038ad25014a018e83058a0aec9f954038ad24fdca015405a7ee15a474f875f1d06501ca0253ed81a24fb2a05c3c31ce1502605c82eca80f4acc1925405a6ea1cdc718875f1d060e741198e7107623962a01c75f1d3d4fde9fb93ef057a0b1c7309401846638da9ffc3b11ced387e39b87771c3d4ff606880cb1b514fee71f93f9846638929fbd3ef058e0af42b4873524124fca9face330466) (ReplayFast.packedGroup 6 0xd263bb815b09620d240a887350dd61b7c39b8e8527fe0d1c71992091d2e12e46a89309061e0cd460b49eb81ee0d2472e815b0e6a27ac25c91ad1cc135569c893a48eef056c39a877724f231c463a84bb235a1cd49d74c758e6a0842638c15b06921cd475384bb13a3482474b484ba59a39a23bbc15b0eee472425c93f71c991dde25893e28eb3397471f82c327c9056e07b877702b64ea419289d082b71ddc1a480f702a201cc02a87351aaa31d496393b701621e8447187cd0fe6212c9cb875902b63a1474692091d0631c432f845f08ba003c008846f02b2092c0ba826304ce36b406f80a082b74edc6aa80730e6a1cdc1a389a902ba056c6f2800d01e203cc0ba824904c6099c13293191c6a4f6c3af854108e538d66ea8db51c4601349654de58e6e1cd464486891d4d1d669cb83491aaa01cc02a877701ee31d496393b701621e8c46887bb1c8639440a887591c8131d63bb8de506923554039805518ea4ec405887a311a21eec93b8e3d1c6a4b12965c0df01354b163af8e36a4ef08cc3bb4d55834650e41e64777869203dc0a893750e6a39743bb8d551cd20c9471489eb0982387c71f865f046e399421f8ce100c22a4a70fc2c127c935563bb8373069203dc72e8685098a50ba1a4c1510e6a1bac36f8737069212c425b84b3277e49dca0f9325241215047418e3127ee0cd46f38a61868e0c3c60b49eb8e6a4b121a4d3a913d64a2c356834893a308cc97a434981ee4ea44f5832525162744039814f00aa38a41a480b1034a4b642a08e6086931e84471884b14c238fc160834894c31cd49048e5902a201cc32f845f08ba0f3c11b84d91cae399421d8ce093d71ddc35693a914c24b1c9e6807300aa1ddc6aa81a301621e8447187f30f9a053c4f54a618eee1ab49d492cb0eed27ae728938714c11dde07b93a902a201cc02a8e551cd227ac0d182b500fa1ddc0588e290f4623443dd8e1f0a8250729d4d397273b133c992539798ea4d1626793fe98eb31d41e8c1a303420f4263ac4cf01ee4d1463a8e2ea68b01cc02a9345054e02c43d088e30fe61f349cb834714c14e5e9a284cf0d3a0b0c9fc534581ee133c9ff8c751c514ade72a8e691c3f1d7c7304de5846638ba6aac6ad1d1929860a8807302ba003416b824893d71cd439b92d3268a39a24e8d3b128564a2a1a4c22f256d03de0a893750e6a03dc96382b9069212c46aa93d10d3a49e44e88e8d0976298407580c70d2a27aa4e8d27902a24dd439a873713a211ca530c7351d463a5c53085b49aab12c425b84b328050d261a48d5503464acca0983cc9aab4acc1a480f705724b1c0a8807326ea015470f869d27a602c43d188d10f76355c6aa8de51c95355e7428e8d01d6503c6ab80c69bcb1cd439b8de49c974eb47284e1f899a133c70f856b1c831d7c2394e1f899e13047534de5868e26a43af80c701d63a9a1a4c3490346068495983d1879a15046f24349a5660f4407b82b902a201cc9ba80550e6a4f4c05887a311a21eec1a493ff1aaa3a3474492092832355e6388e829aab0ae4963815126ea1cd439b84730eb227461a389a928311d6602a8e4a88e71cd439b8e4d1d5e48241a393ab1d350d26039805507a203dc15c93d301621e84471884b258e054439a873708e61d646ab8e431d1a48241a48e828eb30f4407b82b9258e05440a793750e6a1cdc07380c713521d7c9c3447387a2355407b43d388ea27421e8d2b307a213341e643d181ee4b1c26793cd02a201cc02a87350e6e02c43d088e31096387c6ab8e431d1a48242668e831d120d2632f943f191211741e883d306921d64239919c9c3f03dc96384cf279a01cc02a80b102a21cd439b8e1f0ebe39041a393458d123222720c4cd1c990f360d181a51d1103de959873501ee0f3425893790d1748249a243cd879a03dc34594391d111a2e1e680f71d0a03ac6ab8e2f02a201cc9ba80550e6a1cdc0d2868b26f24ec474680b10f42238c3f9884b24123a0c63880c7056e390c0ef8e4098e31cd403e93a913d51a2e1e680f70ad7130474240f7879a054439a86eb0dbe03dc258856b26f248242a0833527aa31c4994830f0d1531c639a94148ad71cd42b592791d5e12ec9d7456b89624de207bc1a300e6015407b84cd26f24ec405887a311a21eec71a80f7079a13349bc93b10e6a166c0f191ad1aa103de07b9379281a0f3407b93792762054439a8737241215ac6388347272e3222638d3750cb31d7c7518e4d01d650f22b5c1a300e6015405887a111c6212c3f987cd02a21cd439b8ea7273a49dc075834703be4eec22c89a902b60924237808502ea098c0508db481ef0f3426784c11d461d7c75340f582ba1964330875d01ee03d48ce43cd98e215ac1e6807300aa13349bc93b128753566471884a8ad715ac638c4b1096e12cc9bc92768ad7068c1e6815100e64dd402a873518e24de49d880b10f421e8c47188d10f9a1fcc42587bb0ad638d4904854103c64f6c6ac80e7287b01f415b80c69c2701fc2354c71899a0f36269815100e6015439a8c71277e384c7448e2f034a4824741937927623a3405887a111c61f3442583cd287d4efe39a84b509664eba709cc7126f24ec4a06807303460154058873524121e84471884b0f9a068c0a880731c2650f41a3815b02ea510422f93bea8834dd4a208e7ea87b1cd490487a111c6)))) (q (q (ReplayFast.packedGroup 6 0x13240f08261279a3a347448075035215ac058475b80ba02ac9ad8dfb0e6a1cdc03d937502e603ec6e4814101da008c23587b702de01dc3ad8e2f258e390c32c865f1d1a0b1c4f587a30352508474447a380aa02c402a87a311a21eec9e081308eb711aca0380ab8e6a4824055456b80aa1e8c46887bb0d5a15ac6f4413389964ffa055c05d02de02ac09992c71b4249fc6ab80ab02664b1c6d087350e6e01ec9ba817301f603b423587b724fe4e4c02a875b1bce372c723814100ea206405884b1283e49e43f1481980aa4a923adc0ab02664b1c6d087350e6e01ec9ba817301f603b423587b724fe4e4c02a80770eb602c425c84bb09665054757475b80ba05bc963834900aa1e8c46887bb1032197c3ad48198f4623443dd8055103104ce055846b00ba1cd4345927f0266069c07b8ddf1bde46b4970413388d64fcc05593b108d61a2c03d927f0f6e1cd439b937502e6008c07680fb0266297463884b9097612cc63a8ea698e34d0c13180770e6a1cdc03d937502e603ec07692af02ea1edc93f805501621e7c3d188e111a21e543dd8c7104664cf40438da50506382a638c0551bbe370c6388e2894bb1cd439b807b26ea05cc07d80ed004a4abc0ba927f1c1237b240cd3cb1ba91d6e9e58dc0869333846f7415b9cb238fc32f8e6882671cdc062826102b502ae26793ff099e11ac02e93750e6a1cdc345807b24fe4abc0b9817501f61a7416181330156069c0d580f71bbe36dc6ee802f259246b46f58d9d1aa22064133842f1b7904ce23584cf0d1601ec93f93750f6e1cd439b817301f61a7416180ed26fe01541a4875b1c4a376c6df8e3100ea050409987bd11721e9452e80b08eb7133c34b82330eb52976235873509664fd23adc46b0eb50d2623584cf069238a434b8607047e38ea1a4c46b0d1601ec93f93750f6e1cd439b817301da4dfc119846b1cb24e346ef834900ee4b923dbd37525924ff2345c05d26b119669cd93b71c7d11ae02e816f0e6a27442358e8d0cb2197c9d9465988d6078415b8e4288d727449ba873f0e6a1cf432c87b7258e0ae43458e051b42134c03f846b08da5044a1647b78e6a48244e893b10cb201740b7937500aa1cd439b8a5d00f649fc95781730d1605d401280ed01f60adc6f68e1f0cbe38c46f38dcb03be0c3c01781411d3204d43db87bd11c222e43d687e50236086c29085f50bee3a3c20e843b1d39387e93f8e471bba069c7044ded80aa37bc6ea8e511c7a069c187802f0282077c6f68ead0f6e1ef447088b90f5a1f9408d821b0a4217d411b8e95083a10ec7594e098e6a1cdc03d937502e603ec076927f00ba05bc02a80770976197c7128dc11bba050418781310f7a22e43d280b101964b246d34da180ba4f1232ccda10cb203144e892c71c0a49fc39a8737017e4dd40b980230dd61b7c939832f018a46f2702c05d02de4dd47008e09281e39ea32cc05d1b42381407b80c5017e27449ba87350e6e4ec470f927f02e6008c07680fb04c248240ad84c10cb1387e2608e009c0b031405f805d02de4dd439a87370986506c2648e011d2e05cc32f802304c2392252ec05d02de38246f98a5d1cf5368606280bf13a201749ba87350e6e133407b8e05258e4e4c6d0927f02e6008c07d822524124b1c9c9805d01ee034c258816f00aa183c70f807501621e7c470878b1c6a197c3548e9c9c6b034c02a8def1baa3acc01781410862018a70fce510d52393a702c05d099a03dc4e893b101a6031405f93750e6a1cdc6d0927f02e6008c07680fb04c248240adc4b100ba05bc02a815b00ea02c43d188d10f7637b432f8e311bce31c46e54ded80aa37bc6ea8c711c79056e25880c5017e015402d815b1c4a377403b830f01624b9c99c4da181a612c406280bf00ba05bc02a87350e6e38249048e7b1bfe38343b9825d00ee37c46d08263016200c423a92ff0115355e0d38def1bce338632f8ddc98e30c3c99b4a5d9c1a08bc6f849d1857a4fba425c73f0e6a1cf403d807900fe368425583d31bfd1dde1588e248d1701eca0b465980ba4dd406580d31b624b24700456ba7963732108c4c526f1078602e93750e6a1cdc6fd8e4302a301ec0a8415b80ba4dd439a87371bfe391c0a8d2f102e503de0d381ab1bda49fc702405da6ea1cd40a880f701920344069805d02b64ff472e807925264fb40f0928b064a38a42608e1f1c7e197c02f8237042233820f0c2c9265d056e959805d81ee034c068815b0cb2054407b815b00ba034c9ba81e1057215ac6ab41e180ba38bc0f0815b1d1a054407b80d10196034c3458dad25263a0c32f873500be08dc670843f1d151d664638695906e20d41d5405d80ba078607b80d101a6056c0f08659a8524ada0f0c0f70196078407b80cb01a6509c0ad942326ea19640a880f701a2032c069815b09821a2e39a87371cba3a147539425068e322432f89d0842310fc732415b82b613149bc80f701a24dd4069875900ba39520adc0f701a6032c0688e5d1d0a509402ec34701ee054439a873700ba297207bc0f702b60844345928b064a212c11993288d1708440ad84b126490d2672c84b91cc108460ad81510e6a1cdc3bb834924f231c4345834719121a54108468b82b60d2439a868a8693056c1a489eb858e4b6a1a4c3490e6a46b471a940113d538d60ad89eb04664bf26f2c2671691) (q (ReplayFast.packedGroup 6 0x46b4041937f034601cc02e87371ada20648d98d8f00b2077c25c80f511c61e8441180b105aa0b6c63242d5868e068c03983a327420c3409f80ed02ba1f4445c87f705aa0922223c34701064dfc0d180730e821cd439e87370536111c3e68267019a2d244a08b4d0ad2115471b80b103be1e9a223c05d0e6a1cdc8d98de51ab5019e1a380e90e6a46b402e87410e7a1cdc3748d771cc215a44d49363052e383c5a482691b5200fc04f927b00ce111c40a8dc31cae397c2908c7e8d171cd48d6937f034601746b88e3f1c4a393402c84b90ad211ac02e8d710e6a46b472680e900e6369c06680b10f4a22e4442868b039e16dc2d3479f8f4a02c20f0c08303c21e7c712834708d638a47128e330e821cfc39e8737053612ac6d2847504ce2d1a3cfc08303c21eec235879e8fcf12cc991479f89a21cd42da85b70b364dfc3a0873f0e7a1cdc14d84ab0fce0d1c3cf8e5d1b62099c5a68b4908a62d1a3cfc4b30f3e36a406a81e3260e36723cfc4b3068e038402c81a300e61cdc067847501622d1c3cf826704d2238470788590086138c20f80668fcf4dfc71f8da71c92033425992968f7711ac3b9c7410e7e1cd439e8737053612ac3b983470f9a1eec72e8ea304ce15a45a447cd8e821cf414d87350e6e36a46d9856908ae2d223ddc7350e6e11d45a38c7904ce15a473047738e821cf414d87351c7e369c7268e490ad211d45b38457a6c6368a0f0d37f034601cc02e8d6d1b1235c46bb805901aa12cc1a381df01621e8447187cd0fe60924131826704ca356c6b48079009249ec06d8d5d013603c40ba815681071b7c374808303c24e9c2cd83d1835e15120f0c1e101061bac36f81af066a39b41e1833883c3020c06080bb00ba1bac37386df0e6e1eec0f08d851c623a7c1e883351bce0c3c22b8e4704c2009c4cd861f1d3a46ac3548e9688af3a7c39b83470d12306a0f0c083036607821e6c65f2711078637586df07a20cd43dd8083033e030405d86e70e6e115c1228e0d0ee609741308263004e0784239899b0c3e46aa0f0c0730dce1b7c0f0899b0c3e0f3222bd3df068e115c39a87371836305c32f93d68f774e7c04147b78e6a1cdc60d8c1708a6304a1e8c1af0107020c02e87bb1ac9020e041805d0f7635fa041c07307a21cdc041807d056e097413187731c1a068c3de87bb0fcd0f3639e873f09560f3442587b7061e38cc3548e3a8f6f1edc3439312909738f4187884a9337038c00c8989888601a2425c7351d4e508c9eb847518611f9e02e81e11b091ef607584c1018d1eee041807d0e6e0adc130801901c6031c209806883c301746cb84bb1ada01640f047b78e6a312462d845318691dde075856b8986031a239c05d1b2e0f4e3af8d8e87a3020c26782b70d390f3639e873f09561cd439b93d91bd2367423a8c7906fe30c21a4c01900c9078602e8d6d1b1235a46ad82b1006e11d406780f7a69e022a041c08301ee0f443d940f783c237ec64980f683c3324c1e64083a5ba01742b583d30f661ddc0418d7f1cda038c1e187b70399020e37586df066a078439b8347010638c46f38e9f00b2077c079830f18361a4c3f3821a81071bac36f833503c20d1c42580e301061cdc4cd83470e6e0c3c1a48de32692262222bc45708e635543af83c31cfd115e2b493d9061e38da041c3470e6a1cdc4c18985182e306c22a83490cbe115c0798e3d03be078c09c87bd0f7622e4468877b0fee1f3c009824902ae00ac041826302ea026c6da499b9c7a197c9a48e2d13130f0c635484b80ba1cdc6b68d612862365a3bbc3d30f6615ac0f087351c86391c7128ddd1ca212ec9f081e3235a01746b880e30e7e1cf472480cf1b4e00fc3bb84a50f4710f40344777807e01e4071935301390f4e37586df0ad60cd402e873f0e7a0af410883d3100a37ec6ff8d651be6375c70080e3061e133c06380790eee212a1e9c211057a1bac36f856b066a1cfc39e87a3099e1a8430383d3283201e420b84ab13123a0ca1c8e8b1b5a3a1c23a842d138d262639a8737068e26144d489b313420de4229940b13350f4e10882bd0dd61b7c19a873f0e6a1cf440c80e3018e01e425589891d064f3c74283d31b59262639a8737068e26144d489b313424f64229830f1c61206637586df066a017439a87371ada35846bf91b314c11e8e10882bd0dd61b7c19a805d0e7e1cd439e8d711c86391c7128ddd01c60c3c26780c700f2265c4c687778956114c4c4456b8ad627443d987a30eee1f8e34591d68eef1bac36f87768f6f4bec03247b3a78620123d1c05d0e6a1cdc6bf8d851b2e0d1c32f8c890a8246ca3bbc3c3065a1d6e98b813e8d174bec8e540f58fe61f342b4805d1ada35fc6a781df068e03d4127456b93a211b672585411c9901b6022806c88d700fc95141e183c20ab41558e2e83c31ddc721416f9ce215a473b4133857a0bb2055c8b90f650176055805d03c205bc099832483c3017403f93750e6a1cdc2358173004a11b4062856a80bb02ac02e816f064a4e74055416fa56602aa02ec05d02de0784055846b0ad60b04164815b25164fec32f93f08ad749fc98880aa88d71a2c0f0c0ab00ba4dd437586df0e6e0aec1ce83a107624d5c19840ab80ba4dd402a87350e6e11ac0558dfb1caa4d6c03d927f02e61edc011802501da03ec3ad8e8308da031425884cb097e) (ReplayFast.packedGroup 6 0x21be468886e8f6323443d8484991c24ee241bc8e1109120d641b8834904320dc410480d906e2032400c83710011fbe41b87ee8fbf20dc3ef47c9906e1f22448c893112121f6449887c90d3224c43448579126215a423c893108d1f7644987dc81af230c06b48ad918622ca454c8c3115121564618854913b230c44e477b91ea1dea451c8f51159222647a88a2905320a44444873905221ca42fc82910bd2106414884090e322e4438483b91c620ea39cc8f10e71233e47787389193239c39c488791da1ce23d5c8eb0e711b4e46786d28ef7232436940d78f56035a009c77b0025221637e934690a31c44930484b8e26499241cc07d2439209e03e88388e671bfc39948258dfe474240cc04d2419204607491c288cf01fc233409f80f2027a234c07f08d1098603e826084b301f412c425b80fa096a12fc07d04bd0d7639b835c8e571bfc39545338e0214ca2c0c7350b01160e39a85828b0b1cd42c2457f8e6a15fa04ec0790139026e03c809a814301e405045398e0214e229ac7010a6914c638085308a6f1c0429b472d8dfe1cb2398c6ff0e611cbe37f872e86c71cdc1b1435f8e6e0d7a1adc73706b51ffe03d918082db01ec0b6416b80f605aa0b8c07b02e11fce227834882df01f40b747ed80ba4c723f3c0e523891f8e02e8d968fa701746c647d180ba36223e6c05d1b091f2e02e8d828f7701746bb47b780ba35c23d9c05d1ad11e9e02e8d608f4b01746ae47a180ba356a3cbc05d1ac91dce02e8d928eb7478410746a18ede1d5a32cc80909ab230c3ff4473893e171a22ac681052d111e0d7875a879701cc0ae83cb049d0f4e2da85110b090f2e6fa87d086934acc03341739052214207ac795016323843e5406781ea019c03d805d0e6a1cdc0d68173002e472c6c28d7f00ee06b4957818502ea4b2493f805d0e6a35dc6b093351ab635741538057034e00d41a480870f2e238c3d087e70162362425c91ad1b1d0d2602e826304ce4d0c6b840f581ea019c93f807b0e6a1bac36f8737035a05cc0119273065e0f0c3f64249853a084606e82ec83c3009420640f580ce01ec39a8737035a05cc01180f502df1cdc96b40f58e6a1cdc033807b035a05cc00b80e724fe1bac36f833500ba03d40328d7e81eb1cd439b807b035a05cc00b80e72592053c408927f01ea01940adc05d1af503d607383c300ca355402e873f0e7a35b46c28d611ae20c3c229865f01ea365c10884aa81eb03d460f40a384064662033c067258e028c9a287b28147028c033815b1caa01746bf80e1258e390c74187410e7e1cf49b180651c2a0a5c020803f25f601141328dc91b5a11cc740415b80ba35fc07092c70e821cf41a440a389aa019c37586df02b6028c12487e3065e05bc0f08e7e82df0b1c37586df065e3554998816e8493038439f86d70dbe1cec035806525f607440e6834303661cac22585d08147056c07084d5068e019c96384550cb2068c96e87410e761cf439b83a307964d8c0358065052e006400b8041007e4bec1e9868b0ee60c349d08827104a208c44388b911c61f4c42787f7014639646e58daf1b4605dc55540a383461cd435093bb235a111c051845f27b9028e0518e691c46077412447738dae1b7c39d833f24be089a350c3470346373c2b4875f27b91a2e0d7831d027d056e22a8067268a056a1e9d34500cd056e02e8d770e6a365c0ad83d289ab019c963845500ba35c40708e471c7e1d0439f873d26c6019414b8041007e4bec0228dc11b4e368c7228473895a05dc23b8aac88ab019c96387410e7a039c22a8349a6c60d2423941e183c239c2239c0e705720baa22ac0e705721154176446d835e031a22bc0270819115602e83c31af5111e25984bb1d4d0f3605887a5117222142d34349a5220a72041c043241d019e03380831be637dc02e8d6526c608b46f840678106019c7178e5500ba35fc9b1822d1c290b6e386919c85ab0b0c350425d808601a20add1ad05a903d61bb87b680cf020c07a815b00cd078639b83470799056e39a91ad04ba056c0f082d508d64d8c070807d0e821cf439b834882b7097439a91ad02b64cb439a91ad05aa4d8c356822d1c350b5602e92e282b70b2c0d9805d0e6e35dc0ad92d301c226cc26680c684bb01746cb82d51cd1019e041805d00ce36147188e5926c608b470c4067810603d403382db04ba11ac1e9425d80fa1d0439e873704ba02dc1e9936306930a7c1a4825e87a701741e942db83c201746cb82d5a6c60b520f0c07d00ba1cdc6bb80e126c6078400c803f25de097a0f0c05d00ca35da033c0f500ce11ac23940678106019c07a81e1088e11b2033c05d1aee38fc03387ba85ab38f41168e2284bb01f43a0873d0e6e4ae412e4249868e01cc3f980a30492099c6da40f58e7a1d0404180f500fa0b0c39b825d04c2079c14f801905aa4a8c39b82c300fa09840f3805d266635b216ac05d254635da07ad39f01e9078604181e1088e2064033877283c31d0439e829b0dd61b7c19a805d0e6a35c471f8e251c9a37742b4830f08ae2cea07ac08326fe068c039805d01ea36147188e4700b2077c1a3846b1c8e396402e8d850e821cfc39a873d0e6e0a6c6d78267019a2d2412487f311c61e8405885a31d3646b474b84ab168e135423d8b45087a3a3a07ac0830e6a07848d6868b00ce111c23583470e6a))) (q (ReplayFast.packedGroup 6 0x395c8f8888693bb22b474f49d585820e7a4a8c9f30cd6163403b807512a21a044fc89d51d3e22d442b807700e212141f383ef13ba25de285853092a31be4335919312a219ac721435180e601d41b7836912a225dc4d782f506a2207426a86791cc109d62c68735235627f437f807300ea391c3ab876b04ea270c0ce8167135e0ddc91e834e9c9b20b49b24e4793e61be47234275a35627f403b80750ed227bc13a89510132275433b8e3d10a6228c8e24275a35627f43b589c300e201d433c82d904ea200472687389c0f01cc03b8075031a27e43368e9f0d1222d445688571c7a275483084630d2e381c4435061a0c241e41618698a4bf037c27c521d89be1702909c3dd0839483e326872a89030fac240520d9bb62772900c5eb23fb226c45851f1915a47128efc3090d9e17c2240c4d91c8a3a6c2404e4380e201d4721440f8dfa221a202c4050036103a8eec8870f061afa8ecc2f3101a0c128e8c869119d391e3358e591c8d472643d88ad00ee01d48e2ce9f13f1470e2ce85bca37f16242858532a35746ac46a8fc4a3671b3c2f551ab93e619d437b8892a303218c44c85eb0d9a148a74fc66d1d3d45e61bb834ea0e719dc71e505182ce0672333c67311ca228c33350498e360cba814c5090a6940963b685d09f8b1c1479fc6410e413cae179831386f20c4a790c887115a19a2757c58f1d5b14242994ea790363a8e91093549d3f1a243334e9d86e60d7274bc58d1d2d3a6e45188529d3322342dd4e9782ce160274ac59d0ae13a3e03980771c661404746c8791d1721942924e898e0a48ba743c2c107393a1646a922e9d07136c33b84829d03048429b4e7f89a616ea73dc1671cef14442c04e7186ce1d5a734ce03074d39960e381c1018d3986038807506da0dbc4e189511cbf0b6413a4e5d8232060272cc8ad110d395e33a89f29cab1f7c39c4e5191ca0bd498f83509c9f2b8c38f4e4d8dfa25da725c2f506a139260f3825a9c8f27e472289f29c7b01dc0388e3c9c8b01dc03a8e349c87080413b4e41a6be22c271fcae3245d38f626d84829c7701cc038817e9c6f21e49af922e9c6b175c3344e338a0215ca718c8550fb538be03b84bb109138a603c93e6894b1d4c3aa84a49c4b162c2c246d38bf622a43694e238096027270fce1328660f5c0eb4e1b9c3e068470d4e1f9c3e40940d490729c3f069c0d181ab205136960748da49c3706940d1904885530aa479082b51e5515ae0d980e90ad5386696a879485530aa41538f3e9c2b00fc04e4e0f8202320a706c5b10a2215fa705c1b5020205aa704c6810959381602291be8263069c18781309c0314442c385a90afd37ee07d81ad030a05aa6fbc0cf007211ec0454df5835e0edc0ea4df38c22185c3794df18bc61bca6f7cdef0282051c8284def9f8a051480a4ded8b2e1d5a6f5c3e11bd30f7c3794de785760ec46ea4ddf8332377c6f2c3c907821d5a6f1c4171511377e0cb85c705da0bbc062809909f13776260841c9bb714242984dd783624bda173c2bb01ce0edc1734dbd81ce36f26eac0eb05d9373e21d841c9b97008c09143bd877a1d5a6e4c37f049d370e016842508f637060318dbf91e602226dec1af25d536de028840c9b6b005c03241bb83760aec1d8831b072d36861ce839f06d236826d9c0c1039936c61db82bb26f936b60d881cc9b530abc97c4da58b92074a6d1c5950ead368617c91fe9b3b0ec415d82ec9b2f0e340634777857606f43bb4d938a122052194c32906461bca6c7c2f50695363623d80889b1311248fa4d858b2a14ca6c1c78b25aa33826bfc027041935ee1829251105a0e926bbc4c109e935c614982910ead066e06f819b093a02721dac3b50ead35b698f88e49ad3009c2044d658a42046a6b0c175024535760d080f30665356e02180649aaf0c3419c4d55813a11cc0e94d518b8e07526a7c1bb253d33860d080f32655324e41a87388533133c063429585321d4c14a4c898cea224a63cc2c9073931d61ea843b081531c68f285f098d710ec8f74c4987aa102a61ac31b067130c607481ce983f19d45a4c739168b20d41d34aab87b60f643794a61834a212252ec2c9073d27ae3c4876093a3098c10449c7809a206490383349337233c44885ba9283215c46747e58fca47cc09c48f581f24e8a478c71b06590cce974813886570cac372833291df03cc09c40f780e203da3b8c70925e51416282877091db477c2a248eb87ba47c246bc07511ad23a606993b488bf01dc22f41e38562078a473c0711b79238e37f91fc91c3013490048d98e6e484a468c0712809233602e91b291931cd48ee406380aa018a2f7c6f90bdd17c637c85f082af01cc0ab408b80e2022a125c07504950566039815882bb01cc0ae408780e2021a22dc07708b5086e02c821a8273015c09c413580ae04d209bc057026d04c602b813088b301dc22c445d80ee1172044c0710111230e26d917886131bf418443078dfa0c1a185c6fd0615149e37d85268a571bec29545298df614a2292c6fb0a490c1637e8304849f01d412747218dee1c82392c6f70e49148e37d8522849b01d412645f38df217ca2f5c6f90bd517b637c85ec91731bfc8ec48b391b22332453c8d9114d211646c88449027236440947eb91b21faa3e2c8d90f89226e46c889a912723a446447fb91d21fea3ebc8e90fad) (q (ReplayFast.packedGroup 6 0x46727ddc2010be53e0e03f807b0b1a160a7bfcfbb1f0611c47bf4fbb88ea11dc8264fb9a51616f2635c76b25fd276e8e8893093b3460c3b149cd90d2148a4d5c129033926962cc84aa932319e4449498d87fa13ea4c5c307101a237c917498580f201f4994829492d72274404495d85e6044c183495b85e60c1a4a5c10d0339252637b837f073524fe8f1888492472354489d251110905260a4833e922307fc48942078dee081a484c5d70bd9081e5718f3e82934c1c05e80b3002a007c3b580650446248c1b683c307660724484814912ba2524103893f1222244e1008974922301f4489414980fe0db41d9806703920f0c3b586ff00f201ec0a485970eae067408689109293005400f820d2689244617983072442244248bc4530cc5244e82d8913068e422c77d82332135244e84a902d061e4212488c66b0dfa1eaa486c6370bd9052603c801d002a01f400f807b025206743a885990b1a0a6c103814913b224544a5811703fe3eec7ea830f1fb505261798149121a26944d58905822e0c1c9a4893082930bcc059801500ca241440589110f8e21a448b89db129a045c28081ff029214940a28fba920b4d541828913022e07fc482491383fe2522488c6fd101a244c4888117139a256c4a44911901a2444482895b8cfe1ce2489c80b10d202cc00a806500fe01e44ad89131222241428081ff0a523f7c23b8f6292b7202c43487c7029224c44a481ff26663eea498c54b12531404292490980f2007400a807b130a24244ad89910dfa0bd449483071016203443489310252262c0ce854b0b1a1494280898c926301fc03386ff0b2e1d5c3358738925301e403d810d022e06742cb898a9247007c00e83030ed6248c00e8015024602fc01086ff0a123ab438990290e7e31ac395492580fe01ec2c4934692472404494898512b60bd4183880b0fba249405d80b300fe073c0be81531c022632480c9011246241c08c891292470454089896a920324044918117126124a605e801f04464c1c7df892905ee248c183880b0f8e240400e8015024602cc032807d00f60ecc0a493331f713efe00e8015024602f400f8223016601949838fbf121a2574179830710161f1c1e183b302924ccc7de82331f814cce9ac8145061e3fc20a4c1491da20c3c7644fbf803a00540919353260e02f400f822326ae02cc00a8065260e02f405d807d00f60e847df8fb99f723f0a7dfc07b26b20c3c7df9332a6b33b440a2900a9f7f054c7e64fb99f7e0d1c7dc535785ee01ec4838915060e054c4018fb91f9a4c7c187834ca6a74c4c05d80b30b0e073a9a7c525060e4d26406886aa0b701e403e807b1f0a416c133905ca68f142c2c2534580f201f41e18294a67b0bb414a45ff8bfe1bca99cc8870f061ada460c8c1110d4cde443889d0bd54cd64568664a6670dfc4c6533185364cb605e80b305d94ca600a801f04194c8e72c86648d77221c3c186baa63b402c0bb8faaa6330bd490a53178b3a15ba989c07f00f64c46288858491e700b403188f311a14c2603c807b0ea21d4c647819ca60f007405d813e8f0b1e1429252ff8e261cba97ec8b311f14bee3c188869d173a2c3d552f7a3a2148a727c6f71c9d4bd615f81ed044909c637e9251112609c418541f383e607d437952f38de607d48ff52f180ea0a8c9ae4dcf87aa373a977c4692866162c73b52eb856206ac97c52e78e161d8a971c0e70362031a970c3c305d14b7607392db8366031a96cc2b705d54b5e26084f6a1ff43fc15b911884b3079c12c52d38cea27ba966c5010add4b2e289853f07c21bca964c5d70be14b1693f80c700f647fa95cc47508e23dba7e5cfcb06814ade571917ea5670b648d352af8d724a963c188da9f971c4c0d892a49bdf37bc7e58141028e415c32f903c9f974abc0a28fbf0cbe3f2a957cff90cbe408a953cf75028a3d7a952c1d525471da494852978ed24a4e389929186721cba717c0e901b63dca6abc3b31aad1fc62b4845882ab099c0aa445d809a04a20aac0870f360e0a008c1a101e6055a003c4bb0cbe0abc067847501121e543f8883708b6117400380111c5e0554127528b9122233a6b2c03b1ac949fe03e82c1018d49ee290855a8f5f10a429087af00c549e607780f31ec149de15d839e8f5f1ebc08d5265893e13e291ec10723113b9e776865f1dcd484e02b92a6a41b014410651f18bbe1c6437951c9817202dc34e51c5818a02e4112801900d146ae2639212a0f31994830c373048a0d6a730c87d11fa21ec45686890cc6395e363876085df037404f42e985de02dc1744e43a44220ba703c1950ead367e1c482f906b527f63208637180d27e6346862d0d7127ce8c1876093df17542f649e78bf6270e4448896935f1dac3ab49398b1e14c2096c0fb02d5049e0968017024d0d46344876284eb0d443ee807104ea24e4039817e86a3395c4f986f9119d09d64f9835113de164c13a89e700e601dc03a89af0c4219d44fc8e9f0bae22c445a889b10fa17ac71983e7241926be1a889ef235627f44a8c76911710d4603b807304ea279c8e48e94869f19d4472427593e619d437c91ab13fa16341a886ff0e6a25443ab876b138601cc03a8275135e0ddc39c8821069d09d68d589fd0b1a0d4437f873512a21d5c3b489ef04ea381c039807102ce367c7214e478a162052721c07700ea) (ReplayFast.packedGroup 6 0x1bc48ff496780e601d4725490d89a20b0c06344838902243424140a181b60282486c9670b36243437e866b00e601dc03889f5110e239442a92271c7a12142b889f107ce0fbc4f4947313bd120e240890d0dfa19ac03b807112e6221c241896713e21d443a284d30ba125ce486866b1c7a2154207496f80e601dc27f850b0ae6278a4b6c167289d259e03b80751d3e19ac4b0c6fd1cb1120e42a8482921b243437e866b13ea396403b80751d3d2436335896712c21a0448689d692cf19ac03a8071040a09dc40086fd0e7125863358955121b39142eb88b1113615d2333c2f9065915d6101890c890351bca3a857512c219ac03b80710d0225cc4bd848112cd15d6a37857512ce1a04a3a45758aea25cc335807700e2120c42988a328ed15d64b9866712ce136c2ba896e8ccf51bc35686f900ee01d4340893d0cce25ea2bac4d30aea1d443a2896ca8eb0b5c49e496d8b5217422bac9730cd61be4467857512ce1d44335807700e2215c43e9475090915d6a3d896f12da51e44b487510e8a19ac0398077102a13ac4b9897b09fe1744722859b116a21f42ba54798cd601cc03b8e3328f221eaa3dc96d00e601dca3d887b1d2951ee3359479915a25cca3bce4512f551d6039807707ce0fbc4b494750a6151be4bd868928dd51d627f850b0ae625b2a39c50b127151c69af81faa8df19ac4b9897b1c8a18dc94688bd0d7151b631382010cfa27baa35c2b904510476290811ca8d3008c39b836306b6498c1b4851102d9519e07c8017004a102c9fb8408a8cb0c54113546383ca089a7e5c3b31f9551860de85b4a747077c9d1545f809a04aaa2ec3ef2591516e33686770cea342a98ed31d20e1516608c8a390a9a2922a2bc6350c5618fc6a454558d1a1a246764cef8c8218b4677545397a2335c08c8af8a8a3190c3208cea9c2b4ccc35c40d981b23852a27c50b0b0104b60dc812ca89b033c25b80f6a8971bcc55594498bc200a2936c70524da1d8222cc3cf08e21162a23c3a1073e0d948ff53b58c0e4ed2413c1ed104d511617482b70539510e0809288958b2b14554820315652b160ff820115891a6600d83d727711a5e34b80c50d315106346876311f2204c45383110d9e17ea4f3c5d525a61a344f3543f839e47ec0e6543b8cf617aa9c6c7070baa4e3439054398b2a14daa18c187013950be2808522a85b22342e051858ec246149174f139e263ca41168f04a8570434757528ba5161702978c57d02d9451e1c187f925e144e61d585c1112220ca371c6e30de20cd287bd1472272197c87b542981de4caaa13c67f112550960cb8756a84719d439c542183920d0aa0fc5971d5903d601d80f4a83b165429c482984d6022a1e2c5a710521f021dec3c50779506e34685f8a8330da40b65415901a0c2aa09c72124a60c1aa08c67d040a5036185940b92d617ca92bd25703f54fae28489388fe74fac3db47cd8fe61f32a03cf4b08ee3afaa02c16705f20d72a01c22f215950062ca8ddaa7ff2354928895aa7fb175c33785eca7f717542f553f9a4a20c2a9fbc5951d594fd63828760a7e71a0404c84aea7e30ddc92a52a983424aa29f7c8d527db494418253e7840622129f2c80726a90fd6019806307ea20ec3c64fbb8cfa3eea9f0c715066e40b26bdc2f31af54f7e41693dd85ba0eaa9edc22d045e3c9a9ecd2d312d60c129ebc233028e3f62770cee102863b329eac83b07e51f963f2821a93e727cc44553d38d1a1d829e8c379247e4f3e1d293cd906a23fa9e5d251060d4f16910888ea78716343ab53c1a6924d529dfc233045e426274cd3571d314a6e0328019044504de94d8136a7770be49d6c36706b903d606781a502ee15a46c680f527594ee60948123276f165c298539d807e4e729dac4cf08394ece307926ea763030c05c81d4a75f0f5c23353ad81e205dc0ac51a186d246829d5c56902b90556151815491df068447753a98a260f9437953a78032048a9d2c0b307ae013c01453a38556086a09cc1a702714e862c584631c194e7606c806889e313c42e8539b910e22b43315397915a21ea6cfc3651b3d4e4e9c99397142a045c583539782260464543539394862b1408a8be8a723089400f80c6a71b235444c85ea90eb21d40bf53898e6e0d943ab53878e0e1c7a9bfc5090e361bca8fdc76d23f5477e38a920e8a4f0fb48ef85270d9a1b442f8896b060d477e433886b113a20348ef53798bae17aa9a7c6c90d964d3a9bac1b124fd4d6e336859d26b61b3436488af0cc54d6e2ce866d1cc225029acc67504060c24404880b113a21a42f686cd0a494d5e33a85470c6a0fb48c0451f8d9a147c2f85353917a1afa8d9d221113646cc18352018cea1a242eb92010cc54d1e014850f0a66047c0e649418b3a15b2461c94111854d1634385dd0cc5422e1b7868101320a6a0f0c01703c127fe1bc83a6927f1bf449f49978292265c4ff8713132d27fe3b5872e932f192c4cb49fba18e435c32f90e0932f27fc0a480bf017a01fc03e899721f244ec34d89fb0cbe45224cbc9ff017a052405f869b017a007c111908b132e4522999c89b117d265e3438996a117086486f49ff8c82422c310862d13fe42563b588b8a117422c38886412109422e32081490c4240b4842c63713ed416e37e8fdea09b1c44816c76b0e593f7e3d58fdba4420c127dfc70f0bba))))) (q (q (q (ReplayFast.packedGroup 6 0xb641028d7aa33307ec8cc88d50d9e4fb2aedc0470135576643e867b119d575ea648724abab167498655d384060c2aae8c6fd1ca956be39b95aeab9f0914a4c55ab840a56aaae6c11329c1572e10295a0ab932e0caa88c4cab8f31341bc8cbaab8b1674a3b55c3840a4762addc70d2b75570638c85e10de556fe030814cab7b1bdc5f98bc117f62e842ce87052b770de498655b9880612baadbd1ff06ba0b0412d55b58dee38faacec6d12b394f2e08693caab670dcc1af55b189fa48baad7c2f926fd56b617995ab8f565676910889b061256742f855a9809e1022ad3c10d12b5569637b9484ab470f9c08695a1aaba4b22acfc717289555963379564ab3b0f9c0868536a48f1f74923559b85f20e4c1ad55998e32512aacbc8b1114e17eaacac5890a16564e028804d0a6d3a7692a814f1d39476637e91d8ab231a4c9a2928f25cd563e37f873705f21c54379558da442553aac5c6731125562637e88928f031e04390558784063842ac2c2cd0755560e9a2928f2ae9560633e8892aaff080c6bd49cda6f2273444f525d8b324972abed1e526f155ee08b8524a3431cdc8d0557987de2f22abbc051081555d6349870b0ec155ce28092f69d0b0bcc4658e84aae30fbc8c0556f8402466228fc51f2339556e2a4955aaadb045ca73556b829e0d7aab4c2052a51559e06d809aaacb19cc5ac529b81c64a6aab1c2451c69149e2a78526aac30be46cf83890e2a0cdc413832caabf19bc3398b2aaabb25ac185555b8e0a54c2aacd3cf29e94bde37d92f6941f045c50749ab811e26aaaabce4306155556040818290d721ac3e4814aaaa71a4c6055551840a553e1798304890b0fbc33886fb119e1eaca43885711361214134945c9c7b16341b48e3ca82b505439c554d910e22b49a2554b840a0c2aaa2c66f2a8947668ec8738aa930d9417c838906b9551eaa3867d0cf62dbaaa3cb8f0cfe342aaa2c6730ce22daaaa1d19304ed5506024809caa7f0de45a4553d92d60c22a9dc4bf0ba1539e9a794e6a9c30de4a7055398ce219bc686553786e60e92a9ac51902d216029c6c67b271954cea448528aa631bf471f552f8e6e0be48f8552d87ba131c234552b968a23faa94c5d70cde47942f6539b8bae19bc9cd55278e2e1bca738c7371ce1549625f84faaa474d5418382f3183154860a98af8aa3f5324917551d80fe143c298853307ae047c014551ba86612fc2575519aa2e33942ac8a96aa2f154c2ab8a74aa2b030c1cf5513804a50ca740c59508063a02a88c36b135d543e458889b26f1543637b86f9180d542e1bc94acaa130adc13055078046009413080c5286553be06080c329dd54161609503836e0e72a80c0e500d1392e0a78e4aa96319d4a5854ff804a006c09454fd833a043418344ed89da031aa7dc117060d1c8e3828722a9f31bfc3b48756a9ef144c014518da31a48ba391c1170e4538d63378e34a9eb1c341bc8762a9e704340a7819ca6331bf498c54f18a5251be434889ea4a74d5492981fa9e43132c16194ee8d8b3c8436186c50cd24e5c2b94f2191ca3c84913946ea9df098401394329c6f1c142a48e37298d51c6a3888f8a70f18a49c354ed836a53ae080816ca9d30de45d154e7a45e522e46a925110c6522aa72c6d10a49538e07484faa7df4fbc39254e1900e256aa6fd3a9286553762ea86230cea4cdaa6dd1d10a5153660a7837311660bc49d654d7a51a535645e86b6a9a7137c35b53d38e164f4aa68d2d30d72533e11685faa99b1a3469454cba4420c2a359c6b30d4e4072a64d3f911a9531e2808940a98b00a418094c38a2a1bca291c5011c6648a4291410b8276145408554c19c860eaaa5fd18328ed028e31d80a2a97b006c10654bb85ca0a7a4d7c6ff135d52e606081d4a463392c9188884a96f170435983aaa4db1a24319926ca96b0ddc64854b389d61742a58c63315c54ffe02884ae87ff0ffc257517fa7fe45faa57ce9f0d1222b447d8762a95b39a48bf54938e1a0de4a4954ab8dee1bec5f754a98d1a4b9aa53c1ad018d529631994a3912623540fd54a18cea081e38282069cb33a7c3368e58a93f1c148cc549d856e0bb2a4dd223061539067208e9ea69314ac9a4830aa9331be4a43549783da0afc130549581f604aaa49c219288152469aa91c6a91f06b40e9548d897a03daa43c66f290d522e29294898da20c1aa43c5d71e4152163828e3ea90719d46a54ae395c61c92a40c5490a962922a3fc6750cda30129ecc62327b1047601d811c93cf188c4f3538d8c4a4e32a3ec70b283551ee070806a82ab03340aa52eb80b24baa2bac6750ae95176337945c9beb039c6fa4829806e20a294dc2b925354d6e344935aa75706949d5537f8e024dfa932c0df24c939863368e609b1b033c6c6546581d64b5a971c2bb25c5375e06d8dd69b87033c6e148d7855a235a22fc4bb08bd239e01688e687371bdc1cd4e458b1a39124b6c58912d907be0f7946488b312cc22c52f183724bc29f9c59927e551e615e91bca59319bc96452d38c464b4aa3bc379247d29760de8a5c9cf7163473d4da5836636924c4c0e31311234606588d0919301744644dff80e61cd403b92091bfd05c639a873702e2009495680c3286606dc03354758ed24bfa0cdc047033551ce70984690a160f5c29b546f8d9a15ca722c1670b0538f60b389738b02) (ReplayFast.packedGroup 6 0x23dc72b48618df216649f6886119361674b6996d712ae224c47288f7244e51dc9e98b4105f22a8cb428b78adaf326c1b493ed2dab1be444988e511ee489c451960aada72184b68c6f92c1f0b64676d3ed2bdd2a8e38985990dfe364c2848ddb1d5a047c09083fb2bd22a8cb078cecac1716742eb86890ece582c3b04c9b8df24fb4b5f8c9b2d9f2c9c5c085d72d63221c44e8574a9cb152c08b87ab242a2194a724c9b90c21be41b493ed2d7e1ce435d880117ee08148ec917718962cd612282f906b6276e1b992b28d771be444988bd05b21a2435d493185ba1aea430c6f90b324fb4b5f962b13b6288c5aa8b5d163e16742eb8c9b16a6045cb678931166a218417c92272d0b5a142764c9b8d1216641b48d931bb63ab40908b5107f6534cb12907893b758ac37c859927da5afcb58859d19365b445e28a6b022e276ab68d6bf06d216649f6962b2d62167464d86f90bae1a24ab5c59d1126239447b922711461d9c98b866506e655aab67c5010a361674386966b11ee4ddc465931705e2053c2764c9b8b324fb464d8bc5195e08146c98ddb193a0f9c31a91e699371be438985990dfe0da434496cf1b2614246ed8ead023e04841fd96252bd241e4a698bb71936188cab456cf8c6e5a7ab58c6f9197229945de8689040a5ac465596cd822e5052b58cd931bb6325c1f3863529a64ccc9bc54d38c6a534a35dc6370d7109e622782d90df21ce44008279010245dc443889d2592197c1f396b10d755aee38985990dfe0da42848ddb02425aec97956cb91265b2641687f4a083050482053ed8cda4fb2b63c8990be30f9c2f849f393e616f2b62c20504ed592eb2596c38bae1992b25c8b1115a488447d964b060d5b0637e930d0d964852b5fc58d02ce1bfc1b48713262639ec28885b325e60be4912d24d24494bce39b92f32b6d5af62329624a45348a449856bb87f65892b5cc6210eb15ade5b1960f14591d663ac86be8f931f2444a517d85b245f4b5ad68b07495ace99986be9d33137c74c56b189a6129ab07c4df2c1d5abe1f686350a02273299ac8870bae4cd2b56c6fd16aa55a465a56ab9c860c1ab54cd35170217cc44d87fcad4f17743878687233708642fd44ed86d2466cadb44e589ca13b29cbce33272e198ab52c2051fbd5a8e517955114a9558e1f6957290cf045cb314843a302210c21b4847913e211c21b452388a60fbca17852310ce053c456956323fd5a8610182f327b15a7e6568bbb16a61be4ab4569d84022d52b4dd227112d5a6637c9528a8df51bc2f956978df64794a2e56958a8a5a4e26685b4813f0064011809ead23011c0945349822e4d2241cc73710715a3e26d8ca6a30f461c917568d8aaa336ab45c78310615a262a78bcead071ae445e968311755a1e16b86b8ad0b053c98b5683a51a460cb06568185b2230235dc2d90d7559fe913856eacfb00640118128acf721e4432942e918b224446256798da2580ab3bc04b033959d6413967386320d6a04fc129013d27568ff89d506b959c616c917d0d72137ca2a566f85ba1ae2b26c2d90d71466e00c80232c992da65b4919b16f92d5e16b82dd16ad59b634b90a8a0f322f445d928d23061d843b386c720f159ae344870d0ec127ae386868913d548961cf9224acd30b6426d86890d75599e2648468a70f166c72252a5abfa4a949c356078b3a1a24b035665822e24c2b31c2f3242959865c982f906ba0dcc3b286cb2c0555b62a8956ca56f4adc5ce415782ae4b44009519fa33e4b3204fc19d01b6027a333c3890ccd597e280918aacbb1ce440683050d9638fa98bc501262d596e2a4854d0aa229cab2cc70d0ec5595e54d854b0a9e339ab2ac59d2435594e3869440aca30bcc3848310ac9f323c8d8564d825258cab25c6cb0ec5592616983a495372a6c53c8547151956ce05d95b2ac8f01ecb175645ac4a0d6ab21c1f704ae031ab20c07b017602f41cf962eac7f01ec00f95b6ac7b03a492e497192e258a2b1dc4db09be2f22b1cc59d17ed58de2ee86870cc958d626d86b6ac670da4b1081b106b958c637b8ae2ac5f0d741af807d2c4958b603d807d06bd58ae05980bb03a958a61b496250052589e0b195b6ac4b0bfc1808028ac4701ec03c819ca42b1bf490a5621833a036c0ea561f85b22e4aa8dd51b09595876122835e90730d6c41c86f2ac372394913918aac330f5c23456178e0a262ab0ac6fd2c27114c4a0561188a64d6ab07c55525155226a44856eac1b1774349907925cd57ae33695eaac171b241b986650ade55ae122956aac1319b4aa356078f124fd2333c71b0ccd58161788304a79f4f3c3b1560383fe0c128cdc68908a6466cafb8663048a0dcc366835f029e462ab00c4531cb2221c4728245115a460c1ad83732bed4abe95781faabff165c6ed55fd8d1a18a435b55b3818206f4912494191ca489c44388ad0b3a3a544a0814f0d9a1b24334930d048a56caafdc14f0ae557e641783aaabef1a2433186c70ec51ff616c83690ffa20bc8bb82452a6e0d6aafac6fd2bdd252e08c817c84ef1bf43d588872442135418482770102252aaf9c1ff2a9d57c63849530abdf224caf6c82d075557ae33c8b92abd31cdc01482ff2895579e135830aabcb155c2a98a76abc74fb45c48d3f040a578631991998e0a4662aefc3d7236d57760a79548a7db19e433a8b8e9af7)) (q (ReplayFast.packedGroup 6 0x4ade33e86f9256e0814b2e51b3981a554462e51978cfa1be45fc91e32b9145d66068ccb1af631728a3cbe32aa230e27efc8370f293eee33e86f911262394a9488bd11461ae413296c29f27543cb61490992121c92742c1df1a630a8c8a34b7d8c762df268ac7091d093376a368d38988b4b245fec52106152fc633e866f16f12df638f8909a32e24225b4d69b25911fbeb3f88028d770714063462b91421fbc8ba45278d76149c69f8b850ce618acab08c4f17f6276e37e82f30f564884b01462b8d76149c69f8b850ce60da43158d0313b60be4b5f8d2f17f61bf4b0049db8a4e1aec5c28d3f0ce6313c4ed8d1d0b2e2fec59ac2f3242a2a3e0868eac93b7149c35d8b85151e34fa315c6bb0a4e32f469f8b850ce627b437f83690e6e166416c8b35189e0be4611868913b634742848d932b5e376c7408ce507b65664b148d3d03ea1c2c315835b0d720dcc4ecc9d91175276e35d85271a7e2e1433983690df6221c26a8bfb13b60be45c2835b048a07fc8bb4b358a4e1aec65e8b8505b2241469f4a8f8ce61bec3d592212be62fea482c3790d125562293c6bb0a4e2ffc482956118a22e24102867d05e61be47ef49058d76149c65f8b8917fe0da4102867d0df2221c8ec84d518a22cd48bb45278a4e241435d8369151d2cf6229868927352a3e33786f911ca460c91388a316d2273610086f90c6e54a2293c9050bae1be435d83691f7655847c9852716522df459e8b750e1a0bcc280877b112e15d2293c76b0cde149c4e6876b0df24654ab449cd8bae19bc37c8b9f17ce2904386850111ca46744e6918311460bc45e7960d1172191c5fe452797e23114293820505e622e49ec86471a61149e5f88a8f19ba345410281170a4d3eee35d8fbb1652175c33786f92d613eee2cc86bb1f76080483cc68904f13eee37c8bbf0c6e55a213cc66f0df209e49cd49cd8cde18d41f6854f1399326e337863705ba38544844c2386d2008cb134a5186f23112482c6bb0dfe0da439b81670b1a1c4c9898e7b0a224bcc2cd85b10b660f4c17882f9089e5afc3b593892a5a071424a80c7033a0e2c086835f048a38d445888ad244223ec183966b173d1aee35d956114a2308c6028c57153e0bcc64d8f931a6a24146924c9baac2315c60282f30dfe1dacaa3836902ce163428893890b0a54b424a819d1897043490a4c2394a21aecab0876b0dfe55146118f931936312a7c9d5610ed61bfc2cb938920f21a0a64dc6fd112623dc1b48c9b0b3a2a8cb358c3e9937311c54888671a2d312e5f9859d2611308e37f86bb0ed6551452887132ac20da40b3858d262639ec28892f32712166c2d885b30b0a0bc4227952d038a1254063819d071604341af8245242a3e4a528c6bb2ac21dac37f8c9b1f762944aa386f90e2655843b587ab2442219462593591846165c6ed872b1d5a0f9c310810d23654d66b3296a298473104aa88b7894a319bc37c876b06d2308c3d596d524424d645288205167628a47edc2f329f529469108fdb06160bcc08b8a50a6b32dcc9ac8c3a9f77326c37c86bb0e261dac37f956b2c722cbc5239547110e2274ac68bed0b2e376c39583e70c423eeaac6c54b1f7155ae3378c9b0d760da4b6a876b164e080437c91952a51326e35d87132ac21dac37f836902ce16349898e7b0a224e242cd85b10b661614979866b089e0bc4180813f2a5a0714232848b092a031cb12819d07160434026835f048a209c9f1943d242a326aaa2c66b23425512aa3c66b2342551a625cc4b2aa22e029acc2052b194c265958c0517421dac344966b11f61e0c16b86b9232b188445c509b8c6e4d6283cc5990dfe46843898d930a12376c740872b1d5a0fec326811f2bd202ec98496949d33151c74c48478c7a01844238fba9f2730145d08e9f251e59aa64dcc9b165e0b5c10090a91f26421c850909b205e417434780cf03c5326e71a88b1115a226c47d872b0c422424100966b16352186b61928f0ecd1aee1b496bf10c2582435d8c9b20f21674ab59611180a2e3c37e889311ca23dc913947718ae0be467f824503fe0b4c8ca556b8b3a342c5ee86fd1126239447b9227114651dc61982f928bb33fc12286891caf395c3325079ac122dfc69a8cfb17e61bf4b344c9b86d2330c6528cb52c261bf45e04c238e261be42cb8ddb0e560f9c310957c890b114c2424b6f8a9616f235dc6f910c25824b5f836918461aec2ce96d519362dbc26d923499371be439c88e5100220349138c9b040a45dc122960519ff16741ad91ff06e6053c98686c90add326e449888d17c2136c8e746bbad7e218461196090df25b3c37c82d90d7633fc26d863723b9308eb048c230b3a1be41b496d52d1e48d2611c6f92c12328c65c8bbd16aa0814b5688870c422274964945d11720f9c65587471bb52a8e344895690c321842cc93ed2d7e58ac5518c23180a2e3c37e960e98475afc1b4859927da2184b158aa318461a2464d8b2b0dfa255cb5b8d9316ed326e39b83690b324fb461186890b3a1c4c37f82d912ae326c6c985091bb63ab408f812107f65aecb1296292bd2057c83c81f32ce25a541ad8621027e0c6c3984c9babea2fa2611cb7f17e60b64afa4aa38e261bfc1b48cc3196a2f042ce86890dfa224c4ab88f7195a59ac9e985091bb63ab408f812118463304a9795e892af167437d88932ad6) (q (ReplayFast.packedGroup 6 0x52124a0c8390e0625644c089410e0a19f46298549135726ac68c4c538cfa2a8e37c94849357175c05149818df22c9c5f2867d0a9252124accc2306d2059c2888e7b0b1a0d74adb85850b6616c41c98019004e11a44d592c491b347c4ae0962890731c0c41c875b11b2165c4ac8b55167628a44b9c3790aae52b24acc50912af19f42f848d991b225065c08b730cde556a46cc67d256e570c2a48c3a90731c0c41c875b86d2059c3ad8e7a90732c9c51f8557256d1c0e29383690e6e4c2404f87010b2e23642b1850912b21c0c1c48d9f2a921c6c104815f03e620e412d80c50b6a16744a085f11726080c34490c28be31be42f84941981a2734598470386d21c04284859726121be42ce89570e06053c4b982050f56233c43e89410add25ce2ce930906d22e4c5a185d70e1a25cc122835b06e61d9447b88fb26ee1e0c74a84530cbe2dc46c994d316c925ce2ce928e8e074c2437c835d25e60dcc381930c92af0da438085090b3a4c246068ba50e1a25cc0a78957048a0d6c1b9876511ee23ec9bb87831d2a114c32f8be31b26534c5ea49578b3a255a4b9cc0d26120d748ff92f306e6091438b955310c117c610285f10f55256604f850911b21c04293930906d21be439b89590e364bcc0af88cf10fa33fc0f9924d04b5256604f850911b2165c29393090df216744ac87ab112617c447b820516be51dc5a14959978e56ec5d245f1913648841858305021a1b3c2f8853692af30345d285d7251d2506366959c91b3027c2cb87010a4e4c2439b88d90a1211445fc8b831a7608144a08c4d1b3e1c6c0f98ead1706081438083692c7e1cdc0868121061658a440491f1113a33724a0c5d70a12165c37c95ac91b3027c2cb87010a4e4c241b486f911b2142438d92f302ce2fe45c18d3b040a2504086853707ce479496449418a1256841f3853091b3149c46c8167232e2e0a46cc09f0a12165c380852726120da41ae91ff13aa58cc9798373048a56cc086871712da34e45fc8d3b0d26592a3adc5b313a9147e028875a88a30da4b1f851e84ef18ecab7409f8a4e0da404f8d411722349c6a586730df609dc37882f105f23164386889311ee13b469b8501128211444ab44ed98b2352c74b859b2cd509de04f85271a82349c6a58b910ce60da413b8aa31a6d09de611836902ce16341ae91ff2b6e00640138e7b0a2256cc2d8858524fe26ac234409f8a4e4c2404f8b8b180209dc10282f923b2314a13bc527013e2e2c60082051a8a4c2469586f906d2224c472888711ee228c44e960d2592350c1f6841719cd027e29393091a561be41b484ed013e2cc45c985d711b21bc417c8b4304ee2e0c28088b312e509de2938b930bae4c241b481671d2e166cad985b104ee25641c586ba91b3149c1b488d9170614042ce8981029e4c5c8ce887891670bcc38688b2930355241ae8b4306e60bcc38692fd247d2366293895906d2147e0b391ff11b256dc413836902ce47fc0fa835d071a39ec2d881c52c85027e2768d2b013e0be417886f10a4e4c2437c96a50a4e4c2437c8369181a2e942eb870d0a3e2fe428088b312e721e445888f92c15147e2938c0d0bae4c241b481671d2e166cad985b113020da40e280c7071609deb0e928e813f13b4695852726121be41b4809f04ee34ec2ce889311ca23dc9139317029e55241ae8c5d06e648fa13bc527261209dc6cf824512e509de2eb852726121be41b48277040a1ce44728887101a489c44e8973048a33fc62682f30e1a147c18449738df2239445185d70ccb1a2433242778a4e4c241b48ba517f2167413b814f262e21f447e966a84ef16742eb91ff048a4a3a04fd3090df20da40b3954906ba0dcc04f8c0d18ba081413b409f86d2059c8ff824506ba0dcc2c693090df2175c04f88932d8a521c47b86cb089e4e1c3b2409f86d2059c8ff88272b6e23642c6963f013e059caa48ba506d247fc0fa824506ba0e340e2964308c625cc72244ed9a56149c98486f909da451c5988b830f56467643296651461451e27685271a564c2437c8739101a491417882f92366465c37c88e5244e4c5c0a785010e7220341b485d7228e46742cc894112ae1c3432f96c51749491629393090df234ac47292270e72203444988f709da0da49228c0d1a7655442ce931718ba053cb3052458df2149c9848d2b11ca228c9138739101a224c47b84ed06d25834a7d9245228e34045f18d1112ae4c5c67f95690e321a140a788270c42187c0fa95b6a48b0da42938d2b261213b437c88e51126489c39c8801105a4dcc0a7931717f232eca878245248a0d6aa87c20522ed4dce29384ed18460da4b1f930923fe2364adb882726e553ee37c961327b35a5c1028bf8a28f465c2429146a6e7175c37c88e511460da48ff82450cca224c47b835d06e607d400c960d0b3226ac9b983952c864f642ce930d0d965b1420d9552a7b3106c69c537386d20d74989c1b113a913b627692258b1a059c1b486f105f23a5c98985b3244913b60b3858d09d94d6628991f0a61319f43378b9292e7166c94742778b1a059c38682f306d209dc98682450b3625ca947c6892cd64a3c3324d2b8a4e34b45f88d2106d234acb6a8d1a9a57149c5f7836902ce2dec1028d2d17e21be444988e52ad2476447b88a30c42310c17c91ff2b6e5834122882703ea34acb61871926e5) (ReplayFast.packedGroup 6 0x234c94688cb2306198432d8e568223055c13b859727da0da4b1f809f01461cdc0888d9f0a124dfc0fa95a52a2e14c41fc84012c5104460ab859727da027c051850909fa155c5298111148513f604f84518e0a4fb4ada415784ee027c051845109fa55240a781570dee1c1491788d524a24ddc2ec859d262e15bc5bb967917d11766ac58b7e89fb09dc228809f0dee028c1b484fd0a92154c5bb8cd70ce6224c44388f7115a583420b8d2289fb1bdc1f885d90ce6557c5bb84fd167d17662ce870506d213b42808e9c89db2fa4af88c3e87e32dfc3398c472be22fca13bc09f01460fc437882f9244a09dc2cb84ec84ef1bdc13b86732abe2ddc59f8b7f0a9213f62808e370cae34521f8c09f01460da41f8875b09fa19cc5bf8a2d0e0a16742ab95b089fb1bdcad285572a2e2a446c9961314fd13b627695650ce62cfc4b98a2c89db56f4ad281110aae294a1f8c09f01460da44ac83f10ce62ddc5bf85490a021c142ce8e9c87e3055cad242778dee224cad288f70a9230fc65695c51a2d055e2a48557150d04461798c4a813f028c2938b91180e1bf433981110de20bc417c8c59013e34dc2ce89ea813f028c293809f0b2e0da40b38e9709da16142d888f727961c0a088c1110146149c5c88c070dfa19cc1b484511a6e1674449888711ca23dc456922728b9044605185271722301c37e8673198a044417c8c590e1a0de491295d51a6d04460518527198a2e4460386fd0ce6027c38089f706d21cdc611875b1a6e1674b098893110e343447b88ad2c1a51dc2848d49232e3162051c11101462ffc2938624814704442ef830105fe0bc437881570b2e09dc05185330a62043409083e707e22df44a68a2b005215641fc8b6087e3055c2ef86f10b2e028c29981210a6209dc08882ff148225c42ac83f9179d028e1f880a304ed0fc62ef811104ee0be45cf87091c7d09de29381110bbe300437881570b2e19bc5c582f10bae20e20abc27702ae04442ef82f907e2055c04f811113550fc63378c452b8630f213bc09f0222177c17c8b29173e1c2413b41579302027a088c5df06020bfc3788527120e04442cb81570a6614c409083f12bca155c1fc891d2c490fc65018aa7005215541fc8cf082af177c483815707e20be417893ed0df21ce44068305040a430a1f8c1570222165c48385df0de2149c98485f11725055e48386f90a4e303467f8b2e8223241c2ef82f9013e04442a48bed17e23104ae18b788223177c17c809f120e1c1437c8175068a13f45c48c53170225544a98b79168214042ce8d15245e17642ed88d511a6218c9bb9183285e149498b925507e204440ab4b898bbe027c3788e97170f166c38295b089fb177c04f89070e0a0bc437c8175068a25ec4bc8b2f17da19f427e8bf72c7214049b7872511aa234c4319377119646048c18525262e17642ed83f124aa03c40abc1a302ad13f62ef8907013e1bc474b859b09fa350a5bec2052a7a4b22483c90701462e1a483cb870bbe0c0417f86f116fa33742ab8907171133764c08b8696fb2e1c5be854919ba2c925bed1d9170e2df46958b2696fb1c145be51d98bbe0bfc378836902ce163473d85850b62476438181212a3947660b3858d0bbe1bc42c2844f1cf6166c5c3866f23b2378e2a985570a9229c4ac18de28147175c33780a2a3b319bc37c8fb89897312c2994b898b2e154c2ab85330a6228e409083f900512e1e8ec8b89013e19bc2ef82f905e21bc42938369170e2d0c5c1859d0e1a4914b0a8b70a48b19bc6c98b650d12137c31a921a970f165c5c351d98a4e2e245fc83690cde5b525c4c09f0b2e177c17f86f106d225b40b385850b621c0c09085972a392e1e2eb866f10731be4ad547038b2e14dc0ce849128e5177e29387031072177c312d5e31a89177e92285d717124fb441c870318460da4b1f820323b2527c28485970e021cdc3128b870e2e1bcc75685310bbe0484af452458e06149c5c591d997124fb441c85970a1217c28d9c7170de646762ef9448971320e4381919d1712081433e95e1013d46762eb866f013e20e4051c7050145311633786f9040a1eac910889b188938fe33786f91c7d465e740952f2b8200a23adc70106d2142c0b392f30e361d6a41cc70317fe1c0c594883919bb1c1413b495992b21d6a4d5cb750aa228aa4a0c3fb0a6d20e6381852718011c0e1b48703107233744a085571356167451787050df219f4102930d0f56233c1b9922110fa0d74182814f228f1b442b750c3abe22d0274ecd39245d350e9b787249a732354469937723063a742b74b7d8cde08045be4d2b8b3a49b213bc5d70cde09da66ec7031282155c52389ab8cde20e41b496d492831c0c484c6f9296120e6381883908a225042cb8509121233742ab8ead0a6228a4549810d07ce572a484c83927da11443818b2717ee28fc2ab8908928320e422887030e0a250466e854917e226aa66ec7031072114437c8cdd170233fe33e948499bb1c0c4c0c6f90cde5212484c2010c7624224a0c45117ee175c593867d0e0a09da41cc70306d21be441c871b12821c042cb850925e6059c4c0870519ba2e04514866f0aae38fa66ec509040a33742ab8ead0a62568c5494cdd8e0a19f439b937f0ba60814284951f245e043446a96c70a6d26061b485090e361c0497981670df22c9c51f867d0aae)))) (q (q (ReplayFast.packedGroup 6 0x139c088870106d20be446c809e82234fb4277811116f21be459787ab244228bc08b95d282234fb42ed809f0222139c9f6871b09de1894b6886f9178a332c10287690e56188432bc7ab23ce48845fe46258e36027c6968bed195e1da4395820505b21884545820905d218944288cd900c2090c3f595f88c4b1a5c694868d215113be9f685db0bae139c38d93ed022213bc37c809f139a196c312871b05f20da43b4872b0c421d6c37c83690cae1a2444388cf2afa22b43c1887d07ce5b0c35b824509a619848ff475b8bae2c7c511854f0aea2d4444b88512306228cb068b5a8cb72dec3b4865a89df0be42774461a3aa387c23091da89cf139c9f685db8df25292273d3ed0df21d6c48e85db16be139c5a147fd8f120d422edc91d0bae027c2c987fd121225342ed82f30a1220e22edc5db185d1ff648e85d70df2027c2c987030ffa2604102889f0a021eac4599079184d26065e38ba509cf1a24273497389161d5a484ce471211187e38b861e92e3502c18241118be204424a9c6f11d02059c4a94111a7da2a8c08849098b260ff427588150a7214344848745032212ba484c5930ba206448ed84a6890b059c2c2411182221c0404f8369090a0be446cceaf0a121c6c0c292f2890b2364088809f0b260da448e89091d5e1424381810d024214c419e897105fe48241079137215e1214229889f17f125c61f3891d27da1be44b8889f2b422cf4242497197f258045f14909923a1c0404f859306d21cdc484963f18463abc28481210a620cf4acf86970d124512484c3690de214c474083fb2c82589246cc09f0ed2236437282f9252123660888909013e0da42c9873729f21a0c3b487011d5e14246c9812111b2477a484c09f022224240c28eae92b32da48c5491d98ba332c1bc891c92ab02dc05a839e92a71bc449296bd0b0923661b4963f0e6e23624a6cb310bb62f5248ed1751725242604f836903822752483d0972172197c860448584022dc20aac03902a90fc62eb86628223242408842db86f20e9213cc20122ed07d61f783f0822304440fa930905f21b7417886f9013e164c1b4873704f21a0c3ab876d123a241c242889f0a0255cc1f78d131872175c16d448597c63034598848517f1247604f86f10b963a5a13cc09f039209e2483d3090df234b46218d1b0bae0b6c34486f911264e6c47b85652cd509e604f870326120be437c85930ffa09e444f8501119e21a4292811714da54fc52b489f99762e0c62695c71af509e69848bc7181a2cc413c8bf88ffb4c245bd8bef2b86310a291c3390e5907d604f82f903921b9495141118df2027c08881f50e061ff42918d131a760fbca1788652c121eaa291c11103ea1ff404f87032c120da4483809f0e0658241b4889f0a46558c66949078df2227c291889311ca23dc451960d082e344244fcb8327b234023fec11103ea027cb048d2d19f21c0c68d86f906d25802381c5a91cf507d604f859306d21cdc34194f8822307d408885f18392027a0abc89929a9044698486f9013e25642f88111199634ec44988e52ae620b491383e707da33c427586612c3e055a330c593029e38cc2278187094d04462eb93090df20444312d6b1166104464ac85f12612027c2c981110c4a09e6280868904f118962f8895917f208145fc8a950ffa045ca6541118c4a105c088462599765abc64f45f199622dec69686890be1176e31a862483eb027c0e489590e061d6c44f8661013e51d410487690e261cac310873706d2164c9f686ff0ba2071c0e085ad03ea537c0c384a707ce55cc2ed489f813e51d410487690e261cac31093ed0dfe227c330c09f0b92198244fc09f0b260da439b85d1038e07042d694df03ea06140c384a707ce4de444f889b10d250bc48e89070caf195c593491dad3a2ef453281171fc5241e16b95f883eb58fc1ae95b723fe0c640fa96428bb7176c65c475ba52e027a381c703195e2de416c82e9041208048514703813e1da4389865b8e56188432d4661813e07040e382090ed20da42c9873729f21bfcb1f94b30ba2477c03580a308e612641c9835d06b6061412b805326b258a232dd69f0c4a2c9432bc6890406326a312c6f9040254a22f8c2011935177e1008b2484f309e497b85e71f7513be04f836902ce0d748ff82c1038213ba2edcb8127da5aa41028bf68bb34f343b145279ab2216a27ec7110ed24982277c3692c7e027c0e380c708c616ac72244e78f1253d21f8c3ed19a5055e1b4953706b904466658cc90c461a1c7dd40a389de139c063409f8222028c04f8d3f170a19cc2938d4102ae1bc417882f917f6313c90a810d07e23474276c5970a650fc637b854d0a3a33947df8277882e34f20abc0a3013e34fc5c286730a4e350437b89ed06d21cdc61181570e02165c5fd82771126221c62788f7115a583469e87190a123ab42988121289509de33985971669055e08880a3013e149c6a08d1d0aa22a5a088c0a3013e34fc5c286730a4e56946a0409f8146149c04f8d4b0222155c54f41118146027c29384511a95027e08886f1013e028c0ab859709fa155ca8b8ead0a62246409083f92c49055e08893ed05f20bc404f86f7014609dc0ab85492c0e345a0abc3f109da1674280815684ef04449f686f1013e059c2c68e7b0b0a166c2278de3013e2e1c73d41578e0a1bdc9178e3711aa) (q (ReplayFast.packedGroup 6 0xda4b2255b38b3a4fd2ad8c5870b2605b2ad6c7510eaa0a6aa56c597295956ae5a582031639568e14082e8ab4333fc1eb8066ab3f14247568531009e481aaceceaf0b1e0d2e027853085ef0dfc17b834aab1b1344992558b8df61bf451e55838b2e14daac0c2c304c155ce3369573115a198cafb86c30f1155ce47d88870d821d8aab7c245029e0d1c1af8c84a21f55bc858910f045a437aab7d56f047608c4864556fa13208d4844556b81d21742ab4c6fb112555863209560aacb07fc1008c06aac7558c5d081ff167d558e10182011635558631b862d1a9100c60188062aabf0a3c104555b8452089418f9262aab300b40435553a3c236e2aa8c0f302b1551e2b1816caa8b180c379553b9246048a2adc79110e2156aa9bc02d00c52d8e33c867516c5547e00b951eaa5f0bdc1a6552b837205aaa94c07500e63e1aa8fc025081127b6013802513d95476420879ca88b1cac3a28749288a0bb2a87c0e1035e0752a86c0e5089613ec9ce84f3097e12b215fc1ed057e088aa7dd46904520414060813ea9bf010409454d781c20752a54d52b2951535615e94092371534e1eb9666a9a31a3c2cf8760a98f0b1c11454c38b5654ec2bf445786ca16042c284c907ae13bcb17420f80a2115c10752fd80a2083a1f2c6ed0b0216141f296668ecb4bf43b254bb8992119a5bac6f10dca1512515cb75145615245134b758aae15445ba48838b4e056495e8882a9671a240ab93fca96313641f586b7266650eaa56c50f0a6152ae45488faa94b1bdca5153738bae227445693730bd9527ea6b8662a90f0144695525f891a497aa42c7690e554cd637c93349a2719ec689547784a6027aa39c1ad02d550960cc9424a8e31a04174403d8ff2213a009c3cf007a004aa34d263044d51963078dcea8bb06a4a144dc1885211dc6e052f182024bc2a2cc09d003611a23d7c02f0f5d0ebe1dd83af0ead513e06f84bf091a027400d8466a8931624a2748c38cee230a9fcc1670de20d729ecc7dd02f948ce9199354a79b4f3463653d781aa0eaa9e8c36906b94f2e17a834ca77f0bdc18852178b2a14c24c0d4f51302485a9c3c6ef0dc20cc23bdc2f50ef51e163c2871ea6f319bc44c928d13de4dce97981f9048a0a5a9acc5d50cea23dc47c88fb1132229c3c194d0a55f190416b8679255d2fc630d8bf0a6131644a5949e78e16279a48ec09912390fc633783f0890b163424252f38cde5b0a967c66f26f120a60668828a59310fca324dd78766375a3d0c5870f4105962c6816492ef16244bb52bf8dfa5432688c7371a211a661f186989aab037c6aa52b785fe51a2954c057259d381e1b68e069bbf037c6ef52a3822a5162254c22f27ad129e2548751094d4a86212803300c54a5603992a884df09bc94a4271a9824d52137c26f04e257b294ac8930f5620b491095e707554a4637c9580a50f1be4449526d85ca0b8c0635261808201a2927c11926a9493692c9245a4464d52734ce690e41262e17a8113131548b628081150a4a48b492c5225857a4b728f5d6ab18d9479e33686771a25477e14f829d05c609828ecc59d247d465e04694baa31701148fa518780f601fc2c25185827633242a2518182760cc2611cbfd184545de3789048a2eb1b94b4a4d5d9aba1f3a6d0c36900f601f405d80bd1b42591a484c58d121144de05e80288c33186437950c38a0214a2525c377149538360de839c921324242c28e0d0372031a85cc1b11d0d425e8db8066a0f303fc0ce4fbfa57e019a7ddc0b729713cae0d691889d3b0bf48c44e818052058cb174de98e3637a2139d67b298d091e12382729caf06243d0c5a91ced082e3dd820b0f41394617a8de298a707fc6294e458e2e530a721c1b1249d38fe03d807d23fd38de1bb8c529a5701fc6954de386ee0d323f9c7bb00ce1fcc3d9475b86860cb20b2c1650eb50f4e1e985828f6f0b4c121420ba52a082c13387b69b1b00e46c64d97aa920cfa6bdc0611e89350e0db91889a570f5c0144d29858209823f9d2870fe5345632f824a9a23009c011873523124a840618cffa86a019a66ec3e308cd201e403830491973cd4885823321b5159e96188cb0ace0d3266cc6fd2955332e16282249993133420e4c9b8e1a3caa636c377074d314eb248e43110931162c6851902ca3114625d6670b0931162c689090b0211a40b291ea82c305842c04a6d94da402a5bec71917fa1bca4d5c9ab16f9280e5018ef9277e4222120c1ff048130f60ff8884984f02dc05a839c98471c6ca614bfd85f62ff25bdc5111211280e5bd8a0297fb0bf401444f5898613d25f8c2c704492e4e5c98a710aae33525c9c5510a9229ca5c5c705230d2e263829184970f0d0c0ad4b81836658825becc6d06fe309a54dd65715365a346904b7b847208b47854b699e6e443c11990de96c31c6c28a82fd0de52d462cb850f0052047c2994b3d97de48c46424b3581322692551c71b0de20cb2545c6fd1ca129b682381411e79280e86493bf1e3d27b61818aaa93d7013c09449ab86f20ddc60e4981902623e24a6c59329f1248e07e80ff0de5196e32d90c9046e3c7a48ec5991c1124262c6857e91b3248c0fd48c185ba4f4244fc34720c920e633b87388eb714642c04661a7f222f232dc235047e3c2a312c2dd1181176ea3893f489df0e2c6cb44e78a2e11a2088c09f0392) (ReplayFast.packedGroup 6 0x3d7a6eccf6b1bb23d8ab30c4430c1e471420e565d81c6031ab2dc075055a4be2b2bc22f1ed60c747b2564b87623daab24c2b92c85591e3568f72ac874df4b20c3c31ed558fe00b91f4ac731ad47b45633808a472ab14c31d1ed5589e2889432ac470c647b55621879e3dbcb0fc43d00d9510e3558f788fcf08d411682331ef23d8c75a86ad0fce3dca9dac57d24114e2ea218f6a9f9708e47b14b93990604045c98f611ed206940d18f771eda0ecc7e58a5d1c5e1ab47bd4b939c1e3d840d18f6d01ce3f2a54dc23101063d8a302cea727950046477938b002117fe30285fe950b10ec9da455395362e4cb2d85590aa62a12b0dc5510aae3472b09c23f047242faa5ad4b51989582e6568377190157de1bc837718313b7e29d853f24c52c261b38b089d973b2c0a18edeabc732c457a8119178d561e25780530b32049aab7cbfd209154ae09e8aaf8e361512554d52b2ade2abc08b8aa8aadf044c08a8b24aa57289c5028119143905862c68160a5734ae48075527aa4e404c23b8f72aa4f11ec2388f709a5b35142a58d2caa37045c5ee54b1a96239d2a75c01b083923ce06588f28257011c09554c990b6356422d54b18a3a3712a23c51d1d554f861a190489e270f5c2054ef996d242c486f822f1e6d2da65b4823704623be25b4d089047a3c2a584c361036e0d6a563ca171612045c5634a4d8cb62da2525ca4b14993c2611882371e0d3a362808e8d0ad90f4e2da83d3018d3ade7898f091d6e4f847898f091d6e3bda784cf13047608f41188f08a7c308d477a53d981c601aa9cdc40b004e4bf29a5c501256719c4b0d52018a12549a8f5c4db0b8147a608c92149d734f6446749b38c823ae24d4c9a91342114c4d951a38dee57ba8ccc3e71bb50f4e39a80bf017601fc03d83d2a10f09a41338fd8a10b1be49cd504d8d02468a816c67925653b9e17a91ea9d73421475c8621017602cc4a881d49d7318849f08eb9029241344cb4eb9817602f431093e100fa01ec70b94470dca0ecc8164eb7846e08fc11e908684cb3b9c75b82651d713b9e13382691ded39be7738ede9c2f01f403d8e169c4b01f403d836706bd385e1b2835e9bc318ec10194c903f5365e01285171c4a54ac2bf4d8181220d9c340829d053e095407595b9005135fe2ba8aba9afb18ec8cc4d79895e12ac1f3844f2401205640a83fd0a1a546a0b4c36702d20954b224169805205a4b1749538e6e1c040b38953075e0d726b7c29d01ba02726b3c635296117661bb85d918d9358e1bb936884bb038412e4a4f9466293c08c8a089abf18cc3148c029a7306c48244d2181de04d266acc0704022cc2600cbfb04022ca259ec0511afe102a562c20303fe2e12480c6cf060922ae37f864a8f0f1e1c45548d9887e19422adc55b00c51bd637f86508a3b1474af186f50aa2155c480874f0e021d2c46c846b26c603840358b3d180233549c983d12c2a07340628ac524da0a7a562c701158a044c2ef4cd581c201ac37f81c90686110c73c4c018e0234741018be6967b03848f4806a91b31474af186f50aa215642ab81470dfe1c046bc8d91068623640e48cd50dfe105c32548d9abc614740a38d910286357c6bc86f50aa215642ab874d0e861c0446c8c0102262f9c59e8bca98031d343a18701160a2bdc59ec43f0ba123660d786ff06861c0446c8ac117ce16a45f294eb1b2e358c0a98ba891b31c049c981af0dfe0d0c0898b050b5253ac46c8d9715b51bd60a38143021a1bfc3808e6f1a72300454d8d2117de349c1018de1038a2cf437a83c31ade36046b3820900a2083401381e7211610326b7c06526c6011470b4b3d87ce1c0437f8bef1a4e080c3a791e91af2359c1d983c31afa2cf40c3934b1ac655bc6b74b3d8e021bfc5f78d270406359c104874d0e9e1d2c0ce829b029e09140f38b3d041a059c00d8d2d2a36346cb088cf8a3d34d8c2218e209bc31bfc1a18de12a1e35e269cc6ff0e02072469c83430a4235e45f78d2726c6561a737d6132bed34e637f81c9068639e47378d79038e3812690c6ff0e02300469046f59cf239bc6bc81c51c091476af1851d0dfe29243808a8d0a422a8410191e88a3b578c28e86f52c3d1476af186dd0e9e1c049c98a870a4214742a6854914ea2a5c0fd960b0b3616a492b8a911a72297c1bb81c914d1582e3a687432c161742b0fc7050cea394ab0ec48d01be12fc27b56158e9a1d0c278c4f1018d584e37f8551022e0454565560f8936388ab05c439087e3a4ab03d30f011158160d39428ac07034c950557d8cde55f2734c7091cd158062a8863314e957e63198cd698031bfc2a5811718010f4636a86db03660f42278c5ad09e1347e68f8557151157de37f870117de2a340898b0c953315242a88a98abdb2c3408b8aca920304343a6874f0e02588c48055e38c6e578c37f8641180e045c55055e7882e579637f9560abc71bfc38095e18c6e190469355d38e320cd2ae5c61f2337105c32848d98406236240bc70f2335090640b8240ab93222440155c7859a4dca6f6c70106de37b2ae2c20127f9570e12a83609ad300646b4434b86963ab28ccc2032331570607081ceab7b109488c4c23984600a2912c4d124494efeb5985f2a19f144466e509184324efa789cf13212208cc11790a6a123424411c90ceab771d0439e82970fe556de013801f0032))) (q (ReplayFast.packedGroup 6 0x3db409a8eb5061a0c7c12d80a91ed20ec41cf40a982e63d7c0008f6b061e3db41d980a9054a184430b81351d6a05cc7af8001061e3db412d830d004a005c00e8023063e366c6cc8130854b04d475a81731ebe00041878f6d04b63dec3558f790152182c3008001061a009400b801d00460c7c6cd8d99298a0e8212dc2bb043708cc7b441bb8152000418680230c36183c9399622826b02a420b963e826353141cb40a980020c340b98f5f1ed602a47b2830f1aae3db2054c023044d00060b98f5f054a03b400084b1099a131c2608f771ee23dcc0d4807725364b92000c017015200047b981312a023ad2098c1311ed20094054841d04663d94307825a826300047b980250152107400e831f026203ac3de932f2cf5000601280a9083a17d40b982a525363dd40058eb5037604d4953842f1ed21efc8f9831b0efa1e447b280630002086a0ddc173026a47cc9538791097a06ea054c173079647cc3c8800b1d6a02a47b2831b1ed246ec22f8f73254e12f68dd92a1047e3dbca328f7888bf10fc21c92a71ef24e547b7431b80460c7c09882b9063502a60058eb5079647cc3c8823308be3da4054813088bf05cc11b8f79087e10ec95392a91ee50f2e0058eb5026b05cc7af80ed254e04d2098c1731ebe015c15280ed004a0f2c15e82b905760adc7bd8f651eda3d9c0d3807506664be494d8f7308be10fc7bc85f727461df422087bf1d6a4a9c098445f883a17d409c929d27450f2e00e831f282d0c6ea078f7b0c360892115c2c70c3608aa12dc23f1ef108ae115830d11dd05ce0b9825b1ef60b1c7b28017016e0af47b4823300ca3ad212dc17304b63da408082bb1eda040c90887e484b71f9c7b2825b1d6a008c08181051b36366411f8f791ed60c74113860d2a89096e0b980b71b6906ee1198f6482e7007418f8173018e096c7b686131eca06ec7bd87e71ed23dac18d83b112a906ee00e86131eca05cc3fb8f79020a040c6cd8d990bfe1a7a0b9c6131eca130c25e8f6703be12c405c825b1eda01640808f6100e60a9407684cd098e133c7bb8f711ef606942b4865f0f520f2c0b9834508be588475a82331ed606ec7b444c38c264a6c7b9800b1d6a03446a88f68897b096c7b684bd1ed60c6c5c944bd896202e412d8f6d0c263d9402c81011ec201cc152879f25a212f47bd87e71ed2592c17644bd81da008c26884cb1eee3dc430c93aa84b704047b0810301da008c1b984bd09864b4430e84d109963ddc7b893ab068e096a30ec4bd0c263d940828103003a366c6cc861d0bfe3de43fbc31f046a08dc7b4965d1d69187634f84bc898712f426181011ec2068c3098f6500b201cc152801d063e1e7c25880c70c3a15047bb461d896a38ba261c01d063e032494d80c7098a3dca25ec01d063e3dec25e80c92536031c7b984c30fc9096e12d8f66897b3dec0808f6103460dcc3098f6500b201cc08182a501da0094011825b1ece077c1a3861d049e197c7b884bd0f3e4b440ae856323b61f963af8f76897b040c08084bd24223dda30ec073054a03b43fb930125a24c140ae84bb0ac648247b8425b84c24eb412d4613ac52184a30ac6150c3a1bca30cc34504c1184e0118222854b0a94150802304460a943098f7b056a1f92309c4cf054a0a8400e8023063e031c30982611ece0ab47b682252ce23762309c01d05420a9401280170046366c6cc96250a2a08943098618854b3d941588f6d054a3da400e92e31eca0acc2678f7aa8ab06ac5c9831b1ed94e2e0d481a503563d7c7b0938b1ed949f602a85b9096a4a6c424885911d2590c237920b0ac60f322a1cd9b1b323b7c7bb8f750b723dec0f68f67055e01d425b929b004e0064a2a841d28ca107c2218f6f1d6a0154a6492090a22498c2a18f5f254e06a493e92a0a99312dc2698f712a4e590c32f83cf299151567bd80b9082659e42179454a81f12dc25d8f73281e3dc26decf6d03563ddc0738dbca5d701647b380751eda1e2c3c7884925d63ddc7b58dbd9eda069c7af81a31ec2040418f8b93078636f418b81d503120d6c2d49188ac874a6c2698f712a4e12cc271532f857a4cba6a8c00b1d6a03ac18f8d9b1b323d941178f6b1ec64b841e1828f0516354268ac2af1a29588e7b48f790d563deaa22c0e500d54aa69508f6e80130ac4004529b81a62a6a18fca9b063e3d9406082332c863da293cc1f304c149be24384f6a377034454dc00b1d691f96b118f6c8d37183c112431f80163ad43f2819f01823ad434d926f044a4bd41148f63063e3d9c18682392cae3dec03a82af1ed23d7c54d8dd51ee659a406981ad24f24aa234dc69b0c1e3de254dceb51ed608e41e18f688d373ad405a80c1047e1a6c7b5431f9ec608f418f8f788fcb06bc953469ba3763da218fc0c30182182434d427b84f60baa006c4b3079e116a005c00b001a3de40708f6b26c63d8c11d8f6925360f0c18f94450685002e7b2800d1ef2002c7bd87e515363da23f2c00d2885002e7b2936300163d8a006c44328f5002e1168f6b28f23da2004c1a700ae0c3c00492f925ca1de4006821a8013002400587e4acff086c94e88eeacf73dec05b84b7097a12ec7b98f771ee2105c90485a9238159e60348eb4ace318247bc80b9016a02dc05996711d6a0394b2e96391ee559c6304823d1ef159a66cd8d99096a3b7c7bb5665827e) (q (ReplayFast.packedGroup 6 0x45433b91d10a55467e60486970d1a408a40bc5d5102d14ae280852907de30120bdc6fb022a451c29289290a562cbc27f8bf707ce1a042c084af029e02040bd51478cf21eaa402cac90e6e1cd40b888051766054c5fb50f99c0631b27bad56b09ee17424b5c5ed12d63dd26a6c6890d1a3532878c4c509f5424e478813e8bf7177434985faa12316cc0b04a4b85ae292a0abc6750d12055c96749d993b21ada836c68d0761412e03a92849f97142c49287350e023abc2d487a11c02567407d83d711da323c70582f92b3246aa7bdd64f0ba13de607381d49eef18b4b534f7585ea0c227b9d55d13dd3dc6aae92d2865f0cbc19882c509853dbe16e86949edb166ca244f6b8baa1fda745c6fb1d153da62848ead0a623d9e02783d508110c4691d83109ecb1c24729c6f71ca5195e10186750df6195a7b1c2031e6d3d8645f88a7102d3d7e01c83f32a3a022279bc6fd110e1ce444e880d1e6d3d7633e82051132494479bc9010bd93c2641a8c6c9d6b224c4168c6c98c3364c6304e9d8dfa5b32730c6fd29c922be34488ae9cab044c08b8aea9c5f1a6c2f1921f274d25c617a89709c2b1824a634dd9a4aa0d3647b92c326ee451c1a6477d89921df26e4cf4308ea3d026decf7f209536d602794ff081536ce05b8db2958f2f24544c3ef179529165638a89022a04645224a899512044c5f54d9da6164b3a6cdc76d2711366634492f29b1312fc23347af81e21eba3f8c4b90fe1355e02680490339354607f94f68f0f42443c388169a3f395492c4cef81f605b2612c0fb172706b40b64b3581b62a6e023809c93e716744f94a99a8ae33ba542c4d90eb1182e36a86df0c15292e31b86790d1a3854a364a198cde4cd24aac6fd234d213e42790f1218a08bc7ae484f9e123c5411e9092909b2fcc593946d17e9209eaa48d9f071204043fcd2f506691fde1f7943a8fcf100ca1c47e58e8e12ba3f0c11304e11efe89590f9068e41b23dec6751af91ea60308f368f3f5ad435c477d87ae50ca3bcc8272ba51b86a0c835a8d37009400d81228c3b1874581811317c9187608a81171585186654c8d1e8c2f2864523461380fe132496d461189d6075a306d0452012050479945f7835a57022bbc2f91d39150e9a285dd2b2d12c67ab8f5b0ebe3cf222fc1ad039d11162298e610ae10ec633a86230baa1adc99985ea872f18a4604432d8cfe0214aa1431f8cda58da18dc3e7089e2472163d63d01d2521c25542af8d02027a13dc6fb233d093e3408b3484371bbc370832c837712d40d588488263292c1bc837f14b1037625386812412162c257400b81ba09fc96c400182623d9400080b700163ad40dd8f69047e08e47bc93b31ec506ee07380008263002c75a800101ce086a054c4bf0889000600080a9026104ce2bb816c8153000405482c71ef6591c000800b1d6a04cc11f843f1ef104ce05482c71ef60004a2180011b3636643078ddd07c204cca318de903de3daa099c00b1f963ad2054c0a91ee60c7c26080c7004226cc7bc860f087e3772054c001059a02a4b1c8f788153183c1cb860f063e133c9c840019ed2150c7bc81bb1ee600047b282b90c1e0c6a000c1bb1ee63da418f845f000212dc2598f7b1ee20af403f80c6800312c422f827b1ece0aac03a800b1d6a3dac0dd8f7325363da40548055063e4be43bc93a3061a00047bd82bd0266031c0a483b11c2d00067b480a904f63d9c15581bb1ee64a6c0058eb500aa12c403a92f90ef24e8c186845f00020c7c1278f7100fe031c15d8f6d061e5992127cf69015209ec7b382ab03763dcc94d800b1d6a0154258807525f21de49d1935d0ff2077c157865f0576093c1bf8f6c896309ec7b58f691b3a36f222fc27b1ece077c155800b1d6a3dac0dd8f7325363da402a80c50962133426384cf1eee3dc47bd82af28aa06a47af42af80ea4d743fc845e84f7002c75a822f04f506ee7b4831f0a863de426085f71eca0abca1e8f6703be10fc27d817303763dec96480a905da0ba4a3882bb04c63db430687e12602345446b8f711ec23dec9da87e48c1b0ba40058eb51b3608bc9d18f63061a0a2c7b594f9067517de15c860f27210abe2a18f79098210fc6cc8d9b0c1a06ec7bd831f287a3d9c1578173259211bc05481df05d60aec2fb8f6d091612647b88f6f0976197c1e7845b109a213c3bc87f91b924e8a306c4f702e613ec305c68123f51116222926e8bff0afc612829c8bef366c6cc83bd1ed502a62a18f790bea193420f80a91eca150c7bc964102663dec159831f087e10ec7b98f6f0bfe50f43058f671eee01d42fb460b863e50f47b3800b1d6a00cc7b9929b01523d9425b860b00fe031c2a082bb254e4bac031460b9ee60c7ca6485b703a917fe26684c71eee3dc403b85f788763dbc7ba841f00163ad49c5927c815317d418f82b927220ae418d80a885330af414c454380163ad411b96491ec9130e9318224897b01a48e294ea84f73da47b182b704f5117e17582631a290f2e2259444874301146c4431b8636133c7bd83970d523de21cbc5430d350c6e073831f272106ee0dd8f691ef2131418f800b01d23ad41198f65058e18249c842a587aa2a1212dc0eb1baa0ef434082ea837751e47b5417389ee164427d413581d64cba098cf6504662a6a054c4c11ee500060b98f5f000206ec7b28f6b061e) (ReplayFast.packedGroup 6 0x365e2328d969d3319b433242478ce6091a740c7372b75395e2c394c296f7008c5bd4e4f86da465a6d0c5931cad0036238800c9af703ac878460b8b22182a4a0c5951281082e95d820a9aef01e4a1b41eb83d64bf26b9c0cb2a6d311625f925e984b132c9f14c0d82865172597c021165d30263b49308966b064459a4c05830a30925ffc0712a512fde284959c836b06d49404bed81be583a5f0c3691d012426288890897a70dac8ef48618cde21825e2c66d251d2ece37d91e2974707b495b4b7b802e3112459c6fd11651fce39b87f2965f00546d04ae38cde3e4a1efc3d507be14da1e2c3c528512b26104820d03ce56b2542c0db1c45291e37b86fd17f1264621c8d7692fb036ca18497b809a490a445c123024e013c4bb484784ce55623c4c04b07ae1244204477d897e49ba0c7c1b724fd04ce0dc80fb031e04ca399c2c31c911386090811f23391126225844927e5135e1628228849b1bdc4438893113a235439086c70d9617ac90a83e7021a14d20b0d47f049a2ffc0b08bc5180a1be42708bd309be18d426b44e1882e1df44528c0518121754311947c89af0b748ee4397813e0cde34091a082f70b74af7416182f62fb40b0873317a609345ff8337181a1bdc6c98be109b619dc20b8c09072e0f1e3469338866f09345ff81610e662f4c0bd8bed1b262f8426d85090e021dac38987890e56492c4288ba318120864523946918121a5c346843f21d905ee26b8161849a2ffc19b8c0d26de058439a84e117ee16747544161878e0cdc60686f70e4a23540b08991165d058619b8c0d09c205ec564836d11161c9446a88dd112225ec5fb851102c24e84423889912fa1a0404c926d21160a7c9f1949703f2572c602947f0ba617b24bdc24d23862ffa423c337181a09345ff872511a6460c46e889109c205ec5648e7b17ee1674ad985bb0d4a2a121e3c3c7066e302434b868d0c9645221e3c3c7066e3034604817b1592222c2cc836d0d2e1a349578b2f0d021d5c3258eb0866f05ec564888b0b320db43b58789108e4bfc4288337180a51fc6048ba30df2086452389af0d0225ec5974a478e1e1cdc5d9837f2881211e5e9884717da09345ff84df285a09345ff93571809211e1268bff17a6137c523817b1592222c2cc836d2bfe3ab41f3804f23ea30143e98847234e26ba445c4e117c22b8c606876b049a2ffc26d8b7b17ee16742dd888b23064f4c604885109e645a25bdc17b159254b45bd4ae38cee5692542c6f726de2b8a0bdc17b0efa22323c4c76b232905ee1268bff148e05d42de85c10b36167426984df09b62fdc5e98be10b16364c5f68127022a2a1460687050f1223549af87d710c605ea542c76b10a2467a4bdd1e528d925e60f395808e6709343998bfe89c3166c27048058d5a0eaa3c4d36f0e3d13862708c048f0b19dcb1a468fa7a61a3490c86bc89c3099460484e117da1a3c5e986750df2224c1268bff09be22342dd87338aaa291a347c675049a2ffc6c98be109b64a1c44685be83ef08840fb44e1849a2ffc74c923a89af09345ff854b148d099633a86f90f124f4a126c7850b3635ec60684e1049a135c5e9424da8fe09345d1868f178a099416e8a4700c20eac41687850b5e07346d9937d01c235cc449468f9af6492c606424d8f0a1c34542947f0e66301437c86910d1e291c03085af0b5a107c2cd897912f625f4986877d06fe0e143f48bb306ca201416f82d70d5a4c1459785c903964c04063806b049a094c78d48058df2138413288051af630343b486ff0486477410084d9165e463c5f04a858f0a166c4608bc48efb3014a3f92868e671e142cd876111f61e0c2708d7b181a1da437f921b0d72136416e82d717c22f1459786810e6513866bd8c0d23a235ec6068621290909966bd8c0d03922f1413287150e2253a4a548c0884cb1e146bd8c0d0ed21cac310859b04ca135e27e8c09180a0df6385868d26b24f4a132c97d0f0a16b473282a103922f1416e8a47038e17244bc8bd300d601841328bed0a9e3c9c7a782e905760adc15c84d709c2098c79e8f1d1e220df40ef904a84cb2f4c3c285a903922f1416e8d7b181a1da439586210b92164c75785090a6209943be824f17c209e633b8a8484cb06440e48a471af630343c28bc5165e1fd44159183105a1fec2cd93d3181213f496f82e917a63014104806104ca09e26bdd36f0dee51fca5147858a561da4606947f040d1cce1b585910eae0724402452b948e14ac3998bc503922b249088785181a47142c7859117da049c5f081150cee393c8cf901709fa49cc5e98405180a03941f68d7aa38b1ccc5e28785181a14ac0e48ac92422291cab5947f238a2fb4093811524e6393e2a78bd31c9e3012939ca47233e13f45e9806b00c23b5a8e2c733178a1e14606924b2333376c8e28eac9c9f492c5d184fd18121a342ea8f610d6d1e162958733178a07245649211148e1c143c28e4f28fe3024952855117da30148cc906c9c9f291c9088e4f0ab248ee20b8bd29c9f1c14a3f8e4e8f0b163c2c38bed17ee154428081150f094846908936f18194846310872b23a31c443168c088e670e8c8e8862126de3034399872b0e2a0ce28e8c52b28fe0b743ac51c58a123dea295c4d30a562fb42c785d0a3771a0473851a78d022cba295ca4709a61bec2e885930b22161c5648be117ee)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c8c57a95fd15e11c8e0a987228fdf471cafe8c688e47252c71992110a5515be3aa87490ba229942a8854f1976325c21ac43f12a10df60088d9706de0d9c1b5874904c6166c21a8a65195615442a78cbb192e25444288621196a0df465b44358ade318c5dd8aeb14c6054c08984348adf1d242b78a0d15b22aec2a78e550e462b9c9aa885110122bbc578889d0baa35fa2b7c7490ade29642a8854f238e317c4a888510c42319c1be8c688adf14040a9856f10f221f491088fd0fde47742a8924f146d1fbe9278a370a9e2edc42893d31785185e0a986168c3b2bd42a68ae68c2f1fbc9aa44b982a63762009c0bd17fa004a20ec11919090a1e5ca8acd023230520f6c05118e902be039856909720f32009c71b258255ba008cd9706de0d9c1b587550e9e1d043a4826300222fdc75781230d36008c00e80f901fa03ec05790270026015c9f58bf70a12174483d85af0b5a36cc9a38e29073a4b7406480e11f1a41c48338ef3054e069c016819f20ee4ebc2378d93289a420c6f9841c815f0044757836f17ee048c07e80f91b2e1d543a08749002602bc0f686011d5107b62e885ad1b9e4faa057c36b06de098c6cb80111d5e36cc3a4875517ee048c07c80130ba216b42d78e2906ce0e74011869b003a4d1c07092dd01fa14242db8753015e0a1c70f8616815f03248e480af1f623ed435a8fa0815f07b405782a90c3a11d4468879d10be138c218869122e118768a882a7223d185e88d91670d5a458a0f6c1ed0346068482342878e9e1d046f9869e83db07b47a78f270d6a3d620f6c055005a067c88f823f22d5004e8d68a1a8023004c2a08010826318745418119147d00461b3836f002616bc1b5886b06ce365c1b780130b5e4ab42d6812700220dac3aa874f0e821d4c1318131287e032407080db01ce4c7414390011dae07b4148c2331fe10a1e1158377050e044c7054287977a28dc9168bba84572e2452d8a3483db1d3c3a08fd31f92400480b8ed70002068c02b82a7005a067c80a81ed289a2344811879925d23b7c11541ed88de11ec9d79010833f11d449c41319b2e46b2009c36f024e00446cb836706d61d543a492010ba2284c6d980c3035e06c40cf81ed00e604c4823931d00ae03cc670944f050e0a445f691f3229e43ec85a914d03ba004a098c36b06ce48043a487550ba20dbc6d98a13018606bc0d88d970022067c0f68b75024e04c4186871b066a4e6455f916f203e05dc7d9944f050e4594881865f0c2d2afe6cb836f0ebe408c82b817701de34847db87b9289e0a1c95e9167220a0d1c9d541ed96ea4204838875f0262420c38d93990669067e3aa8749142606c4093819f210241c47e9875d0ebe044c08a8b890bb22eea0cfc7550e92284c0d78b750362067c0938abf02a61874805901f06ee0dfc1a3875f18423fe4811871b066a07b45f84abf9712402c7e48abf01e631940ae83791ab92e26089811517512afe80f85692412405249cc4b301ed10d60be87d90faa488491394888023365c1b7836706d600443a48ab915761d543a787410ea643e4565871312a210d4093850912722fdc23ed59f248910d655c8abb06ee2b0c7578ac10df610d42e885af0b5a36cc714839d18da2d247d59151105a11f44318abf24b650ba21ac43528ea0ce409e91ad142755ac0e6443595722aec1bb843507320ce4894443595761c6c2e480e921f22dd40e68acb098237ac0d88951066a10fc307841c80230dbc1b3836b086a16bc008886b984e0732008c3671b2e0dbc21a85af255a166c3a0874f0eaa0dac50987530b9250fc0738b89024e004490c8c6d06ee20ac8a8911523061ab43b3401195ba2b6c52d80110a021494097886a971316b4284893917ee3abc0868123240e03f4284859b0e9e1d043a4853f0de6490c45c923b15b22b94a858b890d1a2b348cf8ae0a4770bd4773961715e910d63a487410e9e1d541b5836706de365c509875324021744ab5943f035e06c450d8127002210d490ccaed15d6395490c443589a643e463683771dce48ec4179047022e254442281410c4210fc21a8af680232b6452d8fc920163f4c1bc8010a48718046e74a1b8a1246c449c4a139426282c5068a1b0e262544921959f0a12376c7568bf7248b151434d843b0246133407e91eea4870ddc17a86fd142231b45a48807105a218ca1785e91429286e50690f9143548ee5898a8d161a486457252338c7e58c290cd3c1125148462298bb88e472bb45758af515761c8c506520186de1d543a787410e921d4cab581ad287d469eae8894a951b2a34af6811502262fba546ca8d143604645244d978e921d541b391a706de38046cb952ca3c70ddc472930d263e1b2c6f151dfa56a378a8eed5e326aa2f1a8cac74f0e8246526b6cd6d2675474637d86fd1775471610182f506ee201a8d3c36f06d607428d0c3772951333e8d08ccf0a9629ba8d0c5470a9e29f28cfc74f0e82185419a50f9a1f23a228cbd2451295382e08c8a6294b7296c56d81171415296e08c811314b5365e6cb8e010b5217442758e0aa32b1854198518f86d60d0a73bc6750cda2a7a158c67514fd0ab615882ad218d382e2888e771c1623b28b4d23327e1395e2d48e571ee9452637286dd0dd61bc493c50f186fe48fa876c6792c993e4e33d95708bf71c2c2fd482785fa209a754c7012401) (ReplayFast.packedGroup 6 0x495492b88f724a218cca918bae85b70df4008836f06f2049c16d437ba9c22ed216dc94b06ce0a1c1b5819f07320cec802428786ce0df44a5801106de04347578cd906f21c34143837b0ec60e6c47b88ff112620d435882da86f70de407b8b48850f2ed420e8ae481ef1a8c73440119296067c1be80111b2e0dbc1b384b901ee0434757828681ef0df40cf836706de365c008894b09722e5460e87050dfa179407b872316921a8c3b140f79b2e0d9c0cf836f00220df44a584b9182e2e5460e856d0b4a168c07b91a3075620b441792510a5503de1b38b95183a1bf407b88df0e721ac40fd40f786ce2e5460e836f159a1f7c4068183061603dc46a823b03f503de1b38983006e0dec13180cd01ee2e5437e877e8adb17942b693f48bcb23fc2f28b448adb15b441688d507561aac0fd456d8dfa49449bb8893060e1b442b686531835179637e88f711f24944449852ba6be0c2c0fd85e52bed12e61bb852b0b3612e432a916915ae31340a988211ca119561bb84b9021a3abc32a44b9973a2adc25c8ba48cab271c32b8ad68a570ddc3a4852b021a3abc66c8655138e2b5c39187050bb21a8c5a449c7823230ec4dac1531ac519560868eaf174a2e6c2a88a328a570ddc7738b9d156e2e940a992590dee1c143ea8d1f23064c7c3b191790caa14aa4a5c19f06d64a5a410c81f104221f447f9248922716bca9541e38966078a40dced1028a3f0a391c3a70d67380c0fd44c5844a4bd415c829484fb2fe492c8aca833f0dbc6cb801106fa067c13e8723098a2a34359859b0caf0ddc32b46b386de0dac3aa87490d6513160cf837d06de0dac6cb801104fa1c8c3aa8749098a166c359ca13027a06c45ba93e0898b0ddc48984c5103615443598ac0898b2fe42628aca92270ddc9aa880324a2460c416876707021a9cb6047238e3614245fb8eaf021a048c07c85450b363b9c1bb87231492206e50384b9147d1c8e1bb86b31596156492b8abd0c6618a420b8c028d670ddc2628bf90caf4f3492a44c586ee054c92c87d523064c7c8ef427d86de1d543a7874104fa2fdc75786b3003a048a13ec36f1b2e1d243a0874f0eaa0dac008894b0b3625440cf837d098a0df41b787490e821d3c3aa836b1296166c0cf865704fa0b743f08381160e20b410189128caf0ddc636882b23061d9c31dc68902c113161bb86212b16131460f8a42898b1314508865714291316ac584c51522195c54144c585ea054c8f18de30cea206c9c98ea2886b52a45f5427d822e3b9a0cfc36f06ce067c4a8862104fa2ae430e8ade84fb0dbc1b387410e9e1d540cf863b0d660df413e8ba905ba1bec1d5882d112619d45d7427d86fa0d9c1b78749033e1d043a7875512a218ec359822b06d6252c2d68127098a09f43918db3086a181c34f47238e921d043a787550e45252e39185d0886b1bf49ee843519251ace4a8871b0a122fdc75793eb2b3e151434d843b0b5a2ff48f744c5833e1d241b7836b0eaa1d3c3a084c50e461aca43cc12717ee048a435c6890cda4ce2391cda50ade2dd450981b110d51ace37e8749033e25441b7836706d61d542e885af0b5a073461380db01ce0a540fc830b101a1acc21a87388d671c6c09389c728ca4faa262c4c50ba216b435944c5898a1ace6d9869c8c770dbc3aa874f0e821d4c05980bb287d067e1b3819f136a18ec33a89ac8c7726cca5244358d663ffc3529002833f463c0cf85af027a2dd469c419f8e360dbc3a78741033e14245fb8eaf0d36048c5fe80f9232a0cba0cfc7490eaa0dac1b78011142616b41b38d97255a1d3c3a0875304c6049c31d822b1fa210d476780550b924024a1f80d3184e036c073900500023fec0d182a7005a067c70f90068c77282c56d855115c910d61b787550e9e1d043a980e1287d0df63a0836b06ce0df4391887912961d3c3aa836f1b2e10d4757810d17ee098c31d83071006203498f88df146e24e451a8af4946f07ec8e3494b85e20bcc17a8a368c7721e4391837d06ce0dac3a0863b12960bc41798a37a6fe303a4a5c36b0e821d3c3aa836706de0df421a82630c76471c757810d0e46485463386390cf6318462f463b86d60d9c1b78d9706fa3abc08687410e9e1d5421a872310f22fdc17a935510064c7c4a5863b146b32ec0a993cb13562d84091463b86fa3abc086836b0e460bd490a8a351b2618ec33b8ca4946b18ec3228c9892970dbc1b58af5242a2bbc31c867b15ce364c57449398e0a504a43cc37d27d6174c39187410e9e1d541b5836706de10d41f38eaf04c6043443c8c6719860bd4336921490f31bf40868675110e1ce444e880d0bd618cca48472386d60dbc3a0874f0eaa0df421a847d978e11f43198bc088fb529433a8bc0886b4fac7578bf70a121c4c23e895086fb0dac21a8bbb06fa25443108cad0c3b19d47b1456f835e284a1bec36706d610d46cb8cab06de2bac5dd801106fa1d543a485d1196215bc64a855914c515be63186fd09d6328433b8d1f0226298a21ac01106fa1d543a485d11b2e0dbc1b3836b0e9e1d04131856f024e480450981af03622dd421a886b0c3a13ac391461d8c3a054c95193e1067a3f42435c71312a251d46f5843f1bba183cae98338886b29642a8854f238e10d462f47ef82a604648cb4723882e1bec3aa87490ba2134ca2d88cf110e1f7443e87830fde)) (q (ReplayFast.packedGroup 6 0x3a427c4ebb9d76048a6d2cda500cd3b465d68377177d3b3e09d83349d7b02dc04e4ebb8e36461263cc1b718f13aa638d85091bc539b615c955a8ce319c4229954c96c3487c5b04549952e15245434e4d87f22d4271ec67b112538262c387569bd345dc261462f8a22424230cc62f0c311de617c83892a92367ca7687789bc71c04379873f0a6536963e6820a9b470d2c0144d6d808214da66dc393072a031a64fc46b192f004414e4c778b2e1bb4270853285570a5c155829a985f2fdc20493ea9823072c06344d189a20af406346af825e052a16dc6af05b52e2e12793f300a23c4a5b2c51323652bee19f914291db2afc47644ef89de59124e5caf912ba29d2476cde329491ef65c58cde8ee3569c757434d86fe47642ce815306991a8e2c79198873716a440f433d8cde4dca143c8ed083246aa126c6a3049a33ac6178c770df219d41438afb14f2338c1cd88e4850f2afc351824d19d619d4617828717aa31dc19e8ce30736200c9f3439b86fe460c98f923f0b361dc4a97433d98ee1be41bf870d2baa072467342878d4609346178c77193e0a1c1cd8ce2850f093464f839918ee30bc1bf833d225639b432482870d46142438b824d17aa33ac4e587011d5e2fdc9f5810d023e3694a2583e728220c0c0f48da316c90e6e460839b0b361dc60a79448850f339c2ce88c0849b2afc14386a30f7a1dc475487bd049a1dc66158bd106fe1dc492b814f1eda39323dece0918e50a1e55f86a3050e1ef47518c2b17a20dfc0fd877124ae23740a7859b112251240e48cdf1bd2470c67247bd98e61ef45d342879d460a1a5c5c59d19c929e60a98d6c8d471a8c5ea8c2f19d6336c33a886714f11a8e3518cd72bf23a8a351c6a30c663a8c351cc1118562f441bf8b8b1c7a1a8a5c5cbd124a6045c53a46a3abe21a8c5c54c1198e6304464b8ea98cea3d92751c675294939563448c92923b166448e4e4daa42337a71ed6012bf1387ea7683349c171be499b462b8c5651b243ac8750ae50936319824d172d38265d3824d8a120932701c509236537a6675951719c9378e33a8ddd8cda33a26ecc0b9018607326e4c6770cea33426decdbd1b9211d42388fa29b9344b423d8fa498c33184a03847108f63af26decfa7226a11dc8974d97aa9e07e46cb4da58b2e1c042998531024227b42044da383e632526cbd585176532561b78c94850f31cc6758c99050e30aa124c249052d360e8f0920c992f325c63b4a0f9472283a66ec67d19b935fe10295570fe928e608c8115147134e61f78a6e9a43114c8424d1f8f564884aa781f917660b34af74cdd840a1b82658d1bb022132ae08993e4874b0e9412282cd211532863409510923b0dbc04c891d033a113cafd46558cea1952400c80127f9325e3198c72992b1a0404c829c99271e0c33a95c70d71200640088a0991319d45454c8586d24fe42424c75917a43b21d8c3ef076107d666d81f519d531a61b49050946f1fd4b4590ec918b23143c243d984aa166404c8a3707b20f8c7044a3786d22f84014835720f1235e71e8e9704aa28da3cdc1ad030a0732043c3fb242d00de01b826903ba021c3cd88d698c7039ca4e4c619b923aea48bc671122d317e340846898770864316965298473f94766822f1fb1307e775830f1e7930760e48122983741048004c179dba08b476d4c15828e05147e04c0f8d0e43b2600c36928092f1e44c9251120215d21bdc2f306f52ece1b780990d020a7a5cacd831ae52e2611c8f1096e3175431185ea968b013cb3b4b078df2537257acd4d22a52bc626f84db18dd2ba65d983070da2536a23cc4790d6d2b9e38089230a5a25ea1f8d1fd07e12b965628c0095b71aa435a912495b3197c8834ad780f6529a566c7430e9a1742192c32519fd20064008246957f18dca284a839a6e16746a04a63898e433a530c011053d296e2be83628af701c403b8f8a8aef15ec2648cdc86c715dc1b1918894b31a24ab94a4986ce0d6a006c65f00192906259847509c64d440454a3f9bd2308a51ecd411a964d6c69b4a378a32145c0144a35a28a1ab48854a339efe36f47c0847b209d284607f945e9417161c3b485110e2616a42b78544940f06cc2e849c78ed21742250c4a11c450aae024820c8497077c155824a8dc31bf408c941486c71b841b144bd888659843078027097a02dc112490d80fa2432331c07314c102d605a80c309f511e623c84710cc5260e3808da292970d941ad48219992474a40fc5110a891f8684380008eff45b4355911e8e470e64b1289d481d703ac27d467f8e46343433f8b908e4719f433d8b708d63080c31b89708caf053c9b446558c6e3d8a329c2dd0fc10c4618883a68adb152c91645478a8e15b4b448be68a8f28e452085471479179637c8c888adb15542a58bca8a571be4abe44b983724ab220ec2dd0df219d4af7439b86ea4d9a1bec2dd2afd0dee3849412849b19d412642db8d6244e213ed26b2a1900461b5836f002207420cfd0af221608b486d40f78cda58c2008c36f06fa252c008819f04fa04347578cd905b60dd472688930e120dd407b85d885b704347578a8c84fb00441be819f1296365c1b782db1dce2fe456581532676207c3ee827c85b700441be819f0c820a1e1ba8e68833f00441b387490eaa067c4a5837d050e0dec16d8eaf0a124fac7bd859b06f2) (q (ReplayFast.packedGroup 6 0x34a2847c05300511c7e08c934f29161c7a843c0e3053d2f3e26c963b179d420e38b8698843b4bd410e82489c3f2bd454d80b704c113be70f93ac84af095c2775081a5ea59ca83cc76d1c1141de38296091ca541c62c38580878b06a41e2506780fa01e405980bd2679008600f80210bc5415e7149038810711ac041829a84974c0c12547ff8ffe53b42a24b5f85ba2d7a828cd0d1a6e114c6a54df1a3c237c2177c04905dd413e33b8d0296bf0b5c5af50338cee19d46524f05a066051478248c5918a47aa823c2dd2319410e2758d88a00b19d480250418cf25a02421c3ed108540e605191d4a04f19b4a4144ada75212b27b6c0b300d128e626c8a3883eb3db40fa4c718df231c24acc3ef12b1407e693854b1a8140566b48aab0bc540360148d5101f21512805c44d082613e2798ca7d1e613f5e3f08fd69c1b540c7068580a00f134c25250058cf22e12528ca511965344ea9c8d1299a733c4669845319c51fde1f794f10fed400e7d88c61028228ca69cca711a7229d20e6ca0703993fee33c867514593f962578fd3aa4a12b2552c68d15493f460d894d69f970314a8a4fc98d1253327e1c735278535be05b80b90d3d2bd66b782968c93192454c8af49edb3db469383e907da34327b6c3eb07da33e27a0d1731e813c5e7b691288c7f18fc78b472f8ed21cba158c6770561382639a8e089f8349e414a4fb7a24243ac11690bc9f6b4fac1ea8c2e995f1cfc39a873d00ce56846574e8d8ca23ed2723c59d1d191c2638489fa997f391c65f4cc7998e3edc214842f222d3ede79284211e45331e6638f269f6b2afc3b94f47845e43a2213c3d523ed108e7a384230866109c2168f429f67086450b4b659c8a2d940144fb1aa4e4ae48064f6184663ef2740cd291d013d2e20d8f4a9d8f3b1c1168ec89e8f108c7a3842908423d4a7a3cf47085e456a7a5c2cb018d365e012840a8847365c7a58423084a3d627a5cf4f085645aa7a0ccd309b6339a798ca6f09b629ca53ec4df09b229f278bc63515413bb602884089cd3436c0a290349c8f391c787842921c5391e21784211e19365e8af915908623d125c4cb8927b63c0c11990a2971343345c4908e9afb013c2054c1b9afa08cc60d4d7d9fe2050481c4c318b8e30c2663d5bd223d32fe78890e5084a43a256cd0891f2a09a4863470995b208cc3844ad9a1e62b648884caf895e384a653c0b70182073a64ec4c101d5316e9e381ce87e30fc49fe4c579e3a3d6c32f8f4c98a33c647a4865f1e81312e7aa8f4b0cbe3c6a620c6891dd9276634489d88eff1dfc8b891230d5a45aa61bc0c5263530b666583308fd347e4a7142438fd2090a3e4c5c10f9205325f0cf610f092d3628585ef07ae1612579d1f1233a2df2535cbb3192a0adc93c4a5598ee56ba517cbb321164fcc12781e700fa01441eb948717c20594a83491d8c821bdc0fd935f169a1eaa407c07d00f24cc23c0c929285e043448e477180fa01e414e47219b263f2c9f547099e623ce432f8f1685ff0d9c17f825523fe2c2467745ef8a16312ca2440f781ee0dd42f78a550ab215442ab8c2d188231446c993eb082e30dc1f38c5b271a315a2f7c3750c821c242f7872114d517be1ba80f70c8215443b880f70aae156438486410bde1c8639088df106a27fa2f7c375193a32fc6c9841727d6329c66383e70bdd1dc665783791cd117be9c68cc286eb190433694a481ef03dc1ba8a5502c217bcab68c408bdf03dc1ba86410e4a235444c8c571afa080c33d93ef2bae30dc367810d0bde0f9ca0e437581ee0dd43b88a6a86eb03dc1ba87718c821c2438f88d3101e23549288fb302c10dd61ba86410e121c7c46a925101ee391c57943759b2e3ec432087090e3e234c40788d524a203dc0b083750ee257cc51743758c821e04af983748ee31904384871f11aa494407b81611b2e1dc404f4d9781ee365c0b04fb386f21e026cbcfb10c821c2438f88d524a2237c41a8d9728b658c27d8c0f70c821c2438f88d524a2330c0b08fab8406553a7d3c113061608e40a64fa58cda224a3c0c7092a9e1e04116965098c72ecc6318c949f470a74a84829e81ef190407b4fa199ea136c68e4f83a7e634ac1274b798406080458f4a2f945e3f6c5bc4a3989be340a507ca39141e2af2723c95d02c1205672388149b83032c6e0477b8dfa1dea46bcf8311ad32c62cc8cb0908f032c4234eeb8a5a3baa5b8c67516e131a62c68c6896f700945bd457b80e615ea4a0c50d128105be3a0873d053e05bc14e426f8dfa09ba3c3c6f90f550b1e3878786811f023c16349538b2a254a6c0c0b31b011a6639b94c488af461c22b4693804a1a622a1c6930a8520562ca88149f1b19b4a4f4f8b8c6e4d626e0c0391b81220e0d288828f5f051c3d74d678cf6359a712c675296505a67128168969b19d43368c5686eb0dd45a64adb9556013c2064a7b87da0fac53d477f95b61dfa48ec3e712393dfe3a28749052d0bbe14682ee930719ac4c1945a9187114c4614f658eda3d927b6d043028a3cb2383c7090e0e31522a4d61b0a912d067b68b3f0cde2d027b6c6730cfa315a277c36509dd3d962d486a291db1c744764f3d8d02260a789d42b22fd380e3808e028a9b15642a68a86876b4bd41da4ef385f25832687c66d0cee343a775c0ff13d50ed611282b9052d0eb61d683b49dbb) (ReplayFast.packedGroup 6 0x12d4870922521b911660598064859f11ec7af426b816601aa133c14721b5038e86d80e31cd1096660285630afa116486b40e3828e383c7f382f91bf502ce05980db1f2902ce0708f0b04b202cc2a08e6881670b3c05980b904b202dc96e90c901c23c2c07188f304c609ac13390891c92431a399c4b321ad0b3e237825901d2436423a90d708f6534c86a425981d2436486e82cf04b1198e35a90de859f16e486d425981d2436486e80e301b63e5407080e71e164324016866321ae09641678a408cc7038478580e7219249f407490d9096a038c064866309c6216c501930f11a2098c13387328cc703a486c80b908de11ecb0c90d484b33c2c0168055219201c407490d9096a038c06480b708ea2904271826304ce216450190c70cc606ec12c905f06ae434a071c0e921b2374486f84311e16038c940c6b52191374607480b924fa181c0708dd0a4fb49f407390c8a4fb438407486ad21b1374e13182672682431a414c8f31052098c13390890e671ccc8634dd19e1643642128dcf21a90d3e37c834e9af3374c6e887568637175c04c8d7909a60c6a32cc6230cb1461615386b88c570b5c100862a90030b5c10086371001184e309856b049d392e0ce82451c9544562f685eb03f246124bcc979057a44524bccbb312f2422a57bc20905d2429a507ca0f14e22bdc0898bcaa4eb1a24939c66d264523c65fe88f0a4cf1cdca7792669a93053c9dd4c0b9a921954605514f810e16541b393ad229e58ba6c7c45314b1195e37e8b48874b195c08693551006494498f882d074a363a32bc59901320dbc32b819ca4df0ddc04c8c6d105a4944961935529e64f2a574c6fb15d10ffe34084e507fe3e0a935c4e5049d1e1e3378786a31f1bf499186cf24293f7e874911f04663d3a3f8c57d297502261e784770fe23f7c04451678df2463a7ebd167180d1f863f08fd69b9700646e54da980ea36a2441c569110533560e286128243048428747ed8fda55945c847ed84063352072c01b01ca056c00d80e50e6e1fb494180668fdb113c3f640e58e6e4e7403480b901ca49d4657525f837a49fa92dc6792d0d495e2c987351c0216a46d089730ba149562cb8f68a4a7152c8cc4c75a4a2218c63a45e990c649442f49568848318b416b8219048257ca63ac3070da255ea32ccf5d18e9091e16b81ff048e196461e524985ba4922927c6f90dfa2f42924c2d716b13db600a8f6c86e3064c1b84c6f86721c541a14c2998520dfc637524581b655023f2c7450fc92de65bc8bc103fe2d6291fcb7703fe2fa291ec05100963e8a91dc07900fe12aa91cc53b23dd48de37c9426a45b0e64033521b8dfa505290cc203281948467bb95c912b547f629f853b23c1149e8fe852708b148066b4920ca3fb12cc23888e8a07b0d5491e4973891225ca511c2d705ba288a6b7d3b11ade52e434f44a9828e12a40a28fbc96a70b7416b8b52851f0a3c1744ff99ff23c740a0903c9f670314a044ee39f662822536ca6d1037206c0a381431dc5467e8cf819c9ef34e3c7bc51df857e51ac14a51dda6264eb26cbc0171b2d28de3468a36a3b311ac843806aa3ab4ec4a71472f8e2a1cba8e9c7490e8e06740d694d6a3931a345224d6d80d238146b651c78c9655843b94a3da0a228f28d9d2f519960d6a197c71b17fa0cbc0144013827645fc0098224a35b4e7425351ab8b3a48e449451a38e6a162c6505199a332470a8cfc1ad1ef14676346870b0b36486a8ccd237125145fe38d917e99a328e426d8cd082170bf408551978cf218b43469196a00f0f9c8035197a5f65a1a8cac59d19bd463e37d86fd17d109ce9f9824f07ce113c1394a198d1228628c3c20304022c822efc2030bbd3e362eb86891acd0c6e0ab831b1f19461664a8bb307ce0adc6ea93f29fef4bdc3668e0a9fa7080c1008b269c9b1bc417d82fd069614cc72681229bd33f4c279432b8e2a1bfc6f4832a8fc300043f0826b1fed46061008203143928c655a8113146145fe17e9180a2ef4ea48db5173a2da39328b7c59702422d14ac1516d82421004ac1516987da2f5a6cec6890ec618d46ce4539810e2d4420181210a7136166c284090a69459e3118c0a92d717544b5516583e62bd214dc07d00f20a6a8b1c0e5095d457e12a95b6a2a719d435f514f8de20d2a8a2d69902c128fe3788a3e9c9b3934a5651438b3202549ff43ff8b3202541ff513982c647fa89ad513231144ae26094e2a23744144bd5115a73e04d49f4824ea217080c0b05107867e39e2882c0272979387e707813f06024f4270cc01106e134e670f8fa291df0fbc294408b8116386447745e982320c2c2f49532969b1a342f748178cea205a53dca7f150e0fa453a48cd94f634e240bc67717b917be31388168a1b16245a643498b1217ba0fbc5e103ed021e286808684171cd48d680670692082c99f88cca2071cd49048348815f0694057408f8b32023a4a9c36912a536062ca8d8087b301f41ec46b18cea1ac2115c175045504c60ba81308a871c2c2a150fb8e0e394a876c64121d943ceab68d24a1db1c14867d45b1ca51c962ab872511ba22448f550cd8d1211e283bc64120ed42d60fd929111a90ed61b68fc2865f04ec197421d843a0ed2520c0cf1481387e0238e1e83ef0bec0fb4ebb8a123ab41a58ebaa15f3abc5fb85091d771a6c75d50918712)))) (q (q (ReplayFast.packedGroup 6 0x3c2c0038d73149a3be46a98f948547095c86a800702ea370412cc1911f29095e04484390259022604490d521b204b40718259206a095c25990d7087601fc86f8dd12501096602780f90251095e12c90dd0366022486a804f21b204b400380b307aa10ec21e84cd21be3c2c4d980d3018e0a8494a905f01f606146fd948f04ae00a212cc0e304b240d407c80890559096686c84b521b616e404490d5025a0a8c20f800704b20f0621d90de854706a400392d5110233842d3905f0ac6301212cc5b910da19042af408981660f0404490dd21b6436412c90350b7204b420f80e3000e33843e091f310e61e442af96031e16110c86f84170c31096605981af25da073c1518f0a81134b7c2a0903521b2001c78596030f164b5441b8259011111669938ef88547001c0ba819105450f0682f818508bd0b8e07181268547370c7ca41d38ca22afc86f412d81c604b42a990da825b0a8c09690d5000e02cc97f876b238243641e08f0b2c061e2c96a8541206a06cc67081d3030a417a151c0b325fe1d143a387490ed60a8c9308f0a8547437486d812d016638ac71682a30b7243646f480b5008e06446aa42a3800e436c09690d5085229ca096c2a302590ad6a4a905e8547038c6cb416b93f629da096c9eb01c7001c0b590d921b6038c1718a73056a0f54296816b21b2116478590db01c60a8c81a82e3000e02cc71585b921ba13340d98cc923ee04b482f8ce123e61e446b98f950322073a096c04f00f6061407d95e902590ad622c8f0b02d643641519035000e43544bb96030f164b5415a445981c60f06059926085c702cc210842f21aa3c2c02780688547038c86d816b21b202cc1518421085a10bc86a90df1e1614b42978d6c8547436c0b590d901c6150486e85b905450ad66708c0520bd0a8e0038a7281c70a8c0b58d93083e436428d80070166110c21d8f0b21aa25dcaff80332c06482c54d878d21ae36f441d80e28547105c471956121bd066e31186291541062eb018471079e4f543c6416b82d613cc0c582a321ae107c86a83cf0a36001c6ed819b1f2a00e423b83f310821e4c6b982a788823c2a151c16b032702cc25f84f8831705ac059899082d702cc260898d2801038e1e783f28113338482f4037a52a40d2003c00721b200dc8958e2d000e436415a8f0b1cd2436c0a38fe7191e00dc05981af01f221e40c98e2b0b8e05ac0ba80e30f42172486e85cf20be062c7ca802d019653fc4f590d50112435c4b98d8882d717342e785c927d612642608f7481c71e6c0c2866702d500de15a8f0b1cd2436c0a38fe7191e03e40d7800721b202cc17184e901c600dc03d818519b605aa01bc03721920ad47858e69035e001c86c82e309d202cc071927f218e0a8c2e490dd0b6e436c0a38fe703163e54065805520be1e8405790d70d26410a071c00721b20b8c2e490dd09d616dc01b90c9056a3c2c73490db028e3f9c64780f9035e062c7ca80cb00aa434c8498aa3054e038a171c00721b20ad47858e6921b6051c7f3803701f2130476e8d9308ba280a156c9eb21a900de15a8f0b1cd206bc00390d9016600dc27584e9287a36c400390d90b9243742db82b51e1639a486d81471fce323c07c81af03163e54065805521a6424c55182ad01c7038c838920b20be02bc86b4037856a3c2c73490db028e3f9c07c81af03163e54065800721b202cc0e78df502ea0614869905f098250f476e90c71b2600dc22e9088856b001c86c826b888209aa0c5c46b0315001e003846b000e062e785818b1fce39a400ac04726d9001e00a80071cd23c2a00ac01521aa0a06059961e83771aa48704007835e005486a80b3000e04fc94f80171fce436c0a380f58f463c2a003c0f51b6206ec86f89b3002a43540038fe707aa23c486d8045028e3c2a133c2bd099611b20ddc01521aa001c7f380b31c0a062e1338f0a800f45fc07a801521aa3e54059804f037638141ea818b00f601f403f905f218e435c6b08f0b005a001c15290e08377005486a80f521be26cc1ea818b809e36c447840f5802a435486483d50cc602cc00a90d52c3e3c2c86d81471fce39a4647871b01f210ec7158e2d1afa14b450180bda652446a00ac0b3002a107c212806b1e1500567ca847b07ce134c00a845901ea02f46d885f726f903d66e88f0b00aa11ec6d889a104c637dc3ce885f11d216dc7bc80f5277a06bc73440f585c60f041e482631bee1e548698dd11c5638b40df926d03760ab415a828121c21d5c70392250996062c7f390dd21ae03d482f41bba1a6033c03880b3109206ec0d381a321ba40d482f84c90202383c484909305f23caa4d0cdb121a637447858055019e01c405989a102ea36343ca883705d64f2415082b7057a21240dd90c721c2069c0d190dd001a40d482f90d70202296c70749a19b62434c6e88f0b00aa11ec06780710166268442d88591ab20bac15082b7057a21240dd90c721c2069c0d190dd001a40d482f92f121ad268647485b718b517de869807b00fa01fc70b905f218e129c1a389a088b3005478583e71406099c7f3804d08b239a429e93b888b33f9c07c8e68802b3e5422c8015008601048448fe71ebe437c2f3910f08f600e46e885f7107a0fdc29090da8bef11ec067879910ba3634271817502ee16dc2fb905e9ebf02cc221806a9c931f0c0a64dd1896e) (q (ReplayFast.packedGroup 6 0x2cc7158e2d00da124c24a803f013206cca1f403f8412000c01c8f9500da124486a80b31fce015c82f80f108de123486c803f013605d400390db1aca02ac3c896031e1600ec21085210f6a21041fb90890bce3d7c86f403f80063f9c86d852100761084003803f00923c2c84496030f1a20ec94c83f704060472036c06d0036599a036c06d21aa15dc26480031fce015c82f80f100723e5486d8007016638ac716809d02ea35943d680b10332384c5bd83e50ac605640d081a3206a434c1948c8280db00e40368f9480af04ac01c8f95030e029c01c8f95089e015c86c80cf007e436c2dc859b00063f9c06c849109264354a0e8521160a40942e8876915d62c3416e86412192262486f40a780723e54227805721b2033c86d85b9096a000c7f3800702ea0364237849121aa00ec2908421014e138c42e883d10de0fdca508560814f015c86c90db00723e540ba844f019e036424890d50842000c7f3803b08de4aac2dc84b5029e001c05380a501aa4324080827f1aa640d4863908903ba0f142828874819f3c2c069800e80af02cc01c8f95091a12fca2c8039030e3e5201cc44f019e046c86e8f0b21b600e49da905e80730f7406580031fce05dc3d7803900ae4352067c26b098e000c7f390d9000a05d40bb905f020240d4067812ba76a4372067c0cf096a02ba092c6410ab904060d692f123ae473408095b12049046e78580cb001d03d6246961d087e110486f8f0b01a243241778b68801f436c86b80031fce3c2c0178007001e436421785b900c61e44438811b01ea49ec86a411b898e435a07ad0db001e43642dc8f0b085e12d400380031fce00bc031879310be138c23793af237e1014076cf0b21b6436421780031fce001c01780630f164b546069035035e00b41e0400fa1b63c2c05984bf001e13e40018fe7005e001c0598e2b1c5a11bc2468489090e122c7ca90d50852018c092878d02ea05dc987905f291e37941d790c921a620a4071c75f21c100d62908a70801f3c2c059800f08721df2007c5b721b6000c7f3802f000e435421485210ab5001600290c902563c2c007812d00a2001c0718dd311cd001609580e30256046c1318f0b001e04b402880031fce03d4078905f00f603bc81a800501da43640678035000e02cc0928d7308de11d43c790d707ae34ac3f881e721ba431c25a826705ce438486981ab1b5104b60079633025a046e785800701c6239a07ac0031fce00d4003800f01ea015c0958f0b1ae61e3494c811b0a36239c131812508de083c096c263010202cc50192d915b104ae140800e81eb003c00380031fce00d486c90db21ae11d407a82811e1503d62178124801f436486a800f0842436a007d0d921aa001c0018fe721b636343cc87b1019e14846b2800f059d00e603f80031fce00d40038d73024a11bc90587f10ac600e482f406d892202cc7118003283e12441eb804b0819015e20f80b301ea01b402b40f5883e0f5c05980f5241615e4095877d21b104ae269841f0006038c7568045080d03d620f80b3090e01b407140af80e2000c7f38007016603bc0d4921305422b5a02bcf0b00ae107c057848701c502be90594490809015e20f80b321b610bc86c91a9090e15f43d084f48073000c7f3817701e21e2c3c680b1261e05640018fe702ee02cc0d281a321ba434c264937525c600e2020c4a3080900c62378475080e012c7ca402d936602cc35a86a921920a648704003800600b402093eb024d000e02780b301ea010400190d9087251d40e9400380063e5402b804f008200c4237847521ae01fc2638d2b015e438435490df087635a2057c0b3054a437c35a90c9057a031c0e1938e8063001c86d842f1ae61e4c42f878d261e032c02085b709c612dc25990e121ae01fc4148dd12191000e86d802d000e02ccaed8a9b17da124423790d921ae12cc0958f0b01a610bc057885d10b61e3c6ac803100c642240018d530506116c52682a50e1104ae02780b30f45015e01680410b6e001c05980ed01f203ec81a905f00ae01cc0d0812b1f2a2a6c5f690d9025a4cac3e0885f015e01b478540af805a2fb486c80b31536436c02085b701a610bc057412d8922435c259841f087a10ec78590df01a602bc42c88490542116432d412b81f240d407d905f07aa001c095841f087a2e54785412b81f240d407d905f034203fc07e80ed21b6001c7158e2d265647cc3c893151e1635cc217843321b2437c26091ee805b00b412c40af88de124439984e28073431c42390c8805b4b7c785802d007243540ba8041000e061482f87a1015e43641ea80e3024a11bc23a91b721ad038e86c80e31e1502be06580550b6e001c2e491a921ba435c0578569054224542608e6481c710bc86d40398072436a044c4c126e100e60ba80b3030a022401c8041000e10a40928dc108de435c3d0920a81134bb47854041800e04b420f808904ae435402082e302ea038c237848d1f2a00e415381259ae6032c6df40e38112064c020d0db024a3e5407180410256049412c412b81f204aa092c2a321be02cc071804125da095c0968f0b21aa435c1e7841f000e3704065847702ea0fd42f39089009a0492151c089087e04b2020c089025a10fc86d82a30082013477c42a3811204b4220903521ae04b420f80e3000e3c2c15182ad0f164b5467082b4855b) (ReplayFast.packedGroup 6 0x326418688ed19d61dac058859b05920b8c16482cf15f2165c058859b17a225b4a248c73029e0dfc547860485c746543518ce4859f2f446ee9663022629d2164c8ed19d60ad464c8bd105e6335c16782c918e60b8c57c945323d218145b18dc902a6468c66f42e3856a32645e88cd7016223b4675876b0dfe0b8c6729195076a19ac4338a7485c70ad40e48c988593335c05882b519322f4417982c8859f335c05882b519322f44179837f18e60b2616491e915f20b3c17142c9856a32641b28737016223b46758b631b920b248d187bc816302c41738803230659ac67442e793962f42058c2b5193202c4171c1c919c902c61868bd1249e0b8c63990f111ee494496195232a9e04340fc889316c602c46e442e38b6e0ad464c88ed19d61dac37f83971b92334417382e324aa335a173d24f13350b8e2a58a74859f166c73d9194859319ac0368dc8856b377415a42bda6fa422a15ad24f02f50ab638286411bba394a153c5dd122d0a8e337863d10850a660b0829905460dac3368bfb0bae18dc34482a7113a22b43c18c93259e1a048668bda854f2fec37c866d110d032e431937701950a8e1518bfb177e0a9c5cf83790e1a1be433a87fd02c10a9e0b086890cda0a645df82a70d721e7c45e83731da24a341b382f906b609149798bfa854f0b745df429985320a8e31b8bfa853318ec59482d702c219cc35c88bd113257145fd4283a10a4ce42388e0a850314248b9426b8cea413a133c6fd1a3d096637e8679119d095e9ce806b2316458a121c6750c6e080ca9e85f2806318f40308030841f323432a8bac83bb0fac33d863d0406502c7d541d38a1616242c2848f0a19073e1a18c2c83772a34a509392835f1fb449f41a593da56a20d1c93f14bd065e521863702c21a244e68a1d02c25a640fc852b07ce1be43368893117a0d3c45185d726724c8c84284790d72134c122844f14760b342528454832716448dd418b8bde270c9fd417786ce3bca0b5c6f317fa51a20acca951a36153c671413585f213ba096c70b279d04aeaba94ab0bf500d68c08034824b1fb4858411d8eae1b741ad411b810e368a080c327098503d612983fe81e31a242cc8681063503be08a8113173503b69eb85c081c70d94129838b06bd03660a780d586e64eea067c04701f6063409140cb8a021e02059d47f0cda19d48798e76816316641b780991c963252057cd5f1fad01b62c894f880af3ce4119911080772f9c32a8d1c807309748ec403782a64cea018c20305ba19d49438242805f00dc01780311d4500de017803105d24924104834321322de435983aa806b28b40ff8a4280631904017c2e904122d7c3f68343213100b679b9144801f3bbc82c823320b9001e0d687fe800b203c5fe4003800a000c86e4005805a4354002843921b200ec78580d301d9000e001846f005a4354002843921b2003c86b84751f2a012c003803b1e16034c4be905f0876437c4d984b3016606cc26680c70a820a8401b4003800e00ec7858005083e000c7f3802f005a435421c90d901a6018c3c9885f001e435c259843b21be436c27185b921ba06cc02b402da1b6001420f80031fce00ec785802f001e435c0038e2b1c5a14840c590d9098210fc86f823d211200b43c68d73055a3e5452681971bbe0bbc2399264805b000c7f390db0a42001c01d8f0b001e435c1e78005005e107c0c590d9087e437c11e9089016620ec94c83f308de11dc7ca954102ea061c0368d64800b00ec785800521aa00b421490da805b001486a80031fce001c86d902900690016002803921b200ec785800721b610bc01690dd0b7229ca016c03921b200ec78590db085e00b400283d5001e435c0018007016606cc29d8a6f039e13b4018402d80763c2c01c90d901a6003c86b802d054a438425d80031fce00bc00380b308de436c21780630f26217c35684e3219216e486e81b3099a50f40b540058072003c0018fe71c023abc0578f95000a05d40bb8d971726417a057c0031d5e02ae0258c48807302cc26084f71c5a38ac05980ab1f2a130400790d7005a0a9487084bb00063f9c2378497093200e481a85410a7a43742bf84fb0b6e171c057905f031253b2057c0f102ee220a01cc0b301563e54260800f21ae00b415290e1097600e440890dc807300ec78580cb00063f9c0178007035202bca14905f0f7205dcb03402d80763c2c05990df005a436401c903501563e54058843321b502c60018fe701de437c4d9803b1e16001c6b9878b25aa4cacb0281a921a643743bb8a4c8157126c96b4039a1be26cc01d81af0a8200e40558135149902ae86980e321b900e626090df136600ec9718a4c805b437c01c9035035e00b201cc00700763c2c86f843100063f9c01780d300c61e2c96a878f09a626cc059942919c206a482f90dd099a00e456b403b8502436c13590d9001e435c0018fe7000e435401d83cf084211c429083f3107e21c40558443024a437a055c0031fce435400790d704d6436423890db0a42108405591ad199902ae0019028814f0d5c694406d81e2417a02bc9b301661ad435490c909a2438201fc563286500e606090d91e16034c02a80b30072434c0d3803f1ba250f4b2d90c6807f437c94090d88073437c86c82c90375003e01c8f9508d600fc86e80391f2a113c00780cf01ea436201fc0391f2a))) (q (ReplayFast.packedGroup 6 0x6544d78683050a0a245c482a308f229f465f8cc7046608b4780419598d60ecc0df81c924960db416382bf0a76144428a81c50836031ca3b91891c361dac42882cf078649542028751032a06640d1820904b6090a0d1d24b057e1dac4288a630de213cc072945b080a1bfc131825117a62d940fc802b05520a340d188cd0d610aa65369003185232fc030847300b20aa2151c47309f6333c66642699906040c722425b89522e22121c4f308f229f401a8f01216e10a485d4065804e01920a4c24307de3414274909a80cb04ac171876b0e261cac310924b00ca187462a8a9d1a8e348c336886682571dac389872b0dfe05240958c0304b632c40b08bb110022cb482691a3089202649048da484b705243b587130e5604ac0328beb1806065c5ef825b0a9609a212dc76b0e261cac3108f93111a47ac13441498ed621440cb814901620184151947b0796096c0e48f4f09be0a621e5c1970aaa09a60e4829884b731ac1b6859928f6065c05880610ed61bfc2d3904d135e0824595849f1e060b5c7608f2704d2096c15b8f1c85471c4c39588510162065c92a8bdd080a2fa426c854f07d23d141e5915882931dac0a482a30392214492a840509e6151c5e783d715124562151c76b10a2052492a8405032e2f2424b80610a9e0fb4a3d8f44829307243b5885128f605840cb86ff053205242a385a7209a082423a806109be3c0c15185de88eb2734590414998d605842eb924b0ed61bfc65881490cea1c4c3958851032e1884aff850927ee31dc1f385eb0c0e225c8c185430aaa2e5c5d3868908e9150e043924b18d61dac37f8cb10292101c1b6859928f6169c82689af15ce07cc247890718ae01848c34497a4aa2f5a1ebc85108de0fac92a84f3080a4562013c0270bea0b8e3b5812b8e26483a013c027212a04ac925806505c618843b586ff07ae125c59f8543101222a47bb8b8e8a87492c03282e3167e3f6c5bb44978baa080c2ba96a111422ce44068117110a125c5998cb1166d0f5e50f96a114590b8e37e9196825704ac3b58443117104ae635909500ca1c9c31080270bde5a8409542c7ac5a0522095c70f0d1a30ec1b9837f0bee04ac158828d123229fc0e482e3152e2a4426d9654825730ec1b985f70d1a04ac67a81c9058e00ea095cc3b06e617dc17986fd022e1a3410c85f524961bfca2d869703921f8c095862f16f6144409f94691e2a43bc0a2903a82571a3410c870f0bf617742a1812b0da6159469783d719f517ee69f8d0b1a6a152c26d91aa8bef1dac37f904d2346482403345ef8bde1a3492589930ed61bfc2fb8c33209a0cdc4bc87e28bef492c33b81c9189e1e14ac488bc8bdf17542ba8897111251f22f3c46b1ab60a7a2e6c023002e487c34c45c9876631aa2d3d47b0fa5009e01381608af30f0c635432587862e22163c2190e1e1e1445f88a70bf9009e63583b3004d019621d95fe804f31ac34385f50d2e009c1b6876b24960f0c0df81c5039201948779125045a08cc86093631eb5019614c85dd0e261cac31081970bea152c0328c83020a4a7c70f84ed17523f245cd837f058d019614c854b0bea1a5c0b58fc91736086481d8b9b043217d47e486970286051403292ed1fe905ae38986ff0b2e57fc2848ead2d2a06140e98fc280cb17d434b8fc91736086478a40278ed61c4c395819724961bfc70a917b044e08a4a358019003e008c01381f1016e03140e4832500ca320c0b582990a221424a19812902c237bc7378c570286152c7e48ed88ac34dec22e455f9fba3f8c2108fe08ab7198492d453987de51bc47742a985523b047ab8f5b1e4e0334a46452f960e302a0cdc19b153a18cc605452d85ba29a227cc4f91dc23c9a27ccc15183512a628584a909f2050c60b450b98463b1c11c82331fa914167e68ec504663f3a27dca33028a318227cc4a91dc113de16b82dd16b913d685090cb04623eda277d4031e6513a6540854b19ed138e9fb9201205113461d09315205112fe1f6934889671ce4638880d1201129608b8ae8892f0c2436887f6892b221410744919ec60a62246cb3f29422d0a245d2bf1a1a34dc3388d4a851b065c32a8a5e84af0434a0841dd83ba1bfc2c8876923761a043899475002201b48c88e090d02095c10187b326f648240338da52512350c14685450f4e1e5c3dd958d03421dd20eec76908f23fec31a918103ba164424683e707da122a246c6ff0be625c44508a21101a32c450286e106162a3c51341dd88f2460431a8ffb144a0fac26c93bf1446492c0ee8a1e89174fac51344898406065a243c67913b511ee32a80b088f302c423bc655032d11d61bf965888e715542a7803a88e33ab43a3884a88db175c93a445f8e6a499a22dc11524a51166a3191de880f165c29c43f7834255420dbc1b720790f761ee84c7286a23aa1fac66d21990fce34b864887af18b45f043cf862a42021e2c6791cbd0f06b0d901e876b376c2a943af8cda27621c5c05127350ca638a94850b1e4dfc9f582b524850c9e089817c8637144437f87690b0e282c92b8e5685df19e491942e78b261c4c37f8ddb0a122fdc55581f316a10b8e3178e7b0b62059c07186ba859f071403542b58b5a13044e340e58e6a039484b42ad8dfa451c0ff94ca81630ad464c80b118560ab49258cea859314247578bf70392481c2a240b1856a) (q (ReplayFast.packedGroup 6 0xbcc1878ec9242a18243538ed881b72a1c50a924b14a60bcc73b91e8819b1bf404a876b0e221cac92580cd024e036a06ec7a5078609a4301850a81b71e9437f8242819b1bf404a876b0e221cac37f85092b3e1cfc3aa91ed05e2260c90a409da052547c64140958ed61c443958647249631ac20c86ff021a4e4c9fb90291d5a46fc75784d107ce102439f80510c1e180404582690015022e53f8a971522230c54f400f8406189c7b9400b8786096a003c2e3000e364c0058b35249631ac17187130ed622e40038509004e002c21d8ddb01161d5439f87511b2625dc34d841308ce372c113843f0886238428d841f0dfe1c741d983c3191e2e2414f85450256032404a84fb001e026c591820117b9026e10181ff16d5003e007809b1db63bfc7808ef503c63bea04dc145205608cc81740958aba00d44368871001e4b543c88ce11db635cc7be408b9c1e04cc2a2400b8ed622e421d9028800f0b8c3b588b90886009c1718199000e492c635876b024e0f0c06e800b077e0ecc45c86210e261bfc3d2808b0412142c8bd81ef044e08a49318deb003203040628ca709fe1444ab387e127da50cc04a8c0909d6166c253816b07ce29b40ca809b26aa256c599409b9012202c44e886927f614a45bb4095aace049c206868318623ec45568b23168e49345b3408b804e001c9258c6b05c61dac0cc812707860524a3980dd00160efc45c8621083e05b40fc9463220a141404a8001011636dc04d8ff11f7a3b240a28b948137049c10c809b0cee02740cb8b9b174213e41f782331da502761858809113a27bc49f8c1881372e646198c130cea25aa045c00104c61e942378ca1159200ac04d8ec91d9a3b0c10c80cd0115026e47984f9183605147b04095a49631ac3b5812707860524a3983bf02da518c28282630f4a037400583b31172188437f83a30526491406d8d7101361284249806d0256104c653869f0346027404a8ee3051a03947f4409589f202541198ed90d5a3b520d1d167032e05840fe8a6d0bba1a1c1a3927282db142c8bd82270452116422a80191d79037664184470291002e63583c30766049c3b588b90e26492c00580c1018606cc0d681c30452151440f8513088610ec21f850b034607e410480dd037202760fc949b2aa9002e37f924b18d61c4c3b588b9024e0f0c00583b3088610ec21f841108261e940a4809d03f2518c104816d041a0c0c0248df101bb31ac09383b3249614ec0d192ef01ba3ec46878cf70dc22f7a0dcc19717ea2ec45f5856d0531068e50b8ad515c20dfc536416d8e261bfc0f391e123fa144434b92ef059638a406e8fb1160233dc63d8bdf0fde33f204ec7a50e261bfc285917b044e08a49318edf003202dc6538511013a302490484591f621f845b6414980464dec113850a801705c495694730a224dec22194690a15001e6358027024e0664171876b11721c4c92586ff0e6e0d9410a80070016110c21d843f0822104c1d983c31c2e142c2e68c83034606e40b68511103e16a48d1857d1be249147d882f1029106e670b836501c60d7471480c705e203740e5952d1f62052667b8bdf029234220d1c1b3035a2dd41ae400b98d61dac104924b042a049c10f88b8800f492c635821506ca009c09381990ed60b8c45c86210e261bfc10b81a30b92385c003844308761044209850b0b9a49b4005835f1492383c0dc8b7480170954005908e800f0d9439b876b11721884389924b0dfe10ec21f822b0de2144429d800706b908ae88281f923c237c410682f100920c2406e880928b654b444e8fb113de342c9088c32843f15e4221850a842f31ac3b582092496085445c84430786142a10ad17b03de135c4a541a398d6065c1a2812724960e8c13181a303fb058434b868720463fd410c8215042e2e6c5d0854b0e1609947c582990ec6166c0d58c09070e2e6441183ef26020e0c57141a3a2f607bc26b8a4883331dac45c8621004e492c0868199205229140779393043219d4b5085d50c562aa400881a3068a472461d89e7169a09940c5838503fa2294453928d117e1adc35c84b5059a0b7c585937925e60fd434089651a61068e92580ef043e068c115421f9572068e1bf8c3a83330b8c3b580df887622e204dc0df0092550404d849d2a2103be52780ef159e045c55b419596360dfc58e416b832e0a3450286171451027604d809d00221152095c3bf0b8903961bf8a08812b3fac7648ff11fde3fb47f981450b723ef42938e0f0ad23f32032cfef1fe210847f54027804e31ac09580650766492c63587130ed60db4072872b0bee0b1c1e181bf038a07242f880950046097c30381a2812b1c4c395841910a21664a3d86ff027e05ac0ca80190606106ca718cff012a2d1479585112409025604a84a72c4e47b20cac0290252102c20d820929c6031c10f825b08f200d46638cbf0c0e08cc0cc40e58ed61c4c395885118d6492c37f83b301ca0654121c60104d106563b587130e561804635924b06da0ecc163876b10a203940e481c5037e0f0c389872b0dfe0654b4a86f31f862dec20d86070c1e54b434180c71e9612141288302832b1dac389872b0c0e1dac635924b06da0ecc16381c5037e0f0c389872b032a068e3078f4a83333c1c78086ad1ded06563b5885114c60724279924b18d60ecc07282cf07864954202836d057e) (ReplayFast.packedGroup 6 0x415a032c5090e024dfc57984e100c9070e0088771000a1c6c28487010276070c027806903722aac204802903e632540cc41b98e6a48240dc4149829234e20e1d5ff27d604f409d80110246011c9de829e8373056c9448066834707cc64b41958ca202fe0ca8ead0a120d2c05f871b0332068c39d87350e5606e404c92091f7d06e621d8f688347001428487010e3602fc0ca834b1d5a066455580072aa6419c5a881f3192a56a40d1874508761caa0d1c011032a1c04284871b1d5a554c05f834b000a0664555800720ce2d440f994f91ef20a5a0ccc0650245065605f80050e36004428487010ea21d1c39f85950b2e1cac9bf8aab23da05b62f18df1029300648b240bf800a1c6c6ed95ff20521d1c39f872b26fe1804717407f8916302a002c2f905f6001403f80110a121a0404b87e7009a3e8a05ecd451a0e339c7c68d4080ff0044284834b0ea2165c91e9029103234e2002c2fd05f601fc014800507aa4faa002c2fb00fe02f40e882810dd600440028f3d24a902f63758011000a3cf417d82f9017a37b46539149041a2bd205ec07f05f60bf40148751017a048c1ef40bd817a492c03f86eb0022001479e82fb050213cc8768651157e052205ed24b05f60bf403f80290dd600440028f3d05f21c6c18a83c32396441405e8751017e0a043288eb6817f14243808123194e14dc5428fc0817b0bec17c86eb0e36004428487011bda0aac653927880ff1bac00880051e7a02f4b15924b124a0bec17c816d017e19444c283b7078601fa0b6c751041a1dc205fc925017e02ec17c85091bb616d45578323062e10ec03f40bd85fa3abc60e82fd0dd61c6c2848701017a419a002c0110e8a05b49f5876d07aa00120b6c745002205b45fe829b079258aa0b6c7470a120f542984069a73a421c034416b87f240a20a4cf41227d04ce2cb81d0825743b47a084f3078644fa085d62b00510396072801d01dd039607280efa7d60742072c025002e14240328d84803b039420b801d0dfe03ba00ec0650876039400e8017021605c428a8025082e008c19781d112a20d0a072c41701ca0e3c0118225076645fa072c06502161c6c28a813b0a8a105c41384b907360bf40118335194e0892032c51502760bf400e80230e36039420b8413087a10ec032891312a204ac09383fd166a4dec60890ed071e0cd45f884c50fda558486290bf1e0a2a92095c0e5087601944a8841701df04ec17e80230e36073c9f0406581ca10f420b81270e0207440128b6100ca056a072d37b01c903ae31f847881cb009400b801d00461c6c8fa8d7d2a3e403426680e50e6e1cf43a0910319fe50d469482ab0fe5039600b91f50e0204ec38d85951d76039428a82fd0c2a0cd41d9834306520742072c51505fa45fc0ad861481bb1a0414f82ab012249fa06dc22f216d01fe4d9807f00fa01ec3df89a9227503368af809e813b4e4c1008aa8812b37146e38756811718b431b8a9c80d70afca35829680cb0ecc8fc8cfe804f0a4ca12400b8aaa4872003c76b004e001c388872b0c8e022ca3d876b0e221cac300806500d60254757809d0cea492c07781970016018437c876b0e221cac303860f01ba036c39a80cd073503763e98f110b92033460f40dba49603bc0cb81430a9e036c39b80cd1882058206dcac117ca29e45d4409d832e002c030806b0ed61c4439586070c763b62005c6ff0ed631ac388872b0c8e019403580951d5e283c3d2809d032e1804066860f0015033692586ff04d1027633a8eaf179616dc31081f90412004404e84ff232214e45e4409d8412098c0fc91e1041a00ac024800102c238943448a4107e102560358065032e1c4420c876b0e56191c14c80950c0e183c066809d0a1240a40288d84813b082414c81970a8e55dc04e8bcb141e468cabc9010819b492c03085551dae3c4427185c901de307c2a084b0813b027455e40958e221dac3958601012902765e5845b17990256635829900d6065c3b587110e56492c37f860f001602542aa87d304d10256635806b032e1dac388872b0c1e002c92586470dfe025450780dc812b4fdc04e406ba4961c4420c876b0e56191c37f81271b962384284841b0c1e1804095806b0532025455e8b9712c62f341a68ba72106013c90b8bc92c22058204ac299032e01842aa8b8901d6137c7a7406b8c0203340934065832e492c38884190ed61cac32386ff01620194035812711c2183c30080950aaa0a64066cbf7026502561928c6a80d7492c3b587110e56191c0328197016201840358ed71b160252035c5550a9e0a647578be880cb02c40cb93d9231601ac98a91f504ba1344a2280b700324e4c5f4855f0446153c032822d2001022e003876b0e221cac323802724961bf432a80b1012a022c9ec918b00d64c548fa825d288a02dc00c855f0446019411690011ffa10847ff408b8dfa02543b587110e56191c058924b08321bfc066860101b614242a2808b11c204ac07280610266013c0238bf7242e52ec2798c611a0628e42aa8f4e8267372c20d85090246007407e89230d320f748818e8119fd039652982f301c904ae39a89231115039673b921481171dac388872b0c1e191c63593f7205246fc75784e307ce002c04540db819a1bf404a876b0e221cac32380b118d6492c09380db00c23b5c76183b30786206c2a78ee1187e))))) (q (q (q (ReplayFast.packedGroup 6 0x47c00e8701009625ec53581a480970074025860b185d012e0028c8f037e1424008804b22de047c00280dd017600a49db80e506924e840e9809924da0192072c5090022012c8b7811f000a037405d8029276e007407d91b1050e039207dc5090022012c8b7811f000a037405d8029038a4edc00e91db238203961278d688177142405d892503924c1c4cb87172d29037628493b7023e0044025916f0b2e001406e81c508ae0394b17801f1a9e0e340e491751c7d039628483d5276d037659783d5003d02f638683ae815f001428487350dbe1cdc90480671a9e0e6461b85450392518203fc01d000a1424380800700fe1cdc39d86eb073222e41ee806680ff57fc2cb8ead000a142438983d5023e001c008804b22de007438080450ed258ac085801f12f607cc64a81a480970614a0f404580223cf400e8f6880430cfc89f401d882e00841f38045003a5284297401d808a364c002945b003a012c8df8a3d0c8243ea025c04b003a01146c980af00fe28f2057c0211b260614286407f800a1c1c3208d93219d01969c2829e80970084022801d1b2610041fc812301f60d248768a3c803b00840258401003a001428487011d5e163c3b68f7b00ca048c717853f124501960e4804b808a364c002804b00ca03dc057807e80cb0114a508064815f54b4700404b80965284025804500cb00841f3852e809701146c980050a12012c60391e7154231641799215021a044c2768b188097012c05780650e0e2a5c6278d3d05e618a4a09810d022613b458a40658e0e0192057d203186629fc1bd810d022613b457f40658cee54c42ab819b1ca5012e0cb8299015e1c945ee40458042001400380398e2610ec19c8730804340a401095ff11c10086aff93eb03a200846c9841720524fac00382e50c964bb480540218022376c3a88d9320522cd414f401f80525894ae1401d800a1cdc6c987350e7e376caef80670732001c20b843d238d0016284871b000a02fc00e801f1b2600841fc80390dce1cd46f191b700ce105c39a871b24e201142a28331099a06f447094210b690116028813b239606e201cc01d0e02001400f80210e3614246c140219bb640a4aff873f26fe105c717401f8e02142438d8005003a007c05f80211532193c12e8772804344146f8401f8a120014380801f23e2007401085951dda0074010859711c240a2010c01f0e021c6c00e850923c2564c106401f8e7e1cd400e85090832106c9048cff003e14dc12e815b1bae369200fccff0a12007439f95930e7a0044204801f1eda48ec14d8de702b5007e284801d0e7e564c2048cff0e6a482400f94610a121b9c002871b1bc6151409d92df0371007e284801d0e7e564c39e89131d5e415c0cc82bb0582422a00ec0050e3614243808045003a007c03c802102de1bca00ec04500720194aff83f90a1245b400e811f009602fc38d8701005202f497a926306861cf464f815a817b00e403295ff009602fc21d843d06863be2032c039003a1424032853106960662032c039003a364c002871b0022142438087510e7e16249bf814905fe105c1f085e2803b364c002871b002214243808ead02d640a475484ed0ea21cfc200801d0ee2380c0b6404b8072364c002871b00221424380804500964dfc0328ead02d613b43a8816c80cb012c01c8005008a4dfc0108e2f050207c405f81c525da192c6c980bc809700e46c980050e360044284873d0e761b9c39a873f0ee2378c298834b2bbe0664033811f1c9e0e441c784f12d2a4bb40dc4045882e00e605f80050a121c040328eaf008a065402580dd283a14dc3a8873f002200e430a8abf02563ada06ec045017e0014284870123160374746861481bb01140ca804b231602fc008800500ca3abc38d85090e0203742ca86810fce1dc4072815b22fe512a072c0110d021dc438d8e8d075a3b3ca2540dda1da13cc55f8f4102563eda025c0650a12012c3a885328097019481480651d5e04cc0088771008a001405f871b0a121c0406e829f273a012c0e1873b23e2512c2048bb301c9070e5c3875681bb004438080dd273a1e240e187cd0ead070e022804b000a019475785090e021cec8f884090132074206ec065002206540228eaf017e1c043508c970dce1cd40b792c70c3e35a49048d7b0955011605f864f00ca3abc002871b0022142438080dd0b2a1a044a0804526fe3cf42f181f303e20a5c64a81d1077a0ee410d404580ca02fc54c804481bb019405f8a99008a0372034d0ed1e81011600885090e7a1cfc3b98537008a01a206ec065000a1c6c00885090e024dfc80a95830a6e1d446f5816c817b43b434b8d4d109d019638d8005017e0194335873d0d023ed43a887011bd656a41da92bf21da3d0494580bc80cb02fc002871b0022142438081c300ca006400d8047192e3e8c0b795af0bc618549c3833521220d0a032c0050e36142438081cb26fe073c03292630c2a178a032c1cf000a072c0e1801100d2019438d833503c600149bf85e30836142438091ed00221dc4014811f01f64fac05f80dd084602c4a0090ed15ea0d246788cd32b9d037627980b5193a03720f1c1c3000a072c9bf81cf0bc220820e7c00503961c6c3808dea8397004403480bf1d1901960088771000a142455783d50b361334664840900ca1cd48818cff11920a5c1609461037a) (q (ReplayFast.packedGroup 6 0x1be4a11400b8016002403b8075012e24ec05e806e812f01cc03b8075012e38ec3ed87d5115a4c7c74f91791361025e06e807300ea26644e2866d02d501be00480dd00e601d449391791255002e048800901de0d9c005809700de02ec4f88587090653e205dc00900ee01d43368e9f0d1222dc94687df117a38ec498893680df039433680bb00de24b2072c93b13ae38ec718907280df01dc03a8e3b0fb61f7c456806e812f002c06e89c5136e037400480910176282c4df400b81ba01dc03a800b138a19b474f88ad081e257a005c51101ca002c2cd80910b16002407783670d0253e4004807700ea03ec4578e9e801702442c5800901de0d9c34094f92a6a15fc00580e5012e03ee49d89f11c761f543ef87dd230622544198761100a16fa072c0750d821b1c93a8009127638ec3ef80e48017002403b800b0eba296449d92471c75002e2c5857f2a6a024400480ef06ce1a04a7c8097127627c471d87df112a03ec4e4800b123503ee00e89df0df6039639c867513e9025e23280910b16002407783670d0253e403b80750cda3a7ca5788a306e605a404b916711c9025e04b86810b162054aca84031b023f92056c2532b35002604880dd01ca0022052c11700750026004809f001201cc05280a71286358c49e40a5801225144cc807300ea0292053d6c900e201d43fd83c4814b257c0ff923080df19a436187388013047c07d811b0af601c403b80751f3601bc0048fa9184e063a004c077023601c407d8009014e3eba004c11f021601bc07d811b0af601dc0388c791f5201dc038857b036a3e0403a8f9b05aa0294056807700e217d430d80091f2d029e053812a823f042c03780fb023601c403b80751f3603142bd80c302a1046e037810b023e031406184cb073a046c0a4411f80de042c07d811f17fe059415e920a82cb030489a414981f62ffc03880751b4e01bc08586ff029221dc1cc81b721161c548bb414981f6029c0b2411f80de042c79081491d0e046e08d80a701f601cc038811e8293029c037810b1e4203ec0398071217206b408fc11f1f1d029e0d9810b2d2501be07d810b02924824157806f00ee01c403a89a51f3615ec12a825302be029c990926b1f523ebc8da812a8293042c905814882cb01c403a8f9f1f3a1d7c7cc4149a76203ec03880770af601d47cd83571f52057c085807100ee01d47cd93e30b6a3ebc095c75f1f59042e07d810b276201fc03781670af601cc03a80711f0e0954129814900de31a40b3857b090653fcb33812a8293163463486ff055e118c232807f025606cc2b583d30e2649749d28d7d082e1732095c58d06de059c63481650b021174378829f25c64eb2085c07f22ce042c039807513ea26c46448160821701dc03a8e5881f704ac04c807300ee01d407d89e3021627c207dc07701f6273c9ad89d68257061c2c6812b02de1634049809900e601dc03a814902da05c40ca907520c641bc1608e871c1a030c273419580e601dc03a84db133e45e440e88ad1d3e275a0b8c09902e2136c1bb899e82e30dbc37f807300ee01d483a9063051209fc6128fc320ca41fc355906b0e5241f20b7cc45262105b60398075136e266433b816b9516257a0a4c58d00de235c5bd83e50b36007c28b958f029226dc05d89c4829301dc03a814913ae261c3868379295d052683980bb10a652fc4ca412b8b1a061c049809900ee01d44df89d30cee04ac0a488d707ca27c42bb86891d3e563c456898f11f653d20a4c9bf00e601dc03a820f22f220744568e9f13e104ae4df806f00e601dc6fe85850b06146428b859b003e478c107410b9d3e22d443e8e3300fe00ea07dc0fb017627a207dc07300ee3a5443d885520e50396072836f021603ea08dd4ef2a0e4622085c07700e201d439b87351bfe046c6d3810b1b5d046e6ff8d110e6a1cdc04c8dab014e098403380c51c250396038807501ca37fc9a1933f1b4d039606e848301ca046a08fcf890ebe3e4208dc94d0ed21bfca1281890af6368490540e589061da407281c70b2613ac5038c0909fa09d437f807300e201d44a6942503123e1c486868d1f210396072895f090224f44a6812b029225a2072c0fb06d2047c08d811701ca26742a78e8f0636269a08dc36900e201d40a489b9128e046c4d1414986d2164c1b88eac82571bec091c07100ea0f1433c9192823f01c403a890f1206242c08dc967103a13541e2410baa0e117a07dc483129903be0b88dfe81cb3a9c4b340dd800e024205ec9dd103902ee03b807100ea3a0c74d8e9e812325fc37e807700ea396450040878c6642d203cc7010aa639d200ac04b015e1c849048005003a012c05787211d5e02f400a85af19de00445fb808700f21c8c8a7824d01224fac24d80f713560d0493091291e5a10bc8934015a7d6012c757801d0a1200546ec80ba817b001406e80af0d0200442c787010956170c07b80bc81bb1cdc91640bd8b1e02bc34084ab00961c845fb8eaf27d60074002850914363deca3394ed0e764c1c05780870d02007400285090e02046c00f839913560fcc38b91e1034502be057801d1ece012c07740bb884e1512057ceaf03a2012ea0f80dd003a4c5403f800500960d0407b839913563cb489480af08f22a9c52b8433085e02f2057c3991356323c78b404b8a124edc1ea800501ba02ec28493b7015e) (ReplayFast.packedGroup 6 0x2cca5240ef83fa001c0bb81111f8a235432082070bca19e46438b7f000a0bd407741fd800e05dc7e288d503e717945f941e3817a22320dbc655152106a60898117160505de0d48c8b02ee0dac5898bf9148e025c08993551012203441c8d010d0234dc69d86371ca906a60bb81111a762fe43368689035105de5c18679148e1eac9108bf90222465c61e8c0b0ef2322a088c111000e047669b865517f10446a508c470c822fcc587837b02262a42070c203097d021e10087b6810719bc0bb407981e20442028c05103c6110c0f180510882020c03c86ff010e105c0f14087aac23ac473186ad1d49020e028874b0e9e021c1048043041a079c041408781c21474043805100f21d3c37f874b1c3a1fb4235829e81c3014496f874b00f21d3c08e829f010e1bfc0db408780a2038403c874d0e9e1d2c04381e30c82179c235961f20ee12bc2258eaa83c751ec028408783c601440438acd03e65112043c05126c601e43a7874b010e0f4414f8297099e0b0c71441f380a2110456641e38d0a166c32085da823b11ac0284095884202c2028c11d012a01440f981e30dfe08fc119919b1c7107ce03c8095023a1bfc71381fd2336398a0f1cd871ad607f43568d910c0e365208ec09500f21bfc325956103e6364204ac0790dfe0474325956125ea3644731809500f21d3c3a581e5042504760f1811d00a2183c30d8ea50d5a3ac20f1c11d00f2183c731411d80f204740288e5b0d52186c733411d847e014435a8d8680a3014420b811c80a3078c028411dabca0142073c3a3005d014602880e70dfe2362073cd911d56105c3a6874f0e861d2c05880e7023a013c28e8d7880a3014403c88ab1b22398c04ac2391c410146028809483fb01e411b82351ae902560fe95e7012907f604a80790e9a1d3c3a1874b087e3644731821503fa35e210ac095087e511a109c2ab041107ce0f98e6283fb37e40f940958dea02c40f18d9101ce02520f9c2331c71078e37f8abe823b1c0421c8c4880a3014403c874f0e021d2c1049105041a103424d806481cf10cc2148e92812b3a442158eaa80f301e436a86dd023a02549c083b700f1025608e80790dba07f408e8701063a04ec04a8e1108ba52c204ac1f30dfe07e4328811d0e9e01e418e80e703c607cc3048e7d027604f404a822105721bfc380874b05d61dc4936961523f20ffc8768e750d1234b204ac1f30c42078c08e82210572084c16686ff042e0c7409e813b012e065c10a8203006a246404a90ed07fe194210bc11d00f21b740fe4215812e141c7e241fd87860edc82441f380f20f0c0f186ff1cf2105c55f411d83c6105c37f8651157e441a03cc11d03e607f43a5874f271e1bfc19d81e30db21b5436b86db0576375410885ff2b9629742a28079027d04760f98fb303c61bfc19d8e6b0e9a1b643a786d70e861d2c07b89ab023a0afc9f195ca83fb4e3c37f833b041238445bc956324ee0de473541f38daa1b7437f937d05760ae43ad41e38dfe192c0f140878e0215240438a2a812b1d343a787430e021d2c9c981270129078e37f956103c61bfc34b8d4d1d61078e32086971d621a3432086971d6252840e9c6891a8d06de3f68dba80eb152c03a416f8b2605ba03ac59d00e902c60db80b10caa10745db41cf8e1649a2065c7370196027a0b7c73702dd072e03b81608387175c14141b7800e06da0dcd63b053106de476847b17a906d637e953e8353367c0028245151a463a0d2c5e50cf22dda0d1c6770cea33d2092c2090249066e9f68892832b2b9424a8298831f2aac256418b8a9a3abca8c41878e3a2bea082c1a90209060612593a282f323ec3c1893082e34f144ae416f86d253e20b6ccad0caa2eea0b5d2150da23a2a0b4c6891a3105966138cae82a31c048f0851f245614d2004c009079904160049212820700249724079820604146f984170a821bfc566807882932bc4107412b97ee0662091d137044901aea31806a823f2b1c1f591688237153c25f410b8d62319207dc84b000e0ce2077cd17161e046449c40e59a6613f469740dd85ae0b745aa40cb86d2253205ec11718e902ee33c96ca814f19d40c5409788ee2a82048c6fb0e7101de316968280eb032c139888d1cfd01ce5f18acb010a2cc2005c3b303a10026004870500123cfc46a85e5001501c609387012a75002e4fa800900ee01d47208fc4801303740048091121e002c089895e80170024039807103020374048895f0fba0374005809104b22512048c00b014e24f40538009001601cc0388903022605e43ee883327b90116920838080130024490800901ba24ac37e800b0246247a005c0970016024406e807300ee011405d89bf13c602f401d80e50fb21f5440992270ae215cc4b7859b0d921b4438980050a8a263c097831281cb38ec02240bd93c601cc03b80711c6621fc3ef8e5d053102ee0488769001601cc03b8075017622d443e80bd01ca19b436240e5801601dc03a949913c902ee0488769001601dc03a80bb1d3e02f6039807713d238cc2b889df0b36001435140bb80ee01d49138e9f069e27d2022c097001201dc03a8935008a21ec4568e9f1275011604887690016002449980ef00e601dc719892f0b1e011204bc009017624ec004800b012e24ca05dc07300ee38ec3ea92271d2a1f7c005806f13c9025e03b935a80df))) (q (ReplayFast.packedGroup 6 0x1c0418009177a02c453280e11966155405380bf02d9029e00480b10106029c65b8631177a00c42cb95ff0096039475640e181c2020c0538cb7001202c43188bbd006257fc0258eaf01cb0f9c5aa810d282232d2070c083001202c45328bbd02da153c05fc0e11969029e0418cb50012020c5de89bd016200c45328203023605b4aff8a5507ce042a004c08301ae001c0048417196d002606b8083000e32d405386370cea26ec385868d149609947c58b5525ce02fc0d5816d01ca328c1f78f6b20da226425a84dd09b622f48c2800881cb00c406b8083000e32d45258b550baa18dc33a86f923ca4452053c0e50062029c06b8007010632d431b80f11971029e06b8007010632d431b80d7000e020c65a80a71966328c26d803101ca01fc0b683ef01bb055c65c40a781ae001c041803101ca01fc0b68c21196a1c4c27e948501ba32dc3108ca30d1a0fbc05340e581ae001c0418b551842121c5de4083810603945f9408381ca19d416e863702ba24c445e88c7113220d41c08bab010600c40b0809f01e24b3c025813517b1020e02880e5029a2e7416e80d70cea057449888c7106a0e045d588bb230622f494680310ed232c45ec817702c2175c0418d6717ea13f405841778cea03940ae8931117a48dc593415d81ca18ea0a6c67501ca18ec098413587de2f92098c17929e9047633a81b481df18dc07782dd26a5043e1798379100d04162aa80b081cb195410040dd81321a0460484eb08c1036616e95f481af05dc08e40c989b202c2018c031036e065a059c3ed016100c601880b1019202cc6c990ec816702cc06b814d019102ce05980c90e0a2f942a8904681af528406440b3819202cc5de8aed0226378465a40c98166035c65a810f0166035c5de811301b22d5401880b10192041427e8cb7040a3dc206bc0d701ca03740988b9c81bb039433a803101b202c4064810509fa02cc38a94851fa6037431083ab105a226492885ed12022132072c03101b2041405880c90b6e03944a840d7821e00c405880c9020a13f4ae6837901ad039631080e5146e2dfa098c10f0226036459d867d040a486a087c0d9020a2ac401880b1019213f458880b315da2b0c3468659161d036601880b10192041427e80b301b22c3c5768b110cea1be4385868d021e2b741bb9268821f041406c80b3019200c405884fd16221a3458786f90cea2bb43b4811115fa38f445e893081b302cc0648031016213f406c8bbd17ea1c2c34694a90bb20dcc1bc8bab173a0d9c38a872f079e04d206cc0b3019200c405887690b6e043c07280d9196a468433b8c87022233ea06cc10f02261bf40c995cd1dce311c06c8c86821f19d40648713290a18847b141058166291c5898cbb17f2044cae68ee7189a322c69b81050cea03665a480d91d71041669b810517f22c4c01880b11706364c66e8d1a820b2fe40598cbb1626044c7738c8b2b9a31345238d01107219dc41a8b491d721fd41b98d49170500c606480b30062043c00a803102ba34dc08280b3197604c40898d7f1705057608281310e0a1564a508193231a48bc46a88dd24a21f1c7d3415986661f3a098c10f0262043475780c8826300c45fc87050ab248bc46e87c72b7d043e0828031016604c40878bbd17f21c142ac922f11aa237487c950b0fae1f1c0be814b034203cc6ae815c821f04140988031083e043c0ac8d1b017a1f0cadf41698cda05aa087c10501661c142ac8e891316235446d88df106a43b408786390bd23d740b68c7f16e61a041b383ab1a3205a4166833c821f15640878104829b55b468b410f8c821c7c68b410580622b0c5898559020a06a4a738b02820b03240188b130e0a156491788d524a22b0c75793eb17ee04340cc895b15a100c6059810f15da04140188b0e821f03240a6858f0ed205ec08780fa82f70324757814d824e041408980c90ed2107c05980610256153c0b6865327ba0b743218c7f105a09e49288cf3061604440ff8b72825751ec76b4105819202cca3a8339019201844a8862101662ef456193dd05ba20bc13c87c517b216440828eaf021f04ac6ed410597ca04c42a7814c81af52a45fa40c98166032406b8bbc819304140648bab18da07cc41641058192041456e91c5161d041632a8c8706ee32ac54840c982f6081c0648299016632cc6978a5106f903260fe82070166084c06480d78caa32d2064c2f30dfa1c3405983792b9a538405d89ff036a23041888807021e20bc418882b0cd619d42cf81f91026460c64d94f50d221a9c3528105019208bc06b808116fe0d9c14e829f04a60bb2109c0b3177a10745f9420782f602cc5ce8c2127ba20b40778c4683fb02cc576817b15a22b0c1bc837d161d05ee0bd8ac30caa2c3a0bdc0b303fa05ec37e820716aa084c1b98cb90dfa02cc336868924d21b2c8f4800502d9084e17c80b3149232e4122846d1969081e0bd81fd040e19545bf42078dfa0be41008675069e01bc5a488a30fbe0dcc9d68a49029e09141938d991525080637e8d351f4a4f7a0bdc0b3177a05dc5fc81fd164e0584336817b0df602fc5f241fd816607f45de80bb0df22fca0fec6550cf21bf4449882d0fea064e0598cb482ef3f1446a86f70bca3e9469a411180a2064a077c203178d02ce00381770222190407782f9071255241b294ed0e36412419a9675000a) (q (ReplayFast.packedGroup 6 0xa0e01b87ec850300dc51841f5806e07d213fc0371a2509ee01b91e684f300dc33f4275806e3532139c0372bd509be01b8cf884db00dc61c4269806e2f8a133c0371951098601b8d0684bf00dc55a4259806e2ed212bc0371749094601b8bee849f00dc621424d806e31f2125c037169d092601b8b30848f00dc5654243806e2782110c03702c2195402241d3806e409a0dac3572a09062e34681d2804b1cdc17c80be80470b5c16e8b5a802f16440c540138046005c012801282cb02e439b8164806f1904a5293ed06ea00dca508d2502c25284ab68a9e806f001400e8036835f0fec11041a5a652419a0b8c5952b7103d62bf800881cf2e341238c0281770fa4058407598ba584461c4045808a3244603809700ea02ec02282588177301c0228c912bd606ba03acb190226099a022c07504ae2c640228cc5012e409c1268c0680eb01146628009012e301c03a8b190176350422d824d1a4e57ac00e8005016231640b882508177025c60380751632044c00492bf0e6e011466290270176039447296631a1a489c62c9549000a352c0a7965f1a4d02ee5c88097180e01d458c8113055901d60228273013e350460380970012012c03a8d270782045c8288e46808b301c1d1802f008a02ec0738b1901ea2a0c4608c59000a349c08c902704bd03d605d800901ce2c6407a824f1a19039e02283a304d2164c073804b04c2349c0da8099034a173c3f2809707ce409c2524045992202ec0048045136a2c62022c04519220e8ca5a8243049101161d194b50dfa2d246488045074652d41258c91074652d4124cc531721011637e80bb00120e8c58c82491e12054c5c88739008a09b49b54267a04e4c62126c1132cc6574462c95dd02f902ee05d824c84bf1bf45a495d106e605f40c1814f04de4eec5c840bb84be0de462c837304ae2c6460380bb1a4e409c8d386e1029e4eec3f640bb84be0de462c92bf0746001405d8b9084bf4afc133424d9922301c12b824d1dcd095e12b8cc5257e097c13a94b5169109d612b8cc50e0609a212fd5eb180e095c662858d06de090c3818c9124de479a12bc1c904ea097c12b82599922301c81382592631095e34081c91a82254c12b8aa084bf144404b91e7180e012c693811704be059c74b848501c6335213ac275013e324213acb91180e091c6a5425984b22a82139c1c91989096608b804b1a4d090e121804b19b209a464891e71d69090e1348c9104b2090a134c259013e012c66c8267a04e2d2212cc3a3296a0964025809e84b30dcc1d194b506f2316417c93d1029e30040048d4104b2349c813827a84c309a438180090096349c3408099198a057c0b1814f13ee409c603826104ce195c9138c5906e638cc1b1844f04a640e2134c14f0e06002495f8d0d04d2012c693934b1a9509a68f38cc5257e5b2c5c841b59a1a479c662826918b206d460342698e06002417c93d106e6363c6a542618dfa239205dc0bb1989097e98c8c9084b316dc2cd8e7b1505095e2db81a913ee01d400481bf02ce038c0e280c70776118c64240759a4e116c03a8b1884a315548e140f58746158c0ba824919221a046a590270d1206d462c80151a4e0464370918f03f2091407a424fa57e11bc127882d26ca0e8c2b18175049232441b3837306f2316417c93bb06b6352c82891e7029e0914362424f88de479c449424d9632044c550424b874a479a124c009198a0ddc58c8153002a349c60381190c09090e1d28c06808b0114728422b813200443408065053e450c9bd8f828443100c5a840f586ce566c12440cd837e1cdc072836706b6033407a40e58d021644072421f9416002210dd133225a15a483442178dfa18920eec1dd1459085635694ce831f4a3444c85d707ea4b3a028c051031d084e0288268804f0144013420780a20f72100c0511bd50406028810083fb014491c41fb80a2130a0f9c05115b506de02893a8835701448f641a980a20e5a0d2c0512375064e0288336831701446cd418780a218520bdc05116f905e60288e6c82ef0144aa9415d80a253ea0a6c051209904d6028942482370144a34410b80a2248a07bc0511ce103ae0288ba281cb01448fd40e180a24b2a06ec0510b8d035e0288756817f014437940a780a21bb451f40198032006c2f140838d5a3ce203fc58b001100de07b80b100fe00dc04194a10a9a1c140538ffb2b69029ea50854d1d122354ad280bd0349020e03f94a10e3a02c404185590316294c08680eb06f5020e041803700fe3a2446a8f130dee2d0444940838162528401b80830012546405382ef1709029e74488dd1122470a041c03729423d94a8c8450806f00dca50871d2a322afc3288186806f072402886410eda0dac03f808321da1a040889079001224740fd837b11aa044c96180370519020e32094a115a62c5c17981fb11aa234c8c190ed00a24b0c382876d06d61bdc340811120f22b7c004894921e20dfc17b865d0acd01fe38e86510162191438e833f032e51ec3d440318e2a1cb2004c051001202c405f8083196a035c03f816d07da03740538c210e1a00c426c84df194632cc3b48cb118ca0dfc6ce8cb880ff02fc0418cb5001202c431a807e81bb02fc0418cb5001202c431a807f02da0fb406e407f817e020c06b80310b2e01fcaff8ead177a2d541f38256817f001c06b40a781ae) (ReplayFast.packedGroup 6 0x964124834505a90236167829880f755843258079867e0492028c2992902094201bc25706f211f200dc01b005e072404f801b844200dc00d81c900f206d40b3815f029e01140288fcb073e49dc99282c521160c8c00a85d70cde098c1a2868900f609b4098826680f71a242298445272e447488090e70b4a168c0b6824305c23a12028c03700f20d5400d81c9036a059c0af8737165e0e4c38d807b0b26072434080992116014481c8fb3007d01ee03c8373006e059c6c7801b03920114337807906e61be403a40798036072400a807914920914163804480f300dc0b3801b0392011417c81c300f214040b6811d049d01e602280790f0e088203cc1c3006e0d6417c82f102ce053c02286f9244208842eb8305256607e464a88b304d900de00d81c90e6e01141b4803706be4eec1ae824503860bc4180822103a6175c33288b1244201e400a81c1027e164c094819d0512035c2e58b7480f3164c04994fc806f006c01b8079008a08842eb81d300f60a7c0e1824512c2199203cc1bd03922cbc2c983690126355c03c81c713aa133466d407b803607240e98373165e007c0e18419019900de00d81c9002a00da03cc2f906a649dc14a4037806e006c2c98737008a0da403c8681013203740ce81d7134a04341f389eb089e0a7c12282211c6a22c444d8865259e430caf0407986e6006c0e480450df209ec03c8297003609ec0e480450df20fbc03a40798036072404b827b06e600dc022807905f20d8412282210bae199445888b7116a226c432883510ae4b3c03d90c304de05b4229847f0d6a0ea203dc1c3022e0e9c0b640798036072403d807906d227543728301027e151203dc1c1003501e600d81c10a2600dc378801b03922cbc03c807b06d2074c1b0825504a60dcc0638093011a007c28792c503c2070c05180cd852609d40e740a3814610540fa40c78b2607240ce81c726ea0484775841303ea028e1a1821a80f70f8c18d40798de20d84129859306d21a0404c83d901462d140eb40378036164c01b82e7001100de00d81c9165e01e40e3803680f3164c1b4835f06ba094c3788e6505fe002201bc01b006e0bfc92f8078806f039400dc369006e006c34081a90ede0f2414d80c6803700dc176816701c600dc176816706d21dbc07b807b06be0d7414486f10602067418480092cce006c025812880f7011413f803705da059c39b837300f20d4c13481b100f609349d882e280f70884227959105261c640db93b108d101e6176816706d247fc378952d061100de03c8369006e1a040d4876f07920a6c0d7403780f201141108689006e3484130403784421a2402285d70df20da42ce9611009609bc2808037048a2f1443080d504d900de2ce835f23fe0dcc17882f90eca1c3401b4079808a18dc03c80f1044101e60a7807905520114025826100760a8c1104079808a053c03d8221019a18dc03c40cd8442167401b96112cd623dc9bb804b259a09ba03dc04500f6033437c95d8819b01ec0a781bf044101ee02582f902c6053c03d804506d207140d4876f04420e2406682c300f1071617c859d04de4b3443d887d115a23f411086891b3241843b341bf88a63a54b2f804b0075038e07181c505ce0bdc00441af8b3202640df81a90d020da40ce80e3038a0f241dd8613145e01941ae84e51bd20c040d789ea818f06fc0b380e3038a184c06383030499073e37e81ce85ef0bdc17e83d2849b059c176831081cb064c39b809906de16643408167033a172c06e80091dd64fca007c00f0c96558412680e504ea1a5c759400f808a09ec126829306c6003c0e1424d86c6011414982831ee2292c1244085a4b2060c125808504990dae4668a7a86cb19540224363a856072400381ba86af1be425942a9808a080c0e182828503092414082a8869f1884ab094850e2a18b431b8c54869b1c6c01242c98386091c0e982c900e61ce43ef8183021a3abc0dd42c9869211f42c89025069211f42c8876d03a613ac3d5873910ca1f7c1a686a3215e1c64164434d812e091c12881bb06661494494817d09fe053c0044349838609240e996ca868f0b9c07a4063883e018a058c43701610d0621280b080bf017c058433d886202c219dc42901610cde21680b080c3018405843338a9e02c2198c4df01610cbe21780b0865310cc05843278c8602c2192c5630b690c8e2b18e128637158c8db43138ac64622004c58100110c462c1800886131614004430388c6002217fc5ab00110bf62d8800885ef16cc00442ef8b5200220b3c16700110bb62c6800885d7162400442e78a2200220fec7350011038607081fc8333013c0cc42e5800e4a4a053c6e9014d040608084d6853f0da414f42e3a62216d20b8c1712b0d01f603e82e684d30d9c8ee4101858a04020e1c63b008a088495f81d305c609a44fe81c285c718ec022822103a64afc44389fd0d024214227852b10d6401c64942dfacd6095a153c5dd0e160a9c229850111624e5ca6c959085ab088412c880100890b3e26d826885973a648308350858f286411042c38c6a02c200cc019017d0b060ff8b4a857b14ac11042bb845a000a157c299041e2b9449f42a98492598c24642a38a02256214fc30122710a5e5a4816c80eb2d241334037806e01d2022c0370089049601b812480e700dc0394097806e025a149c0371815)))) (q (q (ReplayFast.packedGroup 6 0x31e007913d104a51ec799833b225e183c00184ef000a2cf2057c4a30269028e1998105007500c60188f3300c2001c00780311e66028c057800528ea238c09d8fbb1ef244f43239109028e4024b3e845d044a0aec85640af80623ccc82281452279029600381d0806339cc0528079000e003ca3d92df08d607447dd94d72a1e474c0d880310c8e0caa052d2df088e402482281432279028e03c80a3208a323c80481472279028e0038f791f76016c739812f0c1a58ac002967d0446000c051804d001e0014b3e87131aa205da051d109045a42b2050c2551491025e6d9937c810b001c0428097187e2fa405083732c160be40518a491a4a091433686892726463a051cbe916ee4e4c15640a1800e05b49b2882d1056460c6928fa50d820d4204bc00702da0b744828d248123003c003947503a102360078007043d0216003841d02d901fe32a939280fb19d41e3407b8cda349203cd475001d00562cd859d05da0052003c007001d01d6002967c80e3029414c4067801e001c65e8067041e4c641bb826b074a4012034c16727a1019e1b482f90df6019c44388e5242a22b48c186cf0d960b2c69f40678cda34fa028c36906b6091469f800f0c5a19b4343831f11624a3445388bd1eee313c925966f1979012e08b80bd1c9101160c281d08043019c2648cfe801f00840078365014500be059802e80731a540484037837a0c92017c2c31fed00b615581e51efd00961849667001100861b281c2803b0b9c177828701e9006e17382ef155d005e00b871b00221cdc9dd801b0276551c1738417004a08042f1401b8e360cd420b91b2802f1c6c584813d072a105c3fc400f8036003a00ac1670011003e1b2800f048e074c0028cd9119e23943ee9183002a0d8c164817d0b36053caa482df044100560028cd9048e074c46788910fba0a6400a82e7002e166c0dd805102fa17040a7808d00fe002200bc00504a2074c66c94811f71005614c81d3000a3364467889104a252048e1400f800a33641a4847c800b00e400e8abf0072001419f8039008a01d401c8015003a025c00b804b001e142490b902911ea01c200bc0150096003c4708eae802b00e400e80050ca201e2007c039001e0af4022400f87ce003c00e803927d65004034400f801e008400e803923aa0054017400f806e003c01080170d0212649f5802c802f00dc010801d002e4fac3f4402d807200740028273008a01ec01640178042003c24d8039006e0074002807d1d5e005c6e5833f17a6035203ec01d00421fa401bc00f004200e4022803700eb0f9c15e4037806e165400e93eb283a58f40c88de8806f142424c9216801f008400e84f30072001400780af00ea11f401b917d049101d601c93eb07ce3abc086807524320112007c021003a00e42798c2f0832003a03dc0970df2233c1408891040a0a6408285c080eb00e413d4021804200e400e8650804300e4002802080e73b5480b8329203501c62798069208a44f40a293151e65007600e8039000a105c03d404f865e3bda01cc04f007201cc0388f6680e700146ed874701f501c600287130072001c284859506960ce48fa815b11c605dc32686010c1e01c402582e9140500e6003800505ca1d1c01c8dda809f001c002833908e10016027858f000a001c0994005809e001439f871b0a1205440278595000a09e42cb92bf008a01d40a788cf00fa1f7404b817f02fa044c0394075809e16540028597014201d203ec597000a01f203ac04f0b2a001413c8597008a01d403ec24700fa097a03ac005050601d203ec20500f901d60278595000a09e42cb804505d61d5403a824900fb486c1ab810d018d01d613c92bf008a01f404282f906ba55248ff8373048a0cb403a408584b2025c08980852446552a03ec27902a63e1449f8072809f001475680cd1bb6001c0cc80df009e25d44a789c1165e244471b89ac809f037c75680cd1bb606640278007000a142403e80f109c207ac1ed85e305d2492434b818b03e242a411890d080fb037c00280e5165603340038bc101ba0b4c6ed96331d5a0664027850905d21eec03e80e281bb037c066800701ca2f040028b2b1bb61fd441887831d5a066404f8161175e037460784e101cd039606f8ead019a376c0cc8007021a0014072809f01ee0ba4924811d0412429a07bcead019a376c0cc800501ca027c06f8007021a03dc10483a10f6604769248b7904e20b0207bc509000a3ab40668ddb0332013c06f86fd000e043407184e10c9a364cb049249243633b45bc40e59d5a03346ed8199000e001407286e700fb1bbc270807d01ee0dc438d9485000a25343268d930d0503de3778369030a47fa072c005019a08246ed96330e363ab40278007021a142401280e30f662de40ff8ee72b55038e38d80e481bf14240668ddb1d5a013c06f85d301e2175c071816081e31c6c31089b30e561cec072c0bf07aa2ff2071c0df0d9e3ab408683071012227406f85d71bb60f9c00293ed221617ca06fc005019a001c6ed83e70cea1be40cd8c71105a4f745bc40dd819a376c284871b01ba393405f873b01bd03766ed819705323ab40cc871b0a124c5408287d3017e0bec2038f6881ab0a0c55f8651216103360028ead019a011428480d512ae0b5206ac10d0492092c1399318819b006c75681991bb5031e1f390288147) (q (ReplayFast.packedGroup 6 0x1c4c007410d8e22003a082c007198503ee003816c81ef001c5dc40f5800e3292079c00715dd03c6003839c81cf001c65e40dd800e0752068c00714d1033e0038a0c819b001c53340c7800e2f0a03ac007178101ce0038cc080c7191c007405d800e0ba202dc007163d01260038b58808f001c6334033801e00c46fc8f010fa23c9411d8f530e4e191c0668033001e191c97a8295008e59f4a7f81228067487c08540299ea63c3c11a8f24803300640148091001e001c38a94851ef100a601980292196006411b912080530064019805d00b600040188029009205e4775844c8093006400080910062017402d83150087113477581868053448411e8df9214100660078033000200c43238043012200646fc92f503de0c7418c8049214243d48898029006a292414a828d019e227a024c2b900ea0892014d11f028a40fa00cc00f000e00c404886470e4e017486590e9265a018c0248145000a40dca7f967d01f20c5c00c802880c714f46d886e28093003c0038031032e1c9c310805d02ee42341018a69000e432c174875900fa318c158404380660004024822f000e065c002856100863de48504049845e00cc330862122a6003c31086bd0c8e062a019c2330065010e00781270ed2164c2b085d1217605142a09030806700140198043047e08e421d90bc8067010c024800f01a200c411f8239217a423485b8647199600cc85d822721660c3418e9031028a069c09b8062809359f400040438ac20002015c00f0e4e1ca46dc817703d2031c5084001801e010c039864701ba039c0788fff0002404c01580f31daa4414263801104663fbc97a8c5f055500ae073802b26c63b52015c0e703ca3fbc07882331ffd00060788fff01ce03cc76a800103ca08cc7f740018086039c0798ed526f603c47ff80d1089e03741318031202e0834906802b0092403c000952711a21e643c78063046605147f7868b1f8d03ce021844300e503c6003800f01ce0374145828f1b9a3de44a6807c81cf3f840738fff001e001c02180730c8e001400594d50406062c80e40e7801e0b347f080dd008601cc3238239045a3b547f792f508d60a5206ec00705d23ffc1048fe1019b001c16e8b7880e7406c02180cd0b6e001c0398f791ffd033631b800f12a218b413b4073847e08ec76a93631fc1010e003804300e6406c8c58ed501ba033400281ed1fc208e47d98ffe81bb0014039901b0c1e3fbc021918b1daa0f54abb822f1fc1010e80b900f06763b548fa80dd1ffe01cc80d9017201e0cec76a84bd1fde010c1168fe081bb403c80b833b27b23b52039c00f000e18840398fff12a23de2039c23b1fc2188412e8072819b405c19d8dcf201d025e003924880fb001c04b4015802a01ec33a8015802a00ec003800f006231bc3b4816d05ba5ae43954045800e0ce200ac007002a002c0b686fd008a043c1bc953f03f240b433a867716ee33d46318084808b195461f4015800e00c42db800b03a2002400393dd02d90026003800f0e2a05b44168833113222448e785bf03fa0b9c176859b002a2abc0048317029e02fc6b185d30aea3202005c0e5032e002c03e854b22a2003c003807d006202440cb854b0016011480b8ea1022a033406e8abb178218dc8b587290c8e2f0c3468a4b07622c7c0a68bb881bb001c0cb854b0b6e0ddc2e0888d03a24ddc01b85e5175d03360cb854b019a065a01bc2f927a2053c98b81668017002c0038c350061002e003807d0b6e0374005803702ce390a01bc00700fa16dc0228197276200da06ec0dd001701f42db800b00610376003804500fa16dc0cb80e3006e0bb4173800917020da472140378b6e167401b80dc81c7001c9d840dd800e406482a81411fa23d42022c19700fa0114073810d01ba01843e440dd800e00c40228339061a01f41b980e7024e05d49c1810d082e414c07891ab01ba038c83d40f1800e10d40b640e7800e0dcc082854b02da52a420b8bea808b01f40cb80450a960396003816d01bf10745f44045800e043403e85b70122037c2ce91ab0b7605b444a883518da1fd45d48b25008a4eea071c1a101e605641fb40df832e024406e8127061a05d4086807d22a241ec2e0888f0f8a052c07983f70f9e4ba409c40dd80fa16dc02240c783e646941044045800e0112058c08721d608f411d8f0f269a13d2043c231045e08b47a9934d224101f614c80dd00fa065c03080c7001e0c9c16e80610ed219d435f88bf118e1fac4228835010e0e040588b25175204440b0811f02ad02c619980b30161031e0cb8be90666031a06ec00f00fa0244186876910a20d3c06e85930ba2166c16e80df0d1e300a06fc2dd0cea1d6206ec00f000e02140488127061a1da4428834f00fa0b7406e939318063ffc34694d52039037616e86750d7e0356ab488bc81732544007407d800e02440cb830d02da474405c81271576045403e8333202d01f600780070ed221445e18bc1069e01f205cc007012205b41868bc10cea164c0cb80b90666033603080c7a8f63d3a05cc00f000e1da442885d117860d3c8ce4091800e0ce4018c00f012202e401881970caa031a035c007043a01aa063c007006214b454e91090d1a53548a040b98c8e238a048c00f000e024405c8f33273a51d497f931523a502e60078007018e44f419d912f235e02e4061947503a9) (ReplayFast.packedGroup 6 0x12c2c9836f034a00740df80ad1cc9007637681130dd20dbc0258593004e0674043806303820c4c00e40278006012c1b786e9026e04740d2802701260a240fb80a68097018c0d7912b04560014031860f0c02012c1a6853b05ce028c030807f1eae1674038404b814644ac0d781b51fbe29b40dc814900c20ddc02580fa81033b5c148900080ff01840518ed680f30114001402b80fa01e4042802b00fe0eac41692512ad20c2ca3f407f83f20eac41a882d0e721f5caaa866b14c101e6093808504123f6401a83ab105a1f5c4319569030619acb048081011a24a4861833307ce1842011c023010a19e4ab496c8804701e401182ad032d008e052812700f203ec03f826303fe0c2c404889d010604d402e82091fb2008ca36809681070c2c405886901f60ccc494808c80ff029403f8061066604aa03fc135018e292c03a407980f22914015919680f301e403f819680f30b5c131805d13a24e4c04e86370342428c0318333010901ae1b580b30176546a02bc331019900ce44694b6805f19d4017403197160822016c46b25be05e2009c65501a1000e09187450e92000c0188013057e00cc016819b1aee17fa019c003033200cc307864c8067048c39d80130006043c05b811b05ce01e4018822709ae03ac0029167057e066470a93ed0f5648840ca859d0a2608a4062803f064a017488690f70385004e00181230e7601e40cc810f0c1e004c29e81c903f5004e00181990c1e004c09187450e761d240188033017e05da019d2f5058a0404190927101e20b9c03591ff0196551a018c00302461cec0cc80c1006200cc30781b102ed00ce06080030332183c11440318006048c39d8199021e04f4307815c8007020c00184430331000e04d817d033201e40018063016a00c401980b08007000c04d80c301821a7c0be80570d12058432a818a8137026c03c81428137026c06d8a0303f2232c04180b70332188406480f9153a03440cb868d042d03e603c800501ba03e474e803a81f300142a580fb01f2348a06ec2990a962fa2064c0db000a020c04d88cb22ce02dc0cc8621019203f413288931ec622345f58b6f032d03260cc862100f2124204dc0db14064dec46581230e8a1d2404d8079000a032413582b10a96068a064c0a50132019404780dc8137036c1048a028107020c04d80b1006201e4895409b81b6048c3a2939d0106026c12e8a608137082403c81230e8a06643a3827d006203249ce87e50372067c04d80952155020e8c5800501b62cf450140338332134c07f832f00660a9404140ff854a28d207cc0f927a603f62dc843f006103e67b788fe81b701e40d740bf80f2072205bc063024102c60588095065e3cba058d13106823cd2043c109020e02fa026c095065e3142019c031065e3c7a015c6fb0109007e80282ae80332e2400c8095065e3bf4791822d1e19006600080150a4200aa000c0050001002e18a818680030004018800b262a1f440dd80b1009a007c08f8db50c02042c3078561003200ac1b580331e023c3c1168f25027e021a058c01f0062002c0dd864d023d01360058001009a001408a812729fe164c66485d0809b001408a810d023e17d401893150fa215846da80db0c0e183c3a880b70ba200cc29d8f551e1e011409381ab056602c41868185062e3bc4b3f804c81b704542b0810d023e4c543e8860f005600cc7878f01045a3c9402e812706de04da05bcf4321c600ac119955f222d02c60ec81db1b723c02043d3150ac204a4b48802b02e20daa026cee90676414a019c33b1e8e42ea014c02901f500ae7a180db21c500a605980bb01e9007e0058001000a00c408e9315064e3d4c8b5833b1b6a456a00cc06101463d3a005c00500024b7c0588033000200640058f0f0e6e0d1401880291e4a08b4780804d1b7244149bd9329041200aca2f801f03b2079c7a18175031a3c6c0aa8ebe801700cc0008019010e018c0cd91b91eaa1584780818b0406002a043cf0f010e158478040b18066000400c80b70ac23c0405880630062158478094ff024e1f44058811d1e1e08b4792805d029a06bc0cd91b91eaa01741b787d1026e11a40c581451896442a05bc033000200c402292ed0226537c07c80fd02760cd2021c1bd006a4282019c00100664bb423580b702ca0014a6f967d01fe03f40c382248067000400c800500660744031810d057237e402182bf02721d143a4805d034e0a72021c1d100620c5403187d10085074615c967d0449001e0038b56801f07740074165800e05920d2c0070349008e003802282df05bc00740cb8196003a0e7c0071b590736003932c8393001c7dd41c5800e467a0e1c00709ed06fe15a800e837b001c511406d80da003a0ddc00718dd06d60038e42835f001c7bc41a7800e08420d0c00715ed066e0038fb28333238c0074191800e35ba0bfc00716a505f6003938e82f3001c8e941778656003a0b6c0071c31058e003903282bf001c631415b800e07320acc0071bb1055e4e3800e82a7001c5094151800e15ba0a7c0071b65051e0038b78828b001cad14143800e535a0a0d485001d04fe00394708277001c6134139801e001c2914137929a003a09ac4fd001d04ce0038e86826353e400741259812003a091d2ff001d0486412800e823f1cac007411d8e52003a08ac769001d044e38a800e821f))) (q (ReplayFast.packedGroup 6 0x1a0407b401f8cea175445e88bf1132229c10a89ee8027001433a80fb07621adc07b88bd0d024de2001c003032e004c01580050052009405c801f004d00ae00280032b16065c7fd96cb0caa28b2014c0030562065c01480d1091218dc79b4029800a000c087807905620094ac58197000a0b744aa88e51d6a19541b99227051a2a1c01b8141152d009e340809906de16640af819d038a0724071937b00ca023c56b400d80560292001c0050006003408b80fb0dfa0b7432a807b2bdd003600280e501720a642a5800102c21a2434b91710c5a0032012c0b90149007660194a900e9000e002800302c219b4000801d018e2fac16e8038803b000c0b0866d0c760074013836700f20be403b82dd0049009e001810f0282009401380050532152c06f40278006043c0a08299004a00740138029000a18dc5f440298df600a416d8eb4805318dc5d74027800a40840938001035e038c0c8801f1dba1dfa012c0050006043c0a0829901f6152c05280252042009c2b09613035e448a013c10f023e00b47ac40258c6e01d200ec0050006459c0128675003a03ecb658b24804b01d4595867905b2001403a91672bdd007631b80b9000a000c8b386750532152c3d58e8b00de179444d86cd0d9220d444688f70bda53440a3854b1d16140c3d587c507563ee40768b4902960b442d083790205000e05c800280370be40349229006d006617682f90e6e0b9c0b38309036e0092001c005000603ec00c854b02d605a433a81048033000c32a80e68013152c0049199017a166c17387c30d5e2aba001c0050172000c01d807901b219d403380a4802b2b14802921a800701e400193dd105e20cc3e288910296470c2de812f05ce166c5574003800a02e403c854b010a4f74416800324a217947d0830b03f2057c91f400f9cc202f4019400d98061074063400b822a0442004c54b03c616f2001c0090005001e08e800280030014001800f0016001c031947b0bea1014303860f0c0200640008015003a006c013805d237a07340cd92e3056e098c150952d001a3cec78c8c5103020c3418782131dc9003602c832f22ba452c87e915503be197c25d818100be0032013cf23065e445a00ed0e3065e3c3200dc001000e018ca3d800b001e101430382331e861ab47a440158002001c031947b001e10143078f4521ca00541199118802b000c003806328f6003c202860700024584005860f21ca0acc8ac8f4501a6015425b85f5059a01748de81cd03364b8c87f8263229a077ca9691570cbe0604006c38520950006001800700c651ec007860f0c0e00a4000801506823c9c7888f5b00ba46f415b82631e3a54b40ef8f4d001a00f468a40158002001c031800f28f6002c7a7806106d500060038063001602540008521002900663e987d1012a1f2a007c00b000e018ca3d8005001e1ba437587d30fa2025410387cb01563692007c00f00320014003806328f6049c03e80230036009c0cb400f805e0064002800700c651ec093807d0046006c554801d001d006e00c802f0b22006c340816d026100be00c80a48037000c0038063000a002ca3d811d014a049c03e802302220824554801d0035006600180190089006e02e81bd006a010c02790a28033000c0038063003200146da811d029a02bc6cb838b0b32002c20d8031134a19ac017801b03520be40708156803706b4003916700ba002c031947b06260d1c2a082ef003606f402195ef00ad00c6001859900320f54002800700c636d408e814d071651ec24780d70312000c20d860f023a053402e806327da00fc9778b890a82038417784a905e2151c01a905a8033000c003811d029a0174002800b00c651ec30780310031002e0028007001603a4044402985ba00a2005c4c100160134025400ba7da000c00392e100c6134ca3d8621001601ac104805321460cec77b406b8006002c00392e109a6188410480530006001c031947b0f7603a4260817310220474852909d015212646cb909f01ae0d1c2b4905d035a0624aa340538eb2051a005c00b0412000c003806325c2183ca3d81bd06662e22026c003000e018ca3d811d029a057c0fe820b220a50d2025c003000e018c8958591008a03a440884d328f604740a981510046049c0e781ad0036065c0428e77001e4eec14682f523d2285407780ce80834fccad0814c805f1d4c020819c803f15840af4007882e0014086811f022a44ac00381af014a08ac00f80a301c6072434e877e803f10141b58f31064e456a003c005082e001a005c2dd01f5001e086811f022a44ac005810d023e045402e947b003e02441988006803f007c017912106523c92017c32f066e3ca200fcf27223e0cf4891400b8006043408f8115082e029439d802f00160b9c04f9167003e16749f68331246900be086811f022a0294016805d04123ada013caa900390086199802e803b018476b8ecd066605fa00dc01b04120174307825a803700140018063023a007400d807d0c1e0214202833300c202040358f44803b00740a68681014a0044036401d8fa64d843d3401b803a012c7578063080a07040e3836f034a098c089801b0a8a1064300831b0c1e181c044834d004e04cc010813702f60a141448052804f018c202806100c617d4186802706663b2c00a8095009a060478640279ff2315c0c08f10803b) (q (ReplayFast.packedGroup 5 0x1601280048013000c00480251a7900260068013022e002403c400d8006002e0128a9c800f007c008812509d6002c00b81b30b5a08ac9588007008100160028d2280030094001800100e5000e00d800d004a0054001801300f2001400380fb01a2045c385800f029a058c07a868d02261bf408282a70031006e0038005001a03ec01280150006004c06881170e16003c0a686fd008e4d5491081630f55003e00280fb0e6e07f402381050a024d542ee877b1005000e0028025001a034407d801301e600542fa800300561884007854b01ce004400b816323d255a4367801c802f001c340812509d601b42c88159029e06cc714816502b5003e0028025001a17d4346812701f6004c07981190d2e408a006c013002a009408780790036003400b8007000a1c2c346800f0bb232040c98cf5000e047c3108677042d003e08b800f0a96019a007c68d017a20b447b92e706e60ddc007820f05f2014200bc0a5001b01e40068013002a009401185f5005652a41b9837715be0be4050801680470c342fa800300560d3c34b818b0046516c10b4023800e053422487e28037004c2fa868d011639dc10b400d800a0b740ba8085002604640064015800a00540118005002a02140098025156604640248097001900560098029004a1bf400a9197167d005601680270d1a0094009802f06e60ddc04b801b022e005200dc0030c42009400986fd208228b200ac0030c42004c01881ff2b56006c00a816f0cd6085a018d4c1061500be346870b025a1d8c16988f711f228b492888a7022e0c1c18586cf0476533a016c0270d1a00940098049028e034408b80030c42156a014c68d004a004c1798219130209040244027800a03ec34680250bea082491f805d05ba59b2003c0070005009632a8012803b1c2c452941a8027009400980011805004e002868d002618b416e8027053204542fa802522ce0074a49919706ee2e845958baf02220d9c014402b8c9a000a013c003000a459c2db8027004a004c3108007014a1c2c34689f3208223140fe8b2b029a2f72013c005004e000c012916716562fa40cb833300c6465c6014027800600140128013000e2fa40138197066603740318c0300220b7400e868d06ee2ebc088802985f2205c0e54027804a2e8400982dd120a0582012c41d0025008603180028027001403a801301f6000c33a80210166018c06380d513f1008603a86750006004c00f8063018e2dc499989f8803f000c000864c8027001403a8013018e065c07d800300c60082009c07505ae016c316801102c21a3438585d505ba0b5c02d82cd0026007c01288a50bf10096346818f26f2) (ReplayFast.packedGroup 1 0x7c0108003000a002c00186fb0012004c000811727be004c92888930616516c10181ff000e2e32004c0030012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39166 : (runProg 6 (evenMask 217) (s39166,get4 s39166 0) p39166).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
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
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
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
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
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
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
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
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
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
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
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
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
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
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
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
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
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
  have Z5985 := (m.poolC false [3, 23] [57] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6013 := (m.poolC false [3, 43] [57] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6037 := (m.poolC false [5, 12] [57] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6289 := (m.poolC false [12, 54] [57] 0 0 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h30 h46 h56 h63 h64 h76 h80 h84 h90 h99 h107 h108 h114 h117 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u35 := (R u99 Z1765 99)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s39166 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3534,(R Z7124 u108 108),(R u1 Z6 1)⟩,⟨(R u20 Z877 20),(R Z4715 u117 117),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1753,(R Z5401 u90 90),Z1753,Z1753⟩,⟨(R u99 Z2642 99),Z6276,(R u99 Z2642 99),(R u99 Z2642 99)⟩⟩,⟨⟨Z247,Z3750,(R Z7392 u108 108),Z247⟩,⟨Z1106,(R Z4854 u76 76),Z1106,Z1106⟩,⟨Z1947,(R Z5545 u114 114),Z1947,Z1947⟩,⟨(R u126 Z2818 126),Z6572,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u65 Z424 65),(R Z3976 u76 76),Z7677,(R u65 Z424 65)⟩,⟨(R u121 Z1280 121),Z5007,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u57 Z2089 57),Z5730,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6801,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4308 u90 90),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u63 Z1568 63),(R Z5288 u117 117),(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨Z2344,Z5998,Z2344,Z2344⟩,⟨Z3333,Z6911,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3596,(R Z7168 u108 108),(R u65 Z30 65)⟩,⟨Z958,(R Z4770 u76 76),Z958,Z958⟩,⟨Z1829,Z5435,Z1829,Z1829⟩,⟨Z2666,Z6394,Z2666,Z2666⟩⟩,⟨⟨Z297,Z3783,Z7517,Z297⟩,⟨Z1129,(R (R Z4892 u76 76) u114 114),Z1129,Z1129⟩,⟨Z1968,Z5598,Z1968,Z1968⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z6676 u108 108),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨Z484,(R Z4059 u90 90),Z7725,Z484⟩,⟨Z1378,(R Z5196 u90 90),Z1378,Z1378⟩,⟨Z2151,Z5772,Z2151,Z2151⟩,⟨(R (R Z3093 u28 28) u64 64),Z6830,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z716 7),Z4380,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1605 u127 127),(R (R Z5321 u90 90) u114 114),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u63 Z2411 63),Z6040,(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3384,(R Z6988 u108 108),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3641,(R Z7244 u108 108),(R u65 Z63 65)⟩,⟨(R (R u20 Z992 20) u28 28),(R (R Z4792 u76 76) u90 90),(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨(R u99 Z1851 99),(R Z5469 u117 117),(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨(R u56 (R u20 Z2684 20) 56),(R Z6456 u28 28),(R u56 (R u20 Z2684 20) 56),(R u56 (R u20 Z2684 20) 56)⟩⟩,⟨⟨(R u71 Z330 71),Z3829,(R Z7563 u108 108),(R u71 Z330 71)⟩,⟨(R u71 Z1169 71),(R Z4942 u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u99 (R u71 Z2010 71) 99),(R Z5638 u114 114),(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,⟨(R u57 Z2933 57),(R Z6727 u108 108),(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨Z548,Z4197,(R Z7762 u28 28),Z548⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5218 u117 117),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u107 (R u99 Z2233 99) 107),(R Z5841 u114 114),(R u107 (R u99 Z2233 99) 107),(R u107 (R u99 Z2233 99) 107)⟩,⟨(R u126 Z3199 126),Z6857,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u80 Z788 80),(R Z4448 u114 114),(R u80 Z788 80),(R u80 Z788 80)⟩,⟨(R u80 Z1646 80),(R (R Z5346 u90 90) u114 114),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R (R (R Z2480 u16 16) u46 46) u64 64),Z6124,(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R (R Z2480 u16 16) u46 46) u64 64)⟩,⟨Z3430,Z7042,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3707,Z7337,(R u20 Z161 20)⟩,⟨(R Z1075 u117 117),(R (R Z4822 u76 76) u117 117),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z1898,Z5510,Z1898,Z1898⟩,⟨Z2738,Z6524,Z2738,Z2738⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),Z3866,(R Z7596 u28 28),(R u80 (R u71 Z365 71) 80)⟩,⟨(R u56 Z1202 56),Z4974,(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨(R u56 Z2049 56),(R Z5683 u117 117),(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R u121 Z2955 121),Z6753,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z629,(R Z4267 u90 90),(R Z7814 u108 108),Z629⟩,⟨Z1498,Z5251,Z1498,Z1498⟩,⟨Z2268,Z5964,Z2268,Z2268⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z6885,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u1 Z828 1),Z4581,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u99 (R u65 Z1701 65) 99),(R (R Z5369 u90 90) u117 117),(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨(R u121 Z2548 121),(R Z6194 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3500,Z7090,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3568,(R Z7132 u28 28),(R u1 Z12 1)⟩,⟨(R (R (R Z912 u84 84) u90 90) u114 114),(R Z4736 u76 76),(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨(R Z1761 u114 114),(R (R Z5408 u90 90) u117 117),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨Z2646,Z6292,Z2646,Z2646⟩⟩,⟨⟨Z269,Z3757,(R Z7491 u28 28),Z269⟩,⟨Z1112,(R Z4863 u76 76),Z1112,Z1112⟩,⟨Z1952,(R Z5562 u117 117),Z1952,Z1952⟩,⟨(R u63 (R u56 Z2827 56) 63),Z6592,(R u63 (R u56 Z2827 56) 63),(R u63 (R u56 Z2827 56) 63)⟩⟩,⟨⟨(R u65 Z431 65),(R Z3992 u76 76),(R Z7692 u28 28),(R u65 Z431 65)⟩,⟨(R Z1312 u28 28),Z5016,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z5738 u114 114),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u57 Z3022 57),Z6807,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u80 Z681 80),Z4328,(R u80 Z681 80),(R u80 Z681 80)⟩,⟨Z1580,(R Z5294 u117 117),Z1580,Z1580⟩,⟨(R u126 Z2380 126),Z6012,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3341,Z6923,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z3613,Z7185,(R (R u65 Z34 65) u67 67)⟩,⟨(R (R Z968 u67 67) u84 84),(R Z4776 u76 76),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨Z1833,Z5443,Z1833,Z1833⟩,⟨(R u56 Z2671 56),Z6408,(R u56 Z2671 56),(R u56 Z2671 56)⟩⟩,⟨⟨(R u7 Z306 7),Z3789,Z7521,(R u7 Z306 7)⟩,⟨(R u7 Z1139 7),(R Z4921 u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1973,Z5606,Z1973,Z1973⟩,⟨(R u56 Z2884 56),(R Z6692 u108 108),(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z4068,(R (R Z7737 u28 28) u108 108),(R (R Z490 u76 76) u90 90)⟩,⟨Z1386,(R Z5201 u90 90),Z1386,Z1386⟩,⟨(R Z2161 u46 46),(R Z5779 u117 117),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3115,Z6837,Z3115,Z3115⟩⟩,⟨⟨(R u7 Z723 7),Z4392,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),(R Z5330 u90 90),(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨(R u107 Z2428 107),Z6060,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3390,Z7003,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3661,Z7262,(R u65 Z67 65)⟩,⟨Z1044,(R (R Z4797 u76 76) u90 90),Z1044,Z1044⟩,⟨Z1860,Z5483,Z1860,Z1860⟩,⟨(R (R Z2713 u114 114) u120 120),Z6476,(R (R Z2713 u114 114) u120 120),(R (R Z2713 u114 114) u120 120)⟩⟩,⟨⟨Z334,Z3833,(R Z7578 u28 28),Z334⟩,⟨(R u71 Z1175 71),(R (R Z4948 u90 90) u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u71 Z2018 71),Z5645,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2940 57),Z6735,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R (R Z567 u16 16) u28 28),Z4216,(R Z7768 u28 28),(R (R Z567 u16 16) u28 28)⟩,⟨Z1464,Z5227,Z1464,Z1464⟩,⟨Z2254,(R Z5855 u114 114),Z2254,Z2254⟩,⟨(R u126 Z3203 126),Z6862,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u80 Z800 80),(R Z4499 u117 117),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨(R u80 Z1652 80),(R Z5352 u90 90),(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R u80 Z2489 80),Z6136,(R u80 Z2489 80),(R u80 Z2489 80)⟩,⟨Z3439,(R Z7049 u108 108),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),Z3713,(R Z7354 u28 28),(R (R Z190 u67 67) u84 84)⟩,⟨Z1082,(R (R Z4832 u76 76) u114 114),Z1082,Z1082⟩,⟨(R Z1920 u117 117),Z5516,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R Z2744 u61 61),Z6532,(R Z2744 u61 61),(R Z2744 u61 61)⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),Z3875,(R Z7623 u108 108),(R u80 (R u71 Z369 71) 80)⟩,⟨(R (R Z1230 u84 84) u120 120),Z4980,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2061,(R (R Z5694 u114 114) u117 117),Z2061,Z2061⟩,⟨(R u121 Z2959 121),Z6759,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z644,(R Z4275 u90 90),(R Z7843 u108 108),Z644⟩,⟨(R u126 Z1536 126),Z5261,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2310,Z5976,Z2310,Z2310⟩,⟨(R u126 Z3302 126),Z6890,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u65 Z845 65),(R Z4635 u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1723,(R (R Z5376 u90 90) u114 114),Z1723,Z1723⟩,⟨Z2579,Z6216,Z2579,Z2579⟩,⟨Z3509,Z7098,Z3509,Z3509⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3574,(R Z7148 u108 108),(R u1 Z17 1)⟩,⟨(R (R (R Z916 u84 84) u90 90) u114 114),(R Z4741 u76 76),(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨(R u107 (R u99 Z1793 99) 107),Z5419,(R u107 (R u99 Z1793 99) 107),(R u107 (R u99 Z1793 99) 107)⟩,⟨(R u99 Z2651 99),(R Z6362 u28 28),(R u99 Z2651 99),(R u99 Z2651 99)⟩⟩,⟨⟨Z289,Z3762,Z7499,Z289⟩,⟨Z1119,(R (R Z4877 u76 76) u114 114),Z1119,Z1119⟩,⟨Z1957,(R Z5575 u114 114),Z1957,Z1957⟩,⟨(R u63 (R u56 Z2834 56) 63),(R Z6614 u108 108),(R u63 (R u56 Z2834 56) 63),(R u63 (R u56 Z2834 56) 63)⟩⟩,⟨⟨Z450,(R Z4008 u76 76),(R Z7696 u28 28),Z450⟩,⟨(R Z1363 u28 28),Z5031,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z5745,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u121 Z3046 121),(R Z6814 u108 108),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u80 Z689 80),Z4344,(R u80 Z689 80),(R u80 Z689 80)⟩,⟨Z1585,(R Z5301 u114 114),Z1585,Z1585⟩,⟨(R u126 Z2388 126),Z6022,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3355,Z6931,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3617,Z7210,(R u1 Z38 1)⟩,⟨(R u20 Z974 20),(R Z4782 u76 76),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1837,Z5456,Z1837,Z1837⟩,⟨(R u20 Z2676 20),Z6428,(R u20 Z2676 20),(R u20 Z2676 20)⟩⟩,⟨⟨(R u7 Z317 7),Z3805,(R Z7529 u28 28),(R u7 Z317 7)⟩,⟨(R u7 Z1146 7),Z4929,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1977,Z5615,Z1977,Z1977⟩,⟨(R u56 Z2891 56),Z6710,(R u56 Z2891 56),(R u56 Z2891 56)⟩⟩,⟨⟨Z514,Z4084,(R (R Z7744 u28 28) u108 108),Z514⟩,⟨Z1391,(R Z5206 u90 90),Z1391,Z1391⟩,⟨(R Z2183 u108 108),Z5818,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R Z3121 u108 108),(R Z6842 u28 28),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R Z4407 u117 117),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨Z1637,(R Z5335 u90 90),Z1637,Z1637⟩,⟨(R u107 Z2438 107),Z6084,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3415,(R Z7027 u108 108),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3670,(R Z7279 u108 108),(R u65 Z71 65)⟩,⟨Z1050,(R Z4805 u76 76),Z1050,Z1050⟩,⟨Z1876,(R Z5490 u117 117),Z1876,Z1876⟩,⟨(R (R (R Z2718 u84 84) u114 114) u120 120),Z6492,(R (R (R Z2718 u84 84) u114 114) u120 120),(R (R (R Z2718 u84 84) u114 114) u120 120)⟩⟩,⟨⟨(R u7 Z340 7),Z3854,Z7587,(R u7 Z340 7)⟩,⟨(R u56 Z1191 56),Z4958,(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R u71 Z2023 71),(R Z5657 u114 114),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z2947 57),Z6739,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z606,Z4235,(R Z7787 u108 108),Z606⟩,⟨(R (R Z1472 u30 30) u61 61),Z5235,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2258,Z5878,Z2258,Z2258⟩,⟨(R u126 Z3207 126),Z6875,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u80 (R Z807 u76 76) 80),Z4524,(R u80 (R Z807 u76 76) 80),(R u80 (R Z807 u76 76) 80)⟩,⟨(R u1 Z1677 1),(R (R Z5357 u90 90) u114 114),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R Z2501 u108 108),Z6162,(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3446,(R Z7058 u28 28),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3729,(R Z7366 u108 108),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1095,(R Z4839 u76 76),Z1095,Z1095⟩,⟨Z1925,Z5524,Z1925,Z1925⟩,⟨(R u62 Z2780 62),(R Z6548 u28 28),(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u1 Z392 1),Z3879,Z7632,(R u1 Z392 1)⟩,⟨Z1235,Z4986,Z1235,Z1235⟩,⟨Z2074,(R Z5703 u117 117),Z2074,Z2074⟩,⟨(R u121 Z2963 121),Z6774,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z650,(R Z4288 u90 90),(R Z7851 u108 108),Z650⟩,⟨(R Z1547 u90 90),Z5266,(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R (R Z2319 u46 46) u61 61),Z5984,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3317,Z6895,Z3317,Z3317⟩⟩,⟨⟨(R u65 Z853 65),(R Z4659 u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1732,(R Z5390 u90 90),Z1732,Z1732⟩,⟨Z2585,Z6240,Z2585,Z2585⟩,⟨Z3517,(R Z7103 u108 108),Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3591,Z7164,(R u65 Z22 65)⟩,⟨(R u20 Z926 20),(R (R Z4747 u76 76) u117 117),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R u107 (R u99 Z1805 99) 107),(R Z5425 u114 114),(R u107 (R u99 Z1805 99) 107),(R u107 (R u99 Z1805 99) 107)⟩,⟨Z2657,Z6380,Z2657,Z2657⟩⟩,⟨⟨Z293,Z3776,(R Z7512 u28 28),Z293⟩,⟨Z1125,(R Z4884 u76 76),Z1125,Z1125⟩,⟨Z1962,(R Z5592 u114 114),Z1962,Z1962⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),(R Z6660 u108 108),(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z459,(R (R Z4028 u76 76) u114 114),(R Z7708 u108 108),Z459⟩,⟨Z1372,(R Z5045 u114 114),Z1372,Z1372⟩,⟨(R u121 Z2128 121),(R Z5764 u117 117),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z3059 121),Z6821,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u80 Z693 80),Z4371,(R u80 Z693 80),(R u80 Z693 80)⟩,⟨(R Z1601 u127 127),(R Z5316 u90 90),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R u126 Z2394 126),Z6030,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3375,Z6973,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3632,(R Z7223 u108 108),(R u1 Z42 1)⟩,⟨(R u20 Z982 20),(R (R Z4787 u76 76) u90 90),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R u99 Z1845 99),Z5462,(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨Z2680,Z6442,Z2680,Z2680⟩⟩,⟨⟨(R u71 Z322 71),Z3823,(R Z7553 u108 108),(R u71 Z322 71)⟩,⟨(R u71 Z1161 71),(R Z4938 u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u7 Z1992 7),(R Z5628 u117 117),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R u56 Z2900 56) u64 64),Z6720,(R (R u56 Z2900 56) u64 64),(R (R u56 Z2900 56) u64 64)⟩⟩,⟨⟨(R Z519 u43 43),Z4103,(R Z7756 u28 28),(R Z519 u43 43)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z5212,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R Z2188 u108 108),Z5830,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64),(R Z6847 u28 28),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u71 Z746 71),Z4431,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1641,(R Z5341 u90 90),Z1641,Z1641⟩,⟨Z2459,Z6108,Z2459,Z2459⟩,⟨Z3424,Z7037,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3689,Z7307,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1070,(R Z4813 u76 76),Z1070,Z1070⟩,⟨Z1893,(R Z5497 u114 114),Z1893,Z1893⟩,⟨Z2729,Z6512,Z2729,Z2729⟩⟩,⟨⟨(R u71 Z361 71),Z3861,(R Z7592 u28 28),(R u71 Z361 71)⟩,⟨(R u56 Z1197 56),Z4966,(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u56 Z2042 56),(R Z5668 u117 117),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u121 Z2951 121),Z6747,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z621,Z4248,(R Z7808 u108 108),Z621⟩,⟨Z1490,(R Z5241 u114 114),Z1490,Z1490⟩,⟨Z2262,Z5942,Z2262,Z2262⟩,⟨(R u63 Z3228 63),(R Z6879 u108 108),(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨Z811,Z4560,Z811,Z811⟩,⟨(R u65 Z1694 65),(R Z5365 u90 90),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z2515 57),Z6180,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3454,Z7084,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3737,Z7387,(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1102 u30 30),(R Z4847 u76 76),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z1936,Z5534,Z1936,Z1936⟩,⟨(R u62 (R u56 Z2787 56) 62),(R Z6562 u28 28),(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩⟩,⟨⟨(R u65 Z415 65),Z3883,(R Z7650 u28 28),(R u65 Z415 65)⟩,⟨(R u121 Z1274 121),(R Z4996 u114 114),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2080 u120 120),Z5715,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6796 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R (R Z673 u16 16) u30 30),(R (R Z4297 u90 90) u117 117),(R (R Z673 u16 16) u30 30),(R (R Z673 u16 16) u30 30)⟩,⟨(R u63 Z1560 63),(R Z5273 u117 117),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨Z2330,(R Z5990 u28 28),Z2330,Z2330⟩,⟨Z3322,Z6899,Z3322,Z3322⟩⟩,⟨⟨Z864,(R Z4695 u117 117),Z864,Z864⟩,⟨Z1740,(R Z5395 u90 90),Z1740,Z1740⟩,⟨(R Z2634 u35 35),(R Z6256 u28 28),(R Z2634 u35 35),(R Z2634 u35 35)⟩,⟨Z3524,(R Z7114 u108 108),Z3524,Z3524⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3563,Z7127,(R u1 Z7 1)⟩,⟨(R u20 Z879 20),(R Z4716 u117 117),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1756,(R (R Z5403 u90 90) u114 114),Z1756,Z1756⟩,⟨Z2643,(R Z6280 u108 108),Z2643,Z2643⟩⟩,⟨⟨Z259,Z3752,(R Z7394 u108 108),Z259⟩,⟨Z1108,(R Z4860 u76 76),Z1108,Z1108⟩,⟨(R Z1948 u46 46),(R Z5547 u117 117),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R (R (R Z2821 u114 114) u117 117) u120 120),Z6580,(R (R (R Z2821 u114 114) u117 117) u120 120),(R (R (R Z2821 u114 114) u117 117) u120 120)⟩⟩,⟨⟨(R u65 Z427 65),(R Z3983 u76 76),(R Z7682 u108 108),(R u65 Z427 65)⟩,⟨(R Z1282 u90 90),Z5013,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u57 Z2093 57),(R Z5732 u114 114),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3018,(R Z6802 u108 108),Z3018,Z3018⟩⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),Z4313,(R (R (R Z678 u16 16) u30 30) u46 46),(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨(R u63 Z1569 63),Z5290,(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨Z2345,Z6000,Z2345,Z2345⟩,⟨Z3335,Z6912,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3608,(R Z7169 u108 108),(R u65 Z31 65)⟩,⟨(R (R Z964 u67 67) u84 84),(R Z4771 u76 76),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨Z1830,(R Z5437 u114 114),Z1830,Z1830⟩,⟨(R u56 Z2667 56),Z6400,(R u56 Z2667 56),(R u56 Z2667 56)⟩⟩,⟨⟨Z298,Z3784,(R Z7518 u108 108),Z298⟩,⟨(R u7 Z1132 7),(R (R Z4894 u76 76) u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1969,Z5600,Z1969,Z1969⟩,⟨(R u56 Z2879 56),Z6680,(R u56 Z2879 56),(R u56 Z2879 56)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4060 u90 90),(R Z7728 u108 108),(R (R Z487 u76 76) u90 90)⟩,⟨Z1379,(R Z5197 u90 90),Z1379,Z1379⟩,⟨(R Z2157 u46 46),(R Z5774 u114 114),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R (R Z3094 u28 28) u64 64),Z6831,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z719 7),Z4383,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1606,(R (R Z5323 u90 90) u117 117),Z1606,Z1606⟩,⟨(R u63 Z2415 63),Z6048,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3385,(R Z6993 u28 28),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3653,(R Z7248 u28 28),(R u65 Z64 65)⟩,⟨(R (R u20 Z996 20) u28 28),(R (R (R Z4793 u76 76) u90 90) u114 114),(R (R u20 Z996 20) u28 28),(R (R u20 Z996 20) u28 28)⟩,⟨(R u99 Z1854 99),Z5471,(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨(R u56 (R u20 Z2685 20) 56),Z6460,(R u56 (R u20 Z2685 20) 56),(R u56 (R u20 Z2685 20) 56)⟩⟩,⟨⟨(R u71 Z331 71),Z3830,Z7565,(R u71 Z331 71)⟩,⟨(R u71 Z1171 71),(R Z4944 u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2012 71),(R (R Z5639 u114 114) u117 117),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z2935 57),Z6731,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨Z550,Z4199,(R (R Z7764 u28 28) u108 108),Z550⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z5220,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u107 (R u99 Z2235 99) 107),Z5845,(R u107 (R u99 Z2235 99) 107),(R u107 (R u99 Z2235 99) 107)⟩,⟨(R u126 Z3200 126),Z6858,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u80 Z794 80),Z4451,(R u80 Z794 80),(R u80 Z794 80)⟩,⟨(R u80 Z1649 80),(R Z5347 u90 90),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨Z2482,Z6128,Z2482,Z2482⟩,⟨Z3433,Z7044,Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z163,Z3708,Z7338,Z163⟩,⟨Z1076,(R Z4828 u76 76),Z1076,Z1076⟩,⟨Z1899,Z5511,Z1899,Z1899⟩,⟨(R Z2740 u61 61),Z6526,(R Z2740 u61 61),(R Z2740 u61 61)⟩⟩,⟨⟨(R u71 Z366 71),Z3868,Z7607,(R u71 Z366 71)⟩,⟨Z1210,(R Z4975 u117 117),Z1210,Z1210⟩,⟨Z2052,Z5685,Z2052,Z2052⟩,⟨(R u121 Z2956 121),Z6755,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z631,(R Z4268 u90 90),(R Z7833 u108 108),Z631⟩,⟨Z1499,(R Z5252 u114 114),Z1499,Z1499⟩,⟨Z2295,Z5966,Z2295,Z2295⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z6887,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u1 Z830 1),Z4623,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u65 Z1703 65),(R Z5371 u90 90),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2556 u114 114) u117 117),(R Z6196 u28 28),(R (R Z2556 u114 114) u117 117),(R (R Z2556 u114 114) u117 117)⟩,⟨Z3501,(R Z7091 u108 108),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3569,(R Z7141 u108 108),(R u1 Z13 1)⟩,⟨(R (R Z913 u84 84) u114 114),(R Z4737 u76 76),(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨(R Z1762 u114 114),(R Z5410 u90 90),(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨(R u99 Z2647 99),Z6352,(R u99 Z2647 99),(R u99 Z2647 99)⟩⟩,⟨⟨Z270,Z3758,Z7492,Z270⟩,⟨Z1113,(R (R Z4864 u76 76) u117 117),Z1113,Z1113⟩,⟨Z1953,Z5564,Z1953,Z1953⟩,⟨(R u56 Z2828 56),Z6596,(R u56 Z2828 56),(R u56 Z2828 56)⟩⟩,⟨⟨Z436,(R Z3995 u76 76),(R (R Z7693 u28 28) u108 108),Z436⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5017 u117 117),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u121 Z2115 121),(R (R Z5739 u114 114) u117 117),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z6808 u28 28),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u80 Z682 80),Z4332,(R u80 Z682 80),(R u80 Z682 80)⟩,⟨Z1581,Z5296,Z1581,Z1581⟩,⟨(R u126 Z2382 126),(R Z6013 u108 108),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3351,Z6926,Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z35,Z3614,Z7202,Z35⟩,⟨(R Z969 u67 67),(R Z4777 u76 76),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z1834,(R Z5448 u114 114),Z1834,Z1834⟩,⟨(R u56 Z2672 56),(R Z6410 u28 28),(R u56 Z2672 56),(R u56 Z2672 56)⟩⟩,⟨⟨(R u7 Z308 7),Z3792,(R Z7523 u28 28),(R u7 Z308 7)⟩,⟨(R u7 Z1141 7),Z4923,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1974,Z5609,Z1974,Z1974⟩,⟨(R u56 Z2885 56),(R Z6694 u108 108),(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨(R Z491 u90 90),Z4071,(R Z7739 u28 28),(R Z491 u90 90)⟩,⟨Z1388,(R (R Z5202 u90 90) u114 114),Z1388,Z1388⟩,⟨(R Z2162 u46 46),Z5781,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R Z3118 u108 108),Z6838,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u7 Z725 7),Z4396,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R Z5332 u90 90),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2429,(R Z6064 u28 28),Z2429,Z2429⟩,⟨Z3395,(R Z7005 u108 108),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3663,Z7266,(R u65 Z68 65)⟩,⟨Z1046,(R Z4799 u76 76),Z1046,Z1046⟩,⟨Z1863,(R Z5484 u117 117),Z1863,Z1863⟩,⟨(R (R (R Z2714 u84 84) u114 114) u120 120),(R Z6480 u108 108),(R (R (R Z2714 u84 84) u114 114) u120 120),(R (R (R Z2714 u84 84) u114 114) u120 120)⟩⟩,⟨⟨(R u7 Z335 7),Z3835,Z7583,(R u7 Z335 7)⟩,⟨Z1177,(R Z4950 u90 90),Z1177,Z1177⟩,⟨(R u71 Z2019 71),(R Z5648 u117 117),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2941 57),Z6736,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R (R Z569 u16 16) u28 28),Z4224,Z7771,(R (R Z569 u16 16) u28 28)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5229 u114 114),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2255,(R (R Z5858 u114 114) u117 117),Z2255,Z2255⟩,⟨(R u126 Z3204 126),Z6869,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u80 Z804 80),Z4508,(R u80 Z804 80),(R u80 Z804 80)⟩,⟨Z1654,(R Z5353 u90 90),Z1654,Z1654⟩,⟨(R u80 Z2490 80),Z6148,(R u80 Z2490 80),(R u80 Z2490 80)⟩,⟨Z3441,Z7052,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u76 76) u84 84),Z3715,(R Z7357 u28 28),(R (R (R Z192 u67 67) u76 76) u84 84)⟩,⟨Z1088,(R (R Z4834 u76 76) u117 117),Z1088,Z1088⟩,⟨(R Z1921 u117 117),(R Z5517 u117 117),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨Z2772,(R Z6534 u28 28),Z2772,Z2772⟩⟩,⟨⟨(R u71 Z370 71),Z3876,Z7625,(R u71 Z370 71)⟩,⟨(R (R Z1231 u84 84) u120 120),Z4981,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2067,(R Z5696 u114 114),Z2067,Z2067⟩,⟨(R u121 Z2960 121),(R Z6760 u108 108),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z646,(R Z4276 u90 90),(R Z7844 u108 108),Z646⟩,⟨(R u126 Z1541 126),(R Z5262 u114 114),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2313,Z5978,Z2313,Z2313⟩,⟨(R u126 Z3303 126),(R Z6891 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u65 Z847 65),(R Z4636 u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1724,(R Z5377 u90 90),Z1724,Z1724⟩,⟨Z2581,(R Z6220 u108 108),Z2581,Z2581⟩,⟨Z3510,Z7099,Z3510,Z3510⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3575,Z7158,(R u1 Z18 1)⟩,⟨Z917,(R Z4743 u76 76),Z917,Z917⟩,⟨(R u107 (R u99 Z1796 99) 107),Z5420,(R u107 (R u99 Z1796 99) 107),(R u107 (R u99 Z1796 99) 107)⟩,⟨Z2652,(R Z6364 u28 28),Z2652,Z2652⟩⟩,⟨⟨Z290,Z3763,Z7500,Z290⟩,⟨Z1121,(R (R Z4879 u76 76) u117 117),Z1121,Z1121⟩,⟨Z1959,(R Z5577 u117 117),Z1959,Z1959⟩,⟨(R u63 Z2836 63),Z6622,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨Z452,(R Z4012 u76 76),Z7700,Z452⟩,⟨(R Z1364 u28 28),Z5034,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z5748 u117 117),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z6816,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u80 Z690 80),(R Z4348 u114 114),(R u80 Z690 80),(R u80 Z690 80)⟩,⟨Z1590,(R Z5308 u117 117),Z1590,Z1590⟩,⟨(R u126 Z2390 126),Z6024,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3359,Z6948,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3618,Z7213,(R u1 Z39 1)⟩,⟨(R u20 Z976 20),(R (R Z4784 u76 76) u90 90),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1838,(R Z5458 u114 114),Z1838,Z1838⟩,⟨(R u56 Z2677 56),Z6432,(R u56 Z2677 56),(R u56 Z2677 56)⟩⟩,⟨⟨(R u71 Z318 71),Z3806,Z7534,(R u71 Z318 71)⟩,⟨(R u7 Z1148 7),(R Z4931 u114 114),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1981 7),Z5625,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u56 Z2894 56),Z6712,(R u56 Z2894 56),(R u56 Z2894 56)⟩⟩,⟨⟨(R Z515 u43 43),Z4091,(R Z7745 u28 28),(R Z515 u43 43)⟩,⟨Z1392,Z5208,Z1392,Z1392⟩,⟨(R Z2185 u108 108),(R Z5823 u114 114),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R Z3123 u108 108),(R Z6843 u28 28),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R Z4408 u117 117),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨(R u80 Z1638 80),(R (R Z5336 u90 90) u117 117),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u107 Z2440 107),Z6092,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3417,(R Z7031 u108 108),Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z87,Z3671,(R Z7283 u108 108),Z87⟩,⟨Z1051,(R (R Z4807 u76 76) u114 114),Z1051,Z1051⟩,⟨Z1879,Z5492,Z1879,Z1879⟩,⟨Z2722,(R Z6496 u28 28),Z2722,Z2722⟩⟩,⟨⟨(R u7 Z341 7),Z3858,(R Z7588 u28 28),(R u7 Z341 7)⟩,⟨(R u20 Z1193 20),(R Z4960 u114 114),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2030,Z5661,Z2030,Z2030⟩,⟨(R (R u57 Z2948 57) u61 61),Z6740,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨Z609,(R Z4237 u117 117),Z7796,Z609⟩,⟨Z1484,Z5237,Z1484,Z1484⟩,⟨Z2259,Z5890,Z2259,Z2259⟩,⟨(R u126 Z3208 126),Z6876,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u80 Z808 80),Z4527,(R u80 Z808 80),(R u80 Z808 80)⟩,⟨(R u1 Z1678 1),(R (R Z5359 u90 90) u117 117),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2507,Z6164,Z2507,Z2507⟩,⟨Z3447,(R Z7064 u108 108),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3732,Z7367,(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1098 u30 30),(R Z4842 u76 76),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1927,(R Z5526 u114 114),Z1927,Z1927⟩,⟨(R u62 Z2781 62),(R Z6552 u28 28),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u1 Z398 1),Z3880,(R Z7633 u28 28),(R u1 Z398 1)⟩,⟨(R u57 Z1239 57),(R Z4987 u117 117),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2077 u120 120),Z5709,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u121 Z2964 121),(R Z6775 u108 108),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z651,(R (R Z4291 u90 90) u114 114),Z651,Z651⟩,⟨Z1553,Z5269,Z1553,Z1553⟩,⟨(R (R Z2320 u46 46) u61 61),Z5985,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3319,Z6896,Z3319,Z3319⟩⟩,⟨⟨(R u65 Z854 65),(R Z4675 u114 114),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1734,(R (R Z5391 u90 90) u114 114),Z1734,Z1734⟩,⟨Z2586,Z6244,Z2586,Z2586⟩,⟨Z3519,Z7104,Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3593,Z7165,(R u65 Z23 65)⟩,⟨Z943,(R Z4749 u76 76),Z943,Z943⟩,⟨(R u107 (R u99 Z1808 99) 107),(R Z5427 u117 117),(R u107 (R u99 Z1808 99) 107),(R u107 (R u99 Z1808 99) 107)⟩,⟨(R u99 Z2658 99),Z6384,(R u99 Z2658 99),(R u99 Z2658 99)⟩⟩,⟨⟨Z294,Z3778,Z7513,Z294⟩,⟨Z1126,(R Z4887 u76 76),Z1126,Z1126⟩,⟨Z1963,Z5593,Z1963,Z1963⟩,⟨(R (R Z2874 u117 117) u120 120),Z6664,(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨Z462,(R (R Z4035 u76 76) u117 117),(R Z7719 u108 108),Z462⟩,⟨Z1373,(R Z5193 u90 90),Z1373,Z1373⟩,⟨Z2136,Z5766,Z2136,Z2136⟩,⟨(R u121 (R u107 Z3060 107) 121),Z6824,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨Z696,Z4372,Z696,Z696⟩,⟨(R Z1602 u127 127),(R Z5317 u90 90),(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨Z2401,Z6032,Z2401,Z2401⟩,⟨Z3378,Z6976,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3633,Z7226,(R u1 Z44 1)⟩,⟨(R u20 Z983 20),(R (R Z4788 u76 76) u90 90),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R u99 Z1847 99),Z5465,(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨(R u20 Z2681 20),Z6444,(R u20 Z2681 20),(R u20 Z2681 20)⟩⟩,⟨⟨(R u71 Z324 71),Z3826,(R Z7557 u108 108),(R u71 Z324 71)⟩,⟨(R u71 Z1163 71),(R Z4939 u90 90),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1993 7),Z5630,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R u56 Z2902 56) u64 64),Z6723,(R (R u56 Z2902 56) u64 64),(R (R u56 Z2902 56) u64 64)⟩⟩,⟨⟨(R u107 Z535 107),(R Z4107 u117 117),(R Z7757 u28 28),(R u107 Z535 107)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5214,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u107 (R u99 Z2226 99) 107),(R Z5833 u117 117),(R u107 (R u99 Z2226 99) 107),(R u107 (R u99 Z2226 99) 107)⟩,⟨(R u126 Z3195 126),Z6848,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u71 Z748 71),Z4437,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u80 Z1642 80),(R Z5342 u90 90),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6114,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3425,Z7039,Z3425,Z3425⟩⟩⟩,⟨⟨⟨Z141,Z3690,Z7308,Z141⟩,⟨(R Z1072 u117 117),(R Z4816 u76 76),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1894,(R Z5499 u117 117),Z1894,Z1894⟩,⟨Z2731,Z6514,Z2731,Z2731⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z3862,(R (R Z7593 u28 28) u108 108),(R u80 (R u71 Z362 71) 80)⟩,⟨(R u20 Z1199 20),Z4969,(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨(R u56 Z2044 56),Z5670,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u121 Z2952 121),Z6750,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z623,(R Z4256 u90 90),Z7810,Z623⟩,⟨Z1495,Z5242,Z1495,Z1495⟩,⟨(R Z2264 u43 43),Z5956,(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨(R u63 Z3229 63),(R Z6880 u108 108),(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨(R u1 Z814 1),Z4564,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1695 65),(R Z5366 u90 90),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u57 Z2516 57),Z6184,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3455,Z7086,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3738,(R Z7388 u108 108),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1103,(R Z4849 u76 76),Z1103,Z1103⟩,⟨Z1937,Z5537,Z1937,Z1937⟩,⟨(R u62 Z2789 62),(R Z6564 u28 28),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u65 Z418 65),Z3884,(R Z7656 u108 108),(R u65 Z418 65)⟩,⟨(R u121 Z1276 121),Z5000,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2081 u120 120),(R Z5726 u114 114),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6797,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R (R Z674 u16 16) u46 46),(R (R Z4299 u90 90) u117 117),(R (R Z674 u16 16) u46 46),(R (R Z674 u16 16) u46 46)⟩,⟨(R u63 Z1562 63),Z5275,(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨Z2332,(R Z5992 u28 28),Z2332,Z2332⟩,⟨Z3323,Z6900,Z3323,Z3323⟩⟩,⟨⟨(R u20 Z866 20),(R Z4696 u117 117),(R u20 Z866 20),(R u20 Z866 20)⟩,⟨Z1743,(R (R Z5397 u90 90) u114 114),Z1743,Z1743⟩,⟨Z2635,Z6260,Z2635,Z2635⟩,⟨Z3528,(R Z7118 u28 28),Z3528,Z3528⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3564,(R Z7128 u28 28),(R u1 Z9 1)⟩,⟨Z882,(R Z4734 u76 76),Z882,Z882⟩,⟨(R Z1759 u114 114),(R (R (R Z5404 u90 90) u114 114) u117 117),(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨Z2644,Z6284,Z2644,Z2644⟩⟩,⟨⟨Z267,Z3754,Z7489,Z267⟩,⟨Z1109,(R Z4861 u76 76),Z1109,Z1109⟩,⟨(R Z1949 u46 46),Z5549,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z2825,Z6584,Z2825,Z2825⟩⟩,⟨⟨(R u65 Z428 65),(R Z3984 u76 76),(R Z7684 u108 108),(R u65 Z428 65)⟩,⟨(R (R Z1310 u28 28) u30 30),Z5014,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u57 Z2100 57),Z5733,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u63 (R u57 Z3019 57) 63),Z6804,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u80 Z679 80),Z4316,(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R u63 Z1572 63),(R Z5292 u114 114),(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨Z2346,Z6008,Z2346,Z2346⟩,⟨Z3337,Z6918,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3610,Z7179,(R u65 Z32 65)⟩,⟨(R (R Z966 u67 67) u84 84),(R Z4773 u76 76),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨Z1831,(R Z5439 u117 117),Z1831,Z1831⟩,⟨Z2668,Z6404,Z2668,Z2668⟩⟩,⟨⟨(R u7 Z302 7),Z3786,Z7519,(R u7 Z302 7)⟩,⟨(R u7 Z1135 7),(R Z4896 u76 76),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1971,(R Z5602 u114 114),Z1971,Z1971⟩,⟨(R u56 Z2881 56),Z6682,(R u56 Z2881 56),(R u56 Z2881 56)⟩⟩,⟨⟨(R Z488 u76 76),Z4064,(R Z7729 u108 108),(R Z488 u76 76)⟩,⟨Z1384,(R Z5198 u90 90),Z1384,Z1384⟩,⟨(R Z2159 u46 46),(R (R Z5775 u114 114) u117 117),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R (R Z3097 u28 28) u64 64),Z6834,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z720 7),Z4384,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5325 u90 90),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u63 Z2417 63),Z6052,(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3386,(R Z6995 u28 28),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3654,(R Z7252 u28 28),(R u65 Z65 65)⟩,⟨Z1023,(R (R Z4794 u76 76) u90 90),Z1023,Z1023⟩,⟨Z1856,Z5481,Z1856,Z1856⟩,⟨(R u20 Z2686 20),Z6464,(R u20 Z2686 20),(R u20 Z2686 20)⟩⟩,⟨⟨(R u71 Z332 71),Z3831,Z7566,(R u71 Z332 71)⟩,⟨(R u71 Z1172 71),(R (R Z4946 u90 90) u114 114),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2013 71),(R Z5641 u114 114),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z2936 57),Z6732,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z555,Z4203,(R (R Z7765 u28 28) u108 108),Z555⟩,⟨Z1447,Z5223,Z1447,Z1447⟩,⟨(R (R u107 Z2238 107) u108 108),(R Z5848 u117 117),(R (R u107 Z2238 107) u108 108),(R (R u107 Z2238 107) u108 108)⟩,⟨(R u126 Z3201 126),(R Z6859 u108 108),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u80 Z798 80),(R Z4455 u117 117),(R u80 Z798 80),(R u80 Z798 80)⟩,⟨Z1650,(R (R Z5348 u90 90) u117 117),Z1650,Z1650⟩,⟨(R u80 Z2484 80),(R Z6130 u28 28),(R u80 Z2484 80),(R u80 Z2484 80)⟩,⟨Z3434,Z7047,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u76 76) u84 84),Z3710,Z7348,(R (R (R Z188 u67 67) u76 76) u84 84)⟩,⟨Z1077,(R Z4830 u76 76),Z1077,Z1077⟩,⟨Z1902,Z5513,Z1902,Z1902⟩,⟨(R Z2741 u61 61),Z6528,(R Z2741 u61 61),(R Z2741 u61 61)⟩⟩,⟨⟨(R u71 Z367 71),Z3873,(R Z7608 u108 108),(R u71 Z367 71)⟩,⟨Z1222,Z4977,Z1222,Z1222⟩,⟨Z2057,(R Z5687 u114 114),Z2057,Z2057⟩,⟨(R u121 Z2957 121),Z6756,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z632,(R Z4269 u90 90),(R Z7837 u108 108),Z632⟩,⟨(R u126 Z1530 126),Z5256,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2306,Z5968,Z2306,Z2306⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z6888,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u65 Z840 65),(R Z4627 u114 114),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1704 65),(R Z5374 u90 90),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2573,Z6200,Z2573,Z2573⟩,⟨Z3503,Z7096,Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3570,Z7146,(R u1 Z15 1)⟩,⟨(R (R (R Z914 u84 84) u90 90) u114 114),(R Z4738 u76 76),(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨(R Z1763 u114 114),(R (R Z5413 u90 90) u117 117),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨Z2648,Z6356,Z2648,Z2648⟩⟩,⟨⟨Z287,Z3759,Z7496,Z287⟩,⟨Z1114,(R Z4866 u76 76),Z1114,Z1114⟩,⟨Z1954,(R Z5566 u114 114),Z1954,Z1954⟩,⟨(R u63 (R u56 Z2830 56) 63),Z6600,(R u63 (R u56 Z2830 56) 63),(R u63 (R u56 Z2830 56) 63)⟩⟩,⟨⟨Z440,(R Z3996 u76 76),(R Z7694 u28 28),Z440⟩,⟨Z1341,Z5019,Z1341,Z1341⟩,⟨(R u121 Z2117 121),(R Z5741 u114 114),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u63 (R u57 Z3031 57) 63),Z6810,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨Z683,Z4340,Z683,Z683⟩,⟨Z1582,(R Z5298 u114 114),Z1582,Z1582⟩,⟨(R u126 Z2384 126),(R Z6016 u108 108),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3352,(R Z6928 u108 108),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3615,Z7203,(R u1 Z36 1)⟩,⟨(R u20 Z971 20),(R (R Z4778 u76 76) u114 114),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1835,(R Z5450 u117 117),Z1835,Z1835⟩,⟨(R u56 (R u20 Z2673 20) 56),(R Z6412 u28 28),(R u56 (R u20 Z2673 20) 56),(R u56 (R u20 Z2673 20) 56)⟩⟩,⟨⟨(R u7 Z310 7),Z3801,(R Z7526 u28 28),(R u7 Z310 7)⟩,⟨(R u7 Z1143 7),Z4926,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1975,(R Z5611 u114 114),Z1975,Z1975⟩,⟨(R u56 Z2888 56),(R Z6700 u108 108),(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),Z4079,(R Z7742 u28 28),(R (R Z492 u76 76) u90 90)⟩,⟨Z1389,(R Z5203 u90 90),Z1389,Z1389⟩,⟨Z2171,(R Z5784 u117 117),Z2171,Z2171⟩,⟨Z3119,(R Z6839 u28 28),Z3119,Z3119⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R Z4400 u114 114),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨Z1633,(R Z5333 u90 90),Z1633,Z1633⟩,⟨(R u107 Z2432 107),Z6068,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3412,Z7024,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3665,Z7267,(R u65 Z69 65)⟩,⟨Z1047,(R Z4800 u76 76),Z1047,Z1047⟩,⟨(R Z1870 u108 108),Z5486,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R (R (R Z2715 u84 84) u114 114) u120 120),Z6484,(R (R (R Z2715 u84 84) u114 114) u120 120),(R (R (R Z2715 u84 84) u114 114) u120 120)⟩⟩,⟨⟨(R u7 Z337 7),Z3837,(R Z7584 u108 108),(R u7 Z337 7)⟩,⟨Z1182,Z4952,Z1182,Z1182⟩,⟨(R u99 (R u71 Z2021 71) 99),Z5653,(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,⟨(R u57 Z2945 57),Z6737,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R (R Z572 u16 16) u28 28),Z4228,(R Z7772 u108 108),(R (R Z572 u16 16) u28 28)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5231 u117 117),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2256,(R Z5864 u117 117),Z2256,Z2256⟩,⟨(R u126 Z3205 126),(R Z6870 u108 108),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u80 (R Z805 u76 76) 80),Z4516,(R u80 (R Z805 u76 76) 80),(R u80 (R Z805 u76 76) 80)⟩,⟨Z1659,(R Z5355 u90 90),Z1659,Z1659⟩,⟨(R u80 Z2495 80),Z6152,(R u80 Z2495 80),(R u80 Z2495 80)⟩,⟨Z3443,Z7055,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),Z3725,(R Z7360 u28 28),(R (R Z193 u76 76) u84 84)⟩,⟨Z1089,(R Z4836 u76 76),Z1089,Z1089⟩,⟨(R Z1923 u117 117),Z5519,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u62 (R u56 Z2774 56) 62),(R Z6536 u28 28),(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩⟩,⟨⟨Z387,Z3877,Z7626,Z387⟩,⟨(R (R Z1233 u84 84) u120 120),Z4983,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2069,(R Z5698 u117 117),Z2069,Z2069⟩,⟨(R u121 Z2961 121),Z6763,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z647,(R Z4283 u90 90),(R Z7845 u108 108),Z647⟩,⟨(R u126 Z1542 126),Z5263,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R (R Z2316 u46 46) u61 61),Z5980,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨(R u126 Z3306 126),Z6892,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u65 Z849 65),(R Z4652 u114 114),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1726,(R (R Z5378 u90 90) u117 117),Z1726,Z1726⟩,⟨Z2582,Z6224,Z2582,Z2582⟩,⟨Z3512,Z7101,Z3512,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3579,(R Z7159 u108 108),(R u65 Z20 65)⟩,⟨(R u20 Z921 20),(R (R Z4745 u76 76) u114 114),(R u20 Z921 20),(R u20 Z921 20)⟩,⟨(R u99 Z1797 99),Z5421,(R u99 Z1797 99),(R u99 Z1797 99)⟩,⟨(R u99 Z2655 99),Z6368,(R u99 Z2655 99),(R u99 Z2655 99)⟩⟩,⟨⟨Z291,Z3764,Z7503,Z291⟩,⟨Z1123,(R Z4881 u76 76),Z1123,Z1123⟩,⟨Z1960,Z5588,Z1960,Z1960⟩,⟨(R u63 Z2839 63),Z6628,(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨Z453,(R Z4020 u76 76),(R Z7701 u108 108),Z453⟩,⟨Z1369,(R Z5036 u114 114),Z1369,Z1369⟩,⟨(R u121 (R u107 Z2125 107) 121),Z5761,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u121 Z3048 121),Z6817,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u80 Z691 80),(R Z4355 u117 117),(R u80 Z691 80),(R u80 Z691 80)⟩,⟨Z1591,(R Z5313 u90 90),Z1591,Z1591⟩,⟨(R u126 Z2391 126),Z6026,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3372,(R Z6961 u28 28),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3619,(R Z7217 u28 28),(R u1 Z40 1)⟩,⟨(R u20 Z977 20),(R (R Z4785 u76 76) u90 90),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R Z1843 u35 35),Z5459,(R Z1843 u35 35),(R Z1843 u35 35)⟩,⟨(R u56 Z2678 56),(R Z6436 u108 108),(R u56 Z2678 56),(R u56 Z2678 56)⟩⟩,⟨⟨(R u71 Z320 71),Z3808,(R Z7535 u108 108),(R u71 Z320 71)⟩,⟨(R u7 Z1149 7),Z4935,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1986 7),(R Z5626 u114 114),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u56 Z2897 56),Z6713,(R u56 Z2897 56),(R u56 Z2897 56)⟩⟩,⟨⟨(R Z517 u43 43),Z4095,(R Z7754 u28 28),(R Z517 u43 43)⟩,⟨Z1393,Z5209,Z1393,Z1393⟩,⟨(R Z2186 u108 108),(R (R Z5824 u114 114) u117 117),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R (R Z6844 u28 28) u108 108),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u71 Z742 71),Z4416,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1639,(R Z5338 u90 90),Z1639,Z1639⟩,⟨(R Z2451 u127 127),Z6100,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3420,(R Z7032 u108 108),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3675,Z7284,(R u7 (R u1 Z89 1) 7)⟩,⟨Z1054,(R (R Z4809 u76 76) u117 117),Z1054,Z1054⟩,⟨Z1885,(R Z5494 u114 114),Z1885,Z1885⟩,⟨Z2723,Z6500,Z2723,Z2723⟩⟩,⟨⟨(R u7 Z344 7),Z3859,(R Z7589 u28 28),(R u7 Z344 7)⟩,⟨(R u20 Z1194 20),Z4961,(R u20 Z1194 20),(R u20 Z1194 20)⟩,⟨Z2031,Z5665,Z2031,Z2031⟩,⟨(R u121 Z2949 121),Z6743,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z615,(R Z4239 u117 117),Z7803,Z615⟩,⟨Z1485,Z5239,Z1485,Z1485⟩,⟨Z2260,Z5898,Z2260,Z2260⟩,⟨(R u126 Z3209 126),Z6877,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u80 (R Z809 u76 76) 80),Z4535,(R u80 (R Z809 u76 76) 80),(R u80 (R Z809 u76 76) 80)⟩,⟨(R u99 (R u65 Z1689 65) 99),(R Z5361 u90 90),(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨(R u57 Z2509 57),Z6168,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3451,Z7082,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3733,Z7383,(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1100 u30 30),(R (R Z4843 u76 76) u114 114),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z1928,(R Z5528 u117 117),Z1928,Z1928⟩,⟨(R u62 (R u56 Z2783 56) 62),(R (R Z6554 u28 28) u108 108),(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩⟩,⟨⟨(R u1 Z404 1),Z3881,Z7638,(R u1 Z404 1)⟩,⟨(R u57 Z1242 57),Z4989,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2078,(R Z5711 u114 114),Z2078,Z2078⟩,⟨Z2965,Z6793,Z2965,Z2965⟩⟩,⟨⟨Z652,(R (R Z4292 u90 90) u114 114),Z652,Z652⟩,⟨Z1554,Z5270,Z1554,Z1554⟩,⟨(R Z2321 u61 61),Z5986,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3320,(R Z6897 u108 108),Z3320,Z3320⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z4679 u114 114) u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1735,(R Z5392 u90 90),Z1735,Z1735⟩,⟨Z2613,Z6248,Z2613,Z2613⟩,⟨Z3521,Z7106,Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3594,Z7166,(R u65 Z28 65)⟩,⟨Z954,(R (R Z4768 u76 76) u90 90),Z954,Z954⟩,⟨(R u99 (R Z1814 u67 67) 99),Z5429,(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,⟨(R u99 Z2659 99),(R Z6386 u108 108),(R u99 Z2659 99),(R u99 Z2659 99)⟩⟩,⟨⟨Z295,Z3780,Z7514,Z295⟩,⟨Z1127,(R (R Z4889 u76 76) u114 114),Z1127,Z1127⟩,⟨Z1965,(R Z5594 u117 117),Z1965,Z1965⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),Z6668,(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z464,(R (R Z4036 u76 76) u117 117),Z7722,Z464⟩,⟨Z1375,(R Z5194 u90 90),Z1375,Z1375⟩,⟨Z2140,(R Z5768 u114 114),Z2140,Z2140⟩,⟨Z3071,(R Z6825 u108 108),Z3071,Z3071⟩⟩,⟨⟨Z703,Z4375,Z703,Z703⟩,⟨(R Z1603 u127 127),(R Z5319 u90 90),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u63 Z2404 63),Z6036,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3380,Z6979,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3635,(R Z7234 u108 108),(R u1 Z45 1)⟩,⟨(R u20 Z986 20),(R (R Z4789 u76 76) u90 90),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R u99 Z1848 99),Z5466,(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨(R u20 Z2682 20),Z6448,(R u20 Z2682 20),(R u20 Z2682 20)⟩⟩,⟨⟨(R u71 Z325 71),Z3827,Z7559,(R u71 Z325 71)⟩,⟨(R u71 Z1165 71),(R Z4940 u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1997 7),(R Z5632 u114 114),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R u56 Z2903 56) u64 64),Z6725,(R (R u56 Z2903 56) u64 64),(R (R u56 Z2903 56) u64 64)⟩⟩,⟨⟨(R u107 Z538 107),(R Z4191 u90 90),(R (R Z7759 u28 28) u108 108),(R u107 Z538 107)⟩,⟨(R (R Z1443 u76 76) u90 90),Z5215,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u107 (R u99 Z2230 99) 107),(R Z5838 u114 114),(R u107 (R u99 Z2230 99) 107),(R u107 (R u99 Z2230 99) 107)⟩,⟨(R u126 Z3197 126),(R Z6852 u108 108),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u71 Z751 71),Z4440,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1643,(R Z5344 u90 90),Z1643,Z1643⟩,⟨(R (R (R Z2477 u16 16) u46 46) u64 64),Z6116,(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R (R Z2477 u16 16) u46 46) u64 64)⟩,⟨Z3427,Z7040,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3691,Z7309,(R u20 Z158 20)⟩,⟨(R Z1073 u117 117),(R Z4818 u76 76),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z1895,(R Z5504 u117 117),Z1895,Z1895⟩,⟨Z2732,Z6516,Z2732,Z2732⟩⟩,⟨⟨(R u71 Z363 71),Z3863,(R Z7594 u28 28),(R u71 Z363 71)⟩,⟨(R u56 (R u20 Z1200 20) 56),Z4971,(R u56 (R u20 Z1200 20) 56),(R u56 (R u20 Z1200 20) 56)⟩,⟨(R u56 Z2046 56),Z5680,(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨(R u121 Z2953 121),Z6751,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z625,(R Z4260 u90 90),Z7811,Z625⟩,⟨Z1496,(R Z5243 u117 117),Z1496,Z1496⟩,⟨(R Z2266 u43 43),Z5960,(R Z2266 u43 43),(R Z2266 u43 43)⟩,⟨(R u63 Z3230 63),Z6883,(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨(R u1 Z817 1),Z4571,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u99 (R u65 Z1698 65) 99),(R (R Z5367 u90 90) u114 114),(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨(R u57 Z2518 57),Z6188,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3456,Z7087,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3739,Z7390,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1104,(R Z4852 u76 76),Z1104,Z1104⟩,⟨Z1940,Z5540,Z1940,Z1940⟩,⟨(R u62 Z2790 62),(R Z6566 u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u65 Z421 65),Z3885,Z7662,(R u65 Z421 65)⟩,⟨(R u121 Z1277 121),Z5004,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2082 u120 120),Z5727,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6798,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),(R (R Z4300 u90 90) u117 117),(R (R (R Z675 u16 16) u30 30) u46 46),(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨(R u63 Z1563 63),Z5285,(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨Z2336,Z5994,Z2336,Z2336⟩,⟨Z3326,Z6903,Z3326,Z3326⟩⟩,⟨⟨(R u20 Z868 20),Z4703,(R u20 Z868 20),(R u20 Z868 20)⟩,⟨Z1749,(R Z5398 u90 90),Z1749,Z1749⟩,⟨(R Z2638 u35 35),Z6269,(R Z2638 u35 35),(R Z2638 u35 35)⟩,⟨Z3530,Z7120,Z3530,Z3530⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3566,(R Z7131 u28 28),(R u1 Z11 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z4735 u76 76) u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1760,(R (R Z5406 u90 90) u114 114),Z1760,Z1760⟩,⟨(R u99 Z2645 99),Z6289,(R u99 Z2645 99),(R u99 Z2645 99)⟩⟩,⟨⟨Z268,Z3756,Z7490,Z268⟩,⟨Z1110,(R (R Z4862 u76 76) u114 114),Z1110,Z1110⟩,⟨Z1951,(R Z5560 u114 114),Z1951,Z1951⟩,⟨(R u56 Z2826 56),(R Z6588 u108 108),(R u56 Z2826 56),(R u56 Z2826 56)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z3988 u76 76) u90 90),(R Z7691 u28 28),(R u65 Z430 65)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5015 u114 114),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u57 Z2102 57),Z5736,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z3020 57),Z6805,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u80 Z680 80),Z4327,(R u80 Z680 80),(R u80 Z680 80)⟩,⟨Z1574,Z5293,Z1574,Z1574⟩,⟨(R u126 Z2377 126),Z6010,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3339,Z6920,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3611,(R Z7184 u108 108),(R u65 Z33 65)⟩,⟨(R (R Z967 u67 67) u84 84),(R Z4774 u76 76),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z1832,Z5441,Z1832,Z1832⟩,⟨(R u20 Z2670 20),Z6406,(R u20 Z2670 20),(R u20 Z2670 20)⟩⟩,⟨⟨(R u7 Z303 7),Z3787,Z7520,(R u7 Z303 7)⟩,⟨(R u7 Z1137 7),(R (R Z4899 u76 76) u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1972,(R Z5604 u117 117),Z1972,Z1972⟩,⟨(R u56 Z2882 56),Z6688,(R u56 Z2882 56),(R u56 Z2882 56)⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),Z4067,(R Z7736 u28 28),(R (R Z489 u76 76) u90 90)⟩,⟨Z1385,(R Z5200 u90 90),Z1385,Z1385⟩,⟨Z2160,(R Z5777 u114 114),Z2160,Z2160⟩,⟨Z3106,(R Z6835 u108 108),Z3106,Z3106⟩⟩,⟨⟨(R u7 Z722 7),Z4391,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R Z5328 u90 90),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R Z2423 u43 43),Z6056,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3388,(R Z6996 u28 28),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3658,(R Z7261 u108 108),(R u65 Z66 65)⟩,⟨Z1032,(R (R (R Z4795 u76 76) u90 90) u117 117),Z1032,Z1032⟩,⟨Z1857,(R Z5482 u114 114),Z1857,Z1857⟩,⟨Z2700,Z6472,Z2700,Z2700⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),Z3832,(R Z7568 u28 28),(R u71 (R Z333 u67 67) 71)⟩,⟨(R u71 Z1174 71),(R Z4947 u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u99 (R u71 Z2016 71) 99),(R Z5643 u117 117),(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨(R u57 Z2939 57),Z6734,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z561,Z4215,(R Z7767 u28 28),Z561⟩,⟨Z1461,Z5224,Z1461,Z1461⟩,⟨Z2253,(R (R Z5853 u114 114) u117 117),Z2253,Z2253⟩,⟨(R u126 Z3202 126),Z6861,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u80 Z799 80),Z4472,(R u80 Z799 80),(R u80 Z799 80)⟩,⟨(R u80 Z1651 80),(R Z5350 u90 90),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨Z2488,(R Z6132 u28 28),Z2488,Z2488⟩,⟨Z3437,Z7048,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u76 76),Z3712,(R Z7349 u108 108),(R (R Z189 u67 67) u76 76)⟩,⟨Z1079,(R Z4831 u76 76),Z1079,Z1079⟩,⟨Z1919,(R Z5515 u114 114),Z1919,Z1919⟩,⟨(R Z2743 u61 61),Z6530,(R Z2743 u61 61),(R Z2743 u61 61)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z3874,Z7622,(R u80 (R u71 Z368 71) 80)⟩,⟨(R Z1229 u84 84),Z4979,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2058,Z5691,Z2058,Z2058⟩,⟨(R u121 Z2958 121),Z6758,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z635,(R Z4271 u90 90),(R Z7839 u108 108),Z635⟩,⟨(R u126 Z1535 126),Z5260,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2308,Z5974,Z2308,Z2308⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z6889,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u65 Z843 65),Z4631,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1712,(R Z5375 u90 90),Z1712,Z1712⟩,⟨Z2576,Z6212,Z2576,Z2576⟩,⟨Z3505,(R Z7097 u28 28),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3572,Z7147,(R u1 Z16 1)⟩,⟨(R (R Z915 u90 90) u114 114),(R Z4739 u76 76),(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨(R Z1764 u114 114),Z5418,(R Z1764 u114 114),(R Z1764 u114 114)⟩,⟨(R u99 Z2649 99),Z6360,(R u99 Z2649 99),(R u99 Z2649 99)⟩⟩,⟨⟨Z288,Z3760,(R Z7497 u108 108),Z288⟩,⟨Z1115,(R Z4876 u76 76),Z1115,Z1115⟩,⟨Z1956,(R Z5568 u117 117),Z1956,Z1956⟩,⟨(R u63 (R u56 Z2833 56) 63),Z6608,(R u63 (R u56 Z2833 56) 63),(R u63 (R u56 Z2833 56) 63)⟩⟩,⟨⟨Z446,(R Z3999 u76 76),(R Z7695 u28 28),Z446⟩,⟨Z1358,(R Z5030 u114 114),Z1358,Z1358⟩,⟨(R u121 Z2119 121),(R Z5743 u117 117),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3033 57),Z6813,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z685,Z4343,Z685,Z685⟩,⟨Z1584,(R (R Z5299 u114 114) u117 117),Z1584,Z1584⟩,⟨(R u126 Z2386 126),Z6020,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3353,Z6929,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3616,Z7204,(R u1 Z37 1)⟩,⟨(R u20 Z973 20),(R (R Z4780 u76 76) u117 117),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1836,Z5452,Z1836,Z1836⟩,⟨(R u20 Z2675 20),Z6416,(R u20 Z2675 20),(R u20 Z2675 20)⟩⟩,⟨⟨(R u7 Z316 7),Z3803,(R (R Z7527 u28 28) u108 108),(R u7 Z316 7)⟩,⟨(R u7 Z1145 7),Z4927,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1976,(R Z5613 u117 117),Z1976,Z1976⟩,⟨(R u56 Z2890 56),Z6708,(R u56 Z2890 56),(R u56 Z2890 56)⟩⟩,⟨⟨Z493,Z4083,(R Z7743 u28 28),Z493⟩,⟨Z1390,(R (R Z5204 u90 90) u117 117),Z1390,Z1390⟩,⟨Z2180,(R Z5817 u114 114),Z2180,Z2180⟩,⟨(R Z3120 u108 108),(R Z6840 u28 28),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),Z4403,(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨(R u80 Z1635 80),(R (R Z5334 u90 90) u114 114),(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨(R u107 Z2434 107),Z6080,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3413,Z7026,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3668,Z7278,(R u65 Z70 65)⟩,⟨Z1049,(R Z4803 u76 76),Z1049,Z1049⟩,⟨Z1871,(R Z5488 u114 114),Z1871,Z1871⟩,⟨(R (R Z2716 u84 84) u114 114),Z6488,(R (R Z2716 u84 84) u114 114),(R (R Z2716 u84 84) u114 114)⟩⟩,⟨⟨(R u7 Z338 7),Z3839,Z7586,(R u7 Z338 7)⟩,⟨(R u20 Z1183 20),Z4956,(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨(R u99 (R u71 Z2022 71) 99),Z5656,(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,⟨(R u57 Z2946 57),(R Z6738 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z599,(R Z4232 u114 114),(R Z7783 u108 108),Z599⟩,⟨(R (R Z1471 u30 30) u61 61),Z5233,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2257,Z5874,Z2257,Z2257⟩,⟨(R u126 Z3206 126),(R Z6874 u108 108),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u80 (R Z806 u76 76) 80),Z4523,(R u80 (R Z806 u76 76) 80),(R u80 (R Z806 u76 76) 80)⟩,⟨(R u1 Z1666 1),(R Z5356 u90 90),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u80 Z2500 80),Z6160,(R u80 Z2500 80),(R u80 Z2500 80)⟩,⟨Z3445,Z7057,Z3445,Z3445⟩⟩⟩,⟨⟨⟨Z194,Z3727,Z7365,Z194⟩,⟨Z1092,(R Z4838 u76 76),Z1092,Z1092⟩,⟨Z1924,Z5521,Z1924,Z1924⟩,⟨(R u62 Z2777 62),(R Z6538 u28 28),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u1 Z389 1),Z3878,(R Z7629 u108 108),(R u1 Z389 1)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z4985 u114 114),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2071,Z5700,Z2071,Z2071⟩,⟨(R u121 Z2962 121),Z6765,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z649,(R Z4287 u90 90),(R Z7850 u108 108),Z649⟩,⟨(R u126 Z1546 126),(R Z5264 u117 117),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R Z2318 u46 46) u61 61),Z5982,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨(R (R Z3315 u120 120) u127 127),Z6893,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R u65 Z851 65),Z4655,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1729,(R Z5380 u90 90),Z1729,Z1729⟩,⟨Z2584,Z6232,Z2584,Z2584⟩,⟨Z3515,Z7102,Z3515,Z3515⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3589,(R Z7163 u108 108),(R u65 Z21 65)⟩,⟨(R u20 Z924 20),(R Z4746 u76 76),(R u20 Z924 20),(R u20 Z924 20)⟩,⟨(R u107 (R u99 Z1799 99) 107),Z5423,(R u107 (R u99 Z1799 99) 107),(R u107 (R u99 Z1799 99) 107)⟩,⟨(R u99 Z2656 99),Z6370,(R u99 Z2656 99),(R u99 Z2656 99)⟩⟩,⟨⟨Z292,Z3775,(R Z7508 u108 108),Z292⟩,⟨Z1124,(R (R Z4883 u76 76) u114 114),Z1124,Z1124⟩,⟨Z1961,Z5590,Z1961,Z1961⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),Z6656,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z456,(R Z4024 u76 76),Z7707,Z456⟩,⟨Z1370,(R (R Z5043 u114 114) u117 117),Z1370,Z1370⟩,⟨(R u121 Z2126 121),(R Z5762 u114 114),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z6819 u28 28),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u80 Z692 80),(R Z4356 u117 117),(R u80 Z692 80),(R u80 Z692 80)⟩,⟨Z1600,(R Z5315 u90 90),Z1600,Z1600⟩,⟨(R u126 Z2393 126),Z6028,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3373,Z6965,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3620,Z7222,(R u1 Z41 1)⟩,⟨(R u20 Z980 20),(R (R Z4786 u76 76) u90 90),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1844,(R Z5460 u117 117),Z1844,Z1844⟩,⟨(R u56 (R u20 Z2679 20) 56),Z6440,(R u56 (R u20 Z2679 20) 56),(R u56 (R u20 Z2679 20) 56)⟩⟩,⟨⟨(R u71 Z321 71),Z3809,Z7541,(R u71 Z321 71)⟩,⟨(R u71 Z1158 71),(R Z4937 u90 90),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u7 Z1987 7),Z5627,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R u56 Z2899 56) u64 64),Z6717,(R (R u56 Z2899 56) u64 64),(R (R u56 Z2899 56) u64 64)⟩⟩,⟨⟨(R Z518 u43 43),(R Z4099 u114 114),(R (R Z7755 u28 28) u108 108),(R Z518 u43 43)⟩,⟨Z1427,Z5211,Z1427,Z1427⟩,⟨Z2187,(R Z5826 u114 114),Z2187,Z2187⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z6846 u28 28),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u71 Z745 71),Z4427,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u80 Z1640 80),(R Z5340 u90 90),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨Z2454,Z6104,Z2454,Z2454⟩,⟨Z3422,(R Z7033 u108 108),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3677,(R Z7289 u108 108),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1060,(R Z4811 u76 76),Z1060,Z1060⟩,⟨Z1888,(R (R Z5495 u114 114) u117 117),Z1888,Z1888⟩,⟨Z2725,Z6504,Z2725,Z2725⟩⟩,⟨⟨(R Z360 u16 16),Z3860,(R Z7591 u28 28),(R Z360 u16 16)⟩,⟨(R u56 (R u20 Z1195 20) 56),Z4964,(R u56 (R u20 Z1195 20) 56),(R u56 (R u20 Z1195 20) 56)⟩,⟨(R u56 Z2036 56),(R Z5666 u114 114),(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R u121 Z2950 121),(R Z6744 u108 108),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z620,(R Z4240 u117 117),(R Z7804 u108 108),Z620⟩,⟨Z1487,Z5240,Z1487,Z1487⟩,⟨Z2261,Z5918,Z2261,Z2261⟩,⟨(R u126 Z3210 126),(R Z6878 u108 108),(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨(R u80 (R Z810 u76 76) 80),(R Z4539 u117 117),(R u80 (R Z810 u76 76) 80),(R u80 (R Z810 u76 76) 80)⟩,⟨(R u65 Z1692 65),(R Z5363 u90 90),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2512 57),Z6172,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3452,Z7083,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3735,(R Z7384 u108 108),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1101 u30 30),(R (R Z4845 u76 76) u117 117),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z1931,Z5530,Z1931,Z1931⟩,⟨(R u62 (R u56 Z2786 56) 62),(R Z6560 u28 28),(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩⟩,⟨⟨(R u1 Z405 1),Z3882,(R Z7649 u28 28),(R u1 Z405 1)⟩,⟨(R u57 Z1248 57),Z4992,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2079 u120 120),Z5712,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6795,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z657,(R Z4295 u90 90),Z657,Z657⟩,⟨(R u63 Z1557 63),(R Z5271 u114 114),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨Z2325,Z5988,Z2325,Z2325⟩,⟨Z3321,Z6898,Z3321,Z3321⟩⟩,⟨⟨Z859,(R Z4688 u114 114),Z859,Z859⟩,⟨Z1738,(R (R Z5393 u90 90) u117 117),Z1738,Z1738⟩,⟨Z2620,Z6252,Z2620,Z2620⟩,⟨Z3522,Z7107,Z3522,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3595,(R Z7167 u108 108),(R u65 Z29 65)⟩,⟨Z956,(R Z4769 u76 76),Z956,Z956⟩,⟨Z1818,Z5432,Z1818,Z1818⟩,⟨Z2661,Z6392,Z2661,Z2661⟩⟩,⟨⟨Z296,Z3782,Z7516,Z296⟩,⟨Z1128,(R (R (R Z4890 u76 76) u114 114) u117 117),Z1128,Z1128⟩,⟨Z1966,Z5596,Z1966,Z1966⟩,⟨(R (R Z2876 u120 120) u127 127),Z6672,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨Z473,Z4055,(R Z7723 u108 108),Z473⟩,⟨Z1376,(R Z5195 u90 90),Z1376,Z1376⟩,⟨Z2145,Z5769,Z2145,Z2145⟩,⟨(R Z3092 u64 64),(R Z6829 u28 28),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨Z705,Z4379,Z705,Z705⟩,⟨(R Z1604 u127 127),(R Z5320 u90 90),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u63 Z2409 63),Z6037,(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3382,Z6981,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3637,Z7243,(R u65 Z62 65)⟩,⟨(R u20 Z989 20),(R (R Z4791 u76 76) u90 90),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R u99 Z1850 99),(R Z5467 u114 114),(R u99 Z1850 99),(R u99 Z1850 99)⟩,⟨(R u56 Z2683 56),Z6452,(R u56 Z2683 56),(R u56 Z2683 56)⟩⟩,⟨⟨(R u71 Z326 71),Z3828,(R Z7562 u108 108),(R u71 Z326 71)⟩,⟨(R u71 Z1167 71),(R Z4941 u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2007 71),(R Z5634 u117 117),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R u56 Z2904 56) u64 64),Z6726,(R (R u56 Z2904 56) u64 64),(R (R u56 Z2904 56) u64 64)⟩⟩,⟨⟨(R (R Z540 u67 67) u76 76),(R Z4192 u90 90),(R Z7761 u28 28),(R (R Z540 u67 67) u76 76)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z5216 u114 114),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R u107 (R u99 Z2232 99) 107),(R (R Z5839 u114 114) u117 117),(R u107 (R u99 Z2232 99) 107),(R u107 (R u99 Z2232 99) 107)⟩,⟨(R u126 Z3198 126),Z6855,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u80 Z787 80),Z4443,(R u80 Z787 80),(R u80 Z787 80)⟩,⟨(R u80 Z1644 80),(R Z5345 u90 90),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R (R (R Z2478 u16 16) u46 46) u64 64),Z6120,(R (R (R Z2478 u16 16) u46 46) u64 64),(R (R (R Z2478 u16 16) u46 46) u64 64)⟩,⟨Z3428,Z7041,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3696,(R Z7322 u28 28),(R u20 Z160 20)⟩,⟨(R Z1074 u117 117),(R (R Z4820 u76 76) u114 114),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z1897,Z5509,Z1897,Z1897⟩,⟨Z2735,(R Z6520 u108 108),Z2735,Z2735⟩⟩,⟨⟨(R u71 Z364 71),Z3864,(R Z7595 u28 28),(R u71 Z364 71)⟩,⟨(R u56 (R u20 Z1201 20) 56),(R Z4973 u114 114),(R u56 (R u20 Z1201 20) 56),(R u56 (R u20 Z1201 20) 56)⟩,⟨(R u56 Z2047 56),(R Z5681 u114 114),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u121 Z2954 121),Z6752,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z628,(R Z4263 u90 90),(R Z7813 u108 108),Z628⟩,⟨Z1497,Z5245,Z1497,Z1497⟩,⟨(R Z2267 u43 43),Z5962,(R Z2267 u43 43),(R Z2267 u43 43)⟩,⟨(R u63 Z3231 63),Z6884,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R u1 Z823 1),(R Z4575 u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u99 (R u65 Z1700 65) 99),(R Z5368 u90 90),(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨(R u121 Z2547 121),Z6192,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3458,Z7089,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z3741,Z7391,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1105,(R (R Z4853 u76 76) u114 114),Z1105,Z1105⟩,⟨(R Z1945 u46 46),Z5543,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u62 Z2792 62),(R Z6568 u28 28),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u65 Z422 65),Z3886,(R Z7663 u108 108),(R u65 Z422 65)⟩,⟨(R u121 Z1279 121),(R Z5006 u114 114),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2083,(R Z5728 u117 117),Z2083,Z2083⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6800,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),(R Z4307 u90 90),(R (R (R Z676 u16 16) u30 30) u46 46),(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨(R u63 Z1566 63),(R Z5286 u114 114),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2342,Z5996,Z2342,Z2342⟩,⟨Z3331,Z6909,Z3331,Z3331⟩⟩,⟨⟨(R u20 Z875 20),Z4704,(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1751,(R (R Z5399 u90 90) u117 117),Z1751,Z1751⟩,⟨Z2640,Z6272,Z2640,Z2640⟩,⟨Z3531,Z7123,Z3531,Z3531⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39166 ok39166)
