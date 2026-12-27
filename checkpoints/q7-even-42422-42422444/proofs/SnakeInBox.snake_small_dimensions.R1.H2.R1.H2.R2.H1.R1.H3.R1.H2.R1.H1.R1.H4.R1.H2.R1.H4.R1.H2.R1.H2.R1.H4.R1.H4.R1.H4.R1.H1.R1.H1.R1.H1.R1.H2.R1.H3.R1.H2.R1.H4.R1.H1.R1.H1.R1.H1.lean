import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1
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
private def s36166 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3318163) (lf 7305793443383040573466) (lf 90117)) (node (lf 26940786647049) (lf 109963645616186) (lf 26940786647049) (lf 26940786647049)) (node (lf 15503777987) (lf 8265096213702441074752) (lf 15503777987) (lf 15503777987)) (node (lf 2040039) (lf 84669777526792) (lf 2040039) (lf 2040039))) (node (node (lf 1269899) (lf 981868290710913048) (lf 855785095410728998) (lf 1269899)) (node (lf 1369129474381430828) (lf 100059182432296) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 6375989323) (lf 134700509380616) (lf 6375989323) (lf 6375989323)) (node (lf 17114800375) (lf 114356591919112) (lf 17114800375) (lf 17114800375))) (node (node (lf 83572884127876) (lf 837769590141796363) (lf 83572884127876) (lf 83572884127876)) (node (lf 105016045559979) (lf 9371810775139363586092) (lf 105016045559979) (lf 105016045559979)) (node (lf 16577716423) (lf 1103473178908606496) (lf 16577716423) (lf 16577716423)) (node (lf 3514795) (lf 747678904554274836) (lf 3514795) (lf 3514795))) (node (node (lf 123708011454623) (lf 7822320290746845429784) (lf 123708011454623) (lf 123708011454623)) (node (lf 106115691389089) (lf 1144034160575987764) (lf 106115691389089) (lf 106115691389089)) (node (lf 140202833862863) (lf 936856482887630916) (lf 140202833862863) (lf 140202833862863)) (node (lf 3244337) (lf 891797393312530454) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1597573) (lf 3457383) (lf 7305676353091263610912) (lf 1597573)) (node (lf 26941055131685) (lf 136352327729216) (lf 26941055131685) (lf 26941055131685)) (node (lf 1646791) (lf 8486457146985404858440) (lf 1646791) (lf 1646791)) (node (lf 69826438291503) (lf 909817289648668680) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 385055) (lf 12885426187) (lf 909818391576526886) (lf 385055)) (node (lf 12550856883) (lf 1116994970222805032) (lf 12550856883) (lf 12550856883)) (node (lf 12396644407632502292552) (lf 134705073340424) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 1040507) (lf 666609718046916620) (lf 1040507) (lf 1040507))) (node (node (lf 18143619768329) (lf 112159246549068) (lf 18143619768329) (lf 18143619768329)) (node (lf 12953559213) (lf 954863182198259764) (lf 12953559213) (lf 12953559213)) (node (lf 16711950489) (lf 1103489671851704356) (lf 16711950489) (lf 16711950489)) (node (lf 3244303) (lf 7231844334202947633172) (lf 3244303) (lf 3244303))) (node (node (lf 11208532131) (lf 12482723880) (lf 11208532131) (lf 11208532131)) (node (lf 9445602263833815416992) (lf 900819987743703094) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1585320401323032608) (lf 693631310173929480) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3522875) (lf 882795691481792534) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1409392645) (lf 3424633) (lf 7453376406470775062560) (lf 1409392645)) (node (lf 97318390243469) (lf 139651667968076) (lf 97318390243469) (lf 97318390243469)) (node (lf 1679437) (lf 9150539935839179931724) (lf 1679437) (lf 1679437)) (node (lf 1007699) (lf 101166881308680) (lf 1007699) (lf 1007699))) (node (node (lf 1695903) (lf 1138788) (lf 891817192172601406) (lf 1695903)) (node (lf 11437260579116744491030) (lf 119853479051304) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1728595) (lf 720657312494387220) (lf 1728595) (lf 1728595)) (node (lf 14093884496544902529118) (lf 6493974566855176880140) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 120409073901723) (lf 102264782405656) (lf 120409073901723) (lf 120409073901723)) (node (lf 106115691405495) (lf 1144016568389681204) (lf 106115691405495) (lf 106115691405495)) (node (lf 999920078253867210) (lf 1103503965637296166) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3162395) (lf 7305658332095684329492) (lf 3162395) (lf 3162395))) (node (node (lf 55528894341157) (lf 112161729380396) (lf 55528894341157) (lf 55528894341157)) (node (lf 1613893) (lf 9150449853951027707962) (lf 1613893) (lf 1613893)) (node (lf 1859683) (lf 738671705165299720) (lf 1859683) (lf 1859683)) (node (lf 3211591) (lf 999895880608120854) (lf 3211591) (lf 3211591)))) (node (node (node (lf 581639) (lf 3408255) (lf 882806693040783396) (lf 581639)) (node (lf 4228243495) (lf 15435874404) (lf 4228243495) (lf 4228243495)) (node (lf 121509793849485) (lf 8486511200076538052698) (lf 121509793849485) (lf 121509793849485)) (node (lf 1108019663920054450) (lf 909831583300042760) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 3422740499) (lf 123154362794024) (lf 7674737351848366751806) (lf 3422740499)) (node (lf 1107989974220161190) (lf 94564711301164) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 12544308438262509879316) (lf 93466743095318) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 17249018081) (lf 747674511339733004) (lf 17249018081) (lf 17249018081))) (node (node (lf 6375596055) (lf 9371720692151699734552) (lf 6375596055) (lf 6375596055)) (node (lf 7084410014100092207262) (lf 954875276826345524) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 14832804045) (lf 134702926594110) (lf 14832804045) (lf 14832804045)) (node (lf 3309863) (lf 999900282278887444) (lf 3309863) (lf 3309863))) (node (node (lf 56628540137507) (lf 819252) (lf 56628540137507) (lf 56628540137507)) (node (lf 117111747322053) (lf 8486484160886587736122) (lf 117111747322053) (lf 117111747322053)) (node (lf 1892455) (lf 96760244649992) (lf 1892455) (lf 1892455)) (node (lf 3178833) (lf 999906875724562454) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 548871) (lf 3490145) (lf 6493992592248802672672) (lf 548871)) (node (lf 90067113590792198824411146) (lf 123157785346106) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 44535120453701) (lf 9371954901322555981888) (lf 44535120453701) (lf 44535120453701)) (node (lf 16644882632) (lf 101165807435784) (lf 16644882632) (lf 16644882632))) (node (node (lf 1206988890263601156) (lf 1116976279532273688) (lf 936849888703545382) (lf 1206988890263601156)) (node (lf 106114751766673) (lf 116553870114856) (lf 106114751766673) (lf 106114751766673)) (node (lf 7449862223) (lf 134701180551176) (lf 7449862223) (lf 7449862223)) (node (lf 2089207) (lf 5903624713299868942348) (lf 2089207) (lf 2089207))) (node (node (lf 116558232961156) (lf 1008908577555300359) (lf 116558232961156) (lf 116558232961156)) (node (lf 103916399583387) (lf 8265060173910305767468) (lf 103916399583387) (lf 103916399583387)) (node (lf 2040021) (lf 1103486373048336416) (lf 2040021) (lf 2040021)) (node (lf 3211529) (lf 891794094777614356) (lf 3211529) (lf 3211529))) (node (node (lf 864779649745617040) (lf 9150485864056349065240) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 106115557171377) (lf 126450683117620) (lf 106115557171377) (lf 106115557171377)) (node (lf 14967070879) (lf 1103496271203270726) (lf 14967070879) (lf 14967070879)) (node (lf 3424565) (lf 747685501624123414) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1204363) (lf 3285391) (lf 7674638256163890004000) (lf 1204363)) (node (lf 26941055082509) (lf 119860189937736) (lf 26941055082509) (lf 26941055082509)) (node (lf 1712329) (lf 981894676641169480) (lf 1712329) (lf 1712329)) (node (lf 13503584176538181550126) (lf 855775192826560520) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1187979) (lf 13690830855) (lf 855785096081817648) (lf 1187979)) (node (lf 12550824083) (lf 918844280247222312) (lf 12550824083) (lf 12550824083)) (node (lf 114912858317001) (lf 1103469879031496716) (lf 114912858317001) (lf 114912858317001)) (node (lf 1007709) (lf 792710503452557324) (lf 1007709) (lf 1007709))) (node (node (lf 101715631349909) (lf 1035944471588290644) (lf 101715631349909) (lf 101715631349909)) (node (lf 35738356244527) (lf 1035927976698888244) (lf 35738356244527) (lf 35738356244527)) (node (lf 52232909905947) (lf 936838890701586468) (lf 52232909905947) (lf 52232909905947)) (node (lf 3178773) (lf 720657311621971988) (lf 3178773) (lf 3178773))) (node (node (lf 11476983971) (lf 14227767336) (lf 11476983971) (lf 11476983971)) (node (lf 5033746499) (lf 9371864823832450269238) (lf 5033746499) (lf 5033746499)) (node (lf 17248821471) (lf 765688905285599240) (lf 17248821471) (lf 17248821471)) (node (lf 3326271) (lf 90167335747606) (lf 3326271) (lf 3326271)))) (node (node (node (lf 4630683653) (lf 3539321) (lf 7231871364596804927524) (lf 4630683653)) (node (lf 792728653582860428) (lf 126458065109076) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 42336231399437) (lf 1008918473428697164) (lf 42336231399437) (lf 42336231399437)) (node (lf 679987) (lf 909823886718533640) (lf 679987) (lf 679987))) (node (node (lf 11879456909) (lf 16643981323) (lf 891820490707484740) (lf 11879456909)) (node (lf 11437512784544503480342) (lf 1144037459110920232) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1745107) (lf 134702523645972) (lf 1745107) (lf 1745107)) (node (lf 141304358756543) (lf 7674566187574735667212) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 981886983952621706) (lf 116558433779736) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 106115691372719) (lf 981890277923356724) (lf 106115691372719) (lf 106115691372719)) (node (lf 1810525) (lf 792727001160351786) (lf 1810525) (lf 1810525)) (node (lf 3326235) (lf 7231889370199221420052) (lf 3326235) (lf 3326235))) (node (node (lf 94569074278532) (lf 11543543852) (lf 94569074278532) (lf 94569074278532)) (node (lf 55530505150531) (lf 900822186766958650) (lf 55530505150531) (lf 55530505150531)) (node (lf 15504007363) (lf 855765297221763080) (lf 15504007363) (lf 15504007363)) (node (lf 3342663) (lf 108863999754262) (lf 3342663) (lf 3342663)))) (node (node (node (lf 40134925950981) (lf 1105931) (lf 7674701308757696561188) (lf 40134925950981)) (node (lf 11879702695) (lf 139654620758136) (lf 11879702695) (lf 11879702695)) (node (lf 121509793800333) (lf 1144034160576069722) (lf 121509793800333) (lf 121509793800333)) (node (lf 958549) (lf 891820483057057800) (lf 958549) (lf 958549))) (node (node (lf 14161191059) (lf 139646432772107) (lf 14161191059) (lf 14161191059)) (node (lf 105565532897432) (lf 6863008545114027376684) (lf 105565532897432) (lf 105565532897432)) (node (lf 14295916741) (lf 134703328296982) (lf 14295916741) (lf 14295916741)) (node (lf 17248821441) (lf 7305703363693911605260) (lf 17248821441) (lf 17248821441))) (node (node (lf 14966595743) (lf 6863008534118911098904) (lf 14966595743) (lf 14966595743)) (node (lf 9371810785588483047582) (lf 1035940071326974004) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 69825498701915) (lf 134705074077790) (lf 69825498701915) (lf 69825498701915)) (node (lf 3522857) (lf 7674728321559367811092) (lf 3522857) (lf 3522857))) (node (node (lf 88859811120682653817520134) (lf 102266795671606) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 7822338331541218279556) (lf 1116994970223149114) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 13208400242012121219142) (lf 111055640641544) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3342673) (lf 936859778536783894) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 286739) (lf 3375461) (lf 7305649331493499338784) (lf 286739)) (node (lf 11745468587) (lf 139650460008506) (lf 11745468587) (lf 11745468587)) (node (lf 1477224663142154308) (lf 7822338331533634011208) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 1654954) (lf 909815090625380360) (lf 1654954) (lf 1654954))) (node (node (lf 112711552868493) (lf 11543085063) (lf 7305793449980110340134) (lf 112711552868493)) (node (lf 864788446912544912) (lf 126450682724392) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 13893198023) (lf 16443179016) (lf 13893198023) (lf 13893198023)) (node (lf 2023607) (lf 6493920523659648335884) (lf 2023607) (lf 2023607))) (node (node (lf 84022336846697872777953286) (lf 918839886160166976) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 102816351084699) (lf 9371927868729675431980) (lf 102816351084699) (lf 102816351084699)) (node (lf 1843353) (lf 1103503965234642976) (lf 1843353) (lf 1843353)) (node (lf 3326217) (lf 81371242610708) (lf 3326217) (lf 3326217))) (node (node (lf 8265006124671624741008) (lf 9371864807339775852568) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 141300197695665) (lf 7822257256844736544822) (lf 141300197695665) (lf 141300197695665)) (node (lf 17114587295) (lf 1103503968053215306) (lf 17114587295) (lf 17114587295)) (node (lf 3359031) (lf 882793492458504214) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1597587) (lf 3359091) (lf 909828290536620064) (lf 1597587)) (node (lf 11068532859376786243596) (lf 136352864600136) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 12175256455500754599946) (lf 8486511190180933402696) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1712305) (lf 936839987327189000) (lf 1712305) (lf 1712305))) (node (node (lf 1695889) (lf 14227767307) (lf 7305766433879904206896) (lf 1695889)) (node (lf 1387172460461703188) (lf 1117002666804314152) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 14027432137) (lf 134702523580428) (lf 14027432137) (lf 14027432137)) (node (lf 2105565) (lf 909804095509020684) (lf 2105565) (lf 2105565))) (node (node (lf 101165808427156) (lf 1035951068658057312) (lf 101165808427156) (lf 101165808427156)) (node (lf 69823350956087) (lf 900822184887795764) (lf 69823350956087) (lf 69823350956087)) (node (lf 104576584825608357357895706) (lf 1103475378334548006) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3211543) (lf 7010501419716539875348) (lf 3211543) (lf 3211543))) (node (node (lf 15235113123) (lf 15435874344) (lf 15235113123) (lf 15235113123)) (node (lf 13624713411) (lf 1008906378800791606) (lf 13624713411) (lf 13624713411)) (node (lf 15101305041) (lf 891789696731021320) (lf 15101305041) (lf 15101305041)) (node (lf 3440961) (lf 891803990382395414) (lf 3440961) (lf 3440961)))) (node (node (node (lf 13221601413) (lf 3391869) (lf 828755800930730020) (lf 13221601413)) (node (lf 1433647) (lf 14630551642) (lf 1433647) (lf 1433647)) (node (lf 100344827939109294114947140) (lf 1144026463994675276) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 2007251) (lf 107764488110088) (lf 2007251) (lf 2007251))) (node (node (lf 14027202705) (lf 3489988619) (lf 107764488454212) (lf 14027202705)) (node (lf 135802102669479) (lf 819749693805723692) (lf 135802102669479) (lf 135802102669479)) (node (lf 1794259) (lf 936830094205911060) (lf 1794259) (lf 1794259)) (node (lf 1153061708849987774) (lf 7674584201973245181964) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 2214846491) (lf 126454038577176) (lf 2214846491) (lf 2214846491)) (node (lf 140200686117023) (lf 918844280247222324) (lf 140200686117023) (lf 140200686117023)) (node (lf 6510321749) (lf 134702523875376) (lf 6510321749) (lf 6510321749)) (node (lf 3277089) (lf 7453277320681902964756) (lf 3277089) (lf 3277089))) (node (node (lf 94569074278532) (lf 12214255668) (lf 94569074278532) (lf 94569074278532)) (node (lf 55531042054213) (lf 8043699252721969889338) (lf 55531042054213) (lf 55531042054213)) (node (lf 59930162520133) (lf 936830091722391560) (lf 59930162520133) (lf 59930162520133)) (node (lf 3195211) (lf 12348932118) (lf 3195211) (lf 3195211)))) (node (node (node (lf 9740205152082650513412) (lf 116557292929035) (lf 7674737337554715590692) (lf 9740205152082650513412)) (node (lf 12819226791) (lf 864785690750451752) (lf 12819226791) (lf 12819226791)) (node (lf 990904631520952460) (lf 1144037459110953056) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2023543) (lf 107759522054152) (lf 2023543) (lf 2023543))) (node (node (lf 1220629) (lf 1116987274648551468) (lf 1220629) (lf 1220629)) (node (lf 1116998273120780440) (lf 9371765739143089799212) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 14295802005) (lf 134705073340438) (lf 14295802005) (lf 14295802005)) (node (lf 3219847) (lf 7305766414088694906892) (lf 3219847) (lf 3219847))) (node (node (lf 1318945) (lf 7084387477402337886232) (lf 1318945) (lf 1318945)) (node (lf 175926223028272) (lf 1008922871206674484) (lf 175926223028272) (lf 175926223028272)) (node (lf 12913153249393756454942) (lf 1103490773108179006) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3309867) (lf 7674737328758622568468) (lf 3309867) (lf 3309867))) (node (node (lf 819750800901554310) (lf 116560447045686) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 954875284611965060) (lf 900825485301841984) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 15504007367) (lf 720660604922314760) (lf 15504007367) (lf 15504007367)) (node (lf 3490133) (lf 828750302701420570) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 1106053) (lf 3506533) (lf 828753601639006240) (lf 1106053)) (node (lf 12550791339) (lf 119859653066816) (lf 12550791339) (lf 12550791339)) (node (lf 13490512069) (lf 9150503904843137646664) (lf 13490512069) (lf 13490512069)) (node (lf 7315693613) (lf 765702099425329160) (lf 7315693613) (lf 7315693613))) (node (node (lf 7527046280383705464964) (lf 1105972) (lf 882796793812254758) (lf 7527046280383705464964)) (node (lf 3557187619) (lf 1116992771199516712) (lf 3557187619) (lf 3557187619)) (node (lf 1712209) (lf 134703730999304) (lf 1712209) (lf 1712209)) (node (lf 206716307161204) (lf 7305577262904345001996) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 10256632915856606773254) (lf 918844284206678088) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 846779546229620890) (lf 1116987273641754668) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 15101239497) (lf 134702523777060) (lf 15101239497) (lf 15101239497)) (node (lf 3260685) (lf 6051252713483388846100) (lf 3260685) (lf 3260685))) (node (node (lf 2885984291) (lf 1116976278525476888) (lf 2885984291) (lf 2885984291)) (node (lf 9445602264933595545776) (lf 8265006136212335362102) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 53332689952801) (lf 114357464580176) (lf 53332689952801) (lf 53332689952801)) (node (lf 3359035) (lf 87968312459286) (lf 3359035) (lf 3359035)))) (node (node (node (lf 872488965) (lf 3162487) (lf 7453367399271520305184) (lf 872488965)) (node (lf 103915460059301) (lf 123158993305676) (lf 103915460059301) (lf 103915460059301)) (node (lf 13758980291) (lf 9150620998433449492552) (lf 13758980291) (lf 13758980291)) (node (lf 974947) (lf 882798990016725000) (lf 974947) (lf 974947))) (node (node (lf 1302663) (lf 15033171979) (lf 8191237171017337569328) (lf 1302663)) (node (lf 30239992635415) (lf 1008922871206674472) (lf 30239992635415) (lf 30239992635415)) (node (lf 15101206729) (lf 1103503963892465676) (lf 15101206729) (lf 15101206729)) (node (lf 1810621) (lf 828747003226963980) (lf 1810621) (lf 1810621))) (node (node (lf 10404224882845061103626) (lf 10200875032) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 69823216672815) (lf 1008908577555300404) (lf 69823216672815) (lf 69823216672815)) (node (lf 121510733373595) (lf 1103489671985922086) (lf 121510733373595) (lf 121510733373595)) (node (lf 3326231) (lf 6272640663966070390804) (lf 3326231) (lf 3326231))) (node (node (lf 55528894275619) (lf 100067101294636) (lf 55528894275619) (lf 55528894275619)) (node (lf 14161600707) (lf 9371981917422762115126) (lf 14161600707) (lf 14161600707)) (node (lf 15101206689) (lf 76973196017672) (lf 15101206689) (lf 15101206689)) (node (lf 3178821) (lf 101166881308694) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1105927) (lf 3506557) (lf 7231916400593078714404) (lf 1105927)) (node (lf 7449485359) (lf 15033204832) (lf 7449485359) (lf 7449485359)) (node (lf 121510062301387) (lf 1008922871475208276) (lf 121510062301387) (lf 121510062301387)) (node (lf 2023603) (lf 122058139484168) (lf 2023603) (lf 2023603))) (node (node (lf 1812111379) (lf 112159246352424) (lf 108864000081990) (lf 1812111379)) (node (lf 9076653869361651925158) (lf 918828887084269612) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14698569875) (lf 134700912082966) (lf 14698569875) (lf 14698569875)) (node (lf 2105599) (lf 7231871351402665394188) (lf 2105599) (lf 2105599))) (node (node (lf 2080595991) (lf 83566373699608) (lf 2080595991) (lf 2080595991)) (node (lf 140200551866543) (lf 109957874253876) (lf 140200551866543) (lf 140200551866543)) (node (lf 14832853205) (lf 1103492971191943216) (lf 14832853205) (lf 14832853205)) (node (lf 3162407) (lf 882806691967041556) (lf 3162407) (lf 3162407))) (node (node (lf 56627600613411) (lf 13690830900) (lf 56627600613411) (lf 56627600613411)) (node (lf 97926681079912863791333380) (lf 954865382295502906) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 13134604257418382426148) (lf 87963077885960) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3342667) (lf 999903577189629974) (lf 3342667) (lf 3342667)))) (node (node (node (lf 221195) (lf 10200743947) (lf 828759099599880230) (lf 221195)) (node (lf 35737416622121) (lf 94564711235624) (lf 35737416622121) (lf 35737416622121)) (node (lf 5436465223) (lf 81371712356360) (lf 5436465223) (lf 5436465223)) (node (lf 8523800679) (lf 108859033698312) (lf 8523800679) (lf 8523800679))) (node (node (lf 46732801122309) (lf 126450682724359) (lf 46732801122309) (lf 46732801122309)) (node (lf 11585104751532957909034) (lf 8043618180232095678508) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1827015) (lf 1103489671180615706) (lf 1827015) (lf 1827015)) (node (lf 3285391) (lf 7674737324360576057356) (lf 3285391) (lf 3285391))) (node (node (lf 1297071879269629976) (lf 7527136356769936703512) (lf 1297071879269629976) (lf 1297071879269629976)) (node (lf 106115691421881) (lf 1144030862041055284) (lf 106115691421881) (lf 106115691421881)) (node (lf 123710025195727) (lf 1103490773510832196) (lf 123710025195727) (lf 123710025195727)) (node (lf 3457325) (lf 909808495971876884) (lf 3457325) (lf 3457325))) (node (node (lf 8486322024707295297670) (lf 126456051843126) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12027628456416746422278) (lf 918839883811356736) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 15503777959) (lf 891797393312530440) (lf 15503777959) (lf 15503777959)) (node (lf 3440987) (lf 828755800259641370) (lf 3440987) (lf 3440987)))))) (node (node (node (node (node (lf 155653) (lf 3342687) (lf 7674728324857902694426) (lf 155653)) (node (lf 1333091880732508196) (lf 112162668904506) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 15503843527) (lf 9371900858127027437632) (lf 15503843527) (lf 15503843527)) (node (lf 1892553) (lf 738678302235164680) (lf 1892553) (lf 1892553))) (node (node (lf 1400971) (lf 1008889888475185176) (lf 882806693175001126) (lf 1400971)) (node (lf 1369129474381430824) (lf 102258474123304) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 7449731147) (lf 87968782221320) (lf 7449731147) (lf 7449731147)) (node (lf 2040055) (lf 122053173428232) (lf 2040055) (lf 2040055))) (node (node (lf 954846693886673028) (lf 1008906381149601846) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 105016045559963) (lf 7527172396562072010796) (lf 105016045559963) (lf 105016045559963)) (node (lf 135254830104774) (lf 1103478676466827296) (lf 135254830104774) (lf 135254830104774)) (node (lf 3547567) (lf 792714901499068436) (lf 3547567) (lf 3547567))) (node (node (lf 106113677861009) (lf 8043681219631762702360) (lf 106113677861009) (lf 106113677861009)) (node (lf 106115691323553) (lf 123152013983796) (lf 106115691323553) (lf 106115691323553)) (node (lf 140202833862815) (lf 1103503967650562116) (lf 140202833862815) (lf 140202833862815)) (node (lf 3309873) (lf 936833390257324054) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1204359) (lf 3244397) (lf 828759099197227040) (lf 1204359)) (node (lf 26941055131661) (lf 139650862661696) (lf 26941055131661) (lf 26941055131661)) (node (lf 14027399365) (lf 9150539933640156676168) (lf 14027399365) (lf 14027399365)) (node (lf 1648386740300070958) (lf 936838887815544840) (lf 1648386740300070958) (lf 1648386740300070958))) (node (node (lf 647199) (lf 13422362631) (lf 828759099868315690) (lf 647199)) (node (lf 12282388643) (lf 1008911876090232872) (lf 12282388643) (lf 12282388643)) (node (lf 1513254010252525640) (lf 16442572808) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 1007707) (lf 720652908340887564) (lf 1007707) (lf 1007707))) (node (node (lf 18143619751945) (lf 112156897542155) (lf 18143619751945) (lf 18143619751945)) (node (lf 105565801365676) (lf 981884780365135924) (lf 105565801365676) (lf 105565801365676)) (node (lf 1117015867118911640) (lf 1103490771363348516) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 3260687) (lf 7305631310497920057364) (lf 3260687) (lf 3260687))) (node (node (lf 11476967587) (lf 12885426216) (lf 11476967587) (lf 11476967587)) (node (lf 1597507) (lf 9150485880549023481910) (lf 1597507) (lf 1597507)) (node (lf 15101321437) (lf 720652908340805640) (lf 15101321437) (lf 15101321437)) (node (lf 3162431) (lf 891802890870751254) (lf 3162431) (lf 3162431)))) (node (node (node (lf 2483134469) (lf 3449251) (lf 7674737335355692335136) (lf 2483134469)) (node (lf 103915728511117) (lf 119860995244116) (lf 103915728511117) (lf 103915728511117)) (node (lf 44535388921925) (lf 8265123241897275113548) (lf 44535388921925) (lf 44535388921925)) (node (lf 1007667) (lf 855780690384781320) (lf 1007667) (lf 1007667))) (node (node (lf 1695919) (lf 15435874315) (lf 909831590682116158) (lf 1695919)) (node (lf 11437512784544503578662) (lf 1144034160575987752) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 6107603027) (lf 1103472078591655956) (lf 6107603027) (lf 6107603027)) (node (lf 14093884496544902529086) (lf 828750301761896460) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 120409073868947) (lf 105563317338136) (lf 120409073868947) (lf 120409073868947)) (node (lf 106115691405487) (lf 900825483422728244) (lf 106115691405487) (lf 106115691405487)) (node (lf 999920078253867162) (lf 134701315375142) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3195163) (lf 7453232284685629177876) (lf 3195163) (lf 3195163))) (node (node (lf 55528894275589) (lf 116559775957036) (lf 55528894275589) (lf 55528894275589)) (node (lf 42336097181763) (lf 7527172404258653405242) (lf 42336097181763) (lf 42336097181763)) (node (lf 6913040483) (lf 747678904554258440) (lf 6913040483) (lf 6913040483)) (node (lf 3227975) (lf 96764405612566) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1368199) (lf 3441023) (lf 891813892295540772) (lf 1368199)) (node (lf 7449468967) (lf 16643981412) (lf 7449468967) (lf 7449468967)) (node (lf 121510062301381) (lf 9150593986731289870426) (lf 121510062301381) (lf 121510062301381)) (node (lf 2007157) (lf 936853181466918920) (lf 2007157) (lf 2007157))) (node (node (lf 5570224147) (lf 9060515880) (lf 8191291225207982391364) (lf 5570224147)) (node (lf 106115288719513) (lf 1035922479140732972) (lf 106115288719513) (lf 106115288719513)) (node (lf 12544308434414017740820) (lf 134701985955862) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 17249018049) (lf 828755799320117260) (lf 17249018049) (lf 17249018049))) (node (node (lf 6375858207) (lf 900803493190074392) (lf 6375858207) (lf 6375858207)) (node (lf 9371810785588751548590) (lf 981896874993221684) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 1008927827197329612) (lf 134703329247300) (lf 1008927827197329612) (lf 1008927827197329612)) (node (lf 3326247) (lf 101165002768404) (lf 3326247) (lf 3326247))) (node (node (lf 56628540203047) (lf 15435874356) (lf 56628540203047) (lf 56628540203047)) (node (lf 112713432342661) (lf 9371927876426256826426) (lf 112713432342661) (lf 112713432342661)) (node (lf 56631493189671) (lf 12348211208) (lf 56631493189671) (lf 56631493189671)) (node (lf 3211601) (lf 107759522054166) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 155659) (lf 3514795) (lf 828752502127362080) (lf 155659)) (node (lf 10994466657705893576714) (lf 12483067962) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 40136939708425) (lf 1035933474257403968) (lf 40136939708425) (lf 40136939708425)) (node (lf 15235375275) (lf 855771894291628040) (lf 15235375275) (lf 15235375275))) (node (node (lf 1207006482449645572) (lf 1143997877296545816) (lf 999900283486847014) (lf 1207006482449645572)) (node (lf 12953460909) (lf 119852807651368) (lf 12953460909) (lf 12953460909)) (node (lf 14027448523) (lf 134701314785288) (lf 14027448523) (lf 14027448523)) (node (lf 17114783927) (lf 6051198665889813790732) (lf 17114783927) (lf 17114783927))) (node (node (lf 116558434312324) (lf 1008908577555300363) (lf 116558434312324) (lf 116558434312324)) (node (lf 105015911276715) (lf 9150503889449974857772) (lf 105015911276715) (lf 105015911276715)) (node (lf 1745049) (lf 1103489671583268896) (lf 1745049) (lf 1745049)) (node (lf 3227913) (lf 909808493555531796) (lf 3227913) (lf 3227913))) (node (node (lf 1008894837821472912) (lf 9371846792941266337816) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 106115557171361) (lf 136347495727156) (lf 106115557171361) (lf 106115557171361)) (node (lf 140202699612367) (lf 1103503967784779846) (lf 140202699612367) (lf 140202699612367)) (node (lf 3473717) (lf 792721498568917014) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1335435) (lf 3309935) (lf 855785095008075808) (lf 1335435)) (node (lf 11068262641749675245580) (lf 123158724870216) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 1663051) (lf 9150566955237920948296) (lf 1663051) (lf 1663051)) (node (lf 13503584176538181550126) (lf 882796790993436680) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1187975) (lf 13690830859) (lf 882806693846089776) (lf 1187975)) (node (lf 837769598262853778) (lf 954873077803057192) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 14027448525) (lf 1103472078054785036) (lf 14027448525) (lf 14027448525)) (node (lf 893021) (lf 101164465176588) (lf 893021) (lf 893021))) (node (node (lf 10805780629) (lf 1117009264881107028) (lf 10805780629) (lf 10805780629)) (node (lf 35738356244511) (lf 1116992771199516724) (lf 35738356244511) (lf 35738356244511)) (node (lf 52232909840411) (lf 1103503965503078436) (lf 52232909840411) (lf 52232909840411)) (node (lf 3195157) (lf 6125057704176870785044) (lf 3195157) (lf 3195157))) (node (node (lf 12013854883) (lf 14630469672) (lf 12013854883) (lf 12013854883)) (node (lf 5570617411) (lf 9371900852629469298742) (lf 5570617411) (lf 5570617411)) (node (lf 15101321377) (lf 792710503452475400) (lf 15101321377) (lf 15101321377)) (node (lf 3350935) (lf 792724797103849494) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630814725) (lf 3187075) (lf 7305658340891777351716) (lf 4630814725)) (node (lf 846773498580123788) (lf 136353669906516) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 51132727140421) (lf 9150593979034708475980) (lf 51132727140421) (lf 51132727140421)) (node (lf 111830139851395718072385586) (lf 936845484885409800) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14026940557) (lf 16644137080) (lf 909834889216999492) (lf 14026940557)) (node (lf 101717107957927) (lf 126450683117608) (lf 101717107957927) (lf 101717107957927)) (node (lf 14698586323) (lf 101165002874900) (lf 14698586323) (lf 14698586323)) (node (lf 140204310257855) (lf 6125057699778824273932) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 981886983751221386) (lf 119856968712216) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 106115691372703) (lf 1008911876090232884) (lf 106115691372703) (lf 106115691372703)) (node (lf 6510321755) (lf 936842189236469802) (lf 6510321755) (lf 6510321755)) (node (lf 3178785) (lf 828759098391920660) (lf 3178785) (lf 3178785))) (node (node (lf 11544076450) (lf 126455380754476) (lf 11544076450) (lf 11544076450)) (node (lf 55531042021443) (lf 8486403096093294919738) (lf 55531042021443) (lf 55531042021443)) (node (lf 15504007331) (lf 882786895388639240) (lf 15504007331) (lf 15504007331)) (node (lf 3457353) (lf 111063023042582) (lf 3457353) (lf 3457353)))) (node (node (node (lf 40134926082057) (lf 9060024331) (lf 8191210142822503530532) (lf 40134926082057)) (node (lf 12819243183) (lf 94561490010152) (lf 12819243183) (lf 12819243183)) (node (lf 990906280989769924) (lf 9371981937213971415130) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 958517) (lf 909834881834975240) (lf 958517) (lf 958517))) (node (node (lf 12013756563) (lf 837764092583575563) (lf 12013756563) (lf 12013756563)) (node (lf 136352328261814) (lf 7084369473998944649260) (lf 136352328261814) (lf 136352328261814)) (node (lf 14295916693) (lf 134703462531094) (lf 14295916693) (lf 14295916693)) (node (lf 3162371) (lf 855785093665898508) (lf 3162371) (lf 3162371))) (node (node (lf 12819095707) (lf 7084369463003828371480) (lf 12819095707) (lf 12819095707)) (node (lf 9371806279240076607646) (lf 1117004865827602484) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 69825498701903) (lf 16443179118) (lf 69825498701903) (lf 69825498701903)) (node (lf 3162411) (lf 8191237155624174780436) (lf 3162411) (lf 3162411))) (node (node (lf 88859811120685952419553286) (lf 105565330604086) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 918844288368394372) (lf 1144016568390025274) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 13208364209366475784230) (lf 114354578178056) (lf 13208364209366475784230) (lf 13208364209366475784230)) (node (lf 3391829) (lf 999913472794427414) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 548883) (lf 3391845) (lf 7674584212968361459744) (lf 548883)) (node (lf 11611234467) (lf 109964048269376) (lf 11611234467) (lf 11611234467)) (node (lf 1477224663142154248) (lf 8043699260418551283784) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 15168258218) (lf 936836688792256520) (lf 15168258218) (lf 15168258218))) (node (node (lf 112711552835717) (lf 11543830572) (lf 7453367402570055188518) (lf 112711552835717)) (node (lf 1466419) (lf 136347495333928) (lf 1466419) (lf 1466419)) (node (lf 14966972619) (lf 134702925594632) (lf 14966972619) (lf 14966972619)) (node (lf 2039929) (lf 828743704692031500) (lf 2039929) (lf 2039929))) (node (node (lf 10256524826167014998022) (lf 1008911878707740736) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 855787295844221098) (lf 1008900881242652716) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 2040009) (lf 134700912721952) (lf 2040009) (lf 2040009)) (node (lf 3178765) (lf 6125012668180596998164) (lf 3178765) (lf 3178765))) (node (node (lf 1008911880453030032) (lf 8486457120597125791768) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 141300197695649) (lf 8264979114614571089974) (lf 141300197695649) (lf 141300197695649)) (node (lf 9371954918371161129118) (lf 134703731294282) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3408183) (lf 891800691847462934) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1597603) (lf 3391859) (lf 936849888300892192) (lf 1597603)) (node (lf 97318390292645) (lf 139651399532616) (lf 97318390292645) (lf 97318390292645)) (node (lf 120410416455883) (lf 9150593976835685220424) (lf 120410416455883) (lf 120410416455883)) (node (lf 17248690353) (lf 999890383049900040) (lf 17248690353) (lf 17248690353))) (node (node (lf 1302667) (lf 14630469639) (lf 7305793455477668479024) (lf 1302667)) (node (lf 11363716796102272647188) (lf 954875276826345512) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 114912724066449) (lf 1103489670241091596) (lf 114912724066449) (lf 114912724066449)) (node (lf 2105533) (lf 936825693675896844) (lf 2105533) (lf 2105533))) (node (node (lf 1269787) (lf 1117015861950873696) (lf 1269787) (lf 1269787)) (node (lf 69823350956063) (lf 918836583665713204) (lf 69823350956063) (lf 69823350956063)) (node (lf 104576584816600607743361050) (lf 1103478676869480486) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3227927) (lf 7231862348601457147924) (lf 3227927) (lf 3227927))) (node (node (lf 1351717) (lf 16643981352) (lf 1351717) (lf 1351717)) (node (lf 14161584323) (lf 9371954895824997842998) (lf 14161584323) (lf 14161584323)) (node (lf 15101304993) (lf 909804095508938760) (lf 15101304993) (lf 15101304993)) (node (lf 3506497) (lf 936839987327189014) (lf 3506497) (lf 3506497)))) (node (node (node (lf 11074183301) (lf 3416479) (lf 7010528450110397169700) (lf 11074183301)) (node (lf 3288719403) (lf 126458467762266) (lf 3288719403) (lf 3288719403)) (node (lf 100344237589254090412032012) (lf 9372062994310682837068) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 2007219) (lf 108863999754248) (lf 2007219) (lf 2007219))) (node (node (lf 936845490254913676) (lf 100059182333963) (lf 909835988728627270) (lf 936845490254913676)) (node (lf 105015642841255) (lf 837764092583641132) (lf 105015642841255) (lf 105015642841255)) (node (lf 1728707) (lf 1103496267847827476) (lf 1728707) (lf 1728707)) (node (lf 140754602934462) (lf 738667312084975628) (lf 140754602934462) (lf 140754602934462))) (node (node (lf 2214846487) (lf 136349643374616) (lf 2214846487) (lf 2214846487)) (node (lf 105015911309487) (lf 954873077803057204) (lf 105015911309487) (lf 105015911309487)) (node (lf 6510321741) (lf 855780694478536752) (lf 6510321741) (lf 6510321741)) (node (lf 3326241) (lf 7674638249566820237332) (lf 3326241) (lf 3326241))) (node (node (lf 11544076420) (lf 12482723892) (lf 11544076420) (lf 11544076420)) (node (lf 55531042086981) (lf 8265060181606887161914) (lf 55531042086981) (lf 55531042086981)) (node (lf 59930162520101) (lf 999880487445102600) (lf 59930162520101) (lf 59930162520101)) (node (lf 3244363) (lf 882809985133166614) (lf 3244363) (lf 3244363)))) (node (node (node (lf 9740205152083657170950) (lf 123154362793995) (lf 8191246171619522560036) (lf 9740205152083657170950)) (node (lf 1450033) (lf 900814488306286632) (lf 1450033) (lf 1450033)) (node (lf 990906280989720716) (lf 1144050653250650212) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 8523817079) (lf 909835981346619400) (lf 8523817079) (lf 8523817079))) (node (node (lf 29138736029715) (lf 109960223064116) (lf 29138736029715) (lf 29138736029715)) (node (lf 136352328261784) (lf 7084387488397454164012) (lf 136352328261784) (lf 136352328261784)) (node (lf 9003002017000365523092) (lf 16442572822) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3227907) (lf 7305793435686459179020) (lf 3227907) (lf 3227907))) (node (node (lf 35736342749209) (lf 7527109335172172431384) (lf 35736342749209) (lf 35736342749209)) (node (lf 175926223028256) (lf 116554944118836) (lf 175926223028256) (lf 175926223028256)) (node (lf 12913288357932668928030) (lf 936853184352747582) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3326251) (lf 8191246162823429537812) (lf 3326251) (lf 3326251))) (node (node (lf 1035923583015338118) (lf 119858981978166) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1630279) (lf 9150485886046581620800) (lf 1630279) (lf 1630279)) (node (lf 15504007335) (lf 747682203089190920) (lf 15504007335) (lf 15504007335)) (node (lf 3539285) (lf 7231844337501482516506) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 1138821) (lf 3539301) (lf 7231871362397781671968) (lf 1138821)) (node (lf 12550758563) (lf 123158187999296) (lf 12550758563) (lf 12550758563)) (node (lf 13490512069) (lf 8043735289215570313288) (lf 13490512069) (lf 13490512069)) (node (lf 7315497005) (lf 101166075904008) (lf 7315497005) (lf 7315497005))) (node (node (lf 918828891648401546) (lf 425995) (lf 7453376409769309945894) (lf 918828891648401546)) (node (lf 3557187603) (lf 918836583665713192) (lf 3557187603) (lf 3557187603)) (node (lf 44535523156041) (lf 114357061681160) (lf 44535523156041) (lf 44535523156041)) (node (lf 25233924212) (lf 7453151215494289850380) (lf 25233924212) (lf 25233924212))) (node (node (lf 1253401) (lf 918844284475113544) (lf 1253401) (lf 1253401)) (node (lf 855786745484361882) (lf 1144008871808630828) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 15101239449) (lf 101166076616740) (lf 15101239449) (lf 15101239449)) (node (lf 3293453) (lf 6125039689778361270292) (lf 3293453) (lf 3293453))) (node (node (lf 6644080675) (lf 11543085096) (lf 6644080675) (lf 6644080675)) (node (lf 9445602264933595545760) (lf 864791190724673590) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1585320401457348688) (lf 134705073471582) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3391803) (lf 747687700647411734) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1409359877) (lf 3252619) (lf 7674728328156437577760) (lf 1409359877)) (node (lf 95119232770189) (lf 13691027532) (lf 95119232770189) (lf 95119232770189)) (node (lf 14698520779) (lf 9372062992111659581512) (lf 14698520779) (lf 14698520779)) (node (lf 974931) (lf 891806189405683720) (lf 974931) (lf 974931))) (node (node (lf 1433735) (lf 819207) (lf 882802291370393648) (lf 1433735)) (node (lf 34638307581975) (lf 116554944118824) (lf 34638307581975) (lf 34638307581975)) (node (lf 14027399313) (lf 134699570544652) (lf 14027399313) (lf 14027399313)) (node (lf 140753864720572) (lf 7305604284502109274124) (lf 140753864720572) (lf 140753864720572))) (node (node (lf 10404368998033136959498) (lf 94568200896536) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 69823216672799) (lf 102261292744756) (lf 69823216672799) (lf 69823216672799)) (node (lf 122610245066955) (lf 1103490771497566246) (lf 122610245066955) (lf 122610245066955)) (node (lf 3424537) (lf 6494001592850987663380) (lf 3424537) (lf 3424537))) (node (node (lf 29140078370853) (lf 102266124582956) (lf 29140078370853) (lf 29140078370853)) (node (lf 15235342531) (lf 8043645209526441345082) (lf 15235342531) (lf 15235342531)) (node (lf 17248821409) (lf 81365337014280) (lf 17248821409) (lf 17248821409)) (node (lf 3195205) (lf 882802288551657494) (lf 3195205) (lf 3195205)))) (node (node (node (lf 73735) (lf 3539325) (lf 7305703376888051138596) (lf 73735)) (node (lf 3154468903) (lf 126458870415456) (lf 3154468903) (lf 3154468903)) (node (lf 114912724082829) (lf 1117009263874310228) (lf 114912724082829) (lf 114912724082829)) (node (lf 1859795) (lf 12348932104) (lf 1859795) (lf 1859795))) (node (node (lf 3422724115) (lf 116557292929064) (lf 936859785516154954) (lf 3422724115)) (node (lf 1107989974287311026) (lf 954857684640104492) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 1744981) (lf 134701180551190) (lf 1744981) (lf 1744981)) (node (lf 17249067233) (lf 7305658327697637818380) (lf 17249067233) (lf 17249067233))) (node (node (lf 4228112411) (lf 83569594925080) (lf 4228112411) (lf 4228112411)) (node (lf 140200551866527) (lf 1035937872303685684) (lf 140200551866527) (lf 140200551866527)) (node (lf 14832853197) (lf 1103503966308384816) (lf 14832853197) (lf 14832853197)) (node (lf 3211559) (lf 891813891221798932) (lf 3211559) (lf 3211559))) (node (node (lf 30239724216359) (lf 14227767348) (lf 30239724216359) (lf 30239724216359)) (node (lf 97926681115941660810297348) (lf 9371900854828492554298) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 13134604253569890156580) (lf 90162369576968) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3391821) (lf 891820483057057814) (lf 3391821) (lf 3391821)))) (node (node (node (lf 352267) (lf 83571943735320) (lf 7231916401692590342182) (lf 352267)) (node (lf 35737416605737) (lf 1035922479140667432) (lf 35737416605737) (lf 35737416605737)) (node (lf 6376005711) (lf 134700106678280) (lf 6376005711) (lf 6376005711)) (node (lf 8523800631) (lf 936859778536783880) (lf 8523800631) (lf 8523800631))) (node (node (lf 10182836929063844724740) (lf 126452897726516) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 11585104751532957909018) (lf 837764095402262572) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 2023647) (lf 1103492969715548186) (lf 2023647) (lf 2023647)) (node (lf 3318163) (lf 909804097925365772) (lf 3318163) (lf 3318163))) (node (node (lf 1297089471455674392) (lf 7822284261949826400280) (lf 1297089471455674392) (lf 1297089471455674392)) (node (lf 106115691421873) (lf 1008926169741606964) (lf 106115691421873) (lf 106115691421873)) (node (lf 140202833862875) (lf 1103492972534120516) (lf 140202833862875) (lf 140202833862875)) (node (lf 3522861) (lf 936830093736149012) (lf 3522861) (lf 3522861))) (node (node (lf 26940786663461) (lf 136351656640566) (lf 26940786663461) (lf 26940786663461)) (node (lf 98531217785703672605851654) (lf 9150503900445091135552) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 127008828350631) (lf 909811792090447880) (lf 127008828350631) (lf 127008828350631)) (node (lf 3490139) (lf 882806692369694746) (lf 3490139) (lf 3490139)))))) (node (node (node (node (node (lf 286725) (lf 3408225) (lf 7674737332057157451802) (lf 286725)) (node (lf 1333091880732491784) (lf 116560715481146) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 8486430125394151096454) (lf 8265123235300205346880) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16711999689) (lf 747685501624123400) (lf 16711999689) (lf 16711999689))) (node (node (lf 1663115) (lf 83571944226840) (lf 891813892429758502) (lf 1663115)) (node (lf 11879702701) (lf 105557411659816) (lf 11879702701) (lf 11879702701)) (node (lf 6375989319) (lf 134700912082952) (lf 6375989319) (lf 6375989319)) (node (lf 16712130743) (lf 666609712141336588) (lf 16712130743) (lf 16712130743))) (node (node (lf 116558434312338) (lf 100062269456395) (lf 116558434312338) (lf 116558434312338)) (node (lf 103916399648939) (lf 900814490185564204) (lf 103916399648939) (lf 103916399648939)) (node (lf 1843413) (lf 101165808132128) (lf 1843413) (lf 1843413)) (node (lf 3383707) (lf 101165002047508) (lf 3383707) (lf 3383707))) (node (node (lf 123708011454617) (lf 8265042148516679974936) (lf 123708011454617) (lf 123708011454617)) (node (lf 141300197744817) (lf 1117015860944044084) (lf 141300197744817) (lf 141300197744817)) (node (lf 14967070927) (lf 134703328641092) (lf 14967070927) (lf 14967070927)) (node (lf 3375413) (lf 999883785980035094) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1335431) (lf 3162479) (lf 7231916398394055458848) (lf 1335431)) (node (lf 24741897609229) (lf 112163608428616) (lf 24741897609229) (lf 24741897609229)) (node (lf 14027399365) (lf 9371900862525073948744) (lf 14027399365) (lf 14027399365)) (node (lf 1648378493358686254) (lf 792724797103849480) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 647215) (lf 13422878792) (lf 936849888971980842) (lf 647215)) (node (lf 12282388627) (lf 105559827677224) (lf 12282388627) (lf 12282388627)) (node (lf 1513262256791076940) (lf 1103463281961631756) (lf 1513262256791076940) (lf 1513262256791076940)) (node (lf 1007675) (lf 738667307118805004) (lf 1007675) (lf 1007675))) (node (node (lf 1261025489527685128) (lf 116557293060180) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 1564735) (lf 1008906378532012084) (lf 1564735) (lf 1564735)) (node (lf 1794139) (lf 1103492970386636836) (lf 1794139) (lf 1794139)) (node (lf 3293455) (lf 7453205263087864905748) (lf 3293455) (lf 3293455))) (node (node (lf 12013838499) (lf 13422362664) (lf 12013838499) (lf 12013838499)) (node (lf 4765294659) (lf 918834386253217846) (lf 4765294659) (lf 4765294659)) (node (lf 123710025212113) (lf 738667307118723080) (lf 123710025212113) (lf 123710025212113)) (node (lf 3277119) (lf 936838887815544854) (lf 3277119) (lf 3277119)))) (node (node (node (lf 4630618117) (lf 3473785) (lf 7674755349754201849888) (lf 4630618117)) (node (lf 103915460010125) (lf 123159530176596) (lf 103915460010125) (lf 103915460010125)) (node (lf 44535388921869) (lf 981896875664425036) (lf 44535388921869) (lf 44535388921869)) (node (lf 811091) (lf 882802288551657480) (lf 811091) (lf 811091))) (node (node (lf 7600842271574581133446) (lf 16643981319) (lf 936853188446388286) (lf 7600842271574581133446)) (node (lf 11437512784544503578646) (lf 123152013983784) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 6107586627) (lf 1103473178103300116) (lf 6107586627) (lf 6107586627)) (node (lf 14093884496544902398014) (lf 7305631306099873546252) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 837756402512576650) (lf 109961363914776) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 106115691405471) (lf 918839882200645684) (lf 106115691405471) (lf 106115691405471)) (node (lf 999920078253801626) (lf 91267720396838) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3244315) (lf 7674593213570546450452) (lf 3244315) (lf 3244315))) (node (node (lf 88255274378863047984037892) (lf 119858310889516) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 46734143692867) (lf 7822320309438543102010) (lf 46734143692867) (lf 46734143692867)) (node (lf 13060754226330580041762) (lf 792714901499052040) (lf 13060754226330580041762) (lf 13060754226330580041762)) (node (lf 3260743) (lf 104465953177622) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1630343) (lf 3539327) (lf 936849888569327652) (lf 1630343)) (node (lf 7449600047) (lf 17046683748) (lf 7449600047) (lf 7449600047)) (node (lf 114912724033677) (lf 9371954915616207143002) (lf 114912724033677) (lf 114912724033677)) (node (lf 991349) (lf 999903577189629960) (lf 991349) (lf 991349))) (node (node (lf 10403094675) (lf 126453166161960) (lf 936856482015215684) (lf 10403094675)) (node (lf 136902151184567) (lf 1116987273641361452) (lf 136902151184567) (lf 136902151184567)) (node (lf 102762974726246480931749908) (lf 96765278027798) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2105569) (lf 7453250294686092181516) (lf 2105569) (lf 2105569))) (node (node (lf 10805829787) (lf 1008889885857579032) (lf 10805829787) (lf 10805829787)) (node (lf 9371810785588751548574) (lf 1008918473160097844) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 1826911) (lf 134703463465030) (lf 1826911) (lf 1826911)) (node (lf 3408169) (lf 7305793440084505690132) (lf 3408169) (lf 3408169))) (node (node (lf 88858040197222780681601030) (lf 16643981364) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 117111747289221) (lf 1008908577824047162) (lf 117111747289221) (lf 117111747289221)) (node (lf 61029808136231) (lf 107756703105032) (lf 61029808136231) (lf 61029808136231)) (node (lf 3244369) (lf 936857579513495574) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 286731) (lf 3539297) (lf 7010501426313609642016) (lf 286731)) (node (lf 10994520702000933650442) (lf 126456320278586) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 44535120453641) (lf 1116998268758032448) (lf 44535120453641) (lf 44535120453641)) (node (lf 1851594) (lf 882793492458504200) (lf 1851594) (lf 1851594))) (node (node (lf 9887797121270128132100) (lf 1105960) (lf 101166210727974) (lf 9887797121270128132100)) (node (lf 11879686289) (lf 123151745187880) (lf 11879686289) (lf 11879686289)) (node (lf 14027448519) (lf 134701583253512) (lf 14027448519) (lf 14027448519)) (node (lf 2023655) (lf 6124985642184786214924) (lf 2023655) (lf 2023655))) (node (node (lf 30238247673875) (lf 102261292744715) (lf 30238247673875) (lf 30238247673875)) (node (lf 105015911276699) (lf 9371864818334892130348) (lf 105015911276699) (lf 105015911276699)) (node (lf 1843401) (lf 1103490771094913056) (lf 1843401) (lf 1843401)) (node (lf 3260681) (lf 936830091722407956) (lf 3260681) (lf 3260681))) (node (node (lf 1008911880453079192) (lf 7822338305145354944536) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 106115557105825) (lf 139646433263668) (lf 106115557105825) (lf 106115557105825)) (node (lf 140202699612319) (lf 134703462858822) (lf 140202699612319) (lf 140202699612319)) (node (lf 3506485) (lf 101165807435798) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1597579) (lf 3342703) (lf 882806692772347936) (lf 1597579)) (node (lf 11068532859376786292772) (lf 13422592072) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 99739700883462732043010058) (lf 9371927884122838220872) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2105553) (lf 891803990382395400) (lf 2105553) (lf 2105553))) (node (node (lf 1302673) (lf 14227767303) (lf 891813893100847152) (lf 1302673)) (node (lf 29140480991253) (lf 109957874253864) (lf 29140480991253) (lf 29140480991253)) (node (lf 14027448521) (lf 1103473177566429196) (lf 14027448521) (lf 14027448521)) (node (lf 1711434936395595868) (lf 882782497342144524) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 12416393365) (lf 1008926172627337306) (lf 12416393365) (lf 12416393365)) (node (lf 69823350956091) (lf 1144014369366392884) (lf 69823350956091) (lf 69823350956091)) (node (lf 104576584825608357357961290) (lf 134701181157412) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3227925) (lf 6493992585651732906004) (lf 3227925) (lf 3227925))) (node (node (lf 15235080355) (lf 15033172008) (lf 15235080355) (lf 15235080355)) (node (lf 6644359235) (lf 8265123229802647207990) (lf 6644359235) (lf 6644359235)) (node (lf 141302345490641) (lf 101164465094664) (lf 141302345490641) (lf 141302345490641)) (node (lf 3375425) (lf 101166210138134) (lf 3375425) (lf 3375425)))) (node (node (node (lf 10000375941) (lf 3219847) (lf 7674593222366639472676) (lf 10000375941)) (node (lf 846771849111306380) (lf 139652204838996) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 59928820162629) (lf 9371954907919625748556) (lf 59928820162629) (lf 59928820162629)) (node (lf 2023669) (lf 96764405612552) (lf 2023669) (lf 2023669))) (node (node (lf 11879587985) (lf 17046683659) (lf 936856486981271620) (lf 11879587985)) (node (lf 105015777091751) (lf 136347495727144) (lf 105015777091751) (lf 105015777091751)) (node (lf 14295916739) (lf 1103489670777962516) (lf 14295916739) (lf 14295916739)) (node (lf 140754603131102) (lf 6493992581253686394892) (lf 140754603131102) (lf 140754603131102))) (node (node (lf 8043618172539877081226) (lf 123155503644696) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 140200686117047) (lf 105559827677236) (lf 140200686117047) (lf 140200686117047)) (node (lf 6241869909) (lf 134701583810602) (lf 6241869909) (lf 6241869909)) (node (lf 3211553) (lf 7231916391796985692180) (lf 3211553) (lf 3211553))) (node (node (lf 94569074278532) (lf 136350985551916) (lf 94569074278532) (lf 94569074278532)) (node (lf 46734412161093) (lf 9371846811632964010042) (lf 46734412161093) (lf 46734412161093)) (node (lf 1859779) (lf 891794094777597960) (lf 1859779) (lf 1859779)) (node (lf 3490121) (lf 114361557975062) (lf 3490121) (lf 3490121)))) (node (node (node (lf 9740061028098481635332) (lf 100064618266635) (lf 7305793448880598712356) (lf 9740061028098481635332)) (node (lf 11745452199) (lf 819749693805658152) (lf 11745452199) (lf 11745452199)) (node (lf 936861435992506508) (lf 9372063002007264231514) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2040053) (lf 936856480001851400) (lf 2040053) (lf 2040053))) (node (node (lf 14161240211) (lf 954857688062918700) (lf 14161240211) (lf 14161240211)) (node (lf 1116998273120780440) (lf 7527091331768779194412) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 14832804037) (lf 134703730999318) (lf 14832804037) (lf 14832804037)) (node (lf 3187075) (lf 891813890684928012) (lf 3187075) (lf 3187075))) (node (node (lf 14966579355) (lf 7822239225953552613400) (lf 14966579355) (lf 14966579355)) (node (lf 1581121) (lf 1144026463994478644) (lf 1581121) (lf 1581121)) (node (lf 69825498701855) (lf 12349038702) (lf 69825498701855) (lf 69825498701855)) (node (lf 3195179) (lf 882786898207604756) (lf 3195179) (lf 3195179))) (node (node (lf 88859811120685952352403462) (lf 109963377180726) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 954873085387358340) (lf 9372062984415078187066) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 13208400238163494748198) (lf 122052099096584) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3424597) (lf 114356591919126) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 548899) (lf 3424613) (lf 738678307201253408) (lf 548899)) (node (lf 12550774955) (lf 112163071557696) (lf 12550774955) (lf 12550774955)) (node (lf 1477224663142137864) (lf 8265060189303468556360) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 15168258218) (lf 999887084514967560) (lf 15168258218) (lf 15168258218))) (node (node (lf 774698310208405636) (lf 11543085067) (lf 7674728331454972461094) (lf 774698310208405636)) (node (lf 3691421747) (lf 139646432870440) (lf 3691421747) (lf 3691421747)) (node (lf 14966972615) (lf 134703328296968) (lf 14966972615) (lf 14966972615)) (node (lf 206716307161204) (lf 7010429357724455305228) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 10256632912558071889926) (lf 1144019866924613643) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 855787295844221082) (lf 9150593961442522431532) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1646745) (lf 1103473179177041956) (lf 1646745) (lf 1646745)) (node (lf 3195149) (lf 6493947549655459119124) (lf 3195149) (lf 3195149))) (node (node (lf 1335331) (lf 9371900836136794882072) (lf 1335331) (lf 1335331)) (node (lf 141300197630113) (lf 837769592960401462) (lf 141300197630113) (lf 141300197630113)) (node (lf 1843297) (lf 1103503968455868496) (lf 1843297) (lf 1843297)) (node (lf 3424567) (lf 936836688792256534) (lf 3424567) (lf 3424567)))) (node (node (node (lf 7158066364012550996100) (lf 3424627) (lf 999900283084193824) (lf 7158066364012550996100)) (node (lf 103915728511147) (lf 116561923440716) (lf 103915728511147) (lf 103915728511147)) (node (lf 13893214411) (lf 1035937872303915080) (lf 13893214411) (lf 13893214411)) (node (lf 17181573296) (lf 91266847391752) (lf 17181573296) (lf 17181573296))) (node (node (lf 1433739) (lf 14630469643) (lf 7453367408067613327408) (lf 1433739)) (node (lf 1387172460461588500) (lf 112156897542184) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 15101206733) (lf 1103490769752735756) (lf 15101206733) (lf 15101206733)) (node (lf 2007261) (lf 999876089398607884) (lf 2007261) (lf 2007261))) (node (node (lf 50031738740763) (lf 1144037459715145824) (lf 50031738740763) (lf 50031738740763)) (node (lf 69823216705591) (lf 954865381221548084) (lf 69823216705591) (lf 69823216705591)) (node (lf 122610379350219) (lf 134702523793446) (lf 122610379350219) (lf 122610379350219)) (node (lf 3277079) (lf 7674584206371291693076) (lf 3277079) (lf 3277079))) (node (node (lf 29139809902627) (lf 17046683688) (lf 29139809902627) (lf 29139809902627)) (node (lf 15235326147) (lf 1035927976699265078) (lf 15235326147) (lf 15235326147)) (node (lf 123709890896033) (lf 936825693675814920) (lf 123709890896033) (lf 123709890896033)) (node (lf 3522881) (lf 999890383049900054) (lf 3522881) (lf 3522881)))) (node (node (node (lf 13221666949) (lf 3441021) (lf 828759099465662500) (lf 13221666949)) (node (lf 3288719399) (lf 136354072559706) (lf 3288719399) (lf 3288719399)) (node (lf 100344827939107644646129676) (lf 981901273710936148) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 2023651) (lf 111063023042568) (lf 2023651) (lf 2023651))) (node (node (lf 1204243) (lf 102258474024971) (lf 936857586492899398) (lf 1204243)) (node (lf 135802505322663) (lf 864785690750517292) (lf 135802505322663) (lf 135802505322663)) (node (lf 1728659) (lf 936830094608564244) (lf 1728659) (lf 1728659)) (node (lf 140204243140798) (lf 6494001588452941152268) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 4228128799) (lf 139648178307096) (lf 4228128799) (lf 4228128799)) (node (lf 105015911309471) (lf 981894675969933364) (lf 105015911309471) (lf 105015911309471)) (node (lf 6241820749) (lf 1103489672657010736) (lf 6241820749) (lf 6241820749)) (node (lf 3359011) (lf 792714905660030996) (lf 3359011) (lf 3359011))) (node (node (lf 1368103) (lf 12885426228) (lf 1368103) (lf 1368103)) (node (lf 55531042021381) (lf 918836585276473402) (lf 55531042021381) (lf 55531042021381)) (node (lf 59930162274341) (lf 81371242594312) (lf 59930162274341) (lf 59930162274341)) (node (lf 3260747) (lf 891817184522125334) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1138699) (lf 10200743943) (lf 8191291207615796346916) (lf 1138699)) (node (lf 26941189365801) (lf 918828887084204072) (lf 26941189365801) (lf 26941189365801)) (node (lf 1695823) (lf 134703328747588) (lf 1695823) (lf 1695823)) (node (lf 8121147495) (lf 936857579513495560) (lf 8121147495) (lf 8121147495))) (node (node (lf 46732801122323) (lf 119856096297012) (lf 46732801122323) (lf 46732801122323)) (node (lf 1531963) (lf 7379535393577343860780) (lf 1531963) (lf 1531963)) (node (lf 1827027) (lf 792718205067329562) (lf 1827027) (lf 1827027)) (node (lf 3252619) (lf 7674728317161321299980) (lf 3252619) (lf 3252619))) (node (node (lf 53330676293663) (lf 8043618169236979400728) (lf 53330676293663) (lf 53330676293663)) (node (lf 1441187619047604256) (lf 1035944469373550644) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 12913288357382577569822) (lf 134702925987902) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3391789) (lf 891794097462362132) (lf 3391789) (lf 3391789))) (node (node (lf 1035927981061849222) (lf 123157516910646) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 56629748359235) (lf 8043699256020504772672) (lf 56629748359235) (lf 56629748359235)) (node (lf 16577781959) (lf 101165404733448) (lf 16577781959) (lf 16577781959)) (node (lf 3359067) (lf 828752501724708890) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1204357) (lf 3359079) (lf 7305658338692754096160) (lf 1204357)) (node (lf 6862972516324592599178) (lf 12885721152) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14027399367) (lf 8265096218100487585864) (lf 14027399367) (lf 14027399367)) (node (lf 1639370194458083372) (lf 882795691481792520) (lf 1639370194458083372) (lf 1639370194458083372))) (node (node (lf 918828891447050372) (lf 12214255627) (lf 7674737338654227218470) (lf 918828891447050372)) (node (lf 3959873587) (lf 981886979388424232) (lf 3959873587) (lf 3959873587)) (node (lf 53331750412361) (lf 134704133701640) (lf 53331750412361) (lf 53331750412361)) (node (lf 2040055) (lf 7674512144379207122956) (lf 2040055) (lf 2040055))) (node (node (lf 18143619768341) (lf 109960223293512) (lf 18143619768341) (lf 18143619768341)) (node (lf 12953559227) (lf 837769590141796404) (lf 12953559227) (lf 12953559227)) (node (lf 14295834777) (lf 1103486373316771876) (lf 14295834777) (lf 14295834777)) (node (lf 3162383) (lf 6493974571253223391252) (lf 3162383) (lf 3162383))) (node (node (lf 2886000675) (lf 426024) (lf 2886000675) (lf 2886000675)) (node (lf 9445602264933595480224) (lf 9150449851752004452406) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1585320401457348640) (lf 666609712007053320) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3440955) (lf 792723697592205334) (lf 3440955) (lf 3440955)))) (node (node (node (lf 2483101701) (lf 3375481) (lf 8191237162221244547104) (lf 2483101701)) (node (lf 103915460059277) (lf 126457528238156) (lf 103915460059277) (lf 103915460059277)) (node (lf 14698537163) (lf 8265096220299510841420) (lf 14698537163) (lf 14698537163)) (node (lf 974899) (lf 909820588183601160) (lf 974899) (lf 974899))) (node (node (lf 1695879) (lf 1106020) (lf 7674737344151785357360) (lf 1695879)) (node (lf 65425170161687) (lf 1144030862041055272) (lf 65425170161687) (lf 65425170161687)) (node (lf 15101206673) (lf 134700106694676) (lf 15101206673) (lf 15101206673)) (node (lf 2089087) (lf 6051252709085342334988) (lf 2089087) (lf 2089087))) (node (node (lf 85232590957989897410068490) (lf 10200973336) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 96111964126363120197550110) (lf 1035930175722176564) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 122610245001371) (lf 1103492970520854566) (lf 122610245001371) (lf 122610245001371)) (node (lf 3490073) (lf 828753600833699860) (lf 3490073) (lf 3490073))) (node (node (lf 55528357437477) (lf 105564659515436) (lf 55528357437477) (lf 55528357437477)) (node (lf 14161633475) (lf 8265006138411358617658) (lf 14161633475) (lf 14161633475)) (node (lf 141302345375905) (lf 693635708220506120) (lf 141302345375905) (lf 141302345375905)) (node (lf 3342661) (lf 891809487940616214) (lf 3342661) (lf 3342661)))) (node (node (node (lf 188423) (lf 3359103) (lf 7674638258362913259556) (lf 188423)) (node (lf 4228243499) (lf 136354475212896) (lf 4228243499) (lf 4228243499)) (node (lf 121509793849541) (lf 1144030862041186388) (lf 121509793849541) (lf 121509793849541)) (node (lf 1859763) (lf 882809985133166600) (lf 1859763) (lf 1859763))) (node (node (lf 5570207763) (lf 116553870016523) (lf 7305793463174249873470) (lf 5570207763)) (node (lf 1107986675685277862) (lf 981879282806980652) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 51132995624981) (lf 90168208162838) (lf 51132995624981) (lf 51132995624981)) (node (lf 17249067201) (lf 7453232280287582666764) (lf 17249067201) (lf 17249067201))) (node (node (lf 6375596059) (lf 774702702281457688) (lf 6375596059) (lf 6375596059)) (node (lf 140200551833775) (lf 1117002666804314164) (lf 140200551833775) (lf 140200551833775)) (node (lf 15101305045) (lf 134701986463792) (lf 15101305045) (lf 15101305045)) (node (lf 3227943) (lf 909828289731313684) (lf 3227943) (lf 3227943))) (node (node (lf 56628540153895) (lf 14630469684) (lf 56628540153895) (lf 56628540153895)) (node (lf 112713432342723) (lf 8265123232001670463546) (lf 112713432342723) (lf 112713432342723)) (node (lf 107598678076771388835266596) (lf 91262015422472) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3457357) (lf 909834881834975254) (lf 3457357) (lf 3457357)))) (node (node (node (lf 614411) (lf 918817895927611416) (lf 7305703377987562766374) (lf 614411)) (node (lf 11215908654132681343016) (lf 1116987273641295912) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 7449747535) (lf 81372115009544) (lf 7449747535) (lf 7449747535)) (node (lf 7986798647) (lf 111058056986632) (lf 7986798647) (lf 7986798647))) (node (node (lf 10182981044251920580612) (lf 136348502523956) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 11585104751532957843482) (lf 9371783753541599313964) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 2023623) (lf 84670650630170) (lf 2023623) (lf 2023623)) (node (lf 3350935) (lf 720657306387398676) (lf 3350935) (lf 3350935))) (node (node (lf 10625756967207516225560) (lf 9371810764144247308312) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 106115691421857) (lf 119853479051316) (lf 106115691421857) (lf 106115691421857)) (node (lf 123710025195679) (lf 936856482484977732) (lf 123710025195679) (lf 123710025195679)) (node (lf 3178801) (lf 720660604922314774) (lf 3178801) (lf 3178801))) (node (node (lf 22542605918217) (lf 139650191573046) (lf 22542605918217) (lf 22542605918217)) (node (lf 12027736546106405347334) (lf 9371864829330008408128) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 135805189808295) (lf 936833390257324040) (lf 135805189808295) (lf 135805189808295)) (node (lf 3162463) (lf 891813891624452122) (lf 3162463) (lf 3162463)))))) (node (node (node (node (node (lf 548869) (lf 3440993) (lf 6125057710773940551712) (lf 548869)) (node (lf 1400875) (lf 119859250413626) (lf 1400875) (lf 1400875)) (node (lf 1646665) (lf 8486484164185122619456) (lf 1646665) (lf 1646665)) (node (lf 2040009) (lf 792721498568917000) (lf 2040009) (lf 2040009))) (node (node (lf 1155085) (lf 1035911486239457304) (lf 909828290939273254) (lf 1155085)) (node (lf 12953460911) (lf 109955995041832) (lf 12953460911) (lf 12953460911)) (node (lf 7449731143) (lf 87969184874504) (lf 7449731143) (lf 7449731143)) (node (lf 17114783975) (lf 5682263784414951669772) (lf 17114783975) (lf 17114783975))) (node (node (lf 954846693886673028) (lf 1035927978913873974) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 103916399648923) (lf 7822338316140471222316) (lf 103916399648923) (lf 103916399648923)) (node (lf 1745097) (lf 134702523744288) (lf 1745097) (lf 1745097)) (node (lf 3178761) (lf 882786895388655636) (lf 3178761) (lf 3178761))) (node (node (lf 123708011454609) (lf 900803495069286424) (lf 123708011454609) (lf 123708011454609)) (node (lf 141300197744801) (lf 1144037459110920244) (lf 141300197744801) (lf 141300197744801)) (node (lf 17114587355) (lf 1103492972668338246) (lf 17114587355) (lf 17114587355)) (node (lf 3391797) (lf 738678302235164694) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1597575) (lf 3244399) (lf 7305703374689027883040) (lf 1597575)) (node (lf 59926403964965) (lf 116561655005256) (lf 59926403964965) (lf 59926403964965)) (node (lf 1646789) (lf 8265123239698251857992) (lf 1646789) (lf 1646789)) (node (lf 1648386740299874350) (lf 101166210138120) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 9961593105864873558022) (lf 13422362635) (lf 7674737340853250474026) (lf 9961593105864873558022)) (node (lf 12550824099) (lf 1144019866924613672) (lf 12550824099) (lf 12550824099)) (node (lf 1513262256791076936) (lf 134699569823756) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 1007725) (lf 747674506507763724) (lf 1007725) (lf 1007725))) (node (node (lf 1261025489527668744) (lf 116554944118795) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 35738356244535) (lf 100062269456436) (lf 35738356244535) (lf 35738356244535)) (node (lf 52233044189211) (lf 1103496268921569316) (lf 52233044189211) (lf 52233044189211)) (node (lf 3326223) (lf 7674566191972782178324) (lf 3326223) (lf 3326223))) (node (node (lf 15235063971) (lf 13690830888) (lf 15235063971) (lf 15235063971)) (node (lf 5033730115) (lf 9150503894947532996662) (lf 5033730115) (lf 5033730115)) (node (lf 15101321425) (lf 747674506507681800) (lf 15101321425) (lf 15101321425)) (node (lf 3309887) (lf 999889283538255894) (lf 3309887) (lf 3309887)))) (node (node (node (lf 2483200005) (lf 3506553) (lf 828753601907441700) (lf 2483200005)) (node (lf 846773498580123812) (lf 14227898452) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 59928551710789) (lf 9150566957436944203852) (lf 59928551710789) (lf 59928551710789)) (node (lf 811059) (lf 891809487940616200) (lf 811059) (lf 811059))) (node (node (lf 10805715085) (lf 16644104312) (lf 999903583229689918) (lf 10805715085)) (node (lf 11437512780695877238806) (lf 1117015860944044072) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 6107586579) (lf 1103478675661520916) (lf 6107586579) (lf 6107586579)) (node (lf 14093884496544365527102) (lf 7453205258689818394636) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 981871590588432522) (lf 112160387203096) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 140200686117051) (lf 954868679756480564) (lf 140200686117051) (lf 140200686117051)) (node (lf 990912328639266970) (lf 1103478677137915946) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3277083) (lf 747678909386244116) (lf 3277083) (lf 3277083))) (node (node (lf 88255274414891845003001860) (lf 123156845821996) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 46734412128323) (lf 8043681238323460374586) (lf 46734412128323) (lf 46734412128323)) (node (lf 1892579) (lf 101165002031112) (lf 1892579) (lf 1892579)) (node (lf 3293511) (lf 107764488110102) (lf 3293511) (lf 3293511)))) (node (node (node (lf 40133852209157) (lf 83571943604235) (lf 101166076510244) (lf 40133852209157)) (node (lf 11879702699) (lf 136354877866086) (lf 11879702699) (lf 11879702699)) (node (lf 121510062301325) (lf 1035947767908565082) (lf 121510062301325) (lf 121510062301325)) (node (lf 958565) (lf 104460987121672) (lf 958565) (lf 958565))) (node (node (lf 12013707411) (lf 136348502523944) (lf 12013707411) (lf 12013707411)) (node (lf 136901614297241) (lf 1144008871808237612) (lf 136901614297241) (lf 136901614297241)) (node (lf 12544308438262509764628) (lf 16443179030) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 2105537) (lf 7231916387398939181068) (lf 2105537) (lf 2105537))) (node (node (lf 12819112095) (lf 83569595023384) (lf 12819112095) (lf 12819112095)) (node (lf 9371810785588751483038) (lf 112156897542196) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 53332690034767) (lf 134704134553680) (lf 53332690034767) (lf 53332690034767)) (node (lf 3457321) (lf 7453367392674450538516) (lf 3457321) (lf 3457321))) (node (node (lf 88859811084653856798556166) (lf 17046683700) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 954875284611965122) (lf 9371954898024021098554) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 65427854647335) (lf 108856348950536) (lf 65427854647335) (lf 65427854647335)) (node (lf 3293521) (lf 999907975236206614) (lf 3293521) (lf 3293521))))) (node (node (node (node (lf 548875) (lf 3162467) (lf 7231862355198526914592) (lf 548875)) (node (lf 102816082665643) (lf 136351925076026) (lf 102816082665643) (lf 102816082665643)) (node (lf 44535120437257) (lf 1144019866924908608) (lf 44535120437257) (lf 44535120437257)) (node (lf 1851562) (lf 891800691847462920) (lf 1851562) (lf 1851562))) (node (node (lf 112709673787525) (lf 327691) (lf 7305766428382346068006) (lf 112709673787525)) (node (lf 12953460881) (lf 6711312424) (lf 12953460881) (lf 12953460881)) (node (lf 14966989007) (lf 134701985955848) (lf 14966989007) (lf 14966989007)) (node (lf 16577781943) (lf 6272559594774731063308) (lf 16577781943) (lf 16577781943))) (node (node (lf 30238650343447) (lf 1144016568389681163) (lf 30238650343447) (lf 30238650343447)) (node (lf 105015911211163) (lf 8265123224305089069100) (lf 105015911211163) (lf 105015911211163)) (node (lf 2040033) (lf 1103496268653133856) (lf 2040033) (lf 2040033)) (node (lf 3293449) (lf 999880487445118996) (lf 3293449) (lf 3293449))) (node (node (lf 1008911880453079184) (lf 9150503878454858579992) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 106115288670369) (lf 7527109351664846848054) (lf 106115288670369) (lf 106115288670369)) (node (lf 17114587343) (lf 1103496271471706186) (lf 17114587343) (lf 17114587343)) (node (lf 3522869) (lf 855771894291628054) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1335443) (lf 3482023) (lf 891813892027105312) (lf 1335443)) (node (lf 11068532857727317475340) (lf 126457259802696) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 12175202411205714526218) (lf 1008916274405441608) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 2105521) (lf 909818389160312840) (lf 2105521) (lf 2105521))) (node (node (lf 1433745) (lf 14228185172) (lf 101166881816624) (lf 1433745)) (node (lf 1387172460461703204) (lf 1035937872303685672) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 15101206735) (lf 1103478675124649996) (lf 15101206735) (lf 15101206735)) (node (lf 2105589) (lf 891789696731103244) (lf 2105589) (lf 2105589))) (node (node (lf 12416458905) (lf 119853479051275) (lf 12416458905) (lf 12416458905)) (node (lf 35738356211759) (lf 864793387331960884) (lf 35738356211759) (lf 35738356211759)) (node (lf 104576584825608357357961242) (lf 90168208769060) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3162391) (lf 828752501322055700) (lf 3162391) (lf 3162391))) (node (node (lf 12013887651) (lf 819240) (lf 12013887651) (lf 12013887651)) (node (lf 13356277955) (lf 981884781036519478) (lf 13356277955) (lf 13356277955)) (node (lf 123710025113761) (lf 882782497342062600) (lf 123710025113761) (lf 123710025113761)) (node (lf 3408193) (lf 882796790993436694) (lf 3408193) (lf 3408193)))) (node (node (node (lf 11074117765) (lf 3375485) (lf 6494019616045590200356) (lf 11074117765)) (node (lf 846773498580074636) (lf 123159932829786) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 44535388872717) (lf 1117004865827799116) (lf 44535388872717) (lf 44535388872717)) (node (lf 2007267) (lf 104465953177608) (lf 2007267) (lf 2007267))) (node (node (lf 14027071633) (lf 9060122664) (lf 999906881764573252) (lf 14027071633)) (node (lf 135802505339063) (lf 139646433263656) (lf 135802505339063) (lf 135802505339063)) (node (lf 14295916691) (lf 1103490770289606676) (lf 14295916691) (lf 14295916691)) (node (lf 140754603131070) (lf 828752500785184780) (lf 140754603131070) (lf 140754603131070))) (node (node (lf 1302559) (lf 10201366552) (lf 1302559) (lf 1302559)) (node (lf 140200686117039) (lf 1116998268757737524) (lf 140200686117039) (lf 140200686117039)) (node (lf 6241869901) (lf 93466743652394) (lf 6241869901) (lf 6241869901)) (node (lf 3244321) (lf 7305703368091958116372) (lf 3244321) (lf 3244321))) (node (node (lf 11074289796) (lf 139649520484396) (lf 11074289796) (lf 11074289796)) (node (lf 55530505183301) (lf 7822338323837052616762) (lf 55530505183301) (lf 55530505183301)) (node (lf 1859747) (lf 909808493555515400) (lf 1859747) (lf 1859747)) (node (lf 3162443) (lf 122058139484182) (lf 3162443) (lf 3162443)))) (node (node (node (lf 9740205143286557491204) (lf 112159246352395) (lf 7674728330355460833316) (lf 9740205143286557491204)) (node (lf 12819226795) (lf 837764092583575592) (lf 12819226795) (lf 12819226795)) (node (lf 990906280989769868) (lf 1117015860944076896) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 2007253) (lf 999906875724562440) (lf 2007253) (lf 2007253))) (node (node (lf 945853788618653843) (lf 94567060504620) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 136351858475160) (lf 819749696892747820) (lf 136351858475160) (lf 136351858475160)) (node (lf 14832803989) (lf 134704133701654) (lf 14832803989) (lf 14832803989)) (node (lf 3195139) (lf 936849886958714892) (lf 3195139) (lf 3195139))) (node (node (lf 14966841503) (lf 9371765728147973521432) (lf 14966841503) (lf 14966841503)) (node (lf 35738356162593) (lf 981901273039798324) (lf 35738356162593) (lf 35738356162593)) (node (lf 69825364451407) (lf 1103489673596534846) (lf 69825364451407) (lf 69825364451407)) (node (lf 3260715) (lf 7453376399873705295892) (lf 3260715) (lf 3260715))) (node (node (lf 127005875364007) (lf 112162400469046) (lf 127005875364007) (lf 127005875364007)) (node (lf 954875284410613892) (lf 7527172407557188288576) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 13208400242012120989734) (lf 7382155272) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3473749) (lf 6125039693076896153626) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457381) (lf 6494001599448057430048) (lf 77978150488493595035746308)) (node (lf 11745452195) (lf 116561118134336) (lf 11745452195) (lf 11745452195)) (node (lf 114912455614661) (lf 918844281857867848) (lf 114912455614661) (lf 114912455614661)) (node (lf 7315693645) (lf 87968312459272) (lf 7315693645) (lf 7315693645))) (node (node (lf 918813498284261508) (lf 425991) (lf 8191237165519779430438) (lf 918813498284261508)) (node (lf 3959857203) (lf 100062269456424) (lf 3959857203) (lf 3959857203)) (node (lf 999913480378728646) (lf 134703462531080) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 206716307161204) (lf 7231790286609372577804) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 10256632915856673923078) (lf 918844280247222279) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 855787295844155546) (lf 1035922479141126188) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 2039961) (lf 1103478676735262756) (lf 2039961) (lf 2039961)) (node (lf 3244301) (lf 7674539170375017906196) (lf 3244301) (lf 3244301))) (node (node (lf 2617548835) (lf 9150593950447406153752) (lf 2617548835) (lf 2617548835)) (node (lf 7121298999747529801888) (lf 9150422830154240180278) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 53332690051105) (lf 134704133947472) (lf 53332690051105) (lf 53332690051105)) (node (lf 3522871) (lf 999887084514967574) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1089541) (lf 3506547) (lf 7305793446681575456800) (lf 1089541)) (node (lf 97318390292621) (lf 119860458373196) (lf 97318390292621) (lf 97318390292621)) (node (lf 120410282221763) (lf 1117002666804543560) (lf 120410282221763) (lf 120410282221763)) (node (lf 1007735) (lf 101166478606344) (lf 1007735) (lf 1007735))) (node (node (lf 1695883) (lf 15033491552) (lf 7674728336952530599984) (lf 1695883)) (node (lf 1499191) (lf 1117004865827602472) (lf 1499191) (lf 1499191)) (node (lf 14027432081) (lf 1103496267310956556) (lf 14027432081) (lf 14027432081)) (node (lf 2007229) (lf 76973196099596) (lf 2007229) (lf 2007229))) (node (node (lf 50031738707987) (lf 139646433263627) (lf 50031738707987) (lf 50031738707987)) (node (lf 69823216705567) (lf 981886979388424244) (lf 69823216705567) (lf 69823216705567)) (node (lf 121510733439179) (lf 101166210834470) (lf 121510733439179) (lf 121510733439179)) (node (lf 3293463) (lf 738671710131486740) (lf 3293463) (lf 3293463))) (node (node (lf 29140078338083) (lf 11543150636) (lf 29140078338083) (lf 29140078338083)) (node (lf 13624729795) (lf 1144014369366769718) (lf 13624729795) (lf 13624729795)) (node (lf 17248821457) (lf 999876089398525960) (lf 17248821457) (lf 17248821457)) (node (lf 3547567) (lf 882798990016725014) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13221798021) (lf 3473789) (lf 7010555471708161441828) (lf 13221798021)) (node (lf 4228259887) (lf 139652607492186) (lf 4228259887) (lf 4228259887)) (node (lf 114912724082885) (lf 9371927890719907987540) (lf 114912724082885) (lf 114912724082885)) (node (lf 2023635) (lf 114361557975048) (lf 2023635) (lf 2023635))) (node (node (lf 1543675923) (lf 102263909990440) (lf 999907981276201030) (lf 1543675923)) (node (lf 855785096552530086) (lf 900814488306352172) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 14698569923) (lf 134700107415572) (lf 14698569923) (lf 14698569923)) (node (lf 17249067257) (lf 828753600296828940) (lf 17249067257) (lf 17249067257))) (node (node (lf 6375612447) (lf 774702701744554008) (lf 6375612447) (lf 6375612447)) (node (lf 140200551866551) (lf 1008916274136809524) (lf 140200551866551) (lf 140200551866551)) (node (lf 15101305051) (lf 1103490772168654896) (lf 15101305051) (lf 15101305051)) (node (lf 3195173) (lf 855785094202769428) (lf 3195173) (lf 3195173))) (node (node (lf 30239321546787) (lf 13422362676) (lf 30239321546787) (lf 30239321546787)) (node (lf 97926090784102505085681668) (lf 8265096210403906191418) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 13134604257418382426180) (lf 84664140349448) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3293515) (lf 936853181466918934) (lf 3293515) (lf 3293515)))) (node (node (node (lf 106507) (lf 10201653272) (lf 828755801064947750) (lf 106507)) (node (lf 35737416622125) (lf 1008900880973791272) (lf 35737416622125) (lf 35737416622125)) (node (lf 5436465227) (lf 134699569741832) (lf 5436465227) (lf 5436465227)) (node (lf 8121147447) (lf 999907975236206600) (lf 8121147447) (lf 8121147447))) (node (node (lf 46732801155093) (lf 6711312395) (lf 46732801155093) (lf 46732801155093)) (node (lf 34638576050203) (lf 7527109346167288709164) (lf 34638576050203) (lf 34638576050203)) (node (lf 1728711) (lf 134702523695130) (lf 1728711) (lf 1728711)) (node (lf 3260675) (lf 7453376395475658784780) (lf 3260675) (lf 3260675))) (node (node (lf 53330676293657) (lf 9371783742546483036184) (lf 53330676293657) (lf 53330676293657)) (node (lf 175926222913568) (lf 1117009263874179124) (lf 175926222913568) (lf 175926222913568)) (node (lf 15101321435) (lf 104461859930174) (lf 15101321435) (lf 15101321435)) (node (lf 3440941) (lf 7674755343157132083220) (lf 3440941) (lf 3440941))) (node (node (lf 1035927981531652230) (lf 12214632502) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 56630151028807) (lf 8265060184905422045248) (lf 56630151028807) (lf 56630151028807)) (node (lf 16577781927) (lf 882790193923571720) (lf 16577781927) (lf 16577781927)) (node (lf 3391835) (lf 828753601236353050) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1335429) (lf 3424615) (lf 7674593220167616217120) (lf 1335429)) (node (lf 1417261) (lf 126456722931776) (lf 1417261) (lf 1417261)) (node (lf 14027399367) (lf 954873078876897352) (lf 14027399367) (lf 14027399367)) (node (lf 69826438291535) (lf 891802890870751240) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 253963) (lf 12482723851) (lf 8191246172719034187814) (lf 253963)) (node (lf 3959840803) (lf 102261292744744) (lf 3959840803) (lf 3959840803)) (node (lf 53331750395977) (lf 114357464334344) (lf 53331750395977) (lf 53331750395977)) (node (lf 2039993) (lf 8191020978444014092300) (lf 2039993) (lf 2039993))) (node (node (lf 13745439023113) (lf 954875280248963148) (lf 13745439023113) (lf 13745439023113)) (node (lf 12685107373) (lf 864791188308672564) (lf 12685107373) (lf 12685107373)) (node (lf 15101141145) (lf 855774097408770084) (lf 15101141145) (lf 15101141145)) (node (lf 3211535) (lf 828750302298767380) (lf 3211535) (lf 3211535))) (node (node (lf 87650737709102135901454371) (lf 12214255656) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 9445602264933327044768) (lf 9371810780636921724982) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1585320401457250336) (lf 76967290437640) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3506491) (lf 101166075904022) (lf 3506491) (lf 3506491)))) (node (node (node (lf 4630585349) (lf 3408249) (lf 882793495277371424) (lf 4630585349)) (node (lf 103915728511141) (lf 136353133035596) (lf 103915728511141) (lf 103915728511141)) (node (lf 8043708269824413548682) (lf 954875277900152908) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1007715) (lf 936842186350477320) (lf 1007715) (lf 1007715))) (node (node (lf 1433759) (lf 819211) (lf 8191246178216592326704) (lf 1433759)) (node (lf 65424633159703) (lf 1008926169741606952) (lf 65424633159703) (lf 65424633159703)) (node (lf 8265082710607389065360) (lf 1103469879568367636) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 69826438225983) (lf 6125039685380314759180) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 120407194820755) (lf 100065759117336) (lf 120407194820755) (lf 120407194820755)) (node (lf 96114251522628260181950494) (lf 1116994970222805044) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 120410684874907) (lf 1103496269055787046) (lf 120410684874907) (lf 120410684874907)) (node (lf 3522841) (lf 7231871355800711905300) (lf 3522841) (lf 3522841))) (node (node (lf 55528894308389) (lf 109962706092076) (lf 55528894308389) (lf 55528894308389)) (node (lf 8338874188302428700867) (lf 864793389747929146) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9445746397716005126304) (lf 720657306387382280) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3162439) (lf 936845484885409814) (lf 3162439) (lf 3162439)))) (node (node (node (lf 319495) (lf 3383707) (lf 855785095276511268) (lf 319495)) (node (lf 7449468971) (lf 139653010145376) (lf 7449468971) (lf 7449468971)) (node (lf 112713566560397) (lf 1008926170010091610) (lf 112713566560397) (lf 112713566560397)) (node (lf 1728691) (lf 891817184522125320) (lf 1728691) (lf 1728691))) (node (node (lf 1812127763) (lf 119855827861544) (lf 7674728344649111994430) (lf 1812127763)) (node (lf 1107989974287311014) (lf 1008900880973856812) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 12544308438262509879364) (lf 134701314785302) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 2105593) (lf 7674593209172499939340) (lf 2105593) (lf 2105593))) (node (node (lf 4228112407) (lf 774702705502683160) (lf 4228112407) (lf 4228112407)) (node (lf 140200551833759) (lf 1144024264971190324) (lf 140200551833759) (lf 140200551833759)) (node (lf 15101305037) (lf 96765278535728) (lf 15101305037) (lf 15101305037)) (node (lf 3260711) (lf 936849887495585812) (lf 3260711) (lf 3260711))) (node (node (lf 30239724199971) (lf 15033172020) (lf 30239724199971) (lf 30239724199971)) (node (lf 117111747289283) (lf 981886980059775034) (lf 117111747289283) (lf 117111747289283)) (node (lf 13134604257418382180388) (lf 93461307113480) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3490125) (lf 936856480001851414) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1155211) (lf 954846692946640920) (lf 7674638259462424887334) (lf 1155211)) (node (lf 1369121227842879528) (lf 1144008871808172072) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 5302214727) (lf 16441851912) (lf 5302214727) (lf 5302214727)) (node (lf 13798732086666477748278) (lf 999913472794427400) (lf 13798732086666477748278) (lf 13798732086666477748278))) (node (node (lf 10182981059645284720644) (lf 139646432870411) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 11585104749883086422042) (lf 864785693166534700) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 14967005383) (lf 1103472079396962336) (lf 14967005383) (lf 14967005383)) (node (lf 3449251) (lf 738671705165316116) (lf 3449251) (lf 3449251))) (node (node (lf 106113677910169) (lf 7527172385566955733016) (lf 106113677910169) (lf 106113677910169)) (node (lf 106115691389105) (lf 1035947767908483124) (lf 106115691389105) (lf 106115691389105)) (node (lf 17114603743) (lf 1103496271069052996) (lf 17114603743) (lf 17114603743)) (node (lf 3211569) (lf 882790193923571734) (lf 3211569) (lf 3211569))) (node (node (lf 26940786663433) (lf 105565599039546) (lf 26940786663433) (lf 26940786663433)) (node (lf 12027736546106338197510) (lf 8043735284817523802176) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1108012517094375590) (lf 999883785980035080) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3277151) (lf 909828290133966874) (lf 3277151) (lf 3277151)))))))
set_option maxRecDepth 524288 in
private def p36166 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x128292ac15b00f2495292bc2bb2311495606f82bb23a946ee053872110761f0c8dd52538bca1c92928c4410945493e01c808c8e4b029c392924d900220ac314524988ee016c1d49248a497016c924c40d07f548fe91f80a6a48f212c3f084a2a48b016c20683fca48712dc06252418196093a91fc72123b201c2393c727014d48f635f833e8227016c0908112a20b1664882523ba3b21f9291cc71d014d48de10f827e83a7074c0f35235825e20ce34f82ec8ec3214c419864a8e371c6c3b05233865a27f2918c12d020148be02d81fd007a01b2916d1d90f0148ae09081ff04aa4622914c36f0505489e2cc84a6a44b1afc314518980b646e4400876103ca00440029188a373016c3878737237146ae8d581eaa447016c09081168f4b20a43d25191814e46440be5221843e0a4290fc0df02b201ec17b82bb0272481490ec7330e891bc600b80a70de21bba3b8c8010ee1486e0d1824a8f931eac3e447598eb2029a90cc04f0476485e0d181c8a42b1c7c0535105814e129c882871ca42747cc1bb521181920a42907d1db02f14836145824aa33f06848cf520b82520bca904c05b011201bc903d1d90e2d481606f811084130bdc104517380c645ca901c26b06cd480603d8208a3d319948f447678ece21128ffc27b06ed47f619683708ecf20bc3b38202a3f721843cdc8530f3547e6399874e8edf20a43b751f780a6068414581c8a3eb1dc438dc8010e3547ce42087b0a3e309a40f846978d2e47be356883f10a621428f6c78b23d720bc3b347018e021fc28b9c26922e547a633986968fef214c3fb4841908621028f3c725014d1fae42987ea8f5b19ac14b82b08f330dc43d68798a3cb12d431a51e3852e0aba8f0c29d066a0bea8efc0c722f1217642f885d22c11db610580a70de21db23b5c84b0ed547761b682828ebb20ec3ae51db8e9e476641d870aa397017c0ff91caa3af017408951d580ba1bd28e9c85f0f31474606785b90321473e060836aa36719ac157915f0d2d1c568d98714a39b1db48d9d1b304fd472e01d806ca393213438a50fda2fa09fa382c64b0d5a43f441846c58e0a1b128e3c84d0ed946ae8d5875ca37b017c8de51a782a2029c04587598e3a212c38946fd845209fa37dc7c9014e1bf439346ed8eb21d8437686fb0e0e1f1c8d351c58e42029a8d3d1a700e1470e05383fb0e42470641d87c2a37f1e0c13f51bd833a079a8ddc5e507520ffa8dcc06d000604428dbc08904fa46d638a91b3909a1dfa8d8c085235f122c06251ada35a029a8d4d1a9014d1cce41d8732a35b1ccc8d5c83b0e4146a6391911d02211bd605387210dea1ccc08c47838df61e0a8d3c00707f545e603f9178a34b212c397518d80ba46328d1c05d007a04848d0c06d22f7029c8bd8706a33f09c403182cd03e146764148746a337105c1f55185a30a1d628ccc1590221465e13882dc8fab212c3ac4743909a1d0a3dfc84b0f7d1be609d80a70e861bc6426871e801304ec3a187470de21be438f87d5014e002421651958e8e20a43ea51938e9605ea8c8d17b0e95463e0568290a31b037c8c5c0a70e421bd439981128e6b1cd4414875ea313044403691878e5e461642587068e57213439551838df61d820e9c761014e1bec39241cb8396007c0e94149810205228c0c19d03c945fe13e917d814e1df48bdc84b0e3945e60268094a2ef02b4057836aa2eb018c1389173834207c28b8c4f1020d45be0318271034207ca8b6c6730d8645ae8788694a2d3008401981c88e0b2174382884f909e1ab21b2c49908d50536040814c86c70d9405f8362a2cf03041b347978db21b3a381c7030f2d452e8a58798a2cb06ac0d686608e031c0442351638cea1a528b0c673229d450e8a18798a2bf20fc3c3c8530f0d1bfe42086ff0f620dc28aec27306e1456e067818ea2b3202438087b306e5455e88880348f5b1c143d651558cf61b128a9c17706e545463d6879190be1e428a7c6a10d89453642e914b90be1e12889c2b10f131ab48898788906b20d43255149896e18d23f6c8430fd9451e34086ce8e7b1c0439e51458ff6202c3cf514390be20f28a0c0cd052144fe37f8795058944f64218788a2770a3c14380c4a27309bc10e44c78986131c1eb80170f72212c37551378ab610ec23551358b3644ce4208843100d44c633d8331058544be00e803107d108e60d18239043944b635886b90aba06340c58167073144ae190831d15ed16f61db85bca2530c7c18c47a390961e8a893c6dd224b0c8435d5123816203040c5512180ca1a34202511f8f8a44764148734a23701942489119880a17c42fa8660a22f199c2ef91158d5a2054889c84310a944460d281a70cc1443e34f910d825e148a885c55f08dd442609585228ffb212c3fe4193815602e40c7418d832602b40c65107817e063a882c84b0fc116f60428491087d16b62de85b50d7516962d685a50d75440604283b12201440e2468065082e0ebc202510188ae122c21f50ff8d5a0dc442888530f5d1fd629686ad0fea43f642f884ea1f706a410e50f98cca1a5c2ec883f1027214c40950f7845a1ab43bc882f10ad43d62af86baa1e7152c29750f1907a43be42f885ca1db03b40a3469b8cca1a6a34cc6650cee1a62267c4cd099e00d2875c6a5053a0c9c17c50e9835209b40fc50e783ba080a34ac6650d29) (ReplayFast.packedGroup 6 0x11ec40553078b5e0642982c3890d754c0e01c840f089e4c06037920701154bfe31786baa5fb1d440bc52b184b6067403d805f238a479c3ae877125614bee23e871c8c6718cc35d52f984be471297bc0c3097d4bd62d7818ea5e71b7436752f182de0d82977c5610d754bb634f8522a5d70da41508318868b0d1406252e982f61d4400b52e7874a0fe2972c17b01164b8e8e4874ca5c30ecc1f652df8aaa1ab296ec08901f64b6e3968716a5b31cac07e41eb8e6a07aa8edd1db02f54b5e14b82f8a5ab499c03652d3a3c6452c17c52d1889e022a967c2b706c14b3601981cea5971ca43a580fb02f20abc3c387af06e14b268eb911d002d4b1e24684bea58b18b435d52c3848a1aea960d1f902f1499e9338706a57f0adc17552bd83a24aee01983eaa573001c1fc51f9a3f2475a8c9c80b232548768eb921d02754ade8f392b59002189a8f0c0fd23c21ca2959c02503914ac60f2820d056e0bd41b052af85ea04e2956d11103a14aae8ec8070a5530ebc202520982b24822953c1e5056e0ba2952c3a507f54a8e10f8094a5430e04174529f8d121b3294ec15901be475a94dc04101114a661d7841b07d9473612991cca52f44542ee5295805e074293dc733022549ce06f81510e2e1c4c38c87330e821d44088813902f20adc936c2f506da0d82933d1a50225495638b924f8e66475a925c0cf031548e61298199239b4734105522b8d5a1ed41b943b3876a0ecc330522980da461c8cc52278db64896344857f0d99482638391e1a34a475a8dbc7910f0944660218229223146ae06784bea3471f7c418516d8ebe447408c51558242466216fc69105c10b5e16b865905bd446e2449224801301f4004511980ee46da879c07724d9074e02f81d290bf017c8d546c58d421b12263c4c5098d216e032911890b311fc93346ed80c21bb242bc153234521561db911a841301ec104485388f6489a428c257245121361309254909701dc904484382a649ea41dc06524e5044e0a981129073054c915483788f2492a41ac077249d20be35291e0905b1a848b6482b8d424552038c05b00e101b602d806c80df016c037407380b601ca298c6a30a6114b6351852c8bb7199c2ed45dd8cce177209cc0790271079602f81e4811b01dc046420b80f6082a09dc079027504f603c813c87f701841fd408980ee0222217c07d085d0fe603083f887ff01841ff43fd80c20ff20f4c05f03d107b602f81ec83cf017c0f341eb80be07aa08cc05d0231045602e8114822f017408b411180ba0442216c07d0859022e03b808a856719ac15942b18cd60ac215ac66b0569138e33484e289cf19a427344e58cd21392270c66909c10abe33582ae841b01ec106443180fa10c2360c6a10d810be635282f88a671a8c299452f8d4614ba414c6a321e50bfe35282fe85fb1a9417e42fb8d4a0bea26fc66909bd1b0e35086c28d8f1a8436345df8cce177a2ebc6670bad176633385d8904b210c41a481f9086207a3cac8430f291cee421873a902b210c40a482390a6208a3edc8530fb51dd642987748de720ec379472d90761cb233fc84b0cfd171642585c49017212c91c46eb90961baa3e7c84b10491ede42587ce8f6b1edc3da47a18f6e1e823c7c7b70f1d1dee3db877a8ed31edc3b4473f8f6e1cfa404c80b10111fee40587fa8fe3202c3f847df90161f7a3e6c80b0f99208641788208fbb20bc3ee47cb905e1f2a40bc82f102d1bde42f86f6833f217c0cf481d90be20723d5c7ab1059200e3d588028fd31eac3f447bd8f561ef2400c80110551d4641487508ddf213437747bb909a1eea3abc84d0ead1ab642d86ac90632164356482390a21ab2407c8570d591d5642a86ac8cff20e433f464b906e192a37bc8310c951876411861c8b8b203c2e2419f8eaa067a00bc6f7002d1bce37980168ddf1bbc00b46eb8dd6005a907c05b241d4a4e17b815b04ba0cf28c0c05f2301466606f805d23314a360a8928ca3e3018c8f851e38cd6478a89cc083227108e60418238887f021421f409d80fe027204cc07f013107c603181f083f3018c0fc41f580c607d20f9c06303e507de03181f6843b020c10e50fb810643ea202c0650809025e03f8096812b01fc04a409b80fe026a279c66f09e543b604090ec828f02040a34145810205120a5c081029543a603190e8a5231b6c35d520fa41e01b2947c21f03914a3603c80d902714a2e2e680348e171c2c41d878105051de63c5882f0ef14a261908246a50f095c1b7827ca50b056c90291f902f148160ad805f05764812941c7e109494a060b485ab031549fe2c987a789a2151a3b7c6d90da51d1e3b78746873f20043d34397873e1acc1cb4fcba10e0aec7e547d98f561f623a0c84b0e8149f603b82290086022293dc0d7023a044293cc03107dd1ffe040816d24e11c8e0d081ce814f029c39188290ffe15c293bc48f0c6949d639180a6a43f017c90f527381a21234062527181a249be24780c4a4db1d64046526b93d20cc44ff5269881a128a3e1c36f02f11c86053872110761f0c92252478f7e1c1a38ec0a7248e1c72933c05b00fa1bec924526581be05648ea517180aa45c238fc0a70fa21c7a8d5d1ab014d460612d9180a4c71f043e8c84d0fa1498604182670189497e14680c48e5f1cbc4259192a4bb14141f4525b80c609a40625259881e)) (q (ReplayFast.packedGroup 6 0x42b2a55c019004a073aa54c0bd004e116429c843ea94f1c343e2840d07f2001c037534582aa4d12a52d187022d528e12a9356a94309540e946ed8dda079aa4fc197293b098c0f352aba5561f92a4dc5c70c2952662fc93fca92f1b64366549588be524e1d8843ea92303341c185ab031d523e34586cea91b09648e247d7885e189440087d6a91701ec03c8e3f061e37f291ec16304ca48f2a44c05d02c2479aa43c53d0b79521612d81eca907057c08c54818ab610cc99b521d82b2037c08e921ca8ff01842f2807d286951eea3d8762a8fb082c3b9947b8f561892a1ad4350c4951e60bb9477a6ce1a6a8a2c5c70c7a18ec9a1860f0856081c296914505f14eae18e93aaa8eb27844a780f7148d51ce44c80f7115d00ae03181f300560312a38c83f1026175aa37c31d0d7551b634386cca8d7186c22854698992519e3488660a8c3185ca3054658dd24492159c647056550b631d863d2859518e268854107e2140aa30c3cf0bad517e0b393caa8bb0f449cc545b887611c23efc5c30c2e175c22887df103151662a585690a5949e600e9278a8af18640de827b046151561988372a1a3434472d840b21b11e263358788a8a7389c841840b2109514640d87690405513e89e82aea89b1a1c3cb544b837a177aa24c8310b3950c62af9430a88f192ca22c7f109bd510e41f87870f59510603f801b010600ac0e7824ca87f01fc041824aa87b1764a1dc8170f154836190920ca8730a54158543789061c92a1ac80123cd1e263c491e2a86720fc3c391e2a863021403f84b508dd50be26184e0a84f02140408559284d50b6270942b856250a63c787f2a84f132c2a35425807201b2a11c80f102e175aa10c24d003600ac0e7520d80fe020c906541f8d4a208aa0ec08501061842a0dc677283544fe89f8862a8370b1434a94198e062122a0bc2b128171e3ca055415904a218aa09c32105160e829bdd37b0ea94e769ce84dea8231ae41d0540f8cca1a5441f940d9026208c31f85d8a817212434a540984da06a40f95407a30e0442a02c26927f90266028809895572aec55983cf1555500e42791d305f150060d781b10cc14ffe03d825323cd4ff60d081f2a7f711fc1d483ff24c610c29fcc05f032e1baa20dc3af08354fde066838f05214fd624183a927e717941ff53f18bca0ff29f7c07d0902202a9f6c0c9046e02629f5c16b061e05129f4c6790d854f9e066816701894f96066816901894f8e133823327c3068c10e53dfa05e42b4860816704d60e0c1b04921871e0e04858485d90ba20f248ed3cb018a020418c4919923a24641e88920923b0f4c1e6891ca7bb11142218e96a7b30bc40b393d8a7b73bec1fc53d98a1e0642164c0cf018e3a72160c2c10c7a0b227a3c25504b23d1a9ebc4f90d9948d61c082b724694f5601c844501154f4e295842ca3eb067404491f5240104e60ac80df02714f4613583609063202441853cf88ee462a9e6d0990906462a9e5c08304de03129e4c0d701be3a1a9e3c6ef0e114f1638493c3a39202228c5c05d23154f0602b81cea77f015c01a53bd8db61b329ddc5c90d1e1982144c28906424ee6048824aa76f094c0cc822104154ed6114871501190fc624883f09e1f3c3c27c8f08a35b054c8d68116a76705ac187826f06c14ec61879138a75f141428683e8a75b44f43d853ab86820a8418953a9866a1a64878914ea74f170c2ec53a58dc61aea9d1c55d0d75042e0728144820b042c00e810487e30edc20243e787ce00841f853a18dbe1aea9cfc2950f1e0aba9cec7f110614e6e2b4854b0b394e663f588130bae4e5e32284de88ab15541e98454a72b132c27942fd865a0bf29c9c43b0c194e463ed8804a71f1a44281538d852a0cc4162538b88764caa9c4c69105b54e1e10a9128a70b15942a15383864a0c529c0c55b08761502298c5690a614dfe3f888470d294df603c807d26b2130c3fc937b8fda13829bcc26f06cd4dde41f8694a6eb1b9c35d5371a6e20ac29b9c3c10bad4dc631e8694a6df132c2a0536d89a2150a9b5c28524bd4da618f86baa6b315349ac5367a3e60dca9b2c32506e54d8e10a860ea6c30854189535f852e0bfa9aec7f910821a529adc48f097a03129acc4c30a654d5e02f87c72382460c8e2800d03cd4d5603e848310154d4e03f80c701894d462ad8546a5c705e49718088a69f014404b534d85ee0cfa97ac0cf25e94d2e1fd924700e149be0b480cf24dd4d26020805d0112210c9a3d1a50e254d1612b836f06794d0e2e3860ca683095c1b791e7073e0cf299fc449008a43ca99ec03f08160fec77dd24700dd3bde77d85e51ded4cee2ab855f028e007404b53398046051a99bc58509a2150299ac6890d9d4cce04492e302f54cc61b78155241d4cbe0af82bb02214cb621383eaa65713442ab85770a814ca60b28144a64f0114227808ca64b05140a480ed0a8146fe8df8736a647088491c531fa63e477c0268243031a042c33785ac8c5717943155321807a01c2945c5cf25154c7e066804d012e042c2b0866f07194c760668188a637090c35d53198d161b321dcc3bb07721982902c55f08d53f2e15d92050e6a07921cacfcb21850e361ca838d0d754c5e2468404a62b20943fc852ca627130c296531189e20fb2987c21f03954c363ae81e4a617065c917918503c9106e20d8404a613) (q (ReplayFast.packedGroup 6 0x37ce02c84871be63c947858f511d3604840a981ff00ee00e403691d9291954164428407017a02ac03280632a0a3d7c7ad8f3d097e102c2208f5908ae3d747b18df388fe37caa82d5052a1f04aca615505880e52fca82811b296a102c29184f11f8e5436090902caa0b541443b550b888201940318059081600fc8428fc9205e098c0a9806d0e0e1c249aa91c921a6116c0458eecaa134354a83c40b219954162858e64a967420ca51c1ff2155524682a94b2a547528c00783fe9e1f019403190850c6252b2732c02300320422442c40700ca009c00c86f91cca394ca68888526223d6a442ce6500ca1be472990d71f92018c842849f017203c408f80d71e1e1c1c384870f234a47243c1932f2182541477692a3110a524409848858df201947328e531f92047c44252a380ca018c84280ab003242b4a568255254609faa82c0651ca600ec0454f0f80ca394c7e4811f00c6421491794ab20c5076e03b803901161c5c38991d90e66202c03681db0221399624e840f0df2101ca5f80651cca046c78794c30eb23f6c09090369e1f399408d849d0df202e40558f0f0316540a787c12302423c3aa81c0651f26047c79154fda8e21a6a732c49d081e1be424f840700ca018c0138019004a3994442850b07da53547ed9091025e035c81b81130e6244748e4870d245e472c83690b3039a087c12088351de553762ad9338a4a721ac4054885881e1be4a5f88890d3620fc422881310422214a6e9253110d53ee33986c0a9bb19d42e185ed0bb607f443d525380ca018c34692318b8e17fa741c6ab0a96220444285d71cf317049c94e65825a21da719c243052137fe3468608893b1be40328e771cca1274719811b025a04bc6e68e0f00ca379c0a980d700c638b46ff918a9ccb019403e80791ce637e429e93389c67019437c80b9015638cc0c58e0e9c671be40328de702a652fc203852300c638b424e95011b9a035c08e94dd1bff098c73c46fb8df60ffa488c3810321241e097818a8eb304b427885228df3127c24e840d0eb21b9c31784070d621b646ff86f91c66241c4884e338a4a02e4055806300b2389c7198ddd1c6a389429e82591c5e01f41d4842d0fb21c9c0a98e051bef04bc0c8490789a21494483853d1bee37bc9188de8920f02ec05c80651d06140c2f286910d1a0da473289069bef009c00c8df70a160fb26fbc525297e02e40558523032213c46fb8e171c2248c61d493f524c610b26fbcdf710ed380619691609bef04746ea8dcf1be7098c2f287d787521f5a488c409081a127424f8499297e02e40558e511cde53ec29e850b08d6064443e891102ee383237cc407093a103420487590d621b9c36c8dff0a4a02f405c806326da49fc37c8e2b1bca39c46fb826324a51be629280b90156016491884f10a1606446f98e0104c653f46ec8dbb1bae036403c81510df153f69298df11b7a054c06b811d29b9494e02c807901be056437c4e019bde38046ea921d1c2d37ce0318ddd1be6370c90e8e04a463009c00c843b07d137fe05e80b900c601642c98e331bda3a0c13185e5246237fc03c8159286948c605e80b90b26018c7198e830bca01949188e6524a6140c348868d120d494e03280630cae196c32f85ff05c2241a918c0230172053405d8065061e0da434885030cb6183a3acc409081a127424f94bf017a02e401187591ca239bca7d92310b2653f435e8de500c638ac02c807902b239c41319252a463008c00c84cb0ab248c427955018046006408054fb881210346f284070a46443c08d812d1c1a53540a980d723ae1cc43e894fb0a4a48746fb853d1cd653fe1d4842ca9f737940a980631c5602e401194fb29fb051c6fb54fb80f246341318e70a9f305648c647598eb253de20394f2a9eb098c6ea533981724ce2a79c02700320fb2a78c0bb01720de41b454eb80b20aec130886d23591d662768759081252fc44994eaa9df20fca76c787055d53aea5f94e98a160bcaa73c1bf23c5510ea21869aa9cb0aec8d448938cde1aec19088c71132224c34d883f117a204ca70c1c10c32177a3acc409081a19bc24e849f017202ac0318059004600647138de31ca213c42768dc729be538437394db28de1aec1908095028a36b46fa8041011605643ac54e1893a538c0318e2729b65382a71c0b90156046c0c894c8a9c3378c6e380d7017202ac28594dd0322054c70452db81164b6c07e54df80ee01f44378dad08be3952a6ed18b0a16219aa6dc2631cb55366a688e52a9af15442ce534b802a00149a5544b8c32512aa6ac06529aa10342078f64a9ab0194a69cdcd0812372a086c10f021a1bc2a68c40d081e43220f1d22f0e0e078c405533d874a4cf283fc06500c638b4825820120f941360318e31209a080483f54cfa8760abaa66d22d04fd532e46780f711b552fea5f811b0a12530c34f94c729935324a658dc7023a378aa65ce092993532409081231e09532678f811f1f1945b68b681eca98f008c00c8106a98b047c7e654c3817202ac0c54e159bda385408e8dd29ccb37b415d8e64a98339647e7811f1ec152fe28b8876a97b035c8c554bb8242048c78654b984660a42a39d47310ed50a6a1487aca96f0a8417054b580ca3f247298121205d52ce0318e2720f20804823505583fe07f482a54b1802a0ffaa57c1ff10f552b60328e5303fe) (ReplayFast.packedGroup 6 0x220444185691115548e03280bd015612fc6e984651d321a7c0328dcd00ee3c240318f4100b2148c08d95170c623d3aa8fc40729e6547c071806509e23d6c782848502c2548c78f85b90a16530aa91c0631e7a3c146e3805902e2048409888672a2e54863188f4aaa3f0194a7b84f11b8e3d6c2068f5eaa3b197c32c8502aa371c0426f551981be076aa8bc1ff04aa5456405918b0e0e000c0365513857e20b2a88cd892a0b103c6bc54f58bca527aa63c19d03a5476e8ed806ca96f50ec2ef54a384b646f2a17c1fd2615412e92b806500c6412c76d803d281708a441a920700d9495e13981ff20fd46ee10390ea90bb21748f441298252540281dc55f07d13fbe18f81449c3302ac00c809687ef09540cb822921e602341fb87171b4b1d740f349258176009410f821d124a36941108da8924b088c1148e18923f009c00c866f07d9246648c891f079e24927bcc54d285d16a60968f7281c7038c73285a89ee71414a634f6da8161eb27b5d033081a40ba7b3d037081a40ea7aad0e30b7240f26e9c4f11ba539962828e649ea318c485c4dd3825a531a64dc4f10e7704b408140e38b52101c01380192622038c2d48c9b1ba6018c7a88e271ca2102472b86311c8223840fd873a9ea33ce42d44dd3880e009c00c931108161034032806311c201ac441812d2a12420c31894a2993716a47328c9b01c6142c6e94dc98d2252da64dc5a900ca326a64fc83f0f0e50e22d4cdc90b5201946e680e31ba616a40328c9f1ee2142ca7b94d49b9316a40328dcd193e3dc420794d5080e3724789c51b29e537260328dcd1e123dcc2d58f2302423d6c34f88890a0a21fc2bf8577111622048f4854d107e1fac2734c9f80ca16a47b985a701c616a40328dcd00c63d043188df31e9d16a62d4840b01c6101c64f8dc90fae018c38d86311e7a3d2c6f9c1ff11c137262068dc89ba7220c03588e09b933c4c0318f4503fa238264fc4070b52102c2068505193e53cc7b54c9f8a0a169c6f94c7da4ce48ba2d4c5a918f3143ca5f45a981c6374c2d48511126621cc63e80631b8636ec63c8dc7080e016464f8dd108f2142c8878dbf02a63d5264fc11b1e8e04bc6df45a980c6370c6dd8c7b1b8e327c2bf85770b56168c2d385a91b7e37440a98479075a4ce435d8dbd00f2037c42691d51b920adca784c9f98fa018c6e18dbb18f2371c02c88731266327c6e884791ea23d5615f8dd49ea336ec05c80ab02be054c6e489111b7d0eb603194f51b850afe2f28263238a47041ff8013075a0eac8ea82bf0572233e34a86f71079038e2ca8885119e52fc0718dd11b8e327c0978dbf023637447a3cdbb02a6018c6e180651b9a01643188dc51baa3d1c24385e51e920ffc007801323153d263e291c1223a471400591d6993f101c05e80ab097e018c6e18dbb00ca373402c85230ac21324a6184f31b7e115c0a98dcf00fa11fc3188dc51baa3d1c8dd40e38b2a233c03280e319373ce472940e3aa02233c071812d0e7752ac70d40e3919e2214a5f80e30b3e201c420873b024e21ac096812b1c1121ae34d888881c7233c07186311e72018c7138de31cb639040cb8153090e17940fd886b29411f3634d84150eb31f3442340e3910a395c64e8407297e1d640968e6d0a460e9402584ef10d2038c72585e38c5e1aec1c482f281c737ac0a980631c62065c64d8c9f03f63d24070c25500b248548f394a10dde460c2f385e301c2038c0f286f7021a20f434a88889e93121c7404f43817202ac0c5903a919f233ca828f39825a5402799c32126e93ca62e185d69e23098492b48f18dce51ba46fc7870569233e4428407297e02f405580651e223dc425f8f7500ca3dc43188f4f119e06cc79488df0d72119c74c824f045223c246fc0651ee218c47a780631e8207fc46f4f29807a018c0328f4104c611047848f7100b21a6c42388090b3e04840a9922f0e0e1c249aa91c91ede022c78ac45b1d31237e473869b108a211c3e588090822166c1e085510a96236c9ca88de919f018c0328f411ee218c47a781ff1e12239c34d883f108e1e1c404859f10720ae415788ce9e235414442840708161f5c38d8f111e2752ac79a4f1180c63d1478694bf03fa21ac473869b108e3dec404848704c6215c2cf4df7817202ac6fb48d991ce236434d8553226937cea798f688faf009c00c866f07da333238dc0bd015612fc22086310c5a018c00c80251be63cfc7b68f4d090e1c6c3eb8f6708b2116c962946f1d2e0c7c03b81931e5208a40e48f328faf018c79f85e504c6121c05e80ab097e11043eb471b80c63cfc7b685e504c6121c220871b0fae3d9a38dc0631e7e18c47a681ff1eda098c22080bb004a116422d92c51d2e01dc78a821d1e92088c8de871b106937ce220863108ae119423192c51e223c4c6f98f1d825e530a78ac0b901560164011821f064205140c78f291e3a3a447aa8f150072098c8d34f2980b207fc12a90fd04fe1dfc8e488351e4b3a2478dc1531d093c4e05c80ab00c601640118f3b1e023d0c7468f4708fe00e4789821f064243cc0a2818f02b2054c7f74f138176009410e86109e2302e4055806300b20c740c78df31e363cec7808f431d1a054c7a3807d08fe00e487991a704463c4c1848f389be701646f98f111eaa3ca47bc8ea103fe0954090815300fa11fc785c0392341)))) (q (q (ReplayFast.packedGroup 6 0x2e40558023250206240c58e77071e0e042dc81611c8e397c73a8255057611ec42691d51bf221b46e481449b9b010407e4dbf8172008c38dc30302890eb601380190aba40ea086c019004a4b0c0e440e380824b6a033c0670e3604341d680e3080e02f405584bf0d3e3c7479c8dbf1e8e046c6e5c5231b7b158426484f281c702f408680ab080e0eb425f871b00ce038c032806300b2394c7138de31ca212140b083a50c62536c8688e410bca0ffc3e487d71b5a116ca3f8e54875b1c6c0338065075a394c72884091cad0eb6033871b1e720eb26ddc065124b383470984091c1d24662048e3091df36d42048dae8e7739142048e4a825301dc02c8255124a45fa086c71b00ce0194086873b11de383c0948dcc91df23bc6e581291c1923be47785b91e7236fa477c409075a04a470947d780ee0954393473b821a1c6c03380651ca6394470484090b72395a086c71b021a39946e3410d8e3601940868f391b9916de2db86ba821b019c38d810d004600642d8855d0e760eb22d4cde5048b10246f5410d81c6019c38d82450fae043435d85b70b520eb2476c40712310eb6a6a8dd0848b008c00c866f0e7631ea086c10d1cca36ea086c48502ae043412286b90d6e016400c80250d3e3ce46ce83ad039201dca32927505e60bac88e811b056e045a122c019004a09140e4410d8aca05c435c86b30b7e12140ab80ab0032043425a8096821b05c435c86b30b7e04343188e651b89043612a8dcf021a3ce46e5410d8172016401183a511da0c7c73281451b8236746de8197009601dc932810d231923b628288ed07a223ba6e7ce651b8208a46ce47d78e36018c71385a91b851c6e03280630e361f5c8428f391e811f5e3eb803f0e36038c0328dd31baa16e477e81571b9e39947ad4dcf8b2a3ce40328f090c623d3c0ff8dce9dfb01947918f39205d375638d8dd51dfa019478e8f391e453bf638d80651eb6543c8174dd5817a374c0558407097e1f5c01f871b01c601940b88dd51e1e52d4a8590d89bab055c05e80ab097e019402c8f391e120484a9486311eea3d3c24481ff00da1c1c9f7880b1ede01dc78a4dd38fae103c38d806521aa3ce47b84dcf8242476a66ac68d0a05326e114808c8faf0194033871b21923ce47b2471b8fae1c6c08d840d0816019c66a87d70e36102c03385b919363c1c0908f2099371f5c38d811b1ee5222e12a91a68faf1c6c08d840d0816019c20387d702363f1ca61950c8e37103420580e3090a019c032806300b2326c0b0871b2a12420c31890d1215617940ff92a32a2d1c6e203806708161034445812d0a221c6a445c40700ce102c206888b0fae12d466acf731ed11f5ea80871b8fae1c6c7b44cd18ae2200c39c4c9b9f8e3ce4783488b881a102c03380e3080e02f405580651936222c0968511097e542264dc48500c601647ac87d71ed23c1c79f871b02c216e43188e191e423d3474b812100ee545a445c0e30aca1034205848500ce101c0328063193643347ef8d811afa425434f81611ee6148c27585030d221a247a180590242219c44494eb2a26222a64dc0bd01563dcc25f4067880e009c00c806707d2142c00c8407004e019ca8f869f07d213a4071856500ca140c34882ee80cf547c01180191936019a449c15702c23762033c8931b9e019c25a8dd080cf547c34f80e31ba6224c6e78efd02c2157c2208485080e247c0318eff1baa3c04232845f1e8a33546688f531eee01f41d480669e03018c02c8e9d1d1a3a4422b85b91d363a2403e81212a2d3756203891f090a11042af8efd02c23bfc25a8dd51ea53bfe79a83910c623a7401c8f269dfb11042428f0d08ca16e47428efd02ae3bfc3188f029dff36ec01c80631e02016400c802503fe09541fb90f3251e3bfa6e7c89301c6374c242951f080e247c1e080631b9e1a7c38d8f0d1e8a335466881611e2e3a74234845f1eee0ea479a8f5300fa019e12a81ff00b2545c8e2811b00ce470407083ff002207848ea4f35817602ac1c882910c5e4c6a78bc407123e0f0438d8441007237547a98f171e4e0e461c893049e4f018c7a280bb01560164148821f1ef6098c8794f1780c63d1478684410172016401184ed0ab6443c0a38f272a323c5a6eac03900c63d1402c8019004a07fc12a83f721e64a3c79a4dcf890a37446dd949508ae05846e780631b8601643188dd51b8a4fd48e0948ca92b01dc03e8d9d08be373a449cdd3081a038c220848511260eb46dd8161017a016425287e10ffa4fbc40585711b9e01dc29294951b39224e0138019080e0fb4276951f1ba6103434f83c101c602e405585950b3236fc09781910726224a6e9d51f01c60194a918dd31ee2549c2ca85991e3a3c8aa93c0652a523c240b0847b080e016401380192a56549c39387e907d654be22084a4aa5b1c9c3f484a4aa57149403295291e12058423d80592a56029a1c5c38b031154ae0558065003201dc03e8e991ede117c04b552980c601947a082631ee9549e05e806500ee01f474c94951edd374e6e9951e8e031c0434d552580ca196c32a8502aa47547c20395231ba601942dc8027003237347848f23024212d41f4851b10ed54660909518aa47101c032951f01c6159405e80ab097e118c22b8dd31e123dbc0b084812a4613a42a0850b00ca3c246e6856529863c8c28181210d12) (ReplayFast.packedGroup 6 0x3f2405e80b9015601642dc887d097e3bb422b8f0f0c62436403b90d300da42b412c84830e0e1c3c405878302c20a0c86b836d25e93abe01d91c9011539a692e84be90fb02ac00c8465012d0f0e2038f01123e019c6d8810d07860194097869f295639a443e811f1f7a3e8c7868f031d5d3c360328063023e3ec4097803b032e095488c892106da1c5c3ae81e5056e0bb2781c0b9015600640c4818b012a16cca3249218452022243ecdb100ce04341e180651e0252ac734869f025e00ec781806d0e0e469443e94af1f7a035c9978921216237dc78685ab056e42fc78ac161022121f603294ab0d3e0f0c01d80631f6241f406b806500c63ec4097886700b239a40368707234a3c54847825702be202c24d847710fa412c22f909a9e2b01940318fb1025e0e047868df7056e16ac0888161213d3c361c082ec9e0736c408680651b9204bc1e18063213a52bc85e4f01821a02e4055812f031636c4032810d1b9204bca8880b9015616cc762c5bb07170e2c35d4dc9817202ac097872d8b72062a1e1c38f0d3e04bc179410d9b62019c032810d205e372481383c31c3201946868f3508ce11a478043c380ca3e4c06b8063203a03c4a81803b080e016401380191d8a01dc39687170112022c10f84411c8e404491781970e121bbc39583c301fa40dc26d83e88e5b01947c980d701e2540c01d84070e5a03f426d94f30c623c0681b840f20853726033810d1b6201947c980d701e2540c031901d23961c1c384872b239200ec203805901fa136c6e490431e0240dc1e683c5011637547629021243240449fc807d10de116c8204f0180ca009c00c83e9088211940458ec49b93019420380270032126420783ed1ecd04360338db10076101c0328063024604346e48f010142028c0a981551f923ec47f28fbd081e38b48e581ff1fb61c1c38487110d3e1f5439587e91e06136c07e801101b60794a0d89330a362222781c027003254bc1f44f019b62019c091806500c63c0484e8fe5217a3bce06b8ef29e0336c403381230076101c0328063081e38b40bd874f23b21cb478191cb1f623c048484f0380ca42cc7de8f01a9e6035c26d80fc9df3019403194ad210938b62ca8e2c9b9309cc0868db100ce048c078806500c6016443b81311e02372484e8fe5200a3c0c09c82f51df20db41bf928521c13be60328fe5024600ec77f80651fca018c84e80bb017202ac9179071052209049f1821f1df2429c044921f24e64382781c15301ae048c01d87450e8247643968733245e03ec9978843052a4b2a6e4cdb100ce048c6e44f019b62019c0918f011b9337244464f01804602e40a282f500ca018c84e8f0104c2096c87093eb214d3c060328fe500c64274091803b0032009477f922f20e2072410f824104663be48fa90a69dff035c9334ef3a4ce472a774c4ed07d13b6e2ad846e9d77472c12a917a9ca702ec05c830306c1223671688b690d302e4055802300323fbc04a410d81720194011810d02a605440aa8f811faa1c6c086815300ca055c7f381511f02169c0328ceb080e02f405584bf0e9b5374962410d9b62019c091803b080e02f405c80ab00ca008c72984bf088204343a68ebb1db64b142b0855b08c6051c43488af1de60f1477f8717011618c477481ff11193bfe091803b00ca01648ec806d2396075c3188fbc83af1ccc06b884303ae1bca779c0bb017201947798fdb2002022c06b92730e2e4374399932e9dfb022c778d20723953b6e2038065123e33ac6bc8cb501ae4b6c45ec3d111793aee05e80ab080e12fc091806500b2116c23392c519d6361c03e86311aae363424195168e9b02f40558407097e36c4032806700c634ec3a68edb1ce7119c962474d80ca018c7d880d7017a02ac25f8441007639d2086c407017a02ac72984bf088236c40338123007602ec05c806500c6016400c8025021a1d343188e731f623b6c83e808b209605e438b836d06de1ccc0e4908f10860c7c9674e738c6239cca558e689cef4afc9a44e73824600ec05d80b900ca016403687070e121c3c8d2874123921e0c0458eaf1dd2210c428825505060adc778836d06c20c0c17a8e729ceb022c93d87169ce74a3475d4e4b81ae044a086cdb100ce048c01d8e4b0e1a1d440bc836d1c66223435c86b70d6604347344e33817602ac7194e69a4ae019483f81fd20b5392e35c86b70d6602ec055806d1e1e043472583911c65392e92b80651c9516de2d885b69ccb019400c8025039e348a729cdb100ce048c6e4c51110ed1d366d88067024600ec3a791d900da1d348e480650d6e1ae46e48089043e3c3c7078e4724ae392e83f922f20b5391e00c92b29c1f02ec05583910521372603280631db6472c3188ee89b6301940338e531bce035c6e48e0f023a054c8eb87330e9e36c42ca80651bce054c08e817a9c771d3c0bd4db180ca379c0338e531b92383c0a980d7023a475c399874f0e6e1e0c39884071b6239d40bd8e2d8b3222126d8c065017a02ac25f8e2d008201246d884651cd138b622091c900ca379c06b80631c5a01640458db108ca39a422d8e471ce638ec1d38dd49c8f02ac00c8095043e018c0328e2d1bf208dc70f8e4703f6095413f4df98156006411d80949bab01ec0ce86ee9ba701040454dc980ca379c06b8dc89b9f1af41b44dc9825e018c0328e2d1bce)) (q (ReplayFast.packedGroup 6 0x24c405e80ab097e115c22081530076035c03186311b5a31f473a8ed498fb018c6c0803b1afa31f26d6c48708fe42826c0c07700fa3b726bec063004e006412c8ee125b6136c1f64c7d8076018c02c9215238a47248ec808b295601b41008eca926302f405584bf0882018c02c8ed90c6201dc045909920f61c4c24382591015240e05e80ab097e054c06b806308ca116c69c90931e6a01f484c907b04b24f32365c10d081a102c033803b025204bc08d840707861b2c3e8890312623bfc0368f3529564132498c407081610341e18ef329563bfc9178f3520b9240ea5580d7120610340318edf18fa3b42481c69f080e102c20683c30076035c49892d512064132498c69f080e102c20683c30076035c37c8eff23964174481d2ff0712383c436c21f1ced1f46203840b081a0f0c01d80d700ca018c7b3901f0fa23b24a5586f920251f463e894ab20251f46031901f007601640cb8e1908be3cd4822902900fa0ea49e391ca8df3065c0fe8077245e1c1c8d287d527f2475c1fa80a103cd1b2e08681290a22102c097840700ca0afc3658f66857f101c15f86cb89da53ca15fc549021a1034205812900ce02e4011869f057e156c2b081472006487446388af0d36130ca8d44698fd6137a15fc54902520434205840d0d3e35f46c08063212a054c05580590032025c77a8077116e231c34d88471012166c24282bf21c90f0e48f8d7e83c34b64398419384aa462a0c4c6d90d7504a603380f10326532408d810d0252378c20683c3298904a60338193023e04a403380f10326532408d810d1ca210241e18e568253064c03380f12992046c05c80ab031211a41b6819300ce047c203811b01e2532464883c31cae078470d810d08f2018c71383ad0b7616ac72c8f0302c236b41c6946f1c8207ec09444698326046c03380f1298653221e1c5b9298507860c9806701e2101ca7981e10a0a538a0f0c40729e613b40c98067023e324407894c90236530c00c802528ca07420c9c46903c2019c6f180d70326395c0868479078605840318e2729b6462a234c1e1021a064c72b84091ca201dca6f8dad088238621e1c3c303c204340c98e5700c6389c0328e590b561be4a5f893308d2240c16b832510ba24d43658e5b05ba179432e85ff126111a6a5f89331cb2378c0318e2700ca0aec727885d126a1b2c72d85e5246224c21e1c1e10326395c0338de301ae38240a98e2d249e378c0a98e3a832707841e181930e721f240868e51074a018c713806521a2121c9f94193880e02f405587d10b7212fc0f087d10b7202ac0318e271bc6019c06b932f1c9e324405c81931b5a11a422c92c506fa063a0c9c46703251f460f080671bc6035c704815323ad064e2dc92c506fa064a234c10d03c2395423f807d08820f0c72883a51bc6018c7138c9100b2021c3a084710d72536c3a68df502b248521e1c06703c2378c06b80631c4e324408683c30882115c2318e5508fe0ea43a08731265e11a472781591bea36fc96247418fa210ba234c1e100ce244c6f141df808201dc06b815301161c5c38987330de6202c0ef81108787101c05e80ab004e00647344395804e00642348ee883c30434206806303c20e54844922f295641921cac067007607840368631295652420f0c7090e8207841ca8067021a10347e680d7080e1cac8e4803b004e00641e183e91c32136c6e68eee8787110422f808b1ddd0e56033810d081a3f3406b806321121c24383803b080e0164013801921b601f41d493f91baa419485294f309da0fac6fc846e83c31d0443687070f9e043403181e11f5a18c47e883c31f710786203891f0e0e4694033803b021a02f4055806301ae16e425f845708c64b148eb8115013e028c0ac81e11ffe36fc1ca41e188821c1c3db87bf0e12018c02c83a9085a0ffc377852503c24ce47fb486d90da019c38391a5021a10348198fcd1b63054c489c0d723ad21b603380f10262101c38491c9021a1034205803b017a02ac48984bf110611042328db110da1594a5f886b107e211c40988091d06166a6d8c08b1d55244e38687510b2a169c4368f8d1f9e055c0bd486d80ce1c1c8d280d710da40d4442c16123ad21b677f80668e83043420580632106103486687070f9e019431890d121560f0e24385e504b21892086c067017202ac03280631b6204341e190851f92047c3a094d121aa16e4787863121b242b412c91cb0e1e1e0c141836d031d1d06033806507863f246d8811f00c6421400c80250e821c1c91781cf20c51d061e18db100ce01947e4811f01ae101c01d810d1dda435444285ab21ae058423d886d064a16ec2d98d6502e246943a08111056e244c9ef82f50d7636fc09c8ffc92270194031908500b207fc12a9252910b36c41e18065080e019c01d810d1f92047c77690d500c6421402c888521ae058423d8913215a3be412a91cb24a61c1a489c3c31b62019c0328fc9023e035c203803b021a3bb486a888521ae058423d886d017202ac1c1818e90db01947e48063210a016416b90c104c20aec43691a8910b0f0c03284071b62019c01d810d1f92047c77690d500c642142b294bf110a24cc6f98913064a0aec16b890292270194856817121820e0c489837523e61a6a6f9cdb100ce01941e18fc9023e101c01d810d1dda43542b2888500c637cc8424eed80ca) (q (ReplayFast.packedGroup 6 0x110423c8595094a1f0e3a087e28df3019c0868129002e51cc2768041081a101c48f80630df21d3422094c31c0a1a7c2f194ab1c0e380c12a81fb27691c5638a8c9a8e9b101c39dc02700320faa1c9c3931bed1be6033801707ef1414a3942cf832e09540fd8c9b07ee1c5c087930c802f005c28594f685731bfc34d41df906216820edd4ab1c05064e29e81468273035c37c401783b604a4097811b00ce035c0868407017a02ac00b82b90e7604e40c98153059e12fc220845b03be36bc37cd2551ba5077e20380bd015612fc22d844102a6035c1d2804903be121c37c91c9011636e20efc0bd015612fc22d815300c6077c6d38dab04aa52f20efc0bd015612fc220815300c601640ef94bd1c4a096471a451b8ca2193428142cf823604bc39d819301ae16542d3851b059e0e9402488ed02a6110422d874d090a4b946db474d80c601643a68e2503be36aa3a6c15301ae018c9728da710de36da167c15300c638ac7228e6f04aa1d320c9c193080e0b3a3a6c48523150b3e642874d06f21acc05d80b91c2e121c46d93390606394c29e8367059e1b323a6c0bd015616dc25f84592589064e06b81930146121c8fc8e671c9a1f0c70b4139821a076c15c873b002e04a4097811b00ce035c09c874d08fe064e06b806300b2064c7028e071c1609540af94e48327035c031805902a6064c7218e25057609848d4419381ae018c0c98e2904ae21c20c9c0d703251d3603180591c2238bc7248e6102a6095415d91a9090e39f209cc10d03b60ae439d8129025e046c03380d70176018c02c80250e9a38447178e6b02a60e9402486f90e8647243778dd5032e38f4710886d276208746fd82f5027121b610f823b011236ca11cc30104711d36094810d03b60ae400b812f0236019c05d80b90156016400c847f07521d341bc886d10d2025c22088bd06c20adc3a08731108646646f848bd8156006418f80948327054c0c9486d8d721cec097811b01ae101c05e80ab00c611c425f851b10da38ac72282551c1a21c60a9918a90db1ae4436474d821a0ea423f812903b60ae439d8017025e046c0338407017a02ac3a68871097e110423888d90ac222f445748db80c638147038df104aa0564a5e48718b62146c43892c491b3018c02c8e2b1c1a077c6d74871992a21b623888ec8e9b11fc06b806310da1d342d385b71942322c647886f82c2064a3a6c407017a02ac25f84670e9a054c4378063258a322c12a8c8e8e9b32143a6486f88fe462a436c40710de018c2d385b71942322c6478c8102c221b2437c0bd0156018c25f8467258a32146458c8f1902054c436c25523191cee39d86cb00fa21b4233845b19324b12436c6cb080e02f405584bf10de146c2db8871079a325239dc6cb00f201f403b8c771b4236cca5492c48d9701e403b807b0172008c3658da11b520c240a246cb80f201f4055801910d2025c22d8dfa857304340ed80170e7604a40978dbb02a6046c03380d70d964b0405d80b900460db41b78e63057201f403c948b1cf637f40a6836106ce14f41679496857339b402483a502a60ae406b80590df247243958dd50dde38fc0cb8e2301fa0f34045921911dd1be639891d68d97076c094812f1b76054c08d80671c5a0e260bd815301ae47e20ebc2b72765005e0ed8129025e043403386311b761a7c00b86b70d720e247198e0f10da23ba00bc10d03b6019c094863103ae121c15c85e5025e36ec0a9811b01ae006400b8e6d192a38b497f86cb00f601dc4398e391b5e157c9f646cb84c602ec05c805923521c9c15b82bb0f563974315c62906fe373a00bc10d03b6019c094863103ae121c15c85e50d3e04bc6dd82730236035c20483a5193a4bfc3158017110a447c1ff4017821a10240ed8e7f0b46005c47088e311b20f442b088da8c57006403d807700fa38fc6da8e7b08c24fb200bc067021a076c08d8059002e231a0ebce81081239c200bc2630bca121c06b83a50092075c413862923d221148f58205032e005c88e8885265e217215cc063123238aa0edc129025e046c0868067080e102c36581db057221f43158631204918ae031887d2036342c06b80bd015601648e582550e0e4694442903d0b4e12fc233845b258a40fc81c886926aa05647f942b983b61b2c086840b00ce00ec094812f0236101c03182b920363afca5588e7200e110431890170402502a15cc6cb0c62076c3658129021a019c15c840711ce115c220812f023618ac37c48e7817a02ac0138019097e146c1f446f98076035c76086f929564022315c03b01ae472c383862b1d8e52ac03e83a927f23af2315d1cb1d5e1c2215cc1db021a102c0338129025e046c06b90250d3e472c0ff82550e0e46943e788e7110a4cbc42e903f090e18aa0edc6cb021a102c033803b0236035c20380bd015601640a982b90b6212fc220846308ce11644988ef30c623b9c85a847f03b50ae6365810d0816019c01d811b080e240c7798c7d1afa18c420380bd015612fc22d887d02a6019c06b810d00b242d403e847f075242ec13191a9242a202c15d82b90dde065c9654d7d880e02f405584bf08823bcc01d8e4b0e6244748e4870d011648bc31894ab1d9931f608d8027003216542d3851b0e5e12d41f4472f82a6035c39788851ea1240e365810d0816019c08d8129080e14440a9803b1206) (ReplayFast.packedGroup 6 0x367c020800903b60434220808b0e261edc4468deb03c2118c22c8de51bd20e9423f842e83c331fc9624025802e018c6ee8c7f0012076c094810d080e00940708deb072a11e4716869f25fe24cc6f082550e9a110435d887302e2016436c952d126a224c0aa885c804b31fc20380bd015639cc25f400983b6005c094810d00ce101c05e80b90156018c02c8f1d04720f0420580490b5237746ec8025097e18c42208de11bde095424385e503c221a422d8dd71bd203640a880090a5650dc2928ded0d7a164a0f0c0631bba18c46f082551bb2110401286b900b2367c23891a703c2375c44993390a7a37b211cc12903b63c7400b810d00ce101c05e80ab047237646f2888d1bd612fc43e844108ae367c6f4804108fe0ea404582bf8e261edc21742399e3a1ae435b80f100c600ec20682391f6652ac7d281fd1f2a52ec91787070e12472415f8fbf1e6a383c759821f01110afe3ea80631f66065c12a81e707ea248475988691f0601e406c93f8847300ec20380bd0156018c25f8dc9088208e443e82bf1f123a8c31894ab1f163e1c100822904aa1c5215fc40710fa02f405584bf0882018c31894ab057e0c0c0fe82011f550c0e091803b00c601b438387090faa47240458ea729ea3ada15fc1230076018c7528f9b1dfa3e7211ccdc90176018c7c88faf024618c47dd8fe303fe09548e585e50e0e1c3c3ea8783237a527c4288fb71f4208e47e941db802e04a40868067080e076c15f840b060616dc1bcc91f19d10c0e2d385b9017602e4031838b01420eb4091815102aa055c7c28fd91f6a18c4a55830306f20d847e08fa7056e07fc98543ad8172008c7cb815d02c63df438d8f8e8717102c01d85a70b72018c02c838b1f223e247cb887d0c6212147518f8b00ee095490a91c9295624847c3438b8816169c031805902460e2c1d683c31fc23ebc75684850c6221a47dd8f7f04aa472c03c917a8787018c02c887d08ae3a9c75a8eb10c62121403e8ebb1d510eb605580270032025c9d78eac8717048c35b803b0b62165403192e502f64ccc220874f043e47640368e0f1c8e0e2c0ff82011f350e2e205802700324ebc7dd42bf83b6169c2dc8017021a019c63f8ded112616dc1c586cb057e367a1c5c4850156006443e809710d23794220845b1bae0e946f480d90a5610b48ca813a857f005c0ed810d0b72169c6f68893090a019c02081e180c6377402c86311bc2095490a91c9124202246ed821f1c8d009605d802500f601dc03c8ddf1b3e375c11e83090439076e00b81db03c252ac6ed41e1802e076c2038129021a038448f83ad0d3e019c28885e31bc2018c6ee81fb10f61414a6541db880e043400b80e1075a04a403380f1081a1a7c0ed8f9529763c4c00b810d081a101c070891f025207842f18fbe83c3005c086840d00c652bc7d941db875a247c2dd812f071503862d4840b081a3f7a00bc10d00ca03840ed840b081a0fdc0f080171ece16ac7aa81610829005e0f08129021a076c205840d01c20fdc34f84070786018c84a8067023e005c0a98ef3082a42dc87185a30bc50786094810d03b6103407083f70d3e019c08f803b002e03c4203852310d6132442384f310120afc0f043f78252372400b806701c204a40788407017a02ac1fb84bf1b7a4bb2234c56109e50fde00b806703b6047c433810d0816038403185950b4e0fdc0a98415212e3bcc39744158b2a019c0ed811f021a102c00b80d7090a221428287390a1e21fc40188890ae211a434d43f780c6016481e901b02c2121431895172049076e0338129002e0384360811d07ee03c420380bd017202ac34f8523099213cc2b0818b097e36ea070c0170252019c1e080e10d3e076c08e88890f9a04a434f801700ce076c08e815301ae101c01d84150a46136c8f044158b2a076c03381290d3e005c08e815301ae475c399874f02fa0db417941db880e009c00c83ed02521a7c00b8067021a03842cf81db0782179c20a87cb108a21aa2f3c06700761414033810d0252005c070859f03b61a7c20381e1226621aa2cfc59f002e019403194c30b561a34a9285fe8b3f005c2cf873b2986141407083c100ce047c20a87cb108a018c0948dc91c621a7c08686f90bce1a5449580f711f91cee2038129123e167c34f80e10782005c03380b90156222444386750d2a211442387cb1012105401d81e1075a3b122cfc1290d3e03841e08017021a019c20380270032076c44488870cea1a5441f8845108e1fac3e58809082a00ec0f083ad0a0a4ebc3e8887f08ae4cac44082cf8a9a130c26f41e181ae220c291859f09b6078444241db880e247c06b80f1017a02ac0318059023e3814709887d0c62368c70380410e7612fc22082cf03b51cee0318e0504aa01dc02c85950b6e169c70a8161090a1f5c8ea8803056e0aec2b98e0b0d7a53c237cc92901ee23ea360c01710ed11a641f854d098611a2252d16b0d81127602092e481c3019c070811d002e101c7168883004e006428283ec81c304342068407123e005c09486f91062530c6d183951e6a381c39d844108be384403e83a903b6043420680631c0a04a434f8c83190e11e400b806701ae011c0cb81fb27f203843f08161093a1292418c6f9021a101c00b8129075a20c42dd891f071702e4055838a9063009c00c93af081a368c22f8e110752))))) (q (q (q (ReplayFast.packedGroup 6 0x154c5fa4f178a9626aa789ca190a96286a34bc6650d2d3c3e32e83129e1b19cc7024f0387623c0602a83ea9dff05dc4a94ac583762b121fac68d07e93bf6a1e82b49df30a841a983129deb384c4fb4ef3947e154c52e4ef18a162662777c3310d32147441e859721de20aa776ca590aa628ea774c55314293b9e52f855314813b864ef855313b13b7e2ac84cb1db3015c02984f29dab458409993829c8719ac7214ed18cd6208a762cec514853b3613986ff8dfe1a52765c2730c693b2689a91e89d8f0a8418d4ec58a962912760c61910453afea2288189d7b1ae40a3831894e307040df8a70988b15342aa8c449d7715342aa8b629d6f0f347384eb583e217fa270c0f709c13ace30b83d31ce13ac61e884de9d5f20543d84ead80ae0fb2755c54d14ad3aa62618e70919f0a544674ea787a64e62752c54d0aa2293a751c0f7123138860a38e21062d3a0ea1584e69d0306fc53f4e7f8aaa203a73ec55113e9207640e883c9cf7170c33a90f89cef0a5433e86f6965319d45944e75864a45720efc17703bd39c6334939c9cdb03dc4a24e139c261a62735c55113bd1cfe25a85be824f1fcc39f81269cd319b44784e678d021b32730c2731cab126431a4e538cea1a5a726c1c11c970a541574e498eaa20540134e4581a20a426bec1711af9390e9cf86ac9c7f0c741508341062938f671d8a350aa6291271dc5550aa228e271cc04f012d38b614a8e2c9c6b0cc49154e3384e6091a718c3d3004d2466a1689189c5f19a44814e2d83660aba715c48b0c6938a60df93a68fbf127c3ef4e258cd61a5a710c14725d5219e43386d09c330a841aa83129c2f0c4c0b581469c2b44542ec4e13852a53ba708c12f05b9383e436889e9c1b1a34330491586de1afc48a4e0b8c5e093a703c2350c6938166da86949bfb03041b44dfb8c76453a6fcc59d22661a526fbc6890cc1326e1908c9a9beb03940804df38cca199c5c5492b8dae24aa28ec33116590f862b083e109e614740804df182d60d9a6f7c0310042041a6f6c4b3018937ae07b82b08dc319b437086ba9bd30bcc68c46c38cf60cc43614ddd86ae37726f0d36b0c69377e36e86cc9bbb1a2c36a4ddb865a47a48a192d69bb31eb48af91e89baf1a1c2ff48fb91f6218a48cc695107e1e1c3f589189bab19242704dcfa9de1a6a6e6c83f0d3537264118755107e44f49b84dbf8a2e04126ddc69f1c1136e63c282ae9b6f03dc4aa4db591be20fa6d9c4c328b219cc9ae4daf89aa19826d6c42707d936ae192885c9b5303dc4a14da78cb603ba6d1c56910b9368633693a09b3f00840e74d7d8dca16fa64fd37f09cd326e33693a4993344cc34d4c87a6be452c8f14c83865a2fa263ecc9f0d312cb69b38698955319943348b76926b0594062493385160eb2498c05d235923ce07b894c8013002447948a580122292495c6810da124a60728108924305940c7491f91f61e7248cc4e10c920ac2483c6a10ce61a5a481d1ef0d3523f63398677165923ee42091e891df13f49eb48ed8cf64ea2473c0572659238e03b948c8fbf0f3c3ef48e184ba4d3246dc2611f95236623e9268917b010c64d48938ab6516a446c66f28d1222e24393f0911309ac9f345318a9614c2104c25d041110c62418430909700e442544a580ae12921bcc16d06f1064e0b6819281c3032407048878dce504a441c33110552206065809690ff15349be487d82d24bd2421c05d10851f4636e87d0821b17cc086487b8db251b243bc6d7228d21ce13690fa90df1794364486d80f201ec9af486b8d42203a434c66b0d4a203a433c659062508be0e0822e906306840f847d785420b623e8c34d291d1f360de8619274d1ede13481f68e9b00bc00e81ce8e771a24979472f834207d238dc00f07f11c5632f82dc8df3461c03746ed87024f62365c221250d1b269a586ec8d830674a4245e78b0e4db22f1c6db0da116c602981088b5315342aa8a368b3f0f4c1e88aa8872b00e41ca44a58466485a20ac4cb0a850fde0b6810a87eb19841d983e98b9600d21e1c67309490eb63738634872b4f14036439381da14fc0a6438b86ce4c641b04379892614f42c943038b9a10e4306423984720c0c4db81bf13910c0e0dd81bd13c108e64cd89af038226720f0c03b00d9076e010810082530854123410d8caa193c32d916504d207ca070c237017b014404a4067874a11e4993871700b347041fc40278c2e175a012c6750b8651c434a40178bca5272004c0170252043405c80ab03b600240128027120e3762013c407017a02ac0138019081610341bc8059097e03847ca83e9072613b435d40598816103403380b9015601646e484631f21019e203840b06f24b1420680b9015601664838f94804b00240ed801702520434033840700c6009401d840b081a048c1bc81e1088208e402c92c51f663acc97f808b1de23efa02cc44100c601642ad93390606118c22c8faf1d5a3dfc7ee863100ee11fc4458fba8607158420394f301c108e60f0840704720e5423380e08473101c2058379258a1104203840b06f2048c20680bd0172018c02c80e11f66117c79a86bb1fd23efc03e847f075209548e587070f6e202c216815502ae14947eb8feb0d92164a0f0c407017a02ac0138019097e0fac070402583b6005c20380bd0156009425f888d1bd500960338017004a) (ReplayFast.packedGroup 6 0x17cc330528f840201b2943c03900dd4a160a29269803a49a293dc29d05f549ce0b68144a2fb09648be8fd8a4d300c41f5526594b625440bb8a1ea4bb28cc51585691451074e0d4826d03e10056007801503a5495e5118a5f02ee255292ac48908fa166a163c05d00be0b1a929c43b26a1493e2ab857b0a853d4e2ac85e69ea33d4c31c8f509ea73d4c34a523fa99a01c2467c66b119d2bde8f18af6a46311dc25141d180ae0742915c667281e18e431b8e14a43f50548a75213892610fa8fcce2b0c193f4e190828b1fa547d602b903ea03f19ec80f513f8cf644fc41551af82ca020406791aea3df016c91f51eb8bf2106a8f0c1611225476e041826d018946f623f83a907f10e1e06c8151027506c610e81b10c190df61c3837d0d7546de0b08118a35b374c9a38842a353032c245845b012e008421f516ba2d61eba20ac55908293e567ca859ca34f0c947ca51a380761be28cac5c726c5463e2a88918a31b0c9c8af517f8aa6208a8bdc42b0c1945ae3cd915f852e0bea8aec29d05854536099882ea28f1a9414b86f6a2870a7419382c2a2670c7c9b0512fa6c60854787511b88f2529a7ecc259050523860ad88e09b6304746d84ec58db23f62752cea51d8904a618f8128a143155c8504be38d422f8a6f9c66b1be5078e02f81e2a233099488d511580ba46a2889c15526813d2602e8f48a21f103c01f806e8ebf1d7c386806d000a079a87dc121294e103488e81130026000c9ed50e580f253e2760c6671d81438e333940ca1b7153c3aa410380aa44bc08150d98d0e1b3a86bc5830b7d434e2c09496a1a30d441a780c4a19315a441550bf8c1e21cc2ff50bd80fe021423850bb810202142a34f818cbe4e227a0cf811e813aa62a68ea8a16f1d0c3844969865a25a285ac16f06cd307660e85510aaa3052859c48b097d42c60f982d6a14f3ebc2c950a5a0ba18d2850c57726d93aee75d8b6f0a9e2d821fac4c907e9427e14b9090a13b14441794be38d461a945f1509b8c7a453a84cc20725ad36be3468daea12b020404183189f23127c2a88f9108a219048d1503f810a40fa849c59306f20c560b7831495d30cc41968ae8a1230cb417d508fa42647a283fc0bb20fb1344a33507ba4fe1512826c0c320994176133860ea0b7099c10e4faf815a3eba82ac0bf231d41360588290a09701149685045815e030c25f8634a08305ac0a6503f876200d281ec6270f561ea27cccfed0b323e6281dc28b049d40e61de843e955319ac554503784e207ca814c4950809409e33d938ca04b0cb41b95021886e11aa7b5cf6b1c11407e72591b727193ffe34780bb0cc12e767ff8b9c83bf154c0ef4e419c82386c82a9046840706ec101501d8376478a80dc0af015a0d9a808c4f509f6444205dc2a3203502e603180bb017139068088e40a0370a9401a5017891e12fa5e0c05f2a2d2e765e083351739404e24f85a0a02308040fd8e26a0131a4426a82a50cc1401e14b8dcea00b1a4432f82d8a0070cb417c4977864e25da720d07920aa3902800c055020d3ffe198832d172d03a607380e90cc13ff605880c103213fce15282d8877f134c1df4fef85ce0b627efc297052a2e4a7dad43323d10d167da86c2817302e41b382d686870d0c1a24efd83823bf2156c2ad09c93f6ea5b82ae9bcb3f7c6f2840d1fb53d560e08f549fd702bc05683689fd309ac1b44fe786ae51327f1c33106e13f861e98fe08ef715fc43d42318ef608c26bec5651af93f861e88c189fbb0f3ca254fd587a63f527ecc3590d9d3f5e2c086d29fab0f446094fd38dce0e727a8cf510bb11726346866107d317241f44fd187be13ca7e7c05725793ede30c8fb69f971fa43a94fc989863b5641f883d0fee43bc76a852e9f6f199c0e08755102a44f415a82af01e2191c7db84f29f8310ac2964fbf82360bc2481c5510cce240a7dec58f0d993eee36c948e919f19dc4674deb852a37aa740c1c11d022b9a6eac0f70eaa3ddc3f68dd49f6f0f042ee4fb5a29a392a3bdc77b103525660de89589f570f44167482987a220a26f6d153275a0ac2254c4a91bd920a67d588289f6705dc9b24fb1a7221142741c0f71d053ebe06084be9bef134c6fb436588560d92483c665120d3eae3fc87ed059d3e963248f6e9f4703dca158f7883bf127c0ef46c7904621843634f9d893215942cd4f9b81ee3de27cbc2e327113e562b286d09f2705dc1bb4f91879a127c26f84511f1f1f743f74f898cee3e227c5c3cd1f134dfc1674f87a26a1a52414c4c3105139c631d8e70983b30442a98c1c9f0b09ec1b84f839efa0c4a5dcc6730cee19d45dc4f818aa6152c5b14f7f8102020c18b4f7d854e0aa401a4f7b80fa4f3a7bbc66b22253dd636e83470da13dce33994169ee31a443eb4f6f83760aba7b4c2a106ae0c4a7b2c1bb1c95389633b8e249d531a8c7544e678dae399a6e4cdc90c6e190ca0b4f55a3d23d4e87c883f0c8e53b27a8c63d299d3d3e35086730c2e1a5a6dacdb50d353d1ea1d93a698c718647a34c4b838206fc53b4c47988e153c2a58c4a988f318c2a98c46856744f41594f4d8ad2220a7a3c1c11c853d160e081bf14f93d0e52e854b14a93d065b2854f16f53cfe33289029e73277c2a589dc9b9319946e44f359762152c5d74f278cde15844784f1d893e166a602cf1d17ee153c6024f1d8a96)) (q (ReplayFast.packedGroup 6 0x1d3468c83c9004600a49b58d751a0e048406a8031003a19bc1428e111ace07141f68d6324ce34926bac12b0cde04121e4c0a10cde0f2467bc11b02090f2606080a119ce039467b874d1a3204540118029005e0a141e4816f111235a46838d8f1aea358a6c7c031003a19bc93c83ed083212c46b2946d1acd35d608a80a101ca33dc67380d52412349688788db8c62359a1e4cce70c9a194c16d8d6103e234d40fe819711b502861e4866d05160284179874d1a3236b43378ab1a8ea24f446ec1bf12710f2608a828b0cda028417981e99b5a047c67340a1850a00bc05086530ca203bc0b5864d051619b40b2813105d60b840f9816d0bf24e3a050c0d50e9a0454142802300524dac7088475023600c400e866f0142349c6618cdb007607a4203806f0e0e1c448d287e9110a128c695844109260fbc69284431a4107a623a864d0cde19441f68d21081e443c38887e90946110c69284930922140a050c6530ca203bc14580d5022a0a14011802926d6046c018801d005e19bc6c781c507da11d433686090792028438392cb245e443c2068d390bf235e2050c66d0c12178423a91a50f9e07a446e84030bc2193c3268eb5056e0444050816102be18a442e8ab1081a5412558c66d186e2ac40df8b5c91bb17846c28d43267a17e46c641e98faa46940fe932f03d2527ca5182b71aea4ecc6a643c98bc233cc67493cd221e17e43838cdf0faa07f4a4f41c5822a00f423a80d500620074017866f050a087c203842100de1c1c3848711234a1f543f484a308820fbc30181f3038a33cc6758cdf0bca4f320e2c1c51a7222142218d41092634f20e2c757007a016c33781fd032e07146ca8d7907a60f2446e86ee9b2b221400b8d851b36110c2498d929b1f045401e80d5050a008c014936b1c22046c018801d005e33bc9388707234a52742108d89110a365424986031b1e07cc03e83a927f234faa4ec47500b619b433783ed1afe18246cb85e1267a362424884950bf2363c6ca8d3f02c2098c9f75271822a00c400e866d0cde4b2c91784071a7e0fb430485f91afe102c6c44e11804600a43268651107649c42814dad8cda0bcc66447c5837e2b1a08ac1150c62327208ac01d006219bc6d694a7293a0a2c1428c95292a52a4017864d0ca6328c23e81150c0607cc7084115a92a52a463f82b70236035433686090bc252ac64b83a507f61f1488e8114a957008c014864d0ca617e417084031111529ea4e828b003a5254a5480310c9a194c336866f080e0fb43048c950812325c2fc8e10a93b0a2c00e9495295231fc15b874d1912046c06a80310cda19bc642949d080e0fb43048153022232542f08ca30e6e10248c18c970bf2322c131819703d9527614594a7293952a633682eb1921529ea4a812d19215276146801d006219bc651847d293a1f8c251844107de3254227809718ed527663d864f043e472494d8c77046e183aa4dd409280a0932a4ac66d05e63242a48c5b90a454d1e9a38116a917097c3135485a3163d24a3fc01307f151b623d90faa8d344a40b583128b6b16d48d5496b92a2292407b89e292d325a44b554679b6e279a601cc0312712e4e19683311725516e2a889a8980726b40bb89a297b7164c05980c4975703ac0a24aa597562f6c1938c02950b2a145388aa49607185c58152bd88ba14d495e544587da00cc0e8507b803e00cc1f64e0d8992383205bc2971f4502ce05b80b3010a020483d543784ba445284ac31d212950ce0428083293550b61509094a857020c04082a122513c360df8f0c9c0f1acc703860ea82b00cc01882aaa82728242a88a0489af00c426b935124e61502a07c31f046e09ac18c816b01895036525855114b9502e3559318a7e7154452353f1940e153450253ed940e152c50453e78aa628229efc215063e04a412680c9012d4f6e2c3929ea2d70cb48b59024a7b317e430453d7a40e20d29e7c56527014f36675933d19d14f1e40994ed0c8e176a9e2c6171ea14ed669386311a2d07a60cb81fd03d14ebe53281bf13692b7e22f934e951b2a345c181bd15bd4b3602b92cd07d9312e0ff8d00958b312c5628b12a75306fc4d653a5837e26ca9d0c647055d491e92391bca6671864999539f842a4eaa9cec16f27954e6613182551ab94e46048824e8f731efc3dc538388ca4d3a9bfc5c328454df60d191f4a6ef163ca4b5367810602143095365949603dc4f253618d1e0b829a6c1bf1f6947b68f68202a6970c9c87583711c67081c71952d3852e4b4a9a0d35126730fdc2a0533383823d42996d39926ed4c6e33085ff22ca4c6a95dc01f25754c6e13882d303e14c660df8f50a61b1a242c886d0a6170cd433b915d283247a2982c49326850c560b68314a2bb07748ae52ff84a649d213ed28f040209f27aac6730c323d5297ac4cb24a54bce33785590d754bb62b494faa5d70104044861b1ba54b9633589e4a5b7155c0a34ad395f62b4c0df8a6e862f0cd414e82f88327085418b83130cba03ac0c98612a5b3171c3075205896a4812437c48710dd4b560aa8726a28719f40ee914294fb2b3454981c114f94b460dd81bd17154b3e9678b2703762bba967c1bf037a2b42947c03d251d4b2e01e806e8ebf07fc3af52c381be04ea10bc2170c1d4b06a00821ca57b124ca4952b3a80244e213ed22d04f9464612b9190a547) (q (ReplayFast.packedGroup 6 0x2fc02d8501056e20c40e981f71d163a3c2fc82011d323a8474884871af64764965840d2001140674a80bf194a3a84132949d1d3217e40f994091d1e140403d8e9f091224c2a4ec14f04ca121c7a4893100f6522e0078e8f07fe1784a04547d9b3a02fc0d0949927fa3a642f08ea1090e4cf49e08e96a8db074c03d8e8ea8d30adc0f854378bf23a62a10c25f1d410ef61de8e8ea7f3099475052458bc249129e6c1d31d1d07ae0f58116a7873a8423e85e104a23a1402e815f277e3a341368e8f27fe200431486bf24d94efe0af805d057645b48e291d50eba00440f6516d801600348b653ad84e232a4746532180f6067465894a0a5573a8493bc487091249c674c926d89f23a7a110c24904420804539526786de479c1cf82b7268a4a4c74282f51d0e048488a80d5028948be129822104fd482e8c39222835b06ac0d68ca515d14806652847908f63a642808e9ea30b0484742427d84a6088413e926d2401343e6878d9ca20b11ec88250579d26467c74550538022079a827c6311d2140063188e9c9ccb10342d38e9c9c23055412b880a9b2f3a1c17a81449af701ec12e91c487670ecc9df4d7580c63294947806d1d1600dc0d0803f006a0ecc74b4d3f84b23a82687ce911a1e3a34692cca71d41343e4138e91040200f4038870f0f061c1c3df8d0f0bc23a84748820104b2502413f82211d1d343e3b98ea09a030b246ce882704024c82677c37f1d25209e2068d9c8eff32a474688272382200424380610ee61784a0493fd1d1e09c464093fe8ee7103429bc48707f90a06129807b276e08843b991c70f561dfc90a948b06660a0222ec8311d150fee12f947c82b73a8474f848904ce0a44119821502b63a2c74682630c4a209c3ae949f03fa36720add4090c623a742fc815a877b074c1c9c2cd1d25056e13394091d4211f42f08291046a0ef46528e990c5e1aec29b815b018210fc220845d1d2e0e9420483fb23821f94251415ba812195c74c80611d4211f42f0806319de0e4c74a8e8704ca01e40ad943499df49849bc9305292d334e03d94c6999f0adc65dce8f196f4ecc7434cb183fe3672654cd9d194f098c0ff840d10dd324e22b8e96991b095402f9434990720043124c819d2a31ce0af8e8498bb08047454c0f8bca0e9424383fe97d73e149d68f6e977f1b640629277292d207630c881c961b2e3462e891918e5207630b8b0c8bdb458c40e85ec9737320c6064afd976e303c1938bea95e72bcc5cd8335177d2bce198832d17292ba627e84f70cc125de4bb8aeb15e60cd4580497795d22bc41938afc8a0313fc280916492df25a44bb897c92d325a44b74bbd8d322eda4cacb99066a2ef22f6c5c30bd9236e28a82f290970c7ca344843a8ce26522b8c0bb2711090649d89c301ee26da104c6d9261907a60f4904f04ae414a0f4c25304ba415a08ad2ab0389028614581e901425254642812f03d23242050c1e90516028415b94a8814305c40f4828b043e15c40318631292a52a464e8c7f0236054c050813118f60b349a480d71086324c63b8731046e09048e38c8d1912066424d820908ea11ec640811502da3282050c57101421adc46d85f91096526a46dc64d0ca60a2c0f494a9292a04b416d80a1109615c414581e929521adca4d806311b605bc982811491b719449c7484b8cde0f222b8c1e90ae2322a3adc5ff0c1115c62b881e90cda0a2c10f875b05e631fc63b9349025a31ea2b8c5710eb707a4326865305160b74a5445718eb608dc2b8863103d219b414582f3023631fc6468c9d00f611f4498475b83d2328a2b8c25b04c6353224dc07b286d07a66ba8d25007a0a2c0f4849b00de1c1c8d2875b1962384433682eb0ae20adc652812f1952210c65345718cda0bac15b920b194e15c4654475b83d2126c732457182a6045a24dc49b03d21adc692803d0cda0a2c10f811b05e6384404487172382476403881fd1a6a526c2fc8d6b0bc2359423e83fc893719b4145849b02360bcc46d449b83d2087c318884b196d07a635b8d250366093405086b50cda19bc145821f080e18c430485e103d232dc6cb849b1a7e018c2fc81a903a6362415b840b1afe0f9c220846f207e01546698d6705e604bc67791ad1a1d126e01e81fd293e4f0c3ad41e98cda101c30486b71a4a06cc12680a10cde0a2c10f840f081a32ec24d857102360bcc904900103d115c633686090cde48bc2b885f903a635e46b282b707ce0bcc096812f088233ac66791ad1a1915c63368d3505e60bac096812f056e331466f93491a01126e206840f080e19bc10f87070e121ff48e488350882127c24d844507ce35ec6bc84910b7a019427c81150a4a360c0a78570997717847088cbb196a046c2fc8cad03fa48bc8c2949ea41319b49045231a5b21822708c66d05e632c2692cd251c2148261798d629a4b08cc6924e119aea32ac708828b1bd2046c732c21f109537a63368de89c2335d465580770d6e093402d86b50cda19bc1468273043e101c3048631276a34b4207840d08fa34846918e6507ce17e4220846f1a2a20d424882630e2649840a7880a9b5b0e9c6d647c38f86128a6d6c4430f8607126cac76b0415363e02a81089aeb08dc692c64f0c1d0f260268108838b110c91841158d6e0a349b5926100fe5082050c66d0516028408a812d05e504560508ce7022a) (ReplayFast.packedGroup 6 0x5c74380ed01d6446406a802f194a46dc39c87c923aa01ec03e800f1d1e3a6c1ff85e103f2182c16a8660991b17840f947359d2a135474c80d51d0a1cd48db87390f921ccc3768e8d02c2017488c91d51af6522a39ac6ed1d1a0adc26a8565002e3a1c076802f19aa07d2376ce850e6a0aec3768e948e6b135474c8ea10bca3a140b0911901aa45b48ea46ed8dda3a4426a8e991d42179439a8565002e3a1c742911901aa0c6c15b8e9306fe4ecc1b48e8f1cce01ec0b08fbf23151cd674280d504ce09ac7478e9505761cd48db46ed8dda36723d2c5e519620052376ce8502c2135474c911903fe0054315c5e51d4100569ab801507fd005e75086ed1d1a3a140ac84d51d3244642f28487002e32346ce82bb297a3a5200bc4d51d32121c3768e8d0bca3a140ac807900ba44648f3872723061f243158e911962005a315ce850dda3a346468e9305763a5426a8e99090e056488c807900ba479c40087a50bca0c6c3154c8d89aa323474c47a589aa3a642438e8502b201e488c80d5056e4752376c6ed1b4a00bca5887a49b4b135465bc5011d311bb62f986ed09aa3a647508c8d890e1e96742807902b2035488c91d48ddb0adc0e9860e89ab367437685e109aa0adc74291190062008c0148ca529763a3415d8e951d261e940b0815302b2043c74f8e891d0e12541c080eb01da4ecc4448e8f1d2206740ff81e70faa1c1ca5680728f4b3a1426a94bb1d1a3a4c15d8e951b3a4aac37685e1056e017488c8031003a008c014831b194a52f46468e9106fe0da41b086bd0d0e3df42f886611d4203b43d28e86991b446495586ed0bc236740ff8cd31d1e3a1426a82bb1d2a0adc7508c8d1b4a01e41b68cb69b4b3234141800d1b4a1e02a5ec26b04de3a4474781ff19a552ee2fc86ec8deb3a549e58e8e8ddb00c4376842108091bb626a82b71d0a446406a802f018602c423a8495092207e474f8e9b1d1a058403e82bb1d2a3a4c8c5811b0dda36740908e8889ab3a1488c80d509aa11d424a84911d3e3a6c0b0807d23a913566ce86f51d2252ec74e8031084213542028e8501aa0c6c27c8e9f02c2046488e94bd0236048474482c90e5952f62f08e85223232943af8e8d0bf603ac7508e870912439237ad2ab0de952ee9368031084210142f084d51d0a446406a8ca502c211ec8ea807922da3a1c74680eb0bf51bd6742805d22320354a5d826b04ce3a54747815f00f61bd239ac7350d8152ee742911901aa00c401180290636329406280cd1b3a3a2409081530222445488e807900021c34743806f01d603b4a5654b7892a124474f852b1d3552d688c80d5005e4754a58c2b703e952be0c88e88802f52c400b54ad880e216a2fec82710de36722fdc5fb0bfa1982951cca50d1a4a8a88cd4ab04a200bc0f894ab1d42099488c54ab9d1a52a61318ea0a94f1b3432a860ca93b055c88253c988fa121c2418e9d1d323a6c042883aa48b03540a293c8a417057c0909245241651fe652806f081a3a640868ae8a48b057c02e8001000604443998ea1240311f413291c49e9311e48c2933c8e431c84788c1611d091c86206848700c2097c03d92750e4e44743e48f110e42179474687b7056e3a14a3f91b68e4301ec12f848700c21c82788c0610e4e1f2492246f984be082a314cf4907f10c6e6ce86f91e223a749008e9906363a34060840f1d2e106c27c85e11d3e3a8474292770c52098c9df90e51d2a05ac74346f99e223a7437c847b1d3e4804997c4f91d311be637c8d9c91c31fa4429426184c24efa37cc8e11d120c6c746949d00f200040058e8702d63a1474a81210df24cbaa4ecea106363a3402f814f0c52098c8e291d900de000c8c58e8491c30c6c746814f02ca059c6ce8e851d0e4f2474a807904c20aec4709114a4034804742547d88124b9a900cf111d3a4804744847921f63672900cf111d3a11e418d8e8d02ca059c743884d1d293c466ce8f111d2a059c0b58e891d0a4f249009437a23a044a900cf111d2a05bc74f816b24ee3a1c03c831b1d1a017c0a7920124e949de2448ea0a4030c6c7468255209d3c4674288e106363a3478881ff209d3c4618d8e8d029e3c428ccd1851d1144661c98e94877b17e40f9431b9d423a146ce862924023a240b38e9502d23a7c0b28e87017e0c6c0f981f10bc20adc75091990e6e200488c431b9d12059c74a81651d0e0ef40d581a906363a3a900cea11b3a048493b9201007a51f4745520182420ef4a1b814f240201b40059406a40318a402d83bd029e50dc91491a11d0e09940b58e9486370c6c17b89a0877b0ef46ce88e18c523a82280c4871d410ef60a780bf1b3a0ef49fe81f3281207dc7458e8f056e0804750807b04be3a447428e93059a18c42808e9d1d1248040b293c922290ef61de8e848f4b01e439243bd9d4217e474c8487077a02fc0f881a11d163a4c3d2860105d51e966ce8e9304023a441c7837f0a023a221dece991d4217840a782b7022e1ce43e483ff001e004c88a826504be0ef474a43fd8e721f241fe4629a30a3a2493b816502ce3a147438e950c522134746462982423a2402e81671d2a09940b48e9f0d7e12240b28e8700f2053c05f92750e4e1e943d586290bc207dca0482b711c23a3aa1bc2b703a63a3c12f807b017e07c40d08e8b03ee367442b8487286d14066ce8e95029e)))) (q (q (ReplayFast.packedGroup 6 0x1e0c9174115805209b408a8e990bf24c5c1f883bb0c290456014826d1d1e3a8408a848704e23a5400b8d9d00b608841408e8a872336741008e8b044306849e041159b3a3a5c2058115005209b4747801704e60e4439782211d150e466ce802904da3a3c1388e9501860bdc7448e930d3e16e40978dcb097d056e63991ee822b00a413692d88053018c00b8d9d00b60c6c0148e9d23623a6c03e815b1d32045423f83a904023a2c7498ea127fa467c12c85e11d2a3a140af86fa82b700a474e806306361234062802d0bf2107c98b411580523a74031831b0856045474f848f23b6184208ac0291d3a005c7508f1104b20ea423f807d1b3a016c8e291c107fe09646ce805b26aa1df4383831b0bc24ff4745928f0057046c8cc825923ba4742014c0171b3a00a474c8479005617847508259022a056c1008e8b0efe18920adcd9d19aa00dc003803d106e3a2c3e381a10f0648dc0e641159b3a1c1c3df8772805700a474c8017111607ca00bce91002e00ac6588e8c8057413c74e802b021b11f4750402b9d423a44015810d1d1e096c6ce805b022a0434747819d1d263a4401580a3190209ac1bf82911d42087c1fd411580f650d2086cd9d021a3a4c0fe8e8b209e3a74748801700ca016c18d926102b6129424a8491071e0dfc74b8e9f1d363a847448e95081e01f4131815522090436748801700ca00ac18d811524c2043423a849509223a2c74f8e9b1d4201f4a4f82632306343a08ad04f1d3a3a4400b806500560c6c747807b04b6528c3ae9183072204540628475092a343c74f4115810a045447243919d1e01ec6ce805b04d63a8474a8c81240104562f88614821b413c74e8e91002e01946ce831b24c212942488e971d3600fc2078114802f18c400b8e990056367418d8e9d081a11e41c88e9b249247043f2810d1d1e020c92d8e8d09463a849ee82630bfa12940fe8e8a821b3a640158e9d0b46043474684d51d09043610383910219168e10383911d363a6474e85a31d1a043608686148b4700ac6ce92490f82471c0ce825b10b23a8464086f904d6488226ac4791b3a016c749837f1d2a320415d8d7b0eba1b021c8c0170636021492d8e8d1d3a3a646ce8ea104c617f40fe8e8b07220a2c723913a872336747508e9d04c617f40fe8e8b0c5e32941c886bb047e072a1c8cd9d04c617f40fe8e8b02b63a3c3908e9f08f200ac18d92bd1d2e4cf408d85a31e9252ba0adc2672971005e74c802b1b3a329423a83910d7213546d286311d423a747638e8d021a526c6ba85f70c063c6c74d84931d3e1c84747815b002e198278dcd9d081a49248e087e5038a128c74b844109da0f9a763c21f08ea367413185fd03fa3a2c1198e8f033a0fea6d2c28b09a935d60e9917304991bb63768e8889ab00ac7508d9d0c623a74206904d08ea016c6ba8e8d03963a2c749838f06fe3a2474a84d502aa074c8c28e8f259647646bd4d759b3a103423a82631d260e3c1bf8e891d2a055442c8e9b09263a7c42986bf249a1f9a1c8cca51aea0e448264d75843e00ac23a8ca51d4218bc35d8235047e3a3c745819907f50e461c88e9299ab1034038402ba0023354750802b1d1a179474c85e108420fc474d848300fa01941318d9d00b60c6c6ba826724c20a4424a82331d3e3a2c0fe803d1e22468408d931d233135d666a8ea100563a342f28e990bc210841f88e9b090601f41318d9d1d1e06746778e97075e106c814904d1d3e087c37c87711a1f52247424cef8906103c6d64cd580563a342f082871d42098c2f28e9908420c6c9e48d9d00b633541f884951d363a7c03e8cef1d2a1afc0b192b699ab0194062802d080900ae80085e128123a3c18d8ea104d200ac6588e991b3a04343908e9f0926184a658c269005132a68b281f28fff1ffc0a24ca788f210249524c0f8bc2189246bce8d19523a82445c2730342343c745473984e209b474a8e8f1d42057c03d920085ef0bdc748825d00f6461415b8e85126209a439ac31b27923a8217bc25d040e01ec8c28f1b056e018c02d8015063609cc17b82011d16499c0d084750e6a235c03787391d2e015c44548d788ea018c00a8037007e3a5c445d03f23d63a6c23f8e988e6b0dbc38387350f461ffe17a93448e73102c93b92708e6b005418d87070f464a4c0a28e8685ef461478d82b71d22005418d83931d2a0bdc39a8e9305a20b2c7428d75248a501a17bce951d1e02047438ec705ee235a39ad1851e360adc17a9345073e46e474246ed9d26135615b82cd05963a149058e94835b107c1f8931707761832076d3eb1d0d00a62fc81ad03e5008e0ab93ee802f0b2c749401589aa3a642808ea10e6a1bb474f8023002e3a1c00a8e910ffe3a740768e8d2232135474c85e5104e222c64187c6802b135474c80ed1d1a17943768e9f0e6a3a1488c8023005232c400a81531d1249bc6ce8ca71d391cd60768e8d09aa3a6474291190e6a3a842f293bf1d2a09ac1378e911d1e32c49d694a31d3a1d8c3e493f5181e3a6c8808e968e6b3a8400b8e870dda3a7c29e8e9b0a4a03b474684d51d3217949fd40ed8e6a005c74380ed01d64a8a39ac7351d0a09c474a815f04da3a3c03d94b48e6b005c74380ed006200740118029005e32940f881f30be63ffa376c02f0dda3a3439a827128d21bb4746873504e23a140b084d51d32) (q (ReplayFast.packedGroup 6 0x33474481531b3a048403d8079199e0162015c017016202ac0548d9d002a3294887806f1d2e103402b8e9925321a7c20d83af0a160bc405d83f480173a1400b80b11b3a016c74a815f00563a4406880cd1d3a3a24090800b1d1a0aeca17813d1d15002e0158e9100163a546ce91731d1600f400b8e85019a3a2409080d11d3a057c02d91f103a606ac7478d7b23b251fa015c00b1b3a00ac10081ff05023a2c0d08e8c8057367402d8e851d2a057c01591c50eba1ccc1108e8d05760b2c00894828443002c6ce8221007a3a2c0f8c1a1002e02bc0f8422180163a1474a815f1b3a016c00b802b10161c1c0c88e97015e46848c28e891062088474541919b3a00fc0c8402b80163a547428017015e02ac00a807b00fa00040068e8f1d3600ac74581a323ea3a5c14081910e0e1f5416588311d190b2e15d81e48503005c0578d9d03fe07c47464191802e367408a806d05924662015c00b1d0a3a546ce820100563a3415d88d2805751b4005ce851d2a057c00b80ab1b3a005415b802b1d1a0a0403d807d00163a3c74d81a905963a5c8fa8e8b03223a7416480d11d123a4409082d08323005403d8e8f035201f474d8017015647d4745800b056e3a1424c81911d22034c1108707234a520a110c01701620882168c111230e4a3a165c2810016000415b8e8502be005c6ce82cb1d2203440668e9d1d12103c090940700dd0b2e14080791d0e01f474d807b1d1e002c15b8e8502be005c6ce801506360b2c1648e890242044439b839f0ffd0b2e16587bf0352005c0579409077a0e42165cd9d081e005c0588ca50fc2502474985f30d1e0b2c33084a30a7e110481c4281856e3a140af8017015e367402d880b238a1c1c8e0873305a206441408e911d2e04541008e8b29324ff41c8ce990bc2329a168ce85002e367402d801506363a7416480d11d123a448aa8d9722250a06742815f1b3a016c00b880b0e0e02c405580a9002a329424c81911d22034c74982cb05a207b474582219a0247ac74c41ed83420eca0c8c0171b3a0334376413d80b2202c8e291150e0e1d740018011221e01bc0f68e97081a178420d8e9880b3005c0688e9d1d0a367403d800b1d1e0444252911d1d2e1c34887402b9d0a075474a801506361a4442682e11d0e0a840a240298b3215ca00bc01700b2056c74c401780563a7495580591d32019400b80291d1a09546ce81ff06360a04747813d1d2e00fc207811523de1c1c03e800d0faa3a6c0f284912796088474a413d85023a3c041802b1d3a4aac02c8e9900ca005c0148e8d04aa367402d831b075e04f48e2807d1d3612449e580c51d2a4f0c02c8e9900fa3a6c248841a827b0a04747808300563a7402c8e9900ca005c18d8191027a10149e580c527863a5209ec75d1b3a016c00b92ab00523a3412a80591d32124474d807d242a1d0c0ff84951d3e4fbc3be828306da030c1408e8f06360e4474a83bb0d7a0da49bc82b705ea0c3c0f28e87002252dc09e43bb802e00a474682551b3a016c95580591d32124474d807d0e4e1eac3138ea08723005c0148e8d04aa367402d92ab00b23a642488e9b00fa1c9c40181ff092a3a7c9f7877d1d420a0c1b686bf10a215cc7498e890b2a04bc7fe428180563a7495580591d32005c0148e8d04aa36740ff805b063601ec0ce8cd327fe47142f087711002476408a8e97075e06442028ea1018645f4106862706da0cb49588e948323367400b80291d1a07fc0158e9d23b2045474b805908323a6208ac03f081e01c2015c0591d3212340328d9d002e00a474681ff063600ac64093cb1d1e0a042f091031d2e00fc08a87d323b21d74036810f230104560c880591d32123414085e1080a0e8c08a8e9b1d420c6c01592ab002a10c4217852508824b1c1c88e9f02ba051c74343918b5e3c9217bc1531d110a0675080591d32123418d8065005632049e58e8f00523a34955801704aa36740ff947b294500ae08a8e9b00fa016474c848d2556019400b80291d1a09546ce81ff063600ac66982810de900ae00b80291d1a095408a8e9b00fa367402d92ab1d424d543be80591d3207fc18d85e122063a5c01f802b23410a06955801700523a3412a8d9d03fe217c110c2bb1d09064602c8280822b016474c81150bc200a400b81911d2a4aac7468255277e3a120c8c0591d3212349558065002e00a4746831b27963a3c20f83f10bc24c840adc4f91d0a058474f4115883e0fc202cc0591d0a04546398e951b3a005c0148e8d03fe095431586c9063605840a98e9f1d123a4c732812f1221043e0878e8480b311fc2428e9b1d3e016474e848f1b3a056c203840b1cca324c25f415b802e00a474682551b3a07fc4378ea0822b005c0148e8d04aa3a8424387a480b3005c46b8029802e3674014825104da3a8474781151d3a11f402c8e99081a0884745877f181e367400b802904da3a3c1388e95022a3a7402c8e99081a0884745827306361cbc17b8e891d2604bc1d686350b76064202cc059022a3a740148ea1018636748f585f91d2e0fc46778e9a80b300a47508017022a3a741368e8f00f609c474a82511b3a101c1108e8b00b2101c23e8d9d02b6068401b81ce80b3005c2108e9907223a5c6ce80291d42101c08a8e9d08fa016c1d28e8500b21ce208ac42902290a0620f8e98844300f410080710e1e) (ReplayFast.packedGroup 6 0xad407b8a048bef0a5c7ed45bb899610ec9a084f28b4719b436f86070c0224e44a28951037e170c2d186170c32251c49d85bb055e1e2c40b85db07a214244a445bb85260a5414b893f128208549b4831f2252157c2ad85611ed204cc4a6894b129225542b488288b4724e40df860112a21b7c336866b274e206c40b87b50ed21e3c8f182af1c962504321893f101e15249b4893b04f6080c7c281d5064a1a7c7b8459f8cea46ca26ac145029605b42a044a5894a135455a457380aa37bc1f6450196a20f4c5a944d5955612941e68aac894b167c5554495818e026a22ec48b087d10c624093d284ab016c0ff8255234110b63aa863f0bad107e19092f287f74ce43d343f5809a22021dec0e502ca051a1ddc0c7009a025a1d9c6e50d750e6e34487968727154c24f8fb120250e460df827d05690e0621d8610839b00bc00e81cc846308c42ec431b82de513217bc215063e093216cc1bf052e46ca16ac6e521e90b4e37293a285a319ac87f42c987ca11a215dc63f21f108ce14082330cea3184a268281157e0a0415d82c918bd0b2e10382f8859319dc1408bad04660d7c1ae892d116e19c430c8617161e310c36c937726d645245df42bb85022dec140931918bd0a0691382338cea19cc31e863918ca31ac6348b81158606fc157878b102e176c1198603185909f6a1d85da84670f442828c56844318dc79f41db8062076a0f8c0f713bd07b652181e381ee27720ebc4210bf20fc20e4cfcd1ebe047c72b4195863a0e6a0c8c16d0299056e1458398827b1a1416d411584561de4157410fa3a64262086c747027503b610a8612815700d4051c5cf0436027e21d861280b3197432a82d8805711ec0b1880a802f046c08294c8802b25a44b78331066a25c2003c47b088a14ac09d8749233a1f6438c842d000e022a006c051207d002e22d809a800b10d49a14003800a0adc00b8e8d000650849e6400580060014001800b28423a3a005c02b1d2a005c746800d1d0a36740058e89024200540d493eb1d0e48a401b803d1d1608cc0e4402ba7f2000a00bd4a90005003600194ab000600349fc8e94801b000c052802a8017000c00b80cd000b34fc7484003802e00142808e990016000c00682c88017028c7488d9d03fe002c7464003800a028c00b80d3013e3a6c74485011d323a146ce80591d1a000c38391a50faa12ec1f885e120a6044a04fc4831d41000e74480591d1a3a146ce81210146005c0698e91000a140474c806d0322000c74b91030bc250dc3af405980b2005c057845d1d0a367409080a31d22016400b80af06364a3c383870f0ed61e0c0558e8f0d96027c74a40ab8e1e1e0c38387cf01463a4402c801721d217847508fd910a20db474a8feb0d7a188a005c0a31d2200146ce800b18b9028e0028017015e1cd202cc005056e0164746810d1d0a005c6ce8e9d0592034474488391d21016615b80a31d0a005c6ce800b1d16043474e82c901a23a247488121294a4a3a006c47b24d9002e00b80af293232da002c00b000a3a34006802b87263a1400b80af1b3a07dc8ba8e8b04023a4406880cd0bf23a7474490fb1d3100360028e8d00163a146ce800d023604847498e89059a4a82006ce8500560bdc01582810e1e1e0c38387bf1d0a0564743800b000a3a3400680591d22005407682d305aa056c74c80ab1d1648bc0eb40ab802e0b2405780ab0152005465281a103da3a5c6468ca681db005c01582810e0e1dac74281591d0e002c0028e8d001a016474880af1b3a005418d93eb1d1e415c04fc19904f900ae00580051d1a00347428d9d00b64684001803d222a3a2c15b81f0801b005403d8079057500160058e85002e02bc6ce8015063600ac0028e8b032e0454383876b0faa079415b8e93001a04f4748827d1d1e027c1c08e8910ae01e4076409f9b3a0c6c0028e8b032e005c057800b0056045438387d503ca0adc006876b027a3a4413e8e8f03ce3a1404f93b303c60564743400d9d0a001474581970056045438387d503ca3a4c0058d9d00b604840878e8910160e040064115800a3a2c0cb8d9d007a00ac0058e85002e02c403681211d263a2416480cd022a33547488e971d32056c20d85e1294248d48b6400580563a1400b80ab1b3a005411081211d120b241658707022a3a5c002876323061f240ca807b00fa3a3c9be8e9a832b367400b8e8502423a2416494891d3e13e474c840d25723352002c02b002e3a146ce822102423a2416482cb0e0e045474b8057000a002c749838102364a9a002cd9d022a3a5c00b80ab015200540ca8005006a33541d78e988597002c6ce8e8504423a4c0908e89070200ac02d80150faa0034405810f02b2460415dce8703af4fac747400d80f601e40068e8f1d0e075c0f24221805604f474882bb06da1c2c0158d9d00da0a040008220857704f4748802b00163a1400b8d9d013e08840a98e890592056c6928e988503005c74281531d120b240b08e9f1b3a01cc413932e844304f47488e851782367204fce851b3a01ec03c809f1d1e3a1c0eb9188827b00ac0058e85002e36740668e8902a6462474982b706fe016403d8079197501667428017019a3a240a98d9d00b65452015c00b1d0a005c6ce805b03fe07f47488e8b1d260344066837f1d3a3a24090815300b2202c383802b0006462a02cce85002e))) (q (ReplayFast.packedGroup 6 0x281407b894081730c9c14e86f51105006628484d10d661d1c00c858711de4e3a00cc3210e8e0c7c4c880b90d6e1ae400c843705fe1a4426890bb161a0fec1648035017615c416e80ef03de37c21fdc6b9063e0064268843b07f52d962fd82dc961b141c30449918a160c84179474786420bac18f83210d664f6c00c810d0d7210ec1b184db09a24d042a0932b08d2142c27c818d299200543a390c320563f148608e4f08ca11fc87d90c492f33d5c815811d1f891d1e1b180151eae3f1477580d701c50bfe34884d10546459416e40d3a4d213ca00cc4d1063e1ae428382ff01e213cc58685090a0e37fc35c850709a20bfc07884f307620fac00c88e7070a034c124874725b2518a3a3c4d1217616142c4936a81a71ae426882ff01e213cc3598321063e043428383b107d600641c285050a1606349ed85090d56081c11a87470aca16142c4821117b6034c24c8a3f0d36211c404859b16ca2fdc5e98ddb18991d1e28384d101e213cc1d883eb003a14149b681451f5e18d217fc6b30d720c7c086850727b6142426886b7147e1a6c4bc883f0d221e1c3cd874709f231a49b6946310aa04cc2e382930c1e0ac410382ff16651d1e35986b906420c7c086850727b614142848a3f0d36211c404883f0f0e25e4285818d09a242ec9c785850b121d1c27983fb03b654045b98edf009a26449b58248932316242c28565021a1aac35c86b7042208d43058bdb20fa034c1498499056226425b9c4d10d7242ec35b907f0b8e18223a3c6b9063e141c2688747161b49a426a47478d660c8418f810d09e24f6c2828509147e25e4268938f0aca142c0c685250a7a2c343a349918b362d924bcc9d914060a5c6ec94170cee2ea23a3c97913221d1c579898e961b0bcca644afd942605dc5154af3865a21724ccc16b1755179e59c8b4b1c022e1a086c6170d561acc5f2810d0a1a143c28894750bce2dcc6068b8b16b20f343398c9e8bcf185c5f2810d0a2251d4355850f063e1acc531891917b24f6c6ec8b0c821b2f9430b8525063e0c8435985e71416266428a93db15e62bf450e8a630c2e291c14b861701ea299452c91e9065a3ed45cd883f109215b43cd87b5021a47f257ec61713c12bce30b86ab161a278430b831f1416376453149998c2e282ca3a93db0d562c344cc8dd915f9179e30b8be50bce145c08294750882144c1f386830d721a7c3008f5928c6111c2c383791eb9179e1908517020a51d435c831f0d6e179c300869f17060d8c5798f5697070414a3a868309a20b6c1498a1d17d22e0c5054be9831a495c78f4b83a8ea278452c832d1bda253a57ecb8d17d22e0a579caf315f932ee34686830c112f9618f83210d721acc5f24cb782664e125f2c61717ca4f6c5324c0da7b62e325f2c5090a16141c282861714c629645cd856526da04cc5f28b3b17d32d34653896697cb185c8f4883f0f362f9484f8a0a97cb185c50e4b9b8c2e1aac42e91e9108e20245cd8f1d065a2fc25cdc6170d562f2478e8be493332fa46068c6f13322e6c5c582971bd92d06a0b8b4089ab13542a34cb181d6052a445c6171115329e0bb8968994b054c9114c938aa23ac226bc66f1c1910de21b84d683270c7c0c94c8d82d24c1a640c47f29fd2c3e20e8b0e883f1b9c20f4c7388f251f2140c5950501172e2b08fd0842f172c10b4c6b85164a22038c03900e1018e03191da98d315649b74c658d124dda630c0cb2705317e3508e3498bb19a47c84c578cd2511a033c40900cd310e249909292071a8c481422f8c3208ba39dc34f0e7530b62ab8ebc981f156c8104bad864240ea3efc5530fbd2c3e2468802958733444894abf818e4d3a04bc0c7012d2ab60299156870b01441d8845f07d50dee1bd83850d751c5632b87148e4b058c35f87249557536486a497584e207da4b9c3af233525c62a983d3265925be33287550d2e205431c946092d340948f991e892a31544496ce710d2d244641f879b24f5239633e915c8b17162ca4b46cb85161b2c81d463f8d2e1a5431f947091af1f3475791fe91a705dca6b488b8aaa3a9a437c5551d6d217e34f888685a719bc169473f8dca157c39f48599dbe4ab20adc3210dce056a428c057288921361f383ed00a2442a41bc07700b63c2a418c2a101d64ca22c6c58d106215142a0816b0cae1b5230ac0c50b161854418c6b1294d18562a28541264a195c32d8f751bba1b549d986149053199c3348c1e904f13c42b9476d80f61db2401c5b923551ffe02a93108fa750541dc47cf89de041216dc2db05ba09c465447c7a0321f067d681211c4d07e613881f88f4b05ac1b4477fa2a20b0a3bcc6770d2d1dce0df87388ee30c9416547638d4a0a743b0475f8b0e1d762689380855b1fac33582ad0ec1165e42e859728ed043696b9091021a4eda3a4c47909451ce6335880f0d5a205c3c787388e8f25d497a89728e8718640e088130f0e1ce69d085d88e6f1704307473580ba016c092470b865a241c8f4885d1092165c3854721865a1bec42e470b8f6a409237ad13f10c221943c3879b0f6a1bd43d646fb8aca165c9b6813322d51be633d8331052a19ac35088230d5a1b147bb87930f5e1e842b4938d0deb409490e90908ddb15443358dd48d97072c90d81ce8d934a2c30946c18aa63c72315c47921f5189e0a9817a8c4703dc50b45fda3c6) (q (ReplayFast.packedGroup 6 0x274a09fc6b900ca1e9c18f813f07ee154c390843b14050fde35c84d100ca150c2b28af3063e282209fc019120d019618f8019026601942b283f70a7a04fc46d890706420c7c00c86b911de277c5048a1b1c0247ec84f48ef89a223bc08684f3078228740129343143d23be2a888ef13a6276c653850b127923be2688721282613cc1e08a0b004a4d0c50648db827e1adc268831f00ca16245d586610b820fdc15e80190d72236c52f8551149a13cc1e094fd14c9236e18f82bd142204fc00c88438d4a3cfa09fc23d057a29a418f80650aca04cc11e8321003204fa37dc32d0d42213c36291d30c7a424209fc13f0a16283c51089e522d63bfc52e413f8d422aa4a068823109e21848e98a0f14420cb484d909080cb0c7c099823d06420af400c80650a0e145409f940d14d2266415e8a690d422cfc4778b76827f0c7c03285150a0e0c840c68133047a0af400c813f24ae0bcc37d45ed8cea17b237dc105002e210c78f413f8d4247a4483883f28260434385891111b62dc2032c13f09a21ae42a0831f0a060edc248806502660c8415e801921761adca31885b0be21bec14980bb16821a6c41f87870f362d2c15880f11592241c5b2935f16e7081c3074b65a8264f9c1648a0295930c7c15e8a1101e20af400c84d10d4a3cfc77382c914ca4c64a2d8ac896971e6c4f38855167242445a54b4186420c7c15e8133047a00645a089e5133229a25a0c23d064253a4a0649998d4219ac42791d31442427c50747478d6e2d9237dc3b70922075c42d899905ad04fe26886b9063e140c11e8321057a149435b8747029e059409f86fb28c6171c57482ab28024b6237dc3630a0e145420e810505da532400a90c51eae3f14863902b08f6166456146f98df61be248fc91f0cee1a5441f879b168228448c68a22968320bc77789fe923f27a44fe891113d521564e9870b13a91d1e26886b90a820c7c28186b70e8d08f628782bd063e08f400c832110aa274c190831f003208f442a85091422282450286a10dda145c4a048558d4a142448f89db11b61ebc28b8854923f142430385170cd61a9448f8a35142e291451381df1291247e3528e3b052e19a43c486ad1eee1ed407b8db7128651d481281bf180523be46d87af10ab24f44f389df10aa275246dc6691cd6208a42ac32d22a508f6303823c84c7197416d423d8a121a0c268831f0d6e4e04929843b0b122eac0a2801d25c2224c11e8610821b285c2a88a1a8033006430388550aca0c7c15e810d064223bc00c88550b120c7c131869109a20c8435b925316822eac46d82da87730ee442d48ef942a29044778a3e8033247c42a8589063e098c35b80190a2e2d043044019923e21542c4857704c61a4400c84d10a460c7c35b869f0c020b6c5d59252968313442e39253175641f248fc91f10aa16242c2857704c60af4348810d09a228fc3008321063e1ae435b86b30d3e52fc16d865d05462d045ed901721492d06057901b2161247e48f89918d26182248fc8550d720c7c2b28263057a043426883210d6e171c80484d50876285452088ef95e6280a42ac8ef04c6134435c8541271e21540eb82d69223247c84f48ef90aa098c35c869111de144c300946291df0c8446d84d10d72150421d831f26da4e3c34883210d66518c96c85fb046a2eac31a82f30a223eba2fdc6b70bf60b8242ac26309a20c7c35c936d271e150435b816b0e8f2eac2108854857b1acc9ed42638d664f6c00c810d063e0c8415e874704c620ce193923284c7087c190831f021a006415e8833052e1d1c1b186b90d6623bc0b889110b2a428499585770a1e14442df813305da04148af89791f8a3d5c3ce884302a612744208eeb23d2098c22d8ba6922300644888a4500321d1c4778911149a0c8418f810d057a05dc4a489f10a2e19ec525491191de20cc190831f021a006415e86ab0a4a264492b8517052e29a44fe891928361a6490e8910932323bc419874706420c7c0868019057a134429286b9132205dc0ba8b4122be04cc2a18565017224fc28b885d13f52d0610f8321063e043400c82bd10660a5c3a3879d1082098c49f851723d227ea131c79b0f5e1e84432879d0f2a44f4725902722621b0c15883711226098c0fd91be93230a5c29289f5017215940ab936d026646343ce87a1227a1e5443282b1204e1b0c08e8489158523be190831f021a006415e88330e8e1aac26885250d720dcc3d787b30f3620248af81332142150c2b2859d14be02e44fa483393a20c8418f810d00320af4419867b13cd20ce419851713c920ce419850f13c920ce190818d003204143a38321063e043415e8363064e24f417489788cf719ec19a86b910ba1a542b2883f26da1e6c8a6474786420c7c0868019057a134435c8747064227ac419850f11dd20ce00c883306420c7c08682bd06c606345118321066a04141748979128520ce28b883311df0c84510483386420c7c0868019057a1ae4268874793d619dc34a883f107a288c3cd90ef066a20bc65b882a857b0af44ff44378d3e3c7a15ec6ab057a274c26884370a2e284450189e9141e0cc49e7885c886f041417f8833086d1bd60bb8a08886f06341b18f1f1eae495c00a817717250af61b1850f0a220bb415e8b1d17222e5c1fdc2ff12310af64e98105052a0bfc7828f57057a0cc45a08bec85ff) (ReplayFast.packedGroup 6 0x2bca023c69b10921ed441f879b053a0a5c6e7804701e6142c0ce89f10236087c294832522be0be41b880d90332094c07e8d950e5114a6359948e86ef1a6c42388090d6651dc195d1a70b390ca64048f94824b03cc2858065148a0194079850b00323a9414e82970d4a293c34d8f3f107e1fac1678dcf0baa2962079c29d033a006410f85290e16329c0bb80f30e8e152ca3b869b06560ca40bb883f108e21243c3879b0e7a20243da91e310da1cd42d0859d024a0dda3a3ca570e43174ca3c412588f643f48ea820102491c2e14e8297129e23746e745d3864a0e6a294c06514b2019414e82972752373a14ec065063e282418f801900ca4fb419089ff053a142c0ce86b3128205dc50389e90d2214a42ce8807101a21043da91e922a62844192948e8a5315942b48a110da20c94a3b429d863e0a7400c8a070986019450493ed0a5228042e983c10e02137a2e9c31f0486280c50586171205090e35c86b3096211cc12186348a530c7c14e8019140e130c0328a090d3620fc3f58c9314150a7618f8a04833b0a740ce8019063e01949f68a0713a63e243518e131c4a1754505429d86420c7c0ce89ff003201949f686b31412281428589410d3205dc423851d10122844176859c84b71594366419d80ca0064190819d1e261a9412d8a1913aa130c7098e25119e174c50e425b8642067450b86b9064203c433b8065033a1a5441f86650d660c7c00c825b0ec6170426484f31c0e4404306425b81e20adc14e825b064a0cd4294850b0736495a294c32507362a9214ec6770d2a211c4048f13053a30045ff859d2736288c176c565253d0a7633b8695108e202441f879b056e1a4c285818d05da0a7493d882f1fe20c940a4930d299225f214ecf1314362864294859c84b70a7450b850b283604744a1419d853a19dc10f83270d322cb4a0d883f107a36c43cd87910e6243ac16191c704b6067410546fb864e0a7434c8b2d283620fc424811d02ae035c6d8879b0f6a1ccc875927b06e21d3c03d8253243a21c42b3817a8df346946d846c78f1e212434c46c583fe12922d1c94f0b4624f233dc3670bcf09ac31a457fa8ce29322bbc607140115c628281048adf084430844e38cba369a1fdc1ed10b90196288806482e73e041388714816b02d405d8172847b015c94c41eda4d604de4198137144505ce34891970ae104de19a89ea826b111423b90f2817317c420d40658b2a006418f821f0a1e1434282806502e61af427181ed0ce61a5409a883f129625244a0887910ea251405c879b0fd60af416780f9052e0cb47da8969026e0f1411e41ed94aa165c52582bd141d04d63398695107e1e1c2fe813527e20fec50241358ce61a5442487b5107e1e6c3c38297065a1eb44888af323fa0be441680f703da04d42b78259033222b43b644e393ba27944ed89d313ae19cc4b48af30d2a05c42b2883f0fd60b3c1e6873f13b10bfe3f58f7883c70dcc3d787b10f0e21049b841738d6605cc91289e682e7143c28680650a0a006418f86b302e6489452641738b2a05cc52a894b140e08cc0f18f6c82e715340b983fb141d05ce15e81730b2d0af6a148f7882e70a5c2a68595123236dc07c80f701ea1a242bf86d110f221d44a2832502e620fc42487870fd61ed415782cf06e60f143cd823d85f60be409a819925d105ce8b1887b12d50196282850f00320c8450c8a17144227544a1854d1d45006618f8321047a0af400c850500ca05cc5118a2113fe27544a182970c463dca0b9c5110031019600c8511063e141485081330b2a0af4292806509c602e40b982ff01ee244452644e380ca0064288831f214204cc2ca82bd0a4a02e4271817393ce274c44d889723d20cb45798969109220b424481730f6a029c12c91fc89c70c7c15e8019214204cc03285050a1a138ca218a1089c747a47b98911107e19245028a010fd6138c1e88a0a8173255449e89111281019611e86b9063e006428285110a1a42842bb8321057a134453480650d224e3ca3182f30171165e9b28952817304143a388312992254a032c10506c60bb45ce89531eae3f1408f8e4e80330c8418f823d0032019434880b90bce1a84362867b10aa1c2c4f483310b2e389233dc5e706420c7c00c823d00ca1a4405c89ff0cf627aa362c5e706420c7c00c823d00ca1a4405c8a090cf627d22f3c2bd14be0c8415e8a2306420c7c2928019047a0af403286710d2202e42f388331421179e4f38a23142227f435282971c4a3db448f8b2d243a506a05cc2bd14d2297435c89e51442149405c8a0f0df227ea09fc6a51421019611e831f057a006409f806514d20af452f8a11149a1a942a88e2e80cb04fc35c80650f4e08f4190831f057a00642f3850b0a0e199452f8a111446255451986a503be10ec52045e7857a29a209fc065047a0c8409f85e7144102e650789e5017227ea2f3c5e70d7208f400c84d10a86159497287a70a161b1421d8ef28d8b1a8452e8eff2891179e35c84d10a860c8418f8019047a15942928aa90d42503442791d3141e288437d832d0d8e1b1431d863d05f2097c52e807910462014a24925502ea2314525927526f646741c3413f8bce04fc032832100321ae43d3890708763ba22f3c13f0642286a09fc6b909a201942a1856506420c7c15e813f0e4223ec2f34721827e0c7c00c83f78e16)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xfac92981430155231e418928a918b15ec9de48bb8ab61aea45bc43d0c2922be3518a28914b173490948998d12518a43ac587125516868ac85a08feb1a8c3fa483198f220c242ac3a507ad213e07b8f6c906322942838830906707ec64548318a1a145445b88c728e622bc2a8891911312036090811d18f5201e79d8dc503fa3cb23f9c40b20851ece2ab83b28eff15649ca47718d46436a3b6c61712e11d1e30b85c31c91179683190470bca419a385c21b06310c46330831125811c0625584b717b51bd61af82088de743441cd4671864e4574a0c91628c970d5c3cb4629888a20d230ed3f314b117f65628a8c8bf700241234081810224d22d1c009049d15de1b08ddf06d5003ea42800f0c5114ee29d84932071133e26784f287fb0e941fe452986de4b8a1fec061090e470a088c3fd0221138e23e84a68937057c24d44bd809e073a235c553135910de25e863487bf1a843528bec870f0e1c85b813a86ef173c109c2130c1d0c3618f8215049507b60b5830d175504de0f6813714210d962e181bf0bb50cae33792ee86530c7418942ff8d3243c436142ed9d0209f654a81bd037e2b9a124ca4b0aaa28fa121c5c715d108fe1ee8c0e827700ec091806c824f01ec12991c4821f320493191bc817b11bc05e846a80cb0194627861b1631019630c86171615011e21d934280330a940774009863e1acc00c8065001209f40938f4314ba011c5258a55141e142c4a98177021e1ecc404939b0b3a0bb4534410f82ee454c8128325073629a2023c127063e002450786a500ca00647a1810f008e298c3b989b2808f049c0048a63047e1fc400c812700122954261804714ce0c7c507806514ba043c2e18617192628fc518824313660f0409d423f8032049c0048a550986043c18f8a0f052e1a940238a67118e232c33586b30f3e298c2e186170c9628fc33e867913f629a417f8c65073608fc192835d06be4b5c062936b040e024412442ff918e232c2e186170c9628fc33c8a6918ca0e6c31a835d06be490a15ec6790ad2453a14ec77f06e502de4a280b71401049e28b82bd053a006403286b3063e1424752868304fa043c1958127140a252417f87870f5a17f40df947485ff05dc3d780f905fd049e18f810f04fa142414e82bd06560ca42d1817700d63e6c07b81268657268449c80b713510ca6194832b1f460a5c2bb432b8c0e289a194c60712890af613e829d00320194284810f0642145c521818d020a252c0bb80f7086d0a7600c8065063e043c52785091412291415e851711e509f600c832114320c84004827d1442142450b427d80120c845108321063e043c4ff85171b520af20efc6a30d4a2cda087c10f00ca006418f83210c0e275428489d313be27744eb89db0986278464987f30fd61ed4402832b13ce145c1cd8fb31279043e00489e4808f006402380090c022952023c00900ca09f43018601063e002419081df021e0a74452854b141e232c4a98a310a16292c26183290f5e20141958a69008e3e7443d432b8a961acc2b491fd1cc2166a194c7eb1926298a14ec177053a0dcc192944d0c02283c8128a6885ff28148128a4c853b152c3d98809273616742b2887b0c0229a213ec60114b9043e004810f0c022792087c0090c0227ec190831f0012077c50783271366298c0df91e30f0a043c96c41df8c022882092c2ff107d002609280092886077a12dc9ef0c2e27da0f8c6031455078e45e91b50df9077e032831f1412006418f806527da049400481df063e246450241df863e0c844ff8019063e019409280090d66281c9f681df0dea142c4a041df83c60c940ef9417056219c4339878d065228420efc63d052a1a544f488470d2220242ce939b0aca1b44508419d8cea2dfa092c01913ba01944ef831f13a60c844ea8f390a52279c344819d024a24f20cecdcd001200644ee87eb1ef2142c4ed40478d6621eca268c650c6a16441ae925e8013011c004801913ba276c032804703be067434880191e720c8414e86b90d66130c4ea89d713be14a434d89e7107e211c3f587f710120b3c1e083cd13b2096c29683650b35077e023801913ba011c28a893d008e0194004851503be067434880191e720a7419089d502ee14a41bb89e683bf2dc40f88964833b011c0ce89d08013011c0ce89d10d720c7c00c80f1008e141c26484f303be0f7c004869119620524060816d271e05ac2fd840480131ae4283800909920b2427983df283a02ec13e84e3111909f605d80350b9e22320efc321053a1a94023806500323ce428381df16862d140798b4c83bf019414e80470a0e142c3528665127a275c4ef89e113b2185c0ef40f38c2e25ba023c047053a0c8450e89a3037e401a023c0470a2a03ca09dc1bf04fa478a092c17706ed03e640287af02ee0cac8a94047853a0a5c00c8125008e03d407c861d065a25a457991e90ad624442948175107e212403c813b11661e6c3da919d05f24bfc8fe461d9466295c2618a65078b1c0464940f980320a7414b80f91b9e066e52881bf135503e602380f901ea006403280f30a163a9414e82970d4a0674261869b1b9e3cfc41f879b0fd621b416785d5145a0f141e6819b14c227dc359948f0ee24b620cdc69b107e199410f86750ec2066c45d86f30c39011e09280f30a160a7400c8a430a52011c52645298ad2) (ReplayFast.packedGroup 6 0x172231dc63b144d2d961a18a8c960b28c4581c903145a28044eb934d13492b268648935a7360c940b88fd2888f130c223491b891243f2481c0b7146520ae19a90ef23a620ac2b2927b0266105229dc2070e6d0dee3cb834f06a21b64337856111a60dec564434d8db214ec3cb40b7816e14241a68a3091a70a3c8a4434d8e4228b41a686190c2e26fc4528a24869b1c841a68a2d016e234c4eb9333137d234e20f8a28869b234c390834d1269234e4698b03145a22bc4f689bf1456275c2a58c6291a71c8405b866f224e1524457877913d91c86518891b16ee240c18f88d3016e1c84285898692071b6405b832b25e62c1440a8902960b1b6405b92f30656305c30d8b05102b1a2440a491b8db202dc5168b7712362d94481491b8db2185c48d8a2496ef28b44eb931913492d96191832a9237002419548158db2246a390cb031462284c3908a2a8a7714ec40a40ef81de0b2401a4b5b9456154c51248998b0e22625a5c0af220d1b5634386d48b1f163c0624b419f723e7c1008de2965b50744f44a878d123ef2539ca87038229ca581c505016d24d6a26860890531b744144831851e1bce63286f290533f5c48f46ed8192026a05bc0b7144d16860de87cd04f6206c3b490e6816f20c441485a118ca02dc3408a2d0dda186476286d9283a1e5c1ad893501891bb628b86ec9063168441480b70d0219b436c93db0f2e20c47338301102920c636c93db0ac61aea267c831099d02064188080955b20c455640b5906202d2364c8310d910fa641883e88b9320c42e446f390621bca579c83123610036418800c95d320c48fa4ac990622efa562c831281d2abe4188ffe954b20c45ed4a8d90623e0a4f4c83121a1266641891ae92ff20c481f434390620d0a05dc831017512a641884a892fb20c47be49719062517a4b7c83127c9259641893ca923b20c448e4889906222224a8c83126d5250e4189352925720c4937491f906244ea062c831018900d64188034905328c441880b70d123b1463285a10db220a44958a2d0c76247c30c941d0f2e0d6c0628935896e18d414689be925702dc4148c1d145a247c30b8a249237085448d491f915e1d54420869922c627b47f38a2e8b43143c28885a09237205436645a1928a16845188ea313ad16862a485a10af621ec44c46ed915e275c51586ed128922de2e68df68c2b0f4c4bf458d90621b64a0e843b070222dc48c858d04224dac8a48614923310ec1c0939303621954488c26f0f2d22de41880c30162030445b49038c322c0a05bc8db016d1db62bd88c511961dbc32b868b0c1e4ecc927463b8aa228aa013c55507a61db431c863b1d7e009a06fc1bf0b860a5473b8db8816f289c06f8a2913ae145c05b48fb864a1e5a452c831241a0a2c41283ad224e12dc255845921a2244430640df944e489c06f8a29145a2294469c619137d2296518890314551d8e2ea8dce81bf037c41886d9283a209445287630c6a12dc22c86110c1a529c1088655177e05bc3cb48a580121aea412c831283a1b64326864f01421e5c366860f23f218d40b7826f248520669a186088ec720c4146860910f651349a192d909264e722e8c5c7217d16862a68a28888f1d8c2e882ce81bf037c22386810cda1b64a0e87971cce0d441a788150a76326c31e8562888f037c2238c1110622fbc609854d12361a0433686d90f2e399c192816f102a09bc29d863d182a319428b936b12fe18d40bb84990b4118f641886d921a64d6c6f0453b84de06c429d92b2888f037c41484471836307c2a78617178a399c40a82070d021e5c192863d052e2d4a31ec8af2805111e06f8829088e0f4c30b86810fea1e5c7338325102a18f440c83d30c2e3ca42ef8aaf037e2d6a40cc2071022474c96b89d68c7b2f1c5e58f2910321fc416744478aaa2f245f88c290d021e5c73383250aca205410384470c7a0be43cf8517244e20244c388d3185d111e73385650d021e5c1928bc9098622bc412844705f217043cf860d0ff63f02412c29716b1205630888a50c1d037e06f8a248feb20c443d944d02de1a1c36c85c726864b6498285bd0a7610fc9e58dd7217e4c6c010828d0e461adc9208634888f209498a879d08560be4103861081bf037c304868710f651343e8834f0223171c9a193050b7a10fc0198eb481bf037c6148c1b1856185c7ea88af244e254461340df888e185c2a788fb105222bc06f8c230d5a1e840888c2110f64d0ca2692d90aca10ac19282070fea192417c4111915e394a06fc4470db20f9c1e988150bc21a1c2e3887b2686513496c92130b7a14ec0b7826f00624c6c0a683611b0a48246748d7919f20adc243811b01be05640884815888e20a440a49118caa1e5a40ac3d30c2e153c4578755102a38c4794863918721db49138c30888f23ec60f8bf1186e130c2a78447186a21ec9a1944d0aca10ac192852d228a4d72223c54f0cea2444261854f0db2458c41f879b0fd61fdc16784470a5a159436686550d16183c8dd8ba0922322bc34b48fb97922f1c5e283d30c2e3aa2445c88b1b9914ee32b853b0d990e8619083a081570f9405548ef8cba183a380c83124a605049c0843b0ab6481489b870104321842187d25308760c3c30848dd842a3c3c07648af915e1a8451948af915e236e36c93da919f308c7f08c369197195446240ab9062)) (q (ReplayFast.packedGroup 6 0x1e1c7b28f6f182a190c34b4e8f868e0e6a746c90713cd3a2e47e86969d134f5ca124e87a18243142068e4e9d0b4f7c02882f69cfb22bc5ad8f3e9cef05b40624e6d920e1a8c52b46418c82208a735c6e917c92bb630b861915d9399630b861914e92f565ea861b15f52ad633986a123d21a5c41f8a791d82185c53a4a7994f2186c55a4ac382c22b0a731d3e7140510de21b80c49cbb254472e4e31813a026c00e8e309cc312e4304438b8b9a0e2c3084e5f87e2184272ec6d90c6a395e25686089ca7212c0a3479390461e4c8a1434f8dba0d3c86c4e49935e26b44d48027134d119e057828504de147412584670c6938963438e252685327e26588cb193d389671291269c8f06f46f3474787a61d1a1a8c39b069e0d4471dc4ad12652446308860d0caa244271cc0d1097d2be635186a515f1389629a8dde9223244471248cf9882233a71ac667252d389636c8e250f2d1b4e35186a51775034e264850701a507e60fc86ce829b41040a6816d0da538c605681448da3183c30885cd087d05260a4816b02da1b42717d3df009a0bda712d2f10d99335601e8cd49bff17049b9481d903a37fa1c5c6d9242610fc3b780c10715388e0bb89c69c3f17043064e159d562932706c1ed0da922662ac850711310d3636c834d0d992ece4e1854d13892e4e1e085ba932b2ecc5c989949613185c30c8b089c0f28840bb8a5c9bff314430d8b1a98db1a843518c6c9bfb199c9bf4c5f97e630ec62f8ba28fe73d9c20787f29bef15943ae4def8aaa3aca6f2c31306d2313e189816b0631261e30d8a3a93030fc46278de48c2b260430a898698b718dc31f4c099c1237bc8164be7818637f25d9cbe718120c9c5d94c4f8b9a1832620cc41189e316a6cbcd971495313e1e683d1189d31061e783d1188137c62a889489bdf102c8174de78cce38526f2c40507e2030c5e54d3f9a7e3822309c4390c25377624986109ba310f499b4c5998b20f346244c3d879e0f4461e4c638cee318a6e5d2fd0e31370e056836a9b5f102c83843e98d1a0fa42ff49839306262c2b48984800f03640034925924a372c205840f21c1249686f8e5d081a4372122c2451b86249408e8dd08b9336bc2e480349b87047c6e18ddc9ba3534c6e84de1929a254c4a58b9112a93776790840b1e45370e09181211e0e102c7844dc18b8e135a0fdcdc103f6370a6ebc03107d920ee7d7883a9b97397c2048e629b2b372c71342459bca36541224dd5a2de50141cc4245848a379a6e6c55d28c9372e842840d211137162d6924a9b7311648594d3f9a7e40ca6dbc283245a01b26d4c0af017e062a6d3c9071579369670f8e2308123872001c03b0072000a6cac40f08163f92555caab1b2a541c72b4d9d80d612926cbc54d14a93656a6884091ca135d606191ce9a7f103c8164d258eca0812687c5530a9e293a680ca030a9e281a677c9dd0a9a276a462c68b11892e1e5c38a46955f4eec1f48aae99a702dc5af4cd184023202667d333137110b641f8841102610b2223c7eb088d32de352877889cb19142724ca781e2329a104c00904120936041807f04990826004868918ca0824762895127220312658c9d90a9e2772653c3c10efd327e34385e38bc619824bdc1bf1c95188e6d4862312f5174e13985d306e1324e0fb8271073532365388a85037a2b52645c6d926d1163e2c8858e925b186c2aa83cd125915f673689d68aaf155c2be48dd8cd6451a21bc6e5086d19c633a8670857718dc15d402988f600a22f1c6590bc51f3e18f88dc8b97033c64645838db6160a266c4cd0b9504ae09587ce827b0b9409e442d8cce10b2640c05b234131e6350921e846318641184c638aa21a5a62ec25925f52b1603f8ac498ab0f3462e42bb8d4e0aea2ddc55b0b7531360ab93088053055c014400782ba001a3c4c6a50f112a367bf8a8c988b05944a14c3f943a253c0bb8a5898731b949b445e38cbe178c927498d87a20f3c4c64c3787a20f3c5e7491d86b60d6448e4c3581e21dfa524ca490aa2296a618c9db0aaa2762617c591253d30ae0a085470a8a197c18a45478282151a614cc45187e153c62a420986b60822594c6771651309e52685551481308e50b85551429308673e89f088d711ac4d34c1f948e155451d457d830215f2392c4890e492d9618e8b64982b27bc2a989f497ff2ffc4d44ab9982a516c55c4c1d818e092a2f1c57b03da178a60dc50b05dd2eae26485590a82151c5d48589175524b6320892c982f1e143c891308c83190426f4c158aa226b2609c55114bd2fbe18f851d97de091a17fc69910921ed417f84890a3a3f8c0ab90fc982319dc14a80f7282d2ede63e8bb697ef50245fb4c0f9cd6276a606c5870ab2518a1aec35d1f752ffe2aa89a697ef07cc13482468afb15f42df4bf182de164a5f7ce3904952fb625b84ab0189160e345835f0b061b425f4c61722fd2f962ab86ba97b750249fe824697b308e47974bd39f0232a25e5c1b10c212f263bf928508292f1e32d8540978b13442c4938e8d970c843654bbf86be0d742564ba98cde132c33044ad895a12ec062435386a60d540624ba19f9a048472b4b9d848e12f41254b9b814241525c8c6730a9615a47c34859899621625c5c16f018906561a08194970f153452848598cde2162015c25700552e0e1a580c496ef0c7c89745c989a6) (q (ReplayFast.packedGroup 6 0x19cc6ed832d12d21bfc129820b10ba20b48e3848902ae485214fc617263218fc6e483c101e20a7c3bf8be31e7d0a7e30b863f07a6369a085c99f043e2b843b6899d053e15ec0858ea08af72b844cf821f133a0a7c30b80970d2618fc1e983cf0e42141c31f86651d2220fc8b1860316e90a7e30b89d315da3a342a48cb11136225c4f384cb23d20cb44b4883f10922174416879b0f6a1594244815723fa150c13c8133242a424417e91c7053e082a085cee11962160c2bd85190215267e30b876d012e0c8c5449319152a1a2c4cf86171d4248ac31f81bd07a62b6a54ac61726322bb43378aef13cd2a26544933313352a2604b83230eda2a54345899f0c2e30c431f83d31511267e36c899e952b2bb43378a9515df185c483854907663b82576c6171862241c72a863e95c3025c57686172632275231ec35d0c7a1b324cfc66f25e60d323b6c76d133e27bc33b8695107e1e1c5704ae38bc21822570c97b13b11db64cf80970c2e4c645708ae31dc21db46584ae395c2185c4cf8aef26323a8465889d113ce47a4198883d109220ac3da89d31f0a061c4db4ae18c2e267c31f83cf07a648ac0de89072632025c34982eb19a62c743bc89e70d4a180c6498d3703ba2dd45708ae2963b4b3c5908187163a1a9434b860316512bbe4cf809715de502c4ea4aef8c2e267c98c8aef0cee267c30b8097245618fc34b81bd07a61a9456a8b47030e2cba577c617133e025c98c8b1e934f081c801499f934e267c5ff850508d5267e4ce86170c7e37241e083d301e226a44cf877f0ef21a8c4d5438b8716183a576c097134518fe332863f0c7218dca114ae1830e2cf213ec90704fa48aa569cc490c362c4a568c3cf0bed2b163528de681e7185c0794a9b93b6009c4ec40f381e60f3c62d498da666270230ac98d0c292a0e30c861715b129e64e18555138129d69998bb28db71b6c86b45578dd2155a469c6e711a5184e2e6861294df15347e440ef899a03ba4dac0ad17dd1c961328724926b1a24606437ba83a0dea433c30b11dd037e33580de8ef70324562410b882a042c5e446c784821864a3a441f8dba2a1a0c9c2150326219a04bc097083e2eb4906893301961bca20fc0970fa21dec20f80971d1e24d43638a7908d626d23fac8db0fe91b1e3639318926b025c3bd8e8f1dc224d453c8a83196e2a0249ac77b012e3b8420f8e8f0d8e24d40de922a926b2b4433b8934936b4ccc5378cb714d924d634b922b0d4a06f456946c798b21b1c576484fa4561a5c0de86a315b9107e04b87d10ef63bb404b8e8f083e29e454f8cb7152d107e7768935083e19dc5d28aef259e2e5430d8788883f3bb449a841f1dda1a5c60a884e883f3bb420f893595c22d9c5938b3b0c3632da3bdc0970ef63a52427c6a515f5107e5ea8695052e20fc3c38f6f1391025e04b841f14ea29044da86172631157630b8a40883f025c532425b8aaa213a0c3c21527be3a14717801d0efe4d8c32e8e53270d025e04b8a750aba1a4c6358bad040e096c62282ef1536061c49a841f171e185c70289a6926b3a6c7244187a3d2211c404883f0f36061c20f8a591416294449a92d69537083c54d4c45910e056c89180c712e12a6e1a08e3f1fa6448c622425b8aba025c53a825b15363a6420f8b8f920e3a742354a9b84b62a6c8f4883f0f0e185c4d3861714ea15749a6898712f60b8c5c74e499c9238169a68a0284b72a6c04b91e9107e1e6c776890714ea157463582071c0a0b8c12d4e0598d6081c0ad8987064a4b5c54f425b94160c5c12d4a9b8aba0a2c094484f8c2e3b4204bca750aba31ac5d68511012e3a5c74f8dcd0ce6251c75b80f7109e38140df8a9a9d6f2f3c9a68ab29d3f3a5c2ae8a751b9a3a6e30b8e99a6322ffc4834e978aba29d46358bad0a22025c6e68187a8ea3764505409785161ba4349820f1d2e0bbc1a08e3f1fa6025c0b281871286007499d8e2b028e30e42bc86510a813a5e4438181128612bc4994e5587a62de253aca7513cd065617181949b9b19bc6e64dc3815e370c1ce4a758aba29d44f04ab59caa2e4253fc32516ed29d653f8ee114e929fe19082d3186229d67a789d8930f2eb4635828b0dce056c4438e41018e25c4a0485f323f115764c3855d14ea2074999931914fd29d64f3855d930e2ad474c855d1eaa3a7c4e086171d3515762ae8f550cde3a5c53a934d22564dd274bcf551336185c7aa8e969d33261c74c8ebf23d23adc41f4ebf930e2ad474c89d923d220fc409899d1fba3a9e28c89d69d332b6430b8e9714d52ad655a898696eb2da41e98b74956b2ad474c8f551d2e185c4e04e999d4247a441f86a11d8226da4c3ca6513923a9c8f4883f0d4219944c385051d313af699989e69d6f1a847708ec09d6750eca704ab597fe2ad2758d33316f13aae70d840b20c53aa61e985de9d4f307c4c389069d43502c6184e9f88d62ad274ec90726323d0274dc90726323b8274cceed10453a5e98c89b69ccb3f2c4294c598c322bb430b897b15b130f661e8c5894f3399453c4e958d2614343044e718c2e186c4e446418aaa0f343204b118d462c42320c6650c8220fc34a86371ce119063f586409d27030c8b342638cb6098a2e4c4f50b7d10062e480350cbe10042814bdd86820b7a5ebcbdd059e2f5a748d41f166904fe33b8697120e04fa60ac695107e) (ReplayFast.packedGroup 6 0x16ee70a8695107e273c9998ec10d462e0228fd1e9107e06043508693030e160c2f18ec1120e0bac0e5851f084e04141208f590baa3cba2c1c6030b05155e0c384b50dca157c0c089910b8e4b6431a90a503a645042df84fb89f213ec2ff4433887644dc42684118b9a4e4a1f0cc0f1d150a262ab89e683030a243378181030e158479942898302061c4528187241a0a2c1f08215061a184c144809316ca12ac49943e1830e190419086e70d522f8c2088ea513fa19dc3bc841106f71a5441f8667142229344fe844714ad077e79c81de84fb10ec2dd83c11c3e175a0c0c18104fa061c793869308660dec32b86550d0e183c39d821d003e00bc1f08608886710442c68e811c2509f60c3818104fa1a241bd427d8822279a0c0c4110866060413e84111d1e155e99989ce84fb303c747869b107e09f457386a71d8106062ab8187286210440c089cf030e50c40c084110e8620fc34c89fc8aaf061ca1884110302279a219c4110866155a2c6d33315e1160646986f28aaf160466785571d4a19dc33393330d2a2be44dd89c3138a20fc22387788aaf061c2ab858d149a27f4609813e8b0326dc4e989d113b6277c30c86a518c5060625a8581075a06041c188288b031cfc25a855f075a1b6c2c088d3050e0312219c187082210cc3908619244e273a390c5e3047248aa0efc6671046438c0ef81c115f1155e30c858d139d10ce25a85572862157c46983ad017a10cc48f463da2f65162187c43b01da1f3c32d830e8b53281c7d58a048abb3c5c4d644118dce15740c388430b8e4b649a188d30c064e4c0e985a906420a2c8ca8933065612646dc92c5235219345d685ff03660fcc2088e13112d104658191e9108a1f2c390863d08220f4459a4843830e1b9c2d483210d520a2c2ae91e9107e1e6c3c38843112e384c4bd81b318d604a410383171341225e14586e713e62ad44fa4843830e1b9c19086a906560a2c3908843156a2dc48f4883f0fd63eac14586e7156a2d5c258893290872dfc545930b166e08543b6c37717391c865928ab516451aa645d864f272516a62ae91e9107e1a840c386670b52208c35482391ea11aa68f4883f10263ce4607864ba7263c9c6ff85ba8abb061c2ae8641896a24ca2aec1870dd2157c8f4883f10261a8433385a9104612d42ae85c725b2190485288d3043a007c04a8473078208e42ef4583896a44dc21386088abb16a42c182391eaa1572320c6e9063a0cac9c985e28c7b47a441f879b16e60c5a2f1ca7519dd16a630c8583937226dc2bcc2391c25061e2bc8187004a06cc70989ee8af3061c4ec455d9cf6278a2a7c4f300a64a540804187830e0b2e01281b32789061e0c389e713a219dc30b82cb004a06cc15d854f1dc21a5a2a7c66f004a06cc73d922b13c6327c65842cb9536489c4ef4187804a06cc30b91e9107e204c2ef83cf0d7a3d448718aed13ae14647704025804a061c51d429f8db218d20c3c29f004a0b2c7768187120e29942ae8a5109bb1a8c79f42cb8a0a0a7e14f81870596009452386410a2a39f2165c511053d061e0c384dd1ce2002404b802513c21a6c41f88490f361ed42a78a0b052e14ec532839b06ba236c19282cb0715153e15085548a77376c71991fc89bb061c0128e71001227dc34d883f10921e6c3da934b141608544778554853f009460f829e88d715e432e9362853f27844a78ea3148d061e04b8025143904960048322821704948f44025853e042c01281868217009426e829f0216153c98c853b0d4a11ac79f453b9cc614ec31f8ca71b91153e5998ee11085042e085802509ba0a7c2a7876c8abb22642c38f531c1a37022a7c097142a28e4520868b0f2e0c94a3c850b128d14ee6808f3f0d462f4226ec505053d061e0c38582853f00943b6829f14821a2c32584dd1c7a00942ae829f004a1db404b8619142a290450189d90d160a5c3cb869b1b9e0c9441f81bf03720ae43cd91cd25ad0a7e26e8e3d053d1376012876d012e153c6188c23266629e429d84dd184e28d446285a88a770a842bc44dda3d220f433986a90cca280c51a82971bb214ec26e86f68a9f00943b6829f0a9e0a842bc8583931a27622bcc2f727be4e1c89981290ef600740b5814725b64d8c2bc843d178d153e2a7855d9086280a2a7c54f0aba15ee372868b0b06507431e454fa44e207214fc0250eda19cc4838619053e0a842a74555a26639d4094454f812e28544e0913302520c94766429f920e042e30c8025012e47a442487b5107e1e1c50a8a0313b247f46ed934d2472478a012c10b0eda0094105c3571f7500963b6810b0542185c105854f053e1554999857b004a0a840c389c513961a3c2e38ba88af74ccc2a983cf030e271c28c89be8aab185c4f38ee1196247a441f88130aaa00942eb89e30b821a3c5d44555879e3a9a14fcea117fd082e085820b053e185c0c3863f07823724078877f2666241c5888f3e853f185c746420b95da185c48393190c7e0f4c55e410b8c2e1db4085931904160a7c2a78bff08d61a2c4d5866f0996232c2f1429f8c2e042c98c863f07a626a4421863f07823724078877f26323cfc3518a9c8417042c30b8ae11ea206e498c899f043e0a7c2aa820b134215ec30b931913421a6c41f88130bae4ebc29dc53b1bb515ee1e085051dce343c61a8dd88417309c50288ad1162)))) (q (q (ReplayFast.packedGroup 6 0x4d0c1898bdc913329f444c92d11e8a2b9244ccacd25a22c6244bc16f12c9220e0c68f1e90cf0a541988dec89c33d9413d91ec81f3154407b80f90f0e1fac270485b866a2392270c2b10c921382427c32d05b225a46ed9333105a217437f815704be246a426c31d042a0a2c6358b9d034e4d8a422c6670cd62d62421cb5f23c62f322d2c5a5214d20a6876938e904b0c7c10a8e208f9f27ec53381dd13651f2e06b8f148f731a842bf8cca81d7198488880eb15d11df6030807d08fe47123bdc5fd02ee1de66468a85169a06ec57f4439a85a10e2237c46f14e51db627f885a8ec72c2456947378c8e269c39b47498cd239fa1b0c0af015a0d8239dc83f0fee18f2390c4770886496237dc4090e911b6e6288ba506622fe2361c4590d751aa600e8dd68d3302bc97b465792ea21da31fceab20c117fe89686b12821178e84284852115134e26983bf0a06124c2c9459b9286093a189d409206e0c4a16dc69101760b6a05ac59b016a07ca2ebcc1d0a39174e2ad8c9a8b371a442cd45cd8ab610ec26a45bf80ae00d22ddc66717d111be0df81bd15ad076623789c6833f07640cf45a98d0a19b45e982d68a3f147c4ab81bf12b9166e15282dc8b1b05a47c0938e827b0a841a0813c8b07076c266457987a22d822abc6190aad15be15091328aaf07046f34555a0da41bc2068da48a770a841ab91328a3f07044ac42b383820aca237c5511385111e21a8bca8567199c159443985422aba208c7b910a90fee1af8bec805b006c01683ed21790f8636c86350f2e1b340b78bec86f710e401a42b38eaa0acc6f3430598ca2cb2156c0331b3d09f60e580968443186472341938dce0c8435441878cce18640e090f6830310d43084129863e085409482f70c2601fc049897d151a2f9c3bd4137830e1a4c1108137283a1b640c0831f042a064c8ca861106b60d6421a8e5c8303061c0c081370442209409fc6d900120e6c617818908ce0d8209bc221030209f418282ad026e46545dc8695107a43bc5bb8325027e0dec37f8273025206cc70989f313fa0af44fc437b844209f41828181055a04dc09f8b77064a46545dc8695107e1e1c1bd8b9f12f62a9a1bdc85d0ad2286209fc18116ee0c948ca8bb90d2a20fc3c3813f0dfe09cc09481b31c2627d209fcb9912f62a8a09bc181044209f418282ad027e0dec52f8a23030204dca3c850b12a90dee0c0821f06f60f8409b885d28f215a4285894a87c347a441e90ef030204dc50c90c913d50dee8f488490f6a20fc3c38181132a3f7c42e882d055e12240df8a1b06e20dcc12c8157264609fc6ed877d1216242440542ad91fa1a5441e884921de0dec47e8695107a43bc4ef851f13cd04fe182818104fa08840c3813f063e08548ca94410c262ee434a883d109243bc3da83e1055a27f47098a2303660bfe17b8555012625f2156c18117721a5418f821f07f60ab441e90ef05fe290c7a689f085ff20f4877883f0fee1e1c17f8569098629bc32e863c85ff27cc45988b514a61b0c4bd88830c420bfa156cea5120e1a8434a883f1d4a27d45278a5b148a384c2e184c30baa0ab21fdca19143615a453f885c87c306041bdc9e70f6a085418f89d506f627447a689dc86f72c947f182730ed904fe13e83051d4a08841f083fb13fa19dc1bd813e87f700240c08ea50d26241c1fd846f026e51e42238de10a2a1042223d1e910921ed442e859906e50fee0c08a19143615a41fd43e193ce0c1413e88fd03021a5441f883d21de2f8c1f0851f0cce2dec5b88b25088e2ce228fc13713a243244ee4411960647a441f87eb082247a44238809107e1fac7528907001211bc2cd8b9113e616a437d8c7c88df47a442487b5107e1fac3c38fdf055e1d8c0d9853b17ad10460c08a191f562e44600430584fa061c11080918876156c05984d129021e9c9c0816d060a11bc048856f15490c162b78bec851337dc441427d830e088474a8235896a1b9496c8635014208d416a4221830e0604349827d0db208841958323161a51344338dc084431a6c0c0818704fa1d7c110860305121b64258863510921ed418285d315d629c4709430590921ed40c0818704fa1d7c110860305121b6425886350ba62b52144d33316520c12110c411030e09f43af80b704421a6c41f87eb051215e44dc428995b63eac56e42219d4a186411082888823489c13e43058c321a542f19333107e3b0442786a315150a2630c86950bc64ccc41f8ec10c7e1a8c1e88b6e84fb0a240c384110302147c1828695107e09f42ab81810b19155e2b080b30996141c9c093930aca173442e897701561c0213ec6a10ac2204c30c8f551d823ce405984cb04fa1c04929939307ca050c46344118a3e0c140c384110962155c2dd91370782273c30c8eb1182618fa2abc4110302147c18281870aae160c2c6c9b9137a271c4e283311b45160e258855b08764d0c23780bd015e032434982eb039607dc720899a8823147c1828695107e10444e786191d6228cc609945c8823147c1828695107e1fac2ab8411138626fc7d589c48823061c2ad843b0b0644dc237805108220fb22c1c181030e10ec31686a927261844191865b0612494a2abc6a10c323d541f0451f8ce619dc2c688fc860b147c28c851f030e0604372832b06461b94195899125b20c146e0451f830e1a4c2ab85830a3e) (ReplayFast.packedGroup 6 0x43a253c0d521121bec189c7e5238231ca118d079208e08c490388bc81df0ec421385ab00ae3ab43ff80b706260fac1bc901101dd056605480b1000202bc01490850772127480c896f1dae03548448441088a113c8439083076205648ec88e704610566220800107723b5c06a9089088a421c227908307620d047fb80a9016202bc0149085093a40644b7907908f201847d6815911c6423224ece2701aa0b9c84443b981aa422401490851c4e031c80c82e78c563eb2014c4f9000302c469a800100524214074c42109fa13dc1dc4029815a02bc05880d52112422c2cc901912863b5c7138039019a41e405c8029210e03a4220844f210642341d8825905ce48fc4738e4085cf4224227908320f2087c1148223208e41dc02b921681d302b405780b101aa42242cc901912863b5c03b8e2700b6033483c847b0172423412c8c5d11b215b495a87e6805303548448599203202b405780b112863b5c23d83a901aa422422280b90f8500068458001210a03a476b908d05ce41e4066901900c202e406a9089093a214c3f287e1094e1ff43108028894f02e48e08536893b406403b80d5211202e4a4e42e780ee018406a908908f602e412c84e30fc2202c121c1611f5903a6000908501d2422a118ce271c82335482340e981aa422423d80b9094e031c80c806101aa422423d80b90fca1f848e080e90e363132074c0c90205000684580e90001040e053907881d30354844847b017203a43f291d9014e41e406480cd05ce3b5a053c2592119000606a9089211611ec0538ed7018e03a4713901901aa422405c87c700b61f943f091d9189a000403740e9817203542539088814f0354844908b08f602e403b8fad00ba058440580a70fc214942508441088a16f484340b98206035484480b11a6a08c4845849d2106106c1d780b90bc2090c2fa8fad02c212cc83c80cd20321f1c2cc83891e7a13c40748d8e89670174845908d015a02bc054827309663b5c02880c712fa02ec80c8577072e42043b789150e4912ce06a9089211a0964845847d00ee320ca44449d81aa422420bc40f1c4d08c627c81039b2a03568468e2701963b5c01c80cf0206105ca2980d50f8e01ba06ac417210a121c06a908b01a241e412c8e2700b6032c76b8077019e40643838231101605447fb441781aa0fa627c908a81ab034483c82591c4e016c0658ed7007201dc06790190912055c90a880b23921d2c1f48c8101aa3cf494d827b02f10356067901902ae032c76b80771c4e1224068907904b2040c841805b11c64764173945307d20d840548d3500a63eb427b84fd10e2444406a8035076e421c99f821f22d10fa606787c685cf389c3e3928684631c1c068907904b2389c02d80cb1dae01dc067901905ce08c440542e781a2032c76b82e70e12472405880a91a6a121c2419085210e0edca4384410966374c1f891211e7a13fc2f880e915590b9e173870886c301dc713805b242a0b9e8e4907924fa411a081c0cf2032040c118c1531f59040e1189085090e034483c82591c4e016c0658ed7007201dc06792152392040c3e38c808207108c0658ed701a202a4720805705ce00c48b483e9043e182494d8f3d096e142428b810285cf0fac3ff84411ba63cf2118c0d120f2096471380cb1dae00e403b80cf203202c40548d35082e0ebc89084f909ee422c7d687c70912055c64088711c82035488885be840b1b5c3408e6725e21b3a101c36112c907c675787cc83b351443e6415584e61e6417c410d8d0a3fba071c54901c6187409b940d1b42080c6078ab901c6187409b940d184225ec3c588170f9a180452440e38c3a15240718da1281a303ca058ab881c7303c101810d03e2292471e8441157209ec0dd861d0b861f34118881b0f1e3dbc15a829b04f61ed43b48f8523fe0814091815501c6154424e410d83e20434190831d181e504c55c829703b229247b7878b102e1f3430e41f183e20434190831d181e1874a0981d91c7a3a9435581c123c61e2c40b8e790bb107c60f88203801207620f8cab9043e0db4191861d0a72154460786ab263250340dd827b0d1e1d0c3b287af040a080c1b881d5064a1f5c173894d00d607c229ccc0f0376087c5228c0f06da1aac30e81cb2632292c28b8605031a37c431d806b02ee380a274c03124d21dfc21f44e58afa289a22ccc430c21083e107824a887b1fc427244378cd6507a1a0c53d24250cf62478b8a862713a41f6419580f64be20a0ce3f2756086410d82a1212a4e7c1a0831d06da1b9c3e881cb114a10f421b833d051e247c0408141032a116404b832b0e7e3a9411c810503960adc29c83131e6215fc36389068a73110469690151f523cdc35d91ad08c23b4a22cc6e7087a4eac10c8e3f063a0d04452833d051e02040ca82a10fa210dc305939f0396086c103813d06da226422c8313111a04142cb8f3688b309cc3738d1d20be347c35d85490a720e3c3d482d508b222b23d4d0390b7a4e3a19ec6e7075a26641ce431385ea0adc19e8312886f425418e831506f2247c21b433d84ca122491e86bf20790c4e13282f5056e34ac35d85391f4e057c19e87a90f560c4c243847d20e641d422c85bc8627099415086250bc20c4c16f443d914a38fc0608491092610f441448ada01a41ac8348599170a2c540c38c6e914b0c749d5821b0542)) (q (ReplayFast.packedGroup 6 0x422c9ea81598e2e1ccc064c0391e7a00ac064413980022b7a095c42700723cf4015812b00e613e48458fad02c2244c88e870d250e389a095c12b2112122c22b805510064062095ce270256421423c80391e7a01041d8802b00de1c1c38887bf0fd20fe40098fad0056446c88e8479253a22147fb908b24a20d02095c4991b2901ce27c908b080e1244000812b0b7a14940399089097e14141f3407380723cf4015800108f63eb4561849f022601ca095c44108be3b5c7d6811380723cf401581610271043e713802b21064c0c844848b01df10a440140559c4e01543868751091600040778429097d03be01585950b4e05ec0ab908a80ab00e479e803b005604ec03794530762239c02a40d980723cf4220845b1ba63b5a064d1e11f5902e6887923b0e4100e601c85110ae101563188e408073015428a80390209015602a80391b7d015602a9083007200ac88490191c4e3eb401f80c900de02e438391a5194a0adc06ac1371461032601c910920323eb40a98055210634d420b94532112123427c863101d2422c846907901ce122412c85b107920d8476b40b9807e00ac000806f0e0e1c2438887bf234a1eec3f4811300260f6422080b921124b1c80b90850bc64b9a05cc0ef10a6422a053c295182e50e202ac0550072363a039d34f1dad015601c86a8808b31cc022844f082100e62838039211201cc284850b00a901ce2858039211213c4841841709b600ac4c28e27007e443c3838709234a1eec42a83d7210a004c05b84f91316422c2b691d71f590156278908301e200ac225844d1c4e103c4b18dc9131100e60158001007213c402a8507258e12fc80b908b18d2514c2858c651305015601c80010916141c25f40398ac2110426d802b000234d42788e27210600fc285803900aa4214a2988550f7a1c44037405589d61074246818b1b5206340b38f2702b6160c890931725824b6201cd0831c4e00ac69a90190072514c24692c50c62423483c825909f203a4004908b091201547fb90e51f5901560f68307072e0c8a01cc03f005601bc3838709234a1eec1eb801302263eb2015c0391dae389c02d8077005642243e09019023600042dc818b2502053c0b3908100aa101c20e8423210a178c84183a507f247048e2807184ca423202ace270f824064000811b005642242dc818b1f5a047c79e8167031a36a401c8ed71a6a3ebc220815b02560e34478907900aa20d445e8223208e4f8483b40558f824064000811b005642242dc818b02ce420469a818d1c4e3eb408f8f3d02560e3483c82572502422c0a780391dae016c03b8713101612248464039805642243e09019023600043968e2700b600ac8448c6121061f0480c811b029e05940b481671fee422c8408fad00f2047c79e931f077641e4220845b04ae421c1d384810e3e10c2015c02b1f5a046c713811f0ae23cf2015c7c12032000408d818b1f5a059c0c6802b1c4e047c79e815b23bd00ae7d6802b2106389c08f8f3d09e233da015c4171dae08c422784a30fc64724825400180aa1f1c0158ed71c4e032483c810f2116015480c80d5211202e401c9077000208ec720807311c21c4201cc05b00f6094ca4e400180563b5c713805b019241e4087908b00aa40640ab80d52112166423d80010cba196432f80af1a6a06bc10e831106163fdc840807906de4642015c10f2116015480c80d52112166423d80b9005612843f191c9011600e4713402b81aa422422790830056035484480b108821114a49908680ab043c8458001016202b40578943019a3b5c83c80551e7a01c43a280a7043e088c0ac90771fee05740d7821d01b24aba053c0710e2e02b405780b112863b5c71380390056035484493270c52023484190870882524a038c0551e7a02b405780b112863b5c71380b923b24a1c08f8fac80ab00ac087908b00020ef47fb815d00aa01c40d281ce80e302b405780b112863b5c03b8e270072033483c80d52112043c845847b0172390405391ee80ab033483c80ad015e02c44a18ed71c4e02e406a908900a601547209047210601c41149207264d00ae29280d52112043c845847b01720b9c76b8077077240640668e2720f2016c01c82431f5a09d49618ff702b21274044908100561c4a13ac03900b601dc3a2919d23b21c6493a807104ea022224ec1ed0001090e087824321150ee6087908b02ae0354844859902e20ee43e3817a8773043c84580d5211202e473242e781aa4224087908b018e40642cc80b91f5a1f1c31387530fd2138c84641598002197432c865f015e34d410f822302b1043e06a9089021e420c1738e27221e1c1c3df8c73062713e484242e7821e420c06a908909f2421405880ad015e1f1c4a18ed7089e129a087c0d52112043c118c47d211905661889076821f000406a9089021e13e48428fad0462389c88d911d02b108c608d80011c4e047c79e80e722e1056694e81ed1fed043e84080a9016202bc0ac901912de41e412b810f1dae389c01c805b00ee000405c84f9210a3eb40af800f0e4e47bc08f87c91c823cf48de81a501ce2ba484341599c4e03540779088821f035484480c71c4e4064077c4f905ce4212014c313094100061dc8ed701aa42240149085000202e405880ad015e02a469a849d203216ac4b781590462129c841842701de421c05b85930a4a) (q (ReplayFast.packedGroup 6 0xdf401d43818cda51942d9888686fb25d43db839886df03142f386ce83f7201c0fd820103fe3caa1b0c20120c50d0649d8e231379081643b826b0409076e0ed840486271a7c72043118d5a38d43c793a08613478c50443078bf21cba176c15709125232173c5c30aad0aa62e1897b037e50f213ccfa510dd076613d81bd03b107c60f88f8484eb06fc15a8391087a1e32131c66b05a21e24356827303661e8484c8246848726a407b899c847f00a48f140458812011211bd41d0b0108c60b3858c832b19540ca422180c62462005c0cb0015038606780e0843b153498940e781ce16c2107c68d080107b63338746838b00f466841958c9e098a0bcc67706621bfa0b6c2a71739051e3a6814682cb04bc7e9415d86a615ba0accc6500121b643cb8c2f08ce25441f041438f2e39d41f041398d2e3b840318f38825744dc065889282270c7c142820e821f505445b41038d3e3d7a077c1bf04f61d0c69240d98c46275202ac89309961dfc02a92528193157c9b440bd828204da05cce372146080482840b3a15e419c1008e5a8163186c3aa40a3a09a47e204cc1b30049018e04c80630db21344380409980c61b7c04c83e3008e182204cc75d00c618b418786e50ab61b6405986b3087630ac05e80b124fe050c04c80a30069026603186d90dca156c359830f0d5e10ec615862d017a02c493f814309a202bc36f8033075e0f741da8609197610e475a406380c60e02047d2cf150229b40e08a9681070bb45678b1b03762e32014c51f0051018e21d855b00c61aec18487a680c7156c32885470a82020c0318eda810719442ad85410a8e020c031c4b1095612dc031864f0cda13ec30440838ca24d440a1830f0ab619b404180bd011e4d0c10d8035047e1822039c4c30e7501560268df480930d7436c863507f6523a01dc1dd000100e62af86e08057170c110402992be259c0dd895a801f3cbc7a582011b8d000600084071c4e00ec00790870056107420c90892106443c38887e903890006713800f210e01f401c8f3d00560004841802921161204024840f21123eb406b8072809300a484580391e7a389c01591a3019100a627c803a800300e479e8e2700b600ec0149019001e421c03e802b000242342418049211213e48458fad0192035c0b087310e663dec90081952392094412c908120ee41e41c18291043e08dc3148ed6809300ec000804901324b1a024c4411f5a00049c18ed7001e421c846848300524064089908b0b5e02e201dd085001e421c01c8f3d0056389c01d8165009200e479e80551f5a035c0079087210a0ea423f8029203200ac2038d950b7202e484588850e821cc205cc0391e7a035c0149019001e421c03e802b000234d4070846301b2462c872815f1fee42041be8920809300e479e8e27001e421c842847f00560124841405580723cf40079087210a11fc01580552106389c024d45300923bec97340559f5a0154844844101724212070c5af202d02e601c8f3d01ae003c843847f0052406403e802b0002108c2dc9017211601ce0b080d923150156220800f210e00a480c844508863b5c55f9082805300a402d8e26805300a402a90890b32003c843848102ae01f4015919300aa01cc76b80b92106423412c825f20f2038483b40b980aa00a48448599001e421c01580b91c4d0366318810280ab00a40ab80391e7a00ac7d68db10e6644743a7870d01b205e47138055027503660148fad00723cf406b800f210e12040ab807d0056462a02ac27900a901c637c870680ab18c483c4029a11613e40148d950052422c27c94532116123c02a85a7000212fc220800f210e13e484283a908fe00e479e84651dae0afc6e94029a11613e4842800f210e00e40148f3c80ab13e4842800f210e00e479e8407005346f40ac8fac801f003c01483e8801f003c76b80ef203200e479e80730256420c024802b00aa11047139453260100a6077901902ae003c76b80391e7a01cc245802b000210740648fad0e620e248e4859501b212fa007c10f08b642240779019001e422c2cc847b088204e4941400f862603bc80c810f08b64224220812b2106003c7fb807902a205b4014815d010a000412880c502de01c4840416d881211e4030871c801f00a40ae810f08b642240959083081211e40779019010a00ac000816d018a09447d68153001d00a6087845b211204ac841840908f203bc80c844121161664014415d821e116c84480ef203200ac249908b02ba055c2cc817a82b3447c6d8410f821e05620aec1390e95043e07790190256420c01c8f3d0056000402a841d0b7a4b1c3bf85110c2a51d2077c10f1dae0564245845b01dd0566844812b210600ac09c8707221e389a09cc12b21061efc8d28c7302ba4212087ce2700723cf40959083009200ac09c945326021104087413980e600e479e812b2106012458784f90882422c0ac808a825704e40958ed6834b0074154938701290596923806e8133389c0b290470056000431884b520f239048468259251e1c3c3c186fd04fe3b5c10f809882cb016c21285950056015c31884af096a41e41f58973211a09641d890851102121c6c088030b4e406484581572325057627c80c9211501ce84480391e7a01040158e272606420c0399301088a04ac8434073a11200ac71393032106365403984f9210e) (ReplayFast.packedGroup 6 0x1e6c707400b812a232403b807b112a0274458889b0016223c0dd822b022a1ddc321913d056a03dc43c852101c6061c45f400b8016228404a889504f6223a04ec5091191025646485091136232404e88b511620254076409d9136035404e88c9119a227c36b831f25e6002c450809d119a489c45c88c90dae1a0445880f901d5035644d886d0f3a44f445f94e7111d027600588a1013a0c3c45588bf01aa232403e919511861f7c30388a6813b035444f809d0f361ebc196915301d721e428b88c881ab232428788b8813b002c03c807b113e0bf4450409b835e416a00dc2671c89002e005850f1191002e00588c90a2e22d400d889b00fa01e49ac87f90fda3e6c43c409581ee21fa005c0d51192002c07640598a2e24f2005c00b0036136c0718e690ab622e4289807d00ee226c45388ab01ee127c1e684e71f1e114a00dc5091161002e30380eb0dc619b434f86010d3a230c4c0800b0876006c4699393012a196c00e85cc803701f403b807b1dca21cc77b8edc801701e403b800b0036016404d8eb90cb614fc306409ba5820a1c822405980ee01ec771401b892a1bb400d809a801701e403b807b00163b8c7188ff8801721cc00580bf06964014960400b90e601e403b809d1fe6016480281450c1a4b0475c800b2149027603c8077256644e426c801f028a027475c40eb8642174c34f888702b609340b380eb175a145c62240eb80f201dc3a6823b028a3ae206ac8c9113603ac08080d5113d040643682970f3a44f47b7888e81d71b7444a83210fa24bcc44e88b101d603b628b887881d7035444f8deb229621b206ac34710e9034e0bb939a81a31a4c003408d842a184203fc9df263229da033c6d918ca236c1cd8c2f0da22054101405180ce014475e406780fe019c987809680cf01fc8f4883f1026019c30c864b00fe3d548f4883f00ce186410f8f2703bd01fe03f86191eaa27541fb89de80ff19cc35086191eaa04e2033c0e300a218649998e8c80a34ccc0228619043e0144033922b036608840124067843e15240718ee10cde018c191818880a33ce426e89dc808b1f4409b401ba2ee0e5a00ac3491705001e00385050035001e00682eb000e0034282850b077d001e0038051027e141c0068d05008a14140338a2d16b6005409b861718bd019e2838f030a0a021400481011812084c12783b700a61d3401a404580a23b0c0038507001a087c81880452066111400a807f205e019c816850b104d01fe69f83af1e01011600380090cde13bc9624015945a04dc60c400780120034283813f0a0a142c178818d077e3c7c0288ec3000e40bc03f9031075211fc020821f0cde136c022902d09da00548198445057e023200ac2f1031a3ebc34c863306d25324125902b042a0052022cec3089201148198faf0d320da481586db026e28fa03fc00d0a0a142c1df818d05e20144003902f1d86141c26d807f01a200c4934845d205a011481940d1801a141c09f850500fe142c1df818d05e20144003902f1d86136c068902d008a40cc7d78699104a302458240d1a926440406180c1104a3dac582407f8856141428583bf05e206342ac877f01a60f0495d8ae9004a53245188ef1132e263c30b8392800f1414285818d027e141c00684c9043e19bc27e84f9000e12442de83f109d237042e3877f082a4aec0758e850555001e7c6903502c23c7c06b8ec300ee40c42408007258e03447f590232056532412b918a800f40c47c6903502c23c7c06b805d1d8601040039033026a1114128808d0e2e1ccc489811900fe1e944bc407f86720cbc5fe40079e3e40cc81a8ec31fe2001c8184051827e141c006805101e20eec1fa807f0a1613c428283bf1a7e28b409b83dc80ff003403f4051801a014403fc50b05e10146282813f0a0e0034285818d00a20efc03f80d5145901fe69f8c0901964b1a028c18d00fe49a495d8c6100a24d3c1c280351fd60ed41d794c9128a3a1c076801487bb25145f98c3b18662e8c4338b5c827f19bc006837b021e04fa1dfc3d7026e30fa087c66f001a0dec08785090a0e002436e841f06564bcc21f881886f70024337837b0ac206221bdd1950a0e24d440a424d8516175c4434213a436093a0d3c1cf034e084a122ced9039d083e2aa8da5081e36ba080cd3f18121a6441d401b8a160632006c50b07ba0a94006801b020105a6042837a80370034029804d0012093c337862f09de1aea006c3dd054a0a8c150865d0d2200240b4801b17561dfc9798edf001a382a00dc01b07ba19742648169059216f4306401b82d2132416483dd00361974010860d2426547200dc3dd054205a400d82a50546197434880090ab22eac5e2877f1ba23b7c0068951049d05a61ee82a3054a05a44bf85070a1220620b4c3dd05460a9400483e9049a00d428384cd0a0a1974264866f0efe13cc28586b10a1205a4107860882d300945188009054a0a8c12680350cba13e4012869102d21b3c98d860882d30efc24984d30b4a05a4122895287d30f7415181ce87c70abc4f043dd8a12141c6e0860887b3165c78f43d79c0e254a184c30913bd02b637a8951053d02a605680af01520a3c256829e879300a4a3a8241037a090a1deccc90d750ee60d084bc876339bc84b81ff21710e9e7598e4c874b0fb4028824e873324fc4f880f713a10e460718de68713))))) (q (q (q (ReplayFast.packedGroup 6 0x1a1c36e8a8704cf1b7436788d313d1098e2c386891bbd097601281b31de90956196800904c504560b0811484a31b0c31a40498c620122126cb2b03ba2a4a11fc28d272108ee8f18a1082cb05940ad422f8a160bbc2ff416582ca0bba052c1c1014908b62c8850284570a545f54225927a08fc4a0422380c60102110c69b107e19947368822841b0cfc1cf80fa840722bc1509369063e15243b98617144a085445d884b1df22092005c00b25f5079e00592c883cb002c8c941df8016213a0e2c00b0389071e00583fc836f002c39241af801609520d4c00b1c21068e005948c833b002c640418780164b520bdc00b0de105560058870828b002c5e041398016522209ac00b12610456005918a8217002c377410180161c9a07fc00b24e903f6005880a81f7002c8f340f98016131a07ac00b10ad03b6a64813112a503ae4eb80eb037e2692075c505023602dc0758b5f16a6222c5a884b509ca042c2198b5481d7046c07591e9107e139446f40eb816e309407b8db481d32b5c4218fb515e9036e1a08051187d03564ef92d314110346443828b12e224cc25885d681631404054c3cf0af1029630c873881330c6c43d407198ca01c203bc69f155501c6340895107c2254436b86810cda02bc1b7887704de0024739824a808b1a7c1c04023a83a02a4379401394ae004c514860714a9004e009804514a1004e0118013016e01c45be807117be0264803407180e22fd430b86d3177601dc60286030d2e19d4603407180e22cdc1658bd080e31a940388297026e1a2c1ae941d0f2e0e2c1928bbf040e055414f40778d4a01c41408695107e1e1c04c91e280e32d8c30b8071050232c434b407196c6185c7a086970c060672009c023016e004c47a8b49166e180c0388b7f0d160d748b188490f6a050a009c07717be180c5f086750026006a03bc29714a226ac30181bf0b3e294a038c137175e180c63386711581008e05b86930c06082c649813705d6008a020c1cb0049008e5d78c6700762b0200dc695107e1e1c8f18a06802706fc54e401182460044075815702761c343a8817b072a0104907836d043e05c441b825104ee01c40744011803604ec38491c925d6055c386875102f6374c2a983950082483c00880eb0b321654220872b0e0e469402d8475090236c462a80ff014a101c7e18e391fd90046005801b01d6055c09d870d0ea205ec38491c91ba6154c97587570e561c1c3ea83950082483c8ec802301f603fc009801101ae037406d866900ee1d246f787031042071c05880d104ee3204242856b01aa0b14160867d03cd03563ea81e501a902c60ab920f0faa1dac02d933121ee35ec242856b01620c9c8c080d581aa17bc31c85ea81ab171479f867f0e0902c612e820c8047055c09d870d0ea205ec2cc801b01d61c248e48dd30aa64bac39587bb0e0e1e8c1ca8041241e0db48ec805b0cd602c4407913d0fba0294068807100460354112825d1af61e24725856b067d0356335818721ee06dc06a40238b32154c10f817128d6008c12880e99f8639147cc40d581aa004c07a83da81ab002c06a80fc814b002c335880f0fba02c489e8041045209dc05282af004603d414c845101ab0f1c37540a581fa03fc06d866b289e02c2038c0710275006e075815702761c343a8817b0b320104907836d072a0294998821f1abe006c6a78225039634ba00dc01b1b310296351838701d604ec38391a5072a087c0528229044636c466e8ce1034633f49d88d76814b03ac6b6815702761c343a8817b072a010490783710f621e543d787750d460e1c07585990e12472497587070ffa1f548d2836d01aa1be432186370d461a841629181045a50bc052857481ab190c31b82c30f963514672821f04d203a472280d5044a467c69440eb8016055c09d870d0ea205ec38491c91ba6154c975872b0e0e1ff4020920f23b2016c24482ed106e099406886a10d4615d2074c0d501d235247228d4a81d30b340d493b123e233d206acd531c8a35ca068c3710f6a0b4403b80fe81131c4c39480891ba64bac356878f01a2037406d886f1ede03fa068c0fd04f203ea04ec177148902562478e7680fb1234074407985e601e203dc66b0d4a0a5c46e8c570e0a1e142ea91e280f304140c683d707b101de33492de80eb15ac30f83c2801703e4076889b00161e6c43680790f0e01d447580771c96003448040778f3621b4005809d037e235203ac79b0eea01dc03d822f0139002e005877500ee01ec45f822f1129002e06a88490f6a1e1c03a82150016184c17f831f061e08540d982af05264e1c6278146801701e406a800b06da034203cc8b101d604043fb807900fa4d6445588b5061e0252080c1010eea035403b807b112a08bca2b88d082031fdc3cd80d500f201f403d892712464d64497822100c624dc17e890c81d722fc3ed80eb116103e641f80ed8d36002a06ac0f911420354005807900f6040409b80bd23d21f44076410181aa002c08091e9126d040607c88a100f201ec47b8c871d1e243207cc00b01f20354450800b23d2045408087d111fd045600580d523d222843e88936820306fc00580d523d222843e888e881f304dc06a89050cee1a5400540ed91fe321c48740d5914220fc45f80d5012903ae03e80770c2e115204ac0951135035605e800a813b23dc436890c812b) (ReplayFast.packedGroup 6 0x1afc6b083830686341c39f859904dd010e02180a101b903ae0fe800081bb2e6c33682eb0cde072c68c88990ef2023c0098fe901060cc46b040438ca6010c135826905bd010e15b80a11c8a48440e5914101ba046c2888515005603ac63b8c89190a31fc64e80430bfa054c24f9347011503ae050914101ba03ac0e582b704e619b433780ef19fe22643bc8013211e020a077c5150056072c9088e450cde08e46938cab19b6103c6528d210e6204b41f391c9198611046e940eb839608e468c40dd839619b417994951bd2341c0758028819b03340c74091992204846834039812200e433680a1039637a4a4a82f3005203740668d0701d7048467340dd8c9e41741484039814200e404880dd0072037e326865301be0dfc17040df8c9a194c16e40dd8cda072c33782ef192234640008899011e00a40fe81371576304454740b7890620da048c66d00f71454304403981425014134866f03ee07cca04801f005e00e428a810700f63224648802927ee31fc4068c8480f7143428a8269014201ec34d883f0f0e02dc210851b0aca024205bc66f0026194c35b93ab189e088c71040918cde038c1378225022204840918cbc80f70284336889912a637a468c8cc30246047c1c78cd8807319b4304402b812218040158a2e806f17841c4402b920603ac4578a2d0b8600e40d98de7016e28b430b80371452024401585d3144900de4eb8a2d0c2e00e405b802b109a0a2c19089a50366170c3338679115e01ec5e1891706ee069c14b91e3173a00dc3c58785040e205c37b8365033e03e203dc091005602dc64d884d145a158451385c30cf203ac261807b140102de01c80b7142500e64d285e1005600e45098091051631aca04831280730244516802b01d622bc4eb89a501ba1dcc00486170072289206ec9d706da024451681bf0a12145c4a2818d020a139457e8f18816f269404880dd016e0db415b85e10e5e0774000851705d10376004802a816f27b451685c30cf200ac05b80eb012228b40d988af1bce185c3a688450dbe0db44d2866d13ae28941018039065622ec5008a27145249741968297098631e2053c1bf0cf2037c0ee82950662037480f80a701de0a7206ec331052a19e42e1866727d20d14430886310ca070c0dc87870ec21e5440f87b50bd250e406e902706e60eac08e815303cd03be06e86210c3e04740aa402b934a28b40778ad701d622bc01540ef81d622bc51682e7137d03ae48189d701d628045168297134a1aac71481bf299d03ae0758549012219b436f9369137d03ae07589d7145a26943e6881b0f1e40745008091145a1f3440d878f1ede0a4c0de82b50a9239a44f68a1303e203bc46b81d9064a048c0ea810d128903ae4d28a2d0a921aac04887cd05521684408879110b62d0c7348b3081d3142428780e2812328b45188137145a28c433288af0d36210404880e9120603ac3aa8617029226fc5128183846a18220a4ca2d0c2e02dc4df8a311146275c5128a1301e62804031856f24ba36aa079c67303bd03ae5188a2d13ae502c4d240e99462024451680b70dce03ac074814901e628ca0a4c54901c619bc89240f3946202dc516809101d628ac5168a310cca1a6c42088af0eaa185c074828b0dce003407982e30c12056c443934325b2060c715897081e703a41458a31145a1b9c2728ab5134a182478685c716a24e4c5aa40e9946202dc5168091017a1a6c41f878701d103ae05e869b107e1e1c075894505c6061444380e988de03a2048c69b107e28b43a189d680334e2c048401380460064009869301e6052417589f714c228744d7867103ba138401d8a0b139225d40fa81ab2265052600c820b14161a6c42487b5107e1e1c011801900261a248f181b3118228741658024803304dc34d883f0f0e489c028801301e600644d889cb29ce14ec5064019826e004c34980f30d121e5ca0e835d00320d7c72b40198cea04dc34d88490f6a008c3cb820b053e0c94139837113460b644ff401380461a4c07992270d121af44ef86d90f2e507436683250c1205bc4f186750d2a20fc42487eb0f6a2784028813704160d745df829f04e60dc450b8ad5004e02b45a2858b086a18340a4865b080e12a400982191ef2024c0788019118d08662368edb07820b3c00940f3a44e180c05b80e304321a6c41f88130fd6087416880f307a23eac26f86450bb606cc0df8025008e26aa079d2270d3621243da943301c6008c3448a1701e60d740a18a3485a3489c34489df13b61a6c42487b5107e1e6c409943300460f441e286450c924b642ed835d0f2e082c10381b3064a009417c8143165d087652389e104321a6c41f87f70f361e1ca1985c70c0602dc16889c90a76183c9a18a0b040e10ac8f192d703660c9401286d5008e159410e8a5085a3008c50e869b10921ed441f87eb0d1224b451d82cb86ba050a10cc13713ee0aac165802328661a2433b8e130d2a06cc42480250f6a4b6410c8143026e2872165c13713c204dc34d883f0f361a2450592d9040e23ec96b42c5854e1c2a161c1b306110afe5d98cef26662e1a155c13713c10a1e0128e2d13ed0a0632a936281bf037c35382a88487090c49c427981ae055213bd1350d35044664c859c8047008c088426f8bfa0c22131cead074904464c887d104de21ec1a7868704c60442137c991283a)) (q (ReplayFast.packedGroup 6 0xee4686814f1ae214a465a40578066102c6ab803f00da1c3c3c1930f04fd014e0198d5703fe014c69d403d805619bc35a802d002200cc33680df1aaa35e42d384b70a46361408d8259090e33a48728cf9012a00f410081ff1a4234e4029c26d00ad00f667480331aaa361412c811b0022014c01e8d211b6e03d41b6887d1a15014e67480331aaa361412c811b096e0044247866f00a632cc02781cb043e09fc4948781199a47640f04053806635546c2825908821ad432986b70d5e021c744883708e2087c0af83790a7a07346b7891d029900e62208011006619b433780391aae03742d384650a4632d408d80531d12087c11488511a45014e0198d570402014c691403980661abc8f280dd096e0044336866f0d6a00b4327864d00720e6c2c782710eb500e6008848f0ca61adc01c8063062a164a01cc46508ae0044247866d0cde148c08d802b081a1aa42b280390b262fc40c880bf029e0224048866f01c600cc35b866d00a6093c0d881e9113217f4764808281230ea423f866d01de1df2044c0331ab2364c6768cfb04b2121c872403988ae19bc35486b50ca21352008c08f0cde0044328864d01ba0f9c28184572686440a008c0dd0072023c03780b7020e004404484b5012200ac0198d0308163434336866f0c1212942fc8c4a812300ac205866d0cde12d462080a11b3a055c01585950816016c0488d8d04b212240f240918cde00fc04884890902364c0eb86c51a8502460ab81af019609641298d4301223532065c1570b2a016c33680fc8143055c2ca805b006619b46ab8d5d19c6122409080cb01fe1d440508609057217840db40cb806635749cc825f1a66351c048c5f928110226047802b020e037401c80b7002201bc019864d0cda19bc32885030a46046c09680910112310434c92c70d36032c41f8787004a526407c8d5d1a66338c66384892732035c08a40f9836600fc3379499094a072c0ff821f198a337c656934901ae392c96e409180b600cc6818cd9197e05844898d130e6603e2044c039011e19b43378523025a046c328864d0a06041c05b803302ae022465e8cc719ae096424481c5026a051466182b7060e3312044c0b702ae023c336866f0a46046c083805b0066022409d870723b246944898ce301f233ca044c08f0ca219343368503020e00cc0448ce303fe18242fc8cde81131104047866d0cde148c08d86510c9a140c08380330d6a035c6d887310e6647246e98089195e11c40ff81d71959022605b808f01ba00cc336845b0112356430484810bf204549cc8d32811302dc0ab8107011e016c33681ff01124f640484089a4320ee46988d3d0902049a008c06f006619b43378d551a16004422084b50a46046c0968ce9199a36c4398911d23921c346e9928f239632cc69083b91a7100460378d0b18ea00ac326866d0cde198c328810d01c6140c29192c7023604b467480cb199a32cc0018db100224694044410d821a12246c2410d80de342c6c28ce9024216540ab80331aaa016c336825901fb03f43a580a106da427205bc08f0072041c06e8cf10066356c33680b703fe18246a085f90a3502de0378d110242054c0198d5b1b360964015866d016e360c01f840b033a36dc6c5848306da36441f881d70bc2350495f81ea816f00cc6ad82590cde0f9c22b84651b2202dc65c408f8852037201cc0dd0a3610740838d69006619b43378ce71aa205846b58259091200e408d9491011d00e602d80331aa203f438380ff223a1ad435b86af251e244c0a28d19077a00e400041079942037424c866d0cde146c1f9841d0056041c25a83e7192a233c34d87590825041e20e8c7f0cda19bc2918c910236058402e8033191e04b463d89130e66328c07cc489034503be8e08ae307fd037e6bc8d7f081a325206ec0330d5e18d2050c15702f9024604880a1191207fc68a40a1840220ca048c033191e345c0fe8d3280af00cc35b81a100ad01be336866f0b72443201ec03d192a012c6444057973a072a029c05700661adc33781cb055a073c1f784650425010e7218a98807b00fc01e8d208073014c3914033807200cc06f8042807300cc02180390bc2194c2fc806f02360374047837f012202846868d1319b2342408f826502be32fc0778407084e071c68540ef8cde00ac2b986310fe5028608d866f024604840828cbc8123046c3378c7f190a0414406408f8122339a037c033008601bc050808f1921028601981d5008609cc33680a105c63242037c653008600cc06e81d504e619b403780a105c604c48fb8d188143254c49c87670d3501be32980430066037403780a081bb0e3c1c19388814300cc021808f1a0d01be019804300de339c047c2e3051600a2037c03d007217e428d85650066010c3e882b706da194c336866f02a6045c399911d0e9e1c340be806f0b2a101c14585231132020c6d58f968067010c01c85e104e6028414781cb283a1bcc301863101ba0dfc0198239276a336c68e8d2d1a2a11f4130403380860dfc01581cb0072194c336866f03a647c42fc8329003e00cc1f6820f124a22640478083066a04dc57d8a9f03762cea06ec0390c0600ac3188043051e507437980a1039619b468c8d6b1ace226404191e9107e1e1c06e8d65081a324206ec0430142072c3368d191132025c14786f3010600e420184f91ad2) (q (ReplayFast.packedGroup 6 0x1440958111007e006c30b869b107e018c0128027011e1a4442c403f81b61a6c42487b5108e202439e82b705ea00fc9cd8b0101a62582088c0ab0335034ea3c8f9302ee034c12b81110e6a058c2b3820c825702ac34d883f00a200b4332842d104648ac1e081b30d46006c06d818d004a224c09591790efe090466040ab807e1414111802d034e0afc30c89c312763a8c4db40558b06141c26580ab00a906be1e785190055069e15f8220805b1444016850b00a2270a016c4db0cca1a6c41f802d004a06cc15d81a7150606a66188822834f00940d99333278a2702016c0270d3620fc3f5806300363eac286802a804f01440cd802713821a6c41f87eb09b6004c4e7806300363eac6d982cf005a2e420d1c6171d510686009801b0d3621043328771044230a475d854d28162aca0cfca650c7a29620cec1671112166a03dc69300f5066e02889c68123180c04841919bee006a0c4d3a513c9035606a87c513bd061e34488db046e3a3c0a14185801203220bed0cf219614ac7fd40118022094203ec01100f905e600887d282bf00443b6415780220b6a0aac0111951054e0089374829b0044712414980221eca0a2c0110311050e008834c828300445f2413f8022371209dc011191504e60088c38825b0044893412780220b52090c0111ce5047600883b2822f0044948411580224c6a086c0112565041e00892c08203004483e40ff80224da207ec01111e103e600885b681eb0044a3740ef80224592070c0110719037e00892c481bb004488840cb802216b2064c0110d7502fe00886608177281407b89d2816f20fc3c3826e81430d4c89c404d8cbe02ec0268468813f50ac10a8ddd02b902562ad801a80e701cc4d44091826e00f2047cb610e862c1a01ec03d006627da01ec2ab007a023c09b8023013e20fc3c39475287227da047c505026e27dc01581370556023c048801b012a008c04f8847101220f43c890ef107e1fdc33b8295058e02dc05f8a650ad223b405040bf8f0e392c3cd8c711626282418b882f11da089c2938436816f00ac09b82ab0122006c04a8a5905ea0a5433b8023026e027c41e8791058e211c40490ef107e1fdc53280a18a9615a486492ed27361b0419d833924aa061c07f87d9233a4a34298852f098a10ba04ac023026e027c41f8787176e1eb463e801b026e3cd45d88b951ee615a418e864905263b52048c03d011e02440318094813f47a45de4095826e008c5328095107a47a204aca0b13ee20ac5324091899615640128fcf0a9d00f60488137012a008c01e809f00c6282c4768a64813f1594048875d0129024601181370a161444048801b0d2601bc2158818812b09f4047c2ab011e04dc12e4091826e2962047c08f026e2964011813714ca47a44238809107a43bc19089f701222b2400d40918022156c9ba408f80221ba41908137004600ac6e686bb1cd6157c00d8a650ce6291c7c58a3a810f2964037ca651b66291a036caab0055006e00d806f14a9015e1e8802a80370044036869b107e006c043801314ae1a8402b8595046622cc5288a431eaa096c4e28a370abe30e40ef8a0680372df40438cef00362d240098a5700ae1a6c110883d1092186430b90ef0f6a2b745b186e5096a157c0298b37204a35f4700408990921ed441f879b23fa4c8c80140878a0a015a037c50f00af293c036806f129605dc02b89ab00360634303802b00d636ea037c51700ad01b600d8a1880af2954036801b13ba015c503803f054201bc0718691010e290c4e28ea3063e08548ca93871296386422c90ed0a06145472f408780a22942037c05714a2014400689c480db277414b819b1b9e2952029c0110191006e4ee8053028201b452a802314ae19cc0cd801a80db145c284810513ba014c17286070056252c0368dc700d626aa036c0f71485014e0298a5500af04dc52840538a1e145c28480e312962774303802b13e6290c14a8e8307a22942020c355028d00fe1058033007b04dc4fb40398b9e00bc10d82a7058a027c70b4033856e04dc50e86770066004c01c85610d2a21243da80110d1250740c4839b02860d6409240398066004c09f804080670adc09b8a6500660cc433b8695105a217441e88490f221ed41b8825909120cc4a2a81570c4a1eac40081010272017c1604033856e1a4c2f0803302f209cc3728e610c6900ce09b83310cee1a5442e883f107a1e1c8778a590ad22944144828713c100b623b8dac8023023c0168c91005a0044337866d0072325c015803d192a102464e85a718fe328c2438033191e0964291811b00de04b4642827918f500f633783e7005a00e464b803d259a31dc22080610066323c00885650d6e1abc336866f1912093c45e88990e26004c0418ca323ca2174339848701c617f40d48df8807b19bc1f380330d5e119431a403989f20042016c01109f200ac00885650cda19bc0168039081e102c6208d890b4e038c13b8c3c807300ac33783e7002200cc33680df1aaa35e407085a71a16148c6c2811b04b2121c67481551ac6035c0968ccc805b00ac00880330d6a19b43378441005a00e401e840f081636246ab85a70a46363412c8ceb007e348c10081e3196a116c6c38d65090601bc07a8d0c807f00cc2058d57081e36246c68259023612dc01f801100ae07fc02981cb1a7624ac5f6833d043e) (ReplayFast.packedGroup 6 0x25e00589b28123002c51f408f80162972044c00b1399021e0058b4e80ff002c59f407b80162caa03ac00b158d01be0058c5280ab002c5cb404d80162882023c00b141d00f60058aa08067002c534403180162ada013c00b13c900960058a928033002c4fd40138016292a008c2a1017d002e005804d003200f428389f70066004c5328011004e298442680308033013402a800b0d36003441f8787008e006401281b3056a1454a3a4019809a0034005806f28ea1a6c41f87eb001a004c005801900363de4523405580162782026c00b13c2009c0268055037601bc00594751b6901be008807a80ab002c4e4404d8a0e011e34980110c1100c600589f72616282a008c09100ea004401882a30542010611a92d90dca416c8f2401180ea00142e39367009a004402480ac80231a6c41f878700620a8403a80470036013402082a505464d0c0b4842b0526197c41e90ef00160044145805505622e345a68b3b0ad2380202ac00b01e20b24037401180ea00c415282a3268605a4026809305261a6c41f878700aa002400840558d660154127404d80ea011c00d8031054a0a8c9a1816908560c0c96c85c726ce0a84149865f0d3620fc3c3868f004e09bc086905b1f7601fc55a86b10d66013203fc00b16363dbc5c6404d8016037c02683e5010d01360058473009a021a03ac03105261a6c41f8787004a015600581b307c500c601885c70202006c26b868f017e130434d8013107e1fdc005819e806300c411a80310b8e135c080868f017e130402a804100e600142e39367015e085c0f7860f01424d82039c55f0dca12d48f285c901c2450202ac5c70036004c34d800b0e762992018c5c70202135c34780bf098200c402a801300361a6c2e381a10ec61cec40e40558062171c080801b09ae004c34780bf09821a6c41f87f70f0e002c9b18a65004a18f416140318b8e040434780bf00624d8c96c802527c64d0c3728e2b207100c62e381010d1e02fc2e3827d26861b940519038803b00bc00e8031016901060058a58804f002c4d740238ac60322005c13700aa04dc01180750d3620fc03f81b30f0e002c0208b6123c6009c5e7404185761a6c41f800b0cca185c9e281a8804701d434d883f102601fc0d980130016068c011808f16d9008e34d883f00e601fc0d9881300ea068c04486e50f36002c047802716661cdc01185db097202c2013c027063e0a84020408f8d3620fc40981b30346009c3c3800b23c60abc5018293063e01062b7938702920102044c00b142901d634d883f102601fc0d980730016023c0d18a15001601fc0d9869b107e204c04781a300262904339800b00fe06cc34d883f1026023c0d1802710921ed43c3808913b20abc9e388a914720a6c14c83d5079615bc8ca8325147a1bfc416837300ea09640ba817a8113276434d883f0f0e0222047c69b107e01fc0d982bb001629142dd8a3480ff002c01240738016025c373802706421a6c41f8787001606cc039807f0c2e023c0a081a0811f1a6c41f8787036601cc03f82bb0b76291203fc00b16c202f48f18bce80e706cc005869b107e01cc015807f07a602f44ec869b107e1e1c0058089a3c6280a03fc813278e176c2ef85c30c2e180c5b44073804e0c8434d883f0fd61e1c409800b012e06cc0a980bd0a9201fc2ed939700e501fe05491e3186d01ce40993c70bbe185c5b040618ac242f42674055801a009a005c027026e0034005403fa856465410a815d013e397c21a84ab092d002e01f80270d26060c071803f0056004c005869b107e1fdc3f58787004e1a4c30493430b8e10ac21d801b1f5629145268055037e01ca01fc515007d015652282af0c920a4c299945902664e1c11d403f8a0e009c25880551266004c0058137004e0184311857f00fe00fc192832d0ade02ec4a0407f91e62912030c00b026e1a6c41f80270d26237c0d98061042a0a8417b9387232a184c179809328560c7c1878c4f21da055a030c69b107e1e1c3d68a09231e281202ac02700a3157c08e81390c820492011c69b10921ed476591fc8017009c005875f0031002e09b869b004e006c00680550c0604dc34d802300a2006c013800d00aa101c00989df00c2279c34d883d21de110401f92ed064a09942b7807f00162e4203fc333066e2cba030c05f00c217b447c4055907e1fac0158fab13b5014601180270abe049c09c81248047009c32089df06420a2c37381930656006c55a80230d3620fc3f58b791f563de401585150afd00fe34d883d21de45846d18190804f009c011803f0c32014413e85052716069a01fc239136e009c05e869b107e1e1c8f189ba805b150400d4027805a165402889b7005a015434d883f00fe1a942dd803f004e0c8c2b081450b2a01444de889101e6273a03fc027005a165402889ba80ab00b42ca8051004e26ec016859500a2004c4e7802d0b2a01444db869b107e1e1c016859500a20a5c8f1934d011226f2016c02d00aa009c191812680ab1a6c41f8787102600940d982bb007e185c2ec85df0c8e0f4c15781af18623b0456d403f826e00940d982bb0d3620fc3c38813004e00fc2ec93a70c8e0abc56c8b691d821a3c6588859186100fe30c8af7150500b601380b70d35009e055802d00a2009c01f86ab00fd00fe07185530a96006ca1380551381009e01680ab026e)))) (q (q (ReplayFast.packedGroup 6 0xe4303802b130201da01cc6a301e6047407085c31bce00d630c808880471b640c28035283a056401c92270db2236c0114039806a5074010813b1d1e056403340358d160a040104023801a002401140318d3e40ba012c2eb004900860108681000a1b643038c65006a00c427a86cc806b05e42024031804200c4340822d006a0024a20807100cd00d60108681006200fc281803d0db2001401a86070056489c34f8039053e072c2e58c091c8218fc3bd8938807b0084303803d00621a041f38797122200e422b80ca807f145c010403d8a12008201cc031040a0082018c0210a1231940108681283a099c01c802100620f9c002865711b6489c2b1812d03961a7c72084a50a2e00ee08282431eb100e6a0e8830806b03bc0fc40318c0e008600286d9004225d499a4021804200541758005004b044400040218d1250740108005292e1e5c0b7860909620a7c13593d1088e099a010c00501e6008405080310152009401d82eb002a028c7b2878b102e1f3408e4025800a324a010c00501e604746f986170042038400a8025012e06fc03d807f010e1a943c94021823a185c00280f31e8e047430b800501e6170c913802113be01fc2a98ac48043047401a897b004100d608e8617000a03cc2e185d9102e489c03a803d0aa621a2010d1e300a900160028187000a180400a4005800a5134010860100261fd2012d2270155008630180350c020384002806503960084a26887b244e00ac68d811d0d0e009472085f30bf213d408a4025806201d401280390aa60d5c02140358c020bcc09781cb0c020baca2680e1059a0bcc0108601056e180c002850b006900e6018802515a200f201ac02b07ce02ec7d090592092387441c900e8043180c36c93db18ca50743008df3023a001491380af289a006c351802b04e60c9404c8951123e01940709117079e031a002d44d004209ac04c8035051a0024a208005018900d6a26802104d61a1c43d803525b20c0408384ff0ba100d6a26803511a60c1201ac6030c020514a26802104d600ac343887b209a39140e580e126864b6418192bd041e13fc0af830b020d0086a2680990db218d425584b712ca4b62009c013042a014c00a837b0042001c00a837b25b203cc0318507017e03040d9811d0b8602b46f340218026085418f80150042141c2b086130182017c01f808d007200d40898de50cbe091201ac31f00720214049845f006a018407281a480bf0a349dc40218026003410a92d90d4e03cc00a82eb12ea000402f810d023a185c04f806f0062029c0544013802a008408e80d3026e03340298015042a4b6407980c9063e091c1398aa90042038c19280c7023a038c0f680128193008400a80c901a70d5c03340d1893e00aa064c021042a014c066811d026e0322066c6a10065032608e92d901e6170c0d98390818f43fc04f4021842a0c7c00a9441004208fc104812903020572010c2150042005406382a101ce0bac07640c7863e018c62781470631030618f823f041200fc0944053842a0304029831f0272091c063874d1859031e18f816c80a703043728053042a26d2060c31f0292006c16986e500a6008400a80c701820d540b5816f05d60324066817d24f2363c07640cd8a1a034a064c31f02921b94029843f055a11aa063c0c7063e1b9409c84670191031e18f835b01f251044a84021802a059c01080c701a23fa409d85b3019903e634490d2819b005406640d182ce008414280c706ae005406680c9802a0c7c0a486e500a620943a6846a818f00840b3801524064f442bd801502ce0334010c021002a059c06380c916960d9a064c0c9053d032e14f8362818f00840b38015031e031c18640c98042059c00a915a8043008400480ca804300540b380210dca19ec2d98009022d008637285b301fd005614586e70c6a0c8407c828b0dce18d401080150d323ebc02786e7064203242b180d105162134304814d268638ac57985b507420b8c6e1402181fa013c00a832105161b9c13180210d96318431a40fd802a1104015811d064203f41e8812481fb005419086e7019203f4230881881fb1b9c145863505160c8412586e70192156c068811d241a12dc25586f3021e03f404b410f82b625c444340fd840e006c171812f03a60e741928343112e03541d885690065034602780150a45013e006832105a60a2c373863505161b9c02780cf18360e82027c28b002a0c843738165021e013c11780fc809f35d48bb832b097d00560a0804f0422055c3018321051600547e9817f17b6141c08280b103f6025a00ac04f025608440ab80c1241a0c8406880150a2a0bba0a0c141241a0d420abd20d1c750506301832102a615240d986e70516013c0ab80f3042a050408e4157896218d20a0c0b70b86379c09bc6170121013e095832102a64834145824b048e147402784610e9a1b22095c28b0dce12ec31a412582a602442b080128017002c0c440d58016035208ec00b14c5010e00580428223002c3e7410d8016093203cc00b00f103b600580ec8203002c1eb40f38016299a070c00b1131036e0058f4481a7002c46740bf801631b205ec00b1b2d02ee0058c40816f002c1ef40b580160922032c00b00c902c60058596815f002c62340ad80163d0a055c00b1de502a60058ba68147002c58540a180162daa04fc00b17f5) (q (ReplayFast.packedGroup 6 0x640818003063a04f401b896c801b002c003801b048600943038005010e038c01e896b0072003400f82e713860c84443898702b6448c96682ad02ce101409f806c804b002c303800b01d2009400d8007000a00e401e800d007603dc4b5801f00ae0b9c49d8321130e4b34013403f80ae51d201dc00b0dc6006c0038105007a371c00c810300060c7409e837d000207fca9040198016001c00d8105007a371c341807500323d6427b841b047a030c797815501d500960058607004a006c0038243020a072c5ec40258016006c003810504860c84443828b02b650fc64d80451b8e059c0129123027e06747af92cd00ea00ea01ec601001500d602b8274805b143c005401f8016001c28b94748007002c00185b9019e001c1b6801f0a2e0414121818b250218c46e38f631e963d840a7805b04b20a0c244878301f5007e00580030b72033c002801f0c02056c0248167004a36e41b581950c19007e00580030396145c00585b9019e062c6d486010c62059c72085a903ed000e00580070c02221c00181cb0c620e5c0168e41206e06ac00f801700fa04c40148032805b002c44381cb000e145c082824317b1000e00383e708c6115c220888720f607443548d8f18c200b40018bd8805b49cc038802c80070db411c8ff51c363b3c80581510006022c0918dca803f001c00f4033a0c641840158e1a805f01ac6e340278016180437181cb1baa394414594b28037145c005400d8016143c4ef8607001a03444ec89e10036009c04a8152804f00144ce89e7000e276c00586070a1e277c02b82cf0fde1fac40b880528964e6c4db817110bd006e00589e1000a003402c850f000e038c28b8607001200843008039003601ac03a8a6b152218646fe401b8396001c0828dc70792386a00ccdc700ee3d6a006c00b00b2143c4ef80270d3e002c28b8007020a53240058517000e0414303850f1b52448c0e480cf235600149408081001a072ca60801b0031009e005851700b200841908007020a056c44381c902ce04fa011c6070015008634f800a803715a404140159c9e417c10090a88027285c04e89488017001c005400d812a006a005c00d002a002a006c04d0016001400980b7004e0084006804704aa00ca006c00d026e0472006c005006600bc013829700460bd408e86ab001a00d407992d92686081c215806301aa0be42b4879f0f421fec4328dfb0a590036017800d002a0cb402640358cf2009c0068015004600bc17a811d0c3200d401f914f10c221943c3879b0f6a00f496b804d06e206e40df91cc807f04cc2b280670ad2023a01ac679005e009c14b802305f61e84432808f057a06448a74023805e0bd401180510c121a3496c8041042e01cc083402f8016004c0234023804600540064023823a18640448009024e145403c40199c363e7c08f8f2e8027004c5bb400d806a0472005c0270042022400280330d42029408e40078a12002c00a85090a16141400580090a0e0034178818d000e04042b080df1c1200bc03a807f2059002e0e5850b0016006424c80230a12141c30480152462370404d83ac80473c9c011400b8a1200341788505031a040480585090016047200cc509007e00642b0804f023a003425a850b031a0bc4080900b01be0024029403f803200fc6de80f10a12008408e8005002a3c9c04480b70c320acc013403f8a12008400c804f023a0f0422b8005002a3c9c05b934301e600d46fe40238a1202140028061023a141c0108023007e01ba011c0210dce001408e80230d4602dc02a80f4809f142c284800d05de14240329065009e017a032c509001a141401740198a12019408e8507001a0244044803f0032009a032c50901090186284808500c9017e28480e080a7036c013402f85e2063408090328047038488b400d8a12008c2b0800d00ca047401380890122070402a86a30a9200bc03d40238a12014c00684c900460222029c027001a132400885c100a603c4044811d0c323bf2029c4c90a1213cc08e8df30782001402986190042008c00885c1004e07042ee881710d600ca011c021004e001405b802280a714240068088805f141c01f401b80a6006c02f80611549007e00f802f0211021e28885050a1e02c200cc3a700310216027800680ff063417884f101d901ee333831080df0284051806f0d420292008c691002100b6029802c80cf025403180668057102c0154077881a00aa03ac40f005501a6034802a80d701ac01540718a4a052a00dc5430035019e2a2801a80c710ec00d40618b0a006a02fc589003501562ac801a80a7134400d4045808a0052012c6b90049012664d8014808701740f34039820a1ee2012c6b108cd008e7db811c8043008c2828020804702d4010938b0179008605580ad00c6047405580e3015a1aac0238097004e06fc5c985f6800b236c0118005244e010c0248043000a278c00280230042010c50f89cb244e0014011803900420e6c19280250086014c3a187af04f60dd428b926480a72ed458b8c0b04562e22024c01b0d46157453d8acb014a2a42021c02304721b6401286810d9a13e401280230396001401c86570d3e1792012c39b000a00e40108975004900fe1e7802a804300e47478020807b478c023403980460d743458005283a082c3e8949717960c8c0a28549257a14d400d81430092) (ReplayFast.packedGroup 4 0x418c0fe8029004e0002009c01b127a008c00184f709f20654008800b2552076c2028fc7219e3d641d182ad02c2035c83081b50085003e01b86310046006c00381ad006a0034009800f0056209c0178032801b000c0ca8031001a072c281801101ba00245ce9409042200ec16b400f80d6000c15b80b31c822d04007940901ae02e412f8013090e126c09a8015003241ec81b40378036001c01c40358036000c1188036805f394410090aa8017000c061804100150036001817327fa1c52001c0070036008c01e802d00720014001896b073201140ee800112ea1edc3978014800700e408280e3001a00bc01f8003006a24f201cc105004a090c01c8f1e808b15fc1cc83310089004e1b090ac8007000c009404580060362020c0031d25002e2d4800a807f000c61f403b800642d201cc003180500de00191d080631a14005402780122fda00fc00b0c0e002c28b80030016007c287818c803f002c2879033000e009c7af801f129200c401f90cc8063001c001801f127224f49668c3f037e4192013c00702090096001818c803f000c08d8ba1206600b40c6401980161a7c0188dbb005640b2006c00b0006143c441400380161a7c005800d004a006c00381050c0e371c001806b1351000e00586e30c0e0034012801b000e041401e89391326))) (q (ReplayFast.packedGroup 2 0x1012003c0130046001c03686310019001e009800f0046001c0048e5100da386c25286311c8250242fd82388013004c007802300da386c3188239001204842d1401380060074007801b22e2006c6e3800700464b3470d8ab1004a005a007c01b0046001c01b806b00d2003c00f807700ea004c03692cd20f6) (q (ReplayFast.packedGroup 1 0x1c27b84f9032a00440048e1b0016000c15b81db080a0e8c7288de31cb2371c025805d02c2035c08c87310216065c0cc8001281238da004c2ad0016) (ReplayFast.packedGroup 0 0x420014016803d001e006c01180030026)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36166 : (runProg 6 (evenMask 217) (s36166,get4 s36166 0) p36166).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1.H1 := by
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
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
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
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
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z3043 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4053 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4073 := (m.poolC true [13, 35] [2] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4077 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4089 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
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
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5923 := (m.poolC false [33] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [57] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [60] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6009 := (m.poolC false [3, 39] [57] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 39] [60] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6179 := (m.poolC false [10, 17] [60] 0 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6187 := (m.poolC false [10, 20] [60] 0 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6191 := (m.poolC false [10, 23] [60] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6251 := (m.poolC false [12, 23] [60] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6291 := (m.poolC false [12, 54] [60] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 30] [60] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6383 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6399 := (m.poolC false [17, 54] [60] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6447 := (m.poolC false [18, 54] [60] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6451 := (m.poolC false [20, 23] [60] 0 0 (by decide))
  have Z6475 := (m.poolC false [20, 39] [60] 0 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6491 := (m.poolC false [20, 54] [60] 0 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6499 := (m.poolC false [23, 30] [60] 0 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6531 := (m.poolC false [23, 54] [60] 0 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6567 := (m.poolC false [27, 54] [60] 0 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6583 := (m.poolC false [30, 39] [60] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6599 := (m.poolC false [30, 54] [60] 0 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6609 := (m.poolC false [33, 39] [57] 0 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6687 := (m.poolC false [39, 54] [60] 0 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  intro h8 h14 h28 h30 h64 h68 h75 h78 h84 h90 h107 h108 h114 h116 h117 h119 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u52 := (R u116 Z2666 116)
  have u53 := (R u117 Z2719 117)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u118 := (R u126 (R u120 (R u117 Z2800 117) 120) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s36166 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3756,Z7370,(R u1 Z4 1)⟩,⟨Z982,(R (R Z4967 u14 14) u78 78),Z982,Z982⟩,⟨(R u107 Z1805 107),Z5610,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u120 (R u116 Z2697 116) 120),(R (R Z6778 u68 68) u119 119),(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4018,(R Z7588 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1206 u8 8) u56 56),(R (R Z5073 u84 84) u90 90),(R (R Z1206 u8 8) u56 56),(R (R Z1206 u8 8) u56 56)⟩,⟨(R u7 Z1992 7),(R Z5966 u68 68),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z3045 121),(R (R Z6877 u68 68) u119 119),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),Z4315,(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨Z1475,Z5246,Z1475,Z1475⟩,⟨(R u107 Z2232 107),Z6298,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3337,(R Z7040 u75 75),Z3337,Z3337⟩⟩,⟨⟨Z794,Z4839,Z794,Z794⟩,⟨Z1638,(R Z5396 u90 90),Z1638,Z1638⟩,⟨Z2435,Z6611,Z2435,Z2435⟩,⟨Z3547,(R Z7181 u75 75),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3789,Z7427,(R u65 Z23 65)⟩,⟨Z1077,(R (R Z4989 u14 14) u78 78),Z1077,Z1077⟩,⟨(R u116 (R u108 Z1852 108) 116),Z5667,(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,⟨Z2843,(R Z6800 u68 68),Z2843,Z2843⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4071 u14 14) u78 78),(R Z7622 u119 119),(R u7 Z314 7)⟩,⟨(R u121 Z1274 121),(R Z5113 u84 84),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2052 u8 8),(R Z6018 u68 68),(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z6900 u119 119),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z551,(R Z4530 u114 114),Z551,Z551⟩,⟨(R u126 Z1541 126),(R Z5317 u90 90),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u108 Z2287 108),Z6370,(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨Z3385,Z7074,Z3385,Z3385⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R Z4907 u14 14) u78 78) u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1658,(R Z5448 u114 114),Z1658,Z1658⟩,⟨(R (R Z2480 u44 44) u64 64),(R Z6715 u68 68),(R (R Z2480 u44 44) u64 64),(R (R Z2480 u44 44) u64 64)⟩,⟨Z3596,(R Z7207 u75 75),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3860,Z7468,(R u1 Z40 1)⟩,⟨Z1114,(R (R Z5011 u14 14) u78 78),Z1114,Z1114⟩,⟨Z1924,Z5715,Z1924,Z1924⟩,⟨(R u57 Z2943 57),(R (R Z6829 u28 28) u68 68),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u71 Z331 71),(R (R (R Z4100 u14 14) u78 78) u114 114),(R Z7734 u28 28),(R u71 Z331 71)⟩,⟨(R Z1362 u28 28),(R (R Z5166 u84 84) u114 114),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2083,Z6111,Z2083,Z2083⟩,⟨(R Z3232 u64 64),Z6935,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z641,(R (R Z4737 u14 14) u78 78),Z641,Z641⟩,⟨Z1580,(R Z5339 u90 90),Z1580,Z1580⟩,⟨(R Z2342 u125 125),Z6438,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3441,Z7100,Z3441,Z3441⟩⟩,⟨⟨Z882,(R (R Z4926 u14 14) u78 78),Z882,Z882⟩,⟨Z1712,Z5519,Z1712,Z1712⟩,⟨Z2507,(R Z6734 u68 68),Z2507,Z2507⟩,⟨Z3644,(R Z7245 u75 75),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3882,(R Z7523 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1146 7),(R (R (R Z5042 u14 14) u78 78) u114 114),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1959,Z5818,Z1959,Z1959⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z6850 u68 68),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u1 Z401 1),(R Z4162 u84 84),Z7777,(R u1 Z401 1)⟩,⟨(R Z1393 u75 75),(R (R Z5202 u90 90) u114 114),(R Z1393 u75 75),(R Z1393 u75 75)⟩,⟨(R Z2159 u44 44),(R Z6187 u75 75),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u126 Z3302 126),(R Z6970 u119 119),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u7 Z723 7),Z4783,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1600,(R Z5363 u90 90),Z1600,Z1600⟩,⟨(R u126 Z2391 126),(R Z6534 u28 28),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3505,(R Z7134 u28 28),Z3505,Z3505⟩⟩,⟨⟨Z932,(R (R (R (R Z4946 u14 14) u78 78) u90 90) u114 114),Z932,Z932⟩,⟨Z1749,Z5561,Z1749,Z1749⟩,⟨Z2613,(R (R Z6753 u68 68) u75 75),Z2613,Z2613⟩,⟨Z3689,(R Z7269 u75 75),Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3762,Z7400,(R u1 Z11 1)⟩,⟨Z1044,(R (R Z4972 u14 14) u78 78),Z1044,Z1044⟩,⟨Z1819,Z5637,Z1819,Z1819⟩,⟨(R u116 (R (R Z2716 u84 84) u114 114) 116),(R (R Z6783 u28 28) u68 68),(R u116 (R (R Z2716 u84 84) u114 114) 116),(R u116 (R (R Z2716 u84 84) u114 114) 116)⟩⟩,⟨⟨(R (R Z268 u8 8) u14 14),Z4042,(R Z7592 u28 28),(R (R Z268 u8 8) u14 14)⟩,⟨Z1222,(R (R Z5078 u84 84) u90 90),Z1222,Z1222⟩,⟨(R u7 Z1997 7),(R Z5974 u68 68),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 (R u107 Z3056 107) 121),Z6886,(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),Z4393,(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨Z1481,Z5261,Z1481,Z1481⟩,⟨(R u108 (R u107 Z2271 107) 108),Z6314,(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,⟨Z3352,(R Z7046 u75 75),Z3352,Z3352⟩⟩,⟨⟨(R Z805 u78 78),Z4847,(R Z805 u78 78),(R Z805 u78 78)⟩,⟨Z1643,(R (R Z5403 u90 90) u114 114),Z1643,Z1643⟩,⟨(R u107 Z2440 107),Z6634,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3566,(R Z7189 u75 75),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3823,Z7439,(R u65 Z28 65)⟩,⟨Z1088,(R (R Z4994 u14 14) u78 78),Z1088,Z1088⟩,⟨(R u116 (R u108 Z1861 108) 116),(R Z5681 u114 114),(R u116 (R u108 Z1861 108) 116),(R u116 (R u108 Z1861 108) 116)⟩,⟨(R Z2850 u56 56),(R Z6809 u68 68),(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4077 u14 14) u78 78),(R Z7688 u28 28),(R u71 Z318 71)⟩,⟨(R u121 Z1280 121),(R Z5127 u84 84),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2057,Z6042,Z2057,Z2057⟩,⟨(R u62 Z3182 62),(R Z6906 u75 75),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨Z584,Z4570,Z584,Z584⟩,⟨Z1555,(R Z5322 u90 90),Z1555,Z1555⟩,⟨Z2308,Z6383,Z2308,Z2308⟩,⟨Z3412,(R Z7081 u119 119),Z3412,Z3412⟩⟩,⟨⟨(R u65 Z849 65),(R (R (R Z4911 u14 14) u78 78) u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u1 Z1672 1),Z5463,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u108 Z2486 108),(R Z6719 u68 68),(R u108 Z2486 108),(R u108 Z2486 108)⟩,⟨Z3612,(R (R Z7214 u75 75) u119 119),Z3612,Z3612⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3864,Z7493,(R u1 Z44 1)⟩,⟨(R Z1125 u118 118),(R (R Z5016 u14 14) u78 78),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z1931,(R Z5732 u114 114),Z1931,Z1931⟩,⟨(R u57 Z2947 57),(R Z6833 u68 68),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4115 u14 14) u78 78),(R Z7741 u28 28),(R u71 Z363 71)⟩,⟨(R Z1366 u28 28),(R Z5177 u84 84),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z6130 u28 28),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3247,Z6941,Z3247,Z3247⟩⟩,⟨⟨(R Z649 u78 78),(R (R Z4741 u14 14) u78 78),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨Z1584,(R Z5344 u90 90),Z1584,Z1584⟩,⟨Z2348,Z6451,Z2348,Z2348⟩,⟨Z3449,Z7110,Z3449,Z3449⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R (R Z4931 u14 14) u78 78) u114 114),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1718,(R Z5526 u114 114),Z1718,Z1718⟩,⟨(R u121 Z2547 121),(R Z6739 u68 68),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3651,(R (R Z7250 u28 28) u75 75),Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z157,(R (R Z3899 u14 14) u78 78),Z7534,Z157⟩,⟨(R u71 Z1161 71),(R (R Z5056 u14 14) u78 78),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1968,(R Z5827 u114 114),Z1968,Z1968⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6856 u68 68),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4187 u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1441 u84 84) u90 90),Z5208,(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨(R u108 Z2164 108),(R Z6202 u75 75),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u126 Z3306 126),Z6985,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u71 Z740 71),Z4799,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1604,(R Z5368 u90 90),Z1604,Z1604⟩,⟨Z2404,(R Z6558 u28 28),Z2404,Z2404⟩,⟨Z3515,Z7147,Z3515,Z3515⟩⟩,⟨⟨Z941,(R (R Z4952 u14 14) u78 78),Z941,Z941⟩,⟨Z1760,(R Z5575 u114 114),Z1760,Z1760⟩,⟨(R Z2634 u52 52),(R (R Z6758 u68 68) u75 75),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3696,(R Z7278 u75 75),Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3775,Z7404,(R u1 Z15 1)⟩,⟨(R u117 Z1053 117),(R (R Z4978 u14 14) u78 78),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R (R Z1839 u44 44) u52 52),Z5653,(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨(R (R (R (R u117 Z2769 117) u118 118) u119 119) u125 125),(R Z6787 u68 68),(R (R (R (R u117 Z2769 117) u118 118) u119 119) u125 125),(R (R (R (R u117 Z2769 117) u118 118) u119 119) u125 125)⟩⟩,⟨⟨Z289,(R (R Z4053 u14 14) u78 78),Z7605,Z289⟩,⟨(R Z1229 u84 84),(R (R Z5083 u84 84) u90 90),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u71 Z2016 71),(R (R Z5990 u28 28) u68 68),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 (R u107 Z3060 107) 121),Z6890,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨Z514,Z4426,Z514,Z514⟩,⟨Z1490,Z5291,Z1490,Z1490⟩,⟨(R u108 (R u107 Z2275 107) 108),Z6338,(R u108 (R u107 Z2275 107) 108),(R u108 (R u107 Z2275 107) 108)⟩,⟨Z3359,(R (R Z7052 u75 75) u119 119),Z3359,Z3359⟩⟩,⟨⟨Z809,Z4858,Z809,Z809⟩,⟨Z1650,Z5421,Z1650,Z1650⟩,⟨(R u107 Z2446 107),Z6662,(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3572,(R Z7194 u75 75),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3833,(R Z7447 u28 28),(R u65 Z32 65)⟩,⟨(R Z1102 u30 30),(R (R Z5000 u14 14) u78 78),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R Z1897 u53 53),Z5688,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u120 (R u116 Z2923 116) 120),(R Z6813 u68 68),(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4083 u14 14) u78 78),Z7698,(R u71 Z322 71)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5136 u84 84),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u120 Z2068 120),(R Z6062 u28 28),(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u126 Z3202 126),(R Z6911 u75 75),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R (R Z593 u68 68) u75 75),Z4654,(R (R Z593 u68 68) u75 75),(R (R Z593 u68 68) u75 75)⟩,⟨Z1560,(R Z5328 u90 90),Z1560,Z1560⟩,⟨Z2319,Z6402,Z2319,Z2319⟩,⟨Z3424,Z7086,Z3424,Z3424⟩⟩,⟨⟨(R u65 Z856 65),(R (R (R Z4916 u14 14) u78 78) u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u65 Z1692 65),(R Z5488 u114 114),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u108 Z2491 108),(R Z6724 u68 68),(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3616,(R Z7220 u75 75),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3874,(R Z7502 u28 28),(R u65 Z68 65)⟩,⟨Z1129,(R (R (R Z5030 u14 14) u78 78) u114 114),Z1129,Z1129⟩,⟨Z1945,(R Z5742 u114 114),Z1945,Z1945⟩,⟨(R u121 Z2952 121),(R (R Z6840 u28 28) u68 68),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4127 u84 84) u90 90),(R (R Z7747 u28 28) u119 119),(R u71 Z370 71)⟩,⟨Z1376,(R Z5193 u90 90),Z1376,Z1376⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6149,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R Z3260 u125 125),Z6954,(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4746 u14 14) u78 78),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1589,(R Z5352 u90 90),Z1589,Z1589⟩,⟨(R u62 Z2360 62),(R Z6494 u28 28),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3472,Z7122,Z3472,Z3472⟩⟩,⟨⟨(R (R Z915 u90 90) u114 114),(R (R (R Z4937 u14 14) u78 78) u90 90),(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨Z1726,Z5534,Z1726,Z1726⟩,⟨Z2566,(R Z6743 u68 68),Z2566,Z2566⟩,⟨Z3663,(R (R (R Z7256 u28 28) u75 75) u119 119),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3935,Z7547,(R Z164 u8 8)⟩,⟨(R u71 Z1172 71),(R Z5060 u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z1975 u118 118),(R Z5842 u114 114),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z3018,(R (R Z6862 u68 68) u119 119),Z3018,Z3018⟩⟩,⟨⟨Z440,Z4246,Z440,Z440⟩,⟨(R Z1445 u84 84),Z5221,(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R u108 Z2177 108),(R Z6222 u75 75),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3320,Z7002,Z3320,Z3320⟩⟩,⟨⟨Z758,Z4813,Z758,Z758⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5375 u90 90),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2423 u43 43),Z6574,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3524,Z7153,Z3524,Z3524⟩⟩,⟨⟨(R Z964 u84 84),(R (R Z4956 u14 14) u78 78),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z1764 u114 114),(R Z5592 u114 114),(R Z1764 u114 114),(R Z1764 u114 114)⟩,⟨(R u116 Z2642 116),(R Z6764 u68 68),(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3713,(R Z7297 u28 28),Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3782,(R Z7413 u28 28),(R u65 Z19 65)⟩,⟨(R u117 Z1064 117),(R (R Z4983 u14 14) u78 78),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u108 Z1846 108),Z5661,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u62 Z2790 62),(R Z6794 u68 68),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨Z296,(R (R (R Z4058 u14 14) u78 78) u90 90),(R Z7611 u119 119),Z296⟩,⟨(R u57 Z1244 57),(R Z5100 u84 84),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2030,(R Z6006 u68 68),Z2030,Z2030⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),Z6894,(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R Z519 u43 43),Z4470,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R Z1498 u125 125),(R Z5301 u114 114),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u108 Z2279 108),(R Z6362 u28 28),(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z3376,Z7068,Z3376,Z3376⟩⟩,⟨⟨(R u1 Z817 1),(R Z4892 u114 114),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1654,Z5436,Z1654,Z1654⟩,⟨Z2463,(R Z6687 u119 119),Z2463,Z2463⟩,⟨Z3589,(R (R Z7201 u75 75) u119 119),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3850,Z7462,(R u1 Z36 1)⟩,⟨Z1107,(R (R Z5005 u14 14) u78 78),Z1107,Z1107⟩,⟨(R u117 Z1903 117),Z5700,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u57 Z2939 57),(R Z6821 u68 68),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4095 u14 14) u78 78),Z7709,(R u71 Z327 71)⟩,⟨Z1355,(R Z5150 u84 84),Z1355,Z1355⟩,⟨(R u120 Z2073 120),Z6090,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u126 Z3209 126),(R Z6922 u28 28),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R Z620 u14 14),(R (R (R Z4733 u14 14) u78 78) u84 84),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1571,(R Z5333 u90 90),Z1571,Z1571⟩,⟨Z2330,Z6418,Z2330,Z2330⟩,⟨Z3430,Z7095,Z3430,Z3430⟩⟩,⟨⟨Z873,(R (R Z4922 u14 14) u78 78),Z873,Z873⟩,⟨(R u65 Z1700 65),Z5502,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u108 Z2498 108),(R (R Z6730 u68 68) u119 119),(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3632,(R (R Z7238 u28 28) u75 75),Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z88,Z3878,Z7514,Z88⟩,⟨(R u7 Z1139 7),(R (R (R Z5036 u14 14) u78 78) u114 114),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1952,(R Z5768 u114 114),Z1952,Z1952⟩,⟨(R u121 Z2957 121),(R (R Z6845 u28 28) u68 68),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4146 u84 84),(R (R Z7753 u28 28) u119 119),(R u1 Z392 1)⟩,⟨Z1389,(R Z5197 u90 90),Z1389,Z1389⟩,⟨(R u121 Z2128 121),(R Z6174 u75 75),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 (R u120 Z3292 120) 126),Z6963,(R u126 (R u120 Z3292 120) 126),(R u126 (R u120 Z3292 120) 126)⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4752 u84 84) u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1594,(R (R Z5357 u90 90) u114 114),Z1594,Z1594⟩,⟨(R u126 Z2380 126),Z6510,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3498,(R Z7129 u28 28),Z3498,Z3498⟩⟩,⟨⟨Z921,(R (R (R Z4941 u14 14) u78 78) u90 90),Z921,Z921⟩,⟨Z1735,(R Z5545 u114 114),Z1735,Z1735⟩,⟨(R Z2582 u52 52),(R (R Z6749 u68 68) u75 75),(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3670,(R Z7262 u75 75),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z3975 u14 14) u78 78),(R Z7578 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1187,(R (R Z5067 u84 84) u114 114),Z1187,Z1187⟩,⟨(R u7 Z1984 7),(R Z5957 u68 68),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z3029 57),(R (R Z6868 u68 68) u119 119),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z460,(R Z4293 u90 90),Z460,Z460⟩,⟨(R Z1469 u30 30),Z5227,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u108 (R u107 Z2220 107) 108),Z6262,(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,⟨Z3324,Z7017,Z3324,Z3324⟩⟩,⟨⟨(R (R Z779 u8 8) u14 14),Z4827,(R (R Z779 u8 8) u14 14),(R (R Z779 u8 8) u14 14)⟩,⟨Z1633,(R Z5381 u90 90),Z1633,Z1633⟩,⟨Z2429,Z6602,Z2429,Z2429⟩,⟨Z3531,(R Z7162 u119 119),Z3531,Z3531⟩⟩,⟨⟨Z969,(R (R Z4961 u14 14) u78 78),Z969,Z969⟩,⟨(R Z1787 u43 43),(R Z5602 u114 114),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u116 Z2649 116),(R Z6772 u68 68),(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3737,(R Z7333 u28 28),Z3737,Z3737⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3757,Z7372,(R u1 Z5 1)⟩,⟨(R (R Z992 u28 28) u52 52),(R (R Z4968 u14 14) u78 78),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u107 Z1808 107),Z5616,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R u120 (R u116 Z2698 116) 120),(R Z6779 u68 68),(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4022,(R Z7589 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1207 u8 8) u56 56),(R (R Z5074 u84 84) u90 90),(R (R Z1207 u8 8) u56 56),(R (R Z1207 u8 8) u56 56)⟩,⟨(R u7 Z1993 7),(R Z5969 u68 68),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 (R u107 Z3047 107) 121),(R (R Z6882 u68 68) u119 119),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R Z488 u78 78),Z4342,(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1476,Z5247,Z1476,Z1476⟩,⟨(R u107 (R Z2241 u75 75) 107),Z6306,(R u107 (R Z2241 u75 75) 107),(R u107 (R Z2241 u75 75) 107)⟩,⟨Z3339,(R Z7042 u75 75),Z3339,Z3339⟩⟩,⟨⟨Z801,Z4841,Z801,Z801⟩,⟨Z1640,(R (R Z5397 u90 90) u114 114),Z1640,Z1640⟩,⟨Z2437,Z6618,Z2437,Z2437⟩,⟨Z3550,(R Z7183 u75 75),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3813,(R Z7434 u28 28),(R u65 Z25 65)⟩,⟨Z1079,(R (R Z4990 u14 14) u78 78),Z1079,Z1079⟩,⟨(R u108 Z1855 108),Z5670,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R (R Z2847 u53 53) u56 56),(R Z6801 u68 68),(R (R Z2847 u53 53) u56 56),(R (R Z2847 u53 53) u56 56)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4073 u14 14) u78 78),(R Z7633 u28 28),(R u7 Z315 7)⟩,⟨(R u121 Z1276 121),(R Z5120 u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2053 u8 8) u56 56),(R (R Z6026 u68 68) u119 119),(R (R Z2053 u8 8) u56 56),(R (R Z2053 u8 8) u56 56)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z6902 u75 75),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z557,(R Z4531 u114 114),Z557,Z557⟩,⟨(R (R Z1547 u78 78) u90 90),(R Z5319 u90 90),(R (R Z1547 u78 78) u90 90),(R (R Z1547 u78 78) u90 90)⟩,⟨(R u108 Z2294 108),Z6374,(R u108 Z2294 108),(R u108 Z2294 108)⟩,⟨Z3386,Z7075,Z3386,Z3386⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R Z4908 u14 14) u78 78) u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1659,Z5452,Z1659,Z1659⟩,⟨(R u108 Z2481 108),(R Z6716 u68 68),(R u108 Z2481 108),(R u108 Z2481 108)⟩,⟨Z3606,(R Z7208 u75 75),Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3861,Z7469,(R u1 Z41 1)⟩,⟨Z1116,(R (R Z5013 u14 14) u78 78),Z1116,Z1116⟩,⟨Z1925,Z5725,Z1925,Z1925⟩,⟨(R u57 Z2944 57),(R Z6830 u68 68),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4103 u14 14) u78 78),(R Z7735 u28 28),(R u71 Z332 71)⟩,⟨(R Z1363 u28 28),(R Z5171 u84 84),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u57 Z2089 57),Z6114,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R Z3233 u64 64),(R Z6936 u28 28),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z644,(R (R Z4738 u14 14) u78 78),Z644,Z644⟩,⟨Z1581,(R Z5340 u90 90),Z1581,Z1581⟩,⟨(R Z2344 u125 125),(R Z6446 u119 119),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3443,Z7101,Z3443,Z3443⟩⟩,⟨⟨Z884,(R (R Z4927 u14 14) u78 78),Z884,Z884⟩,⟨Z1713,Z5521,Z1713,Z1713⟩,⟨(R u57 Z2509 57),(R Z6735 u68 68),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3645,(R (R Z7247 u75 75) u119 119),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3883,(R Z7524 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1148 7),(R (R (R Z5045 u14 14) u78 78) u114 114),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1961,Z5821,Z1961,Z1961⟩,⟨Z2965,(R Z6851 u68 68),Z2965,Z2965⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4166 u84 84) u114 114),Z7809,(R u1 Z402 1)⟩,⟨Z1426,(R Z5203 u90 90),Z1426,Z1426⟩,⟨(R Z2160 u44 44),(R Z6190 u75 75),(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R u126 Z3303 126),(R Z6972 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u7 Z725 7),(R Z4787 u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1601,(R Z5365 u90 90),Z1601,Z1601⟩,⟨(R Z2396 u78 78),(R Z6538 u28 28),(R Z2396 u78 78),(R Z2396 u78 78)⟩,⟨Z3506,(R (R Z7136 u28 28) u119 119),Z3506,Z3506⟩⟩,⟨⟨Z935,(R (R (R Z4947 u14 14) u78 78) u90 90),Z935,Z935⟩,⟨Z1751,Z5565,Z1751,Z1751⟩,⟨Z2629,(R (R (R Z6754 u28 28) u68 68) u75 75),Z2629,Z2629⟩,⟨Z3690,(R (R Z7271 u75 75) u119 119),Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3763,(R Z7401 u28 28),(R u1 Z12 1)⟩,⟨(R Z1046 u53 53),(R (R (R Z4973 u14 14) u78 78) u114 114),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1822,(R Z5638 u114 114),Z1822,Z1822⟩,⟨(R u117 Z2764 117),(R Z6784 u68 68),(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R (R Z269 u8 8) u14 14),Z4046,(R Z7594 u28 28),(R (R Z269 u8 8) u14 14)⟩,⟨(R u120 Z1223 120),(R (R Z5080 u84 84) u90 90),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u71 Z2007 71),(R Z5978 u68 68),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z3057 121),Z6887,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R (R Z492 u78 78) u90 90),Z4395,(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨Z1484,Z5266,Z1484,Z1484⟩,⟨(R u108 (R u107 Z2272 107) 108),Z6318,(R u108 (R u107 Z2272 107) 108),(R u108 (R u107 Z2272 107) 108)⟩,⟨Z3353,(R Z7047 u75 75),Z3353,Z3353⟩⟩,⟨⟨(R Z806 u78 78),Z4848,(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1644,(R (R Z5406 u90 90) u114 114),Z1644,Z1644⟩,⟨Z2441,Z6642,Z2441,Z2441⟩,⟨Z3568,(R Z7191 u75 75),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3824,(R Z7444 u28 28),(R u65 Z29 65)⟩,⟨(R Z1097 u30 30),(R (R Z4995 u14 14) u78 78),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1871,Z5685,Z1871,Z1871⟩,⟨(R Z2851 u53 53),(R Z6810 u68 68),(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4079 u14 14) u78 78),(R Z7689 u28 28),(R u71 Z319 71)⟩,⟨(R Z1282 u90 90),(R Z5128 u84 84),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u120 Z2059 120),Z6046,(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u62 Z3191 62),(R (R Z6907 u28 28) u75 75),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u108 Z585 108),Z4582,(R u108 Z585 108),(R u108 Z585 108)⟩,⟨Z1556,(R Z5325 u90 90),Z1556,Z1556⟩,⟨Z2310,Z6390,Z2310,Z2310⟩,⟨Z3413,Z7082,Z3413,Z3413⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R Z4913 u14 14) u78 78) u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u1 Z1674 1),Z5472,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u108 Z2487 108),(R Z6720 u68 68),(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3613,(R Z7216 u75 75),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3866,Z7494,(R u1 Z45 1)⟩,⟨(R Z1126 u118 118),(R (R Z5019 u14 14) u78 78),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z1935,Z5736,Z1935,Z1935⟩,⟨(R u57 Z2948 57),(R Z6834 u68 68),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4116 u14 14) u78 78),(R Z7742 u28 28),(R u71 Z364 71)⟩,⟨Z1369,(R (R Z5178 u84 84) u114 114),Z1369,Z1369⟩,⟨(R u121 Z2115 121),(R Z6131 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3256,Z6946,Z3256,Z3256⟩⟩,⟨⟨(R Z650 u78 78),(R (R Z4743 u14 14) u78 78),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1585,(R Z5345 u90 90),Z1585,Z1585⟩,⟨(R u62 Z2351 62),Z6475,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3469,(R Z7118 u28 28),Z3469,Z3469⟩⟩,⟨⟨(R (R (R Z912 u84 84) u90 90) u114 114),(R (R Z4932 u14 14) u78 78),(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨Z1720,Z5527,Z1720,Z1720⟩,⟨(R u121 Z2548 121),(R Z6740 u68 68),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3656,(R (R Z7251 u28 28) u75 75),Z3656,Z3656⟩⟩⟩,⟨⟨⟨Z161,(R Z3903 u84 84),Z7536,Z161⟩,⟨(R u71 Z1163 71),(R (R Z5057 u84 84) u90 90),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z1971 u118 118),Z5831,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z6857 u68 68),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u65 Z430 65),Z4199,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5209,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u108 Z2166 108),(R Z6206 u75 75),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3317,(R Z6992 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R u71 Z745 71),Z4800,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1605,(R Z5371 u90 90),Z1605,Z1605⟩,⟨Z2409,(R (R Z6566 u28 28) u119 119),Z2409,Z2409⟩,⟨Z3517,Z7149,Z3517,Z3517⟩⟩,⟨⟨Z942,(R (R Z4953 u14 14) u78 78),Z942,Z942⟩,⟨(R Z1761 u114 114),(R Z5576 u114 114),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R Z2636 u52 52),(R (R Z6759 u68 68) u75 75),(R Z2636 u52 52),(R Z2636 u52 52)⟩,⟨Z3708,(R Z7284 u75 75),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3776,Z7406,(R u1 Z16 1)⟩,⟨(R u117 Z1056 117),(R (R Z4979 u14 14) u78 78),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R (R Z1843 u44 44) u52 52),Z5655,(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),(R Z6788 u68 68),(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩⟩,⟨⟨Z292,(R (R Z4054 u14 14) u78 78),Z7606,Z292⟩,⟨Z1235,(R (R Z5086 u84 84) u90 90),Z1235,Z1235⟩,⟨(R u71 Z2018 71),(R Z5994 u68 68),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3071,(R Z6891 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R Z515 u43 43),Z4442,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R Z1495 u125 125),(R Z5292 u114 114),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u108 (R u107 Z2276 107) 108),(R Z6346 u119 119),(R u108 (R u107 Z2276 107) 108),(R u108 (R u107 Z2276 107) 108)⟩,⟨Z3372,Z7055,Z3372,Z3372⟩⟩,⟨⟨(R Z810 u78 78),Z4863,(R Z810 u78 78),(R Z810 u78 78)⟩,⟨Z1651,Z5424,Z1651,Z1651⟩,⟨Z2451,(R Z6670 u119 119),Z2451,Z2451⟩,⟨Z3574,(R Z7195 u75 75),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3835,(R Z7448 u28 28),(R u65 Z33 65)⟩,⟨Z1103,(R (R Z5001 u14 14) u78 78),Z1103,Z1103⟩,⟨Z1899,Z5691,Z1899,Z1899⟩,⟨(R u120 Z2924 120),(R Z6815 u68 68),(R u120 Z2924 120),(R u120 Z2924 120)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4089 u14 14) u78 78),Z7705,(R u71 Z324 71)⟩,⟨(R Z1312 u28 28),(R Z5138 u84 84),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2069,Z6070,Z2069,Z2069⟩,⟨(R u126 Z3203 126),(R Z6912 u75 75),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z599,Z4666,Z599,Z599⟩,⟨Z1563,(R Z5329 u90 90),Z1563,Z1563⟩,⟨Z2320,Z6406,Z2320,Z2320⟩,⟨Z3425,Z7087,Z3425,Z3425⟩⟩,⟨⟨Z864,(R (R (R Z4919 u14 14) u78 78) u84 84),Z864,Z864⟩,⟨(R u65 Z1694 65),Z5493,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u108 Z2493 108),(R Z6725 u68 68),(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3618,(R Z7222 u75 75),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3875,Z7503,(R u65 Z69 65)⟩,⟨(R u7 Z1132 7),(R (R Z5031 u14 14) u78 78),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1946,Z5752,Z1946,Z1946⟩,⟨(R u121 Z2953 121),(R (R Z6841 u28 28) u68 68),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R Z386 u68 68),(R Z4131 u84 84),(R Z7748 u28 28),(R Z386 u68 68)⟩,⟨Z1378,(R Z5194 u90 90),Z1378,Z1378⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6150,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R (R Z3261 u119 119) u125 125),(R Z6958 u119 119),(R (R Z3261 u119 119) u125 125),(R (R Z3261 u119 119) u125 125)⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4749 u14 14) u78 78),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1590,(R Z5353 u90 90),Z1590,Z1590⟩,⟨(R u62 Z2362 62),Z6499,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3475,Z7123,Z3475,Z3475⟩⟩,⟨⟨(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z4938 u14 14) u78 78) u90 90),(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨Z1729,Z5535,Z1729,Z1729⟩,⟨Z2567,(R Z6745 u68 68),Z2567,Z2567⟩,⟨Z3665,(R Z7257 u75 75),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3947,Z7549,(R Z166 u8 8)⟩,⟨Z1182,(R Z5061 u84 84),Z1182,Z1182⟩,⟨(R Z1976 u118 118),(R Z5862 u114 114),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u57 Z3019 57),(R Z6863 u68 68),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z443,(R Z4266 u90 90),Z443,Z443⟩,⟨(R (R Z1446 u84 84) u90 90),Z5222,(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨Z2187,(R (R Z6230 u75 75) u119 119),Z2187,Z2187⟩,⟨Z3321,Z7009,Z3321,Z3321⟩⟩,⟨⟨Z764,Z4815,Z764,Z764⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5376 u90 90) u114 114),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2426 u43 43),Z6583,(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3525,Z7155,Z3525,Z3525⟩⟩,⟨⟨(R Z966 u84 84),(R (R Z4958 u14 14) u78 78),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1765,Z5596,Z1765,Z1765⟩,⟨(R u116 Z2643 116),(R Z6766 u68 68),(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3715,Z7299,Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3783,Z7415,(R u65 Z20 65)⟩,⟨(R u117 Z1067 117),(R (R Z4984 u14 14) u78 78),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u116 Z1847 116),Z5664,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u62 Z2792 62),(R (R Z6796 u28 28) u68 68),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R Z297 u78 78),(R (R (R Z4059 u14 14) u78 78) u90 90),Z7612,(R Z297 u78 78)⟩,⟨(R u57 Z1245 57),(R Z5104 u84 84),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2031,(R Z6009 u68 68),Z2031,Z2031⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),Z6895,(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64)⟩⟩,⟨⟨Z546,Z4472,Z546,Z546⟩,⟨(R Z1499 u125 125),(R Z5302 u114 114),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u108 Z2281 108),(R Z6363 u28 28),(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨Z3378,Z7069,Z3378,Z3378⟩⟩,⟨⟨(R u1 Z821 1),(R (R (R Z4904 u14 14) u78 78) u84 84),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1655,(R Z5437 u114 114),Z1655,Z1655⟩,⟨(R (R Z2475 u44 44) u64 64),(R Z6706 u119 119),(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,⟨Z3591,(R Z7202 u75 75),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3854,Z7463,(R u1 Z37 1)⟩,⟨Z1108,(R (R (R Z5006 u14 14) u78 78) u114 114),Z1108,Z1108⟩,⟨(R u117 Z1905 117),Z5707,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u57 Z2940 57),(R Z6822 u68 68),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z328 71),(R (R (R Z4097 u14 14) u78 78) u114 114),(R Z7711 u119 119),(R u71 Z328 71)⟩,⟨Z1358,(R (R Z5151 u84 84) u114 114),Z1358,Z1358⟩,⟨(R u120 Z2075 120),(R Z6098 u119 119),(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u126 (R (R Z3210 u118 118) u125 125) 126),Z6925,(R u126 (R (R Z3210 u118 118) u125 125) 126),(R u126 (R (R Z3210 u118 118) u125 125) 126)⟩⟩,⟨⟨(R Z621 u14 14),(R (R Z4734 u14 14) u78 78),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1572,(R (R Z5334 u90 90) u114 114),Z1572,Z1572⟩,⟨Z2332,Z6422,Z2332,Z2332⟩,⟨Z3434,Z7096,Z3434,Z3434⟩⟩,⟨⟨Z875,(R (R Z4923 u14 14) u78 78),Z875,Z875⟩,⟨(R u65 Z1701 65),Z5513,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u108 Z2499 108),(R (R Z6731 u68 68) u75 75),(R u108 Z2499 108),(R u108 Z2499 108)⟩,⟨Z3633,(R Z7240 u75 75),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3879,Z7515,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1141 7),(R (R Z5037 u14 14) u78 78),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1954,(R Z5777 u114 114),Z1954,Z1954⟩,⟨(R u121 Z2961 121),(R (R (R Z6847 u28 28) u68 68) u119 119),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u1 Z395 1),(R Z4150 u84 84),(R Z7754 u28 28),(R u1 Z395 1)⟩,⟨(R Z1390 u75 75),(R Z5198 u90 90),(R Z1390 u75 75),(R Z1390 u75 75)⟩,⟨Z2136,(R Z6178 u75 75),Z2136,Z2136⟩,⟨(R u126 Z3293 126),Z6964,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4762 u84 84) u114 114),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1595,(R Z5358 u90 90),Z1595,Z1595⟩,⟨(R u126 Z2382 126),Z6522,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3500,(R Z7130 u28 28),Z3500,Z3500⟩⟩,⟨⟨Z922,(R (R (R Z4942 u14 14) u78 78) u90 90),Z922,Z922⟩,⟨Z1736,Z5550,Z1736,Z1736⟩,⟨(R Z2584 u52 52),(R (R Z6750 u68 68) u75 75),(R Z2584 u52 52),(R Z2584 u52 52)⟩,⟨Z3672,(R Z7265 u75 75),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z3978 u84 84),Z7580,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1193,(R Z5068 u84 84),Z1193,Z1193⟩,⟨(R u7 Z1986 7),(R Z5958 u68 68),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z3031 57),(R Z6869 u68 68),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R Z461 u14 14),(R Z4294 u90 90),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R Z1470 u30 30),(R Z5229 u114 114),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u108 (R u107 Z2221 107) 108),Z6270,(R u108 (R u107 Z2221 107) 108),(R u108 (R u107 Z2221 107) 108)⟩,⟨Z3326,(R Z7026 u119 119),Z3326,Z3326⟩⟩,⟨⟨(R (R Z780 u8 8) u14 14),Z4828,(R (R Z780 u8 8) u14 14),(R (R Z780 u8 8) u14 14)⟩,⟨Z1634,(R Z5390 u90 90),Z1634,Z1634⟩,⟨Z2430,Z6606,Z2430,Z2430⟩,⟨Z3534,(R Z7166 u119 119),Z3534,Z3534⟩⟩,⟨⟨Z971,(R (R Z4964 u14 14) u78 78),Z971,Z971⟩,⟨Z1788,Z5606,Z1788,Z1788⟩,⟨Z2655,(R Z6773 u68 68),Z2655,Z2655⟩,⟨Z3739,(R Z7354 u28 28),Z3739,Z3739⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3759,Z7378,(R u1 Z6 1)⟩,⟨(R (R Z996 u28 28) u52 52),(R (R Z4969 u14 14) u78 78),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z1814,Z5625,Z1814,Z1814⟩,⟨(R u116 Z2700 116),(R Z6780 u68 68),(R u116 Z2700 116),(R u116 Z2700 116)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4026 u114 114),(R Z7590 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u120 Z1212 120),(R (R Z5075 u84 84) u90 90),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u7 Z1995 7),(R Z5970 u68 68),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z3048 121),(R Z6884 u75 75),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R (R Z489 u78 78) u90 90),(R Z4347 u114 114),(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨Z1478,(R Z5252 u114 114),Z1478,Z1478⟩,⟨(R u108 (R u107 Z2269 107) 108),(R Z6309 u28 28),(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,⟨Z3341,(R (R Z7043 u28 28) u75 75),Z3341,Z3341⟩⟩,⟨⟨Z803,Z4842,Z803,Z803⟩,⟨Z1641,(R Z5401 u90 90),Z1641,Z1641⟩,⟨(R u107 Z2438 107),(R Z6626 u119 119),(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3563,(R Z7185 u75 75),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3818,Z7436,(R u65 Z26 65)⟩,⟨Z1082,(R (R Z4991 u14 14) u78 78),Z1082,Z1082⟩,⟨(R u116 Z1856 116),Z5671,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R (R Z2848 u53 53) u56 56),(R Z6807 u68 68),(R (R Z2848 u53 53) u56 56),(R (R Z2848 u53 53) u56 56)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4074 u14 14) u78 78),(R Z7647 u28 28),(R u7 Z316 7)⟩,⟨(R u121 Z1277 121),(R (R Z5121 u84 84) u114 114),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2054 u8 8) u56 56),Z6030,(R (R Z2054 u8 8) u56 56),(R (R Z2054 u8 8) u56 56)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z6903 u75 75),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),(R Z4566 u114 114),(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨Z1553,(R Z5320 u90 90),Z1553,Z1553⟩,⟨Z2295,Z6378,Z2295,Z2295⟩,⟨Z3388,Z7076,Z3388,Z3388⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R Z4909 u14 14) u78 78) u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u1 Z1663 1),(R Z5458 u114 114),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2482,(R Z6717 u68 68),Z2482,Z2482⟩,⟨Z3610,(R Z7210 u75 75),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3862,Z7474,(R u1 Z42 1)⟩,⟨Z1119,(R (R Z5014 u14 14) u78 78),Z1119,Z1119⟩,⟨Z1928,(R Z5726 u114 114),Z1928,Z1928⟩,⟨(R u57 Z2945 57),(R Z6831 u68 68),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4113 u14 14) u78 78),(R Z7736 u28 28),(R u71 Z333 71)⟩,⟨(R Z1364 u28 28),(R (R Z5172 u84 84) u114 114),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u57 Z2100 57),Z6118,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R Z3234 u64 64),Z6939,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R Z646 u78 78),(R (R Z4739 u14 14) u78 78),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1582,(R Z5341 u90 90),Z1582,Z1582⟩,⟨(R Z2345 u125 125),(R Z6447 u119 119),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3445,Z7102,Z3445,Z3445⟩⟩,⟨⟨Z887,(R (R Z4929 u14 14) u78 78),Z887,Z887⟩,⟨Z1714,Z5522,Z1714,Z1714⟩,⟨(R Z2530 u53 53),(R Z6737 u68 68),(R Z2530 u53 53),(R Z2530 u53 53)⟩,⟨Z3647,(R (R Z7248 u28 28) u75 75),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3886,(R Z7526 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1149 7),(R (R (R Z5046 u14 14) u78 78) u114 114),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1963,Z5822,Z1963,Z1963⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6853 u68 68),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4172 u84 84),(R Z7811 u119 119),(R u65 Z418 65)⟩,⟨Z1427,(R Z5206 u90 90),Z1427,Z1427⟩,⟨Z2161,(R Z6191 u75 75),Z2161,Z2161⟩,⟨(R u126 (R u120 Z3304 120) 126),Z6976,(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨(R u71 Z733 71),(R Z4792 u90 90),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1602,(R Z5366 u90 90),Z1602,Z1602⟩,⟨Z2401,(R Z6542 u28 28),Z2401,Z2401⟩,⟨Z3509,Z7145,Z3509,Z3509⟩⟩,⟨⟨Z938,(R (R (R Z4950 u14 14) u78 78) u90 90),Z938,Z938⟩,⟨Z1756,(R Z5566 u114 114),Z1756,Z1756⟩,⟨Z2632,(R (R Z6756 u68 68) u75 75),Z2632,Z2632⟩,⟨Z3691,(R Z7273 u75 75),Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3764,Z7402,(R u1 Z13 1)⟩,⟨(R Z1049 u53 53),(R (R Z4974 u14 14) u78 78),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1825,(R Z5641 u114 114),Z1825,Z1825⟩,⟨(R (R (R (R u117 Z2766 117) u118 118) u119 119) u125 125),(R Z6785 u68 68),(R (R (R (R u117 Z2766 117) u118 118) u119 119) u125 125),(R (R (R (R u117 Z2766 117) u118 118) u119 119) u125 125)⟩⟩,⟨⟨(R Z270 u8 8),(R (R (R Z4050 u14 14) u78 78) u84 84),(R (R Z7596 u28 28) u119 119),(R Z270 u8 8)⟩,⟨(R u120 Z1224 120),(R (R Z5081 u84 84) u90 90),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u71 Z2010 71),(R Z5982 u68 68),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z6888,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨Z496,(R Z4399 u114 114),Z496,Z496⟩,⟨Z1485,Z5267,Z1485,Z1485⟩,⟨(R u108 (R u107 Z2273 107) 108),Z6322,(R u108 (R u107 Z2273 107) 108),(R u108 (R u107 Z2273 107) 108)⟩,⟨Z3355,(R Z7048 u75 75),Z3355,Z3355⟩⟩,⟨⟨(R Z807 u78 78),Z4849,(R Z807 u78 78),(R Z807 u78 78)⟩,⟨Z1646,(R (R Z5407 u90 90) u114 114),Z1646,Z1646⟩,⟨Z2443,(R Z6650 u119 119),Z2443,Z2443⟩,⟨Z3569,(R (R Z7192 u28 28) u75 75),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3825,(R Z7445 u28 28),(R u65 Z30 65)⟩,⟨(R Z1098 u30 30),(R (R (R Z4996 u14 14) u78 78) u114 114),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1893,Z5686,Z1893,Z1893⟩,⟨(R u120 (R u116 Z2921 116) 120),(R Z6811 u68 68),(R u120 (R u116 Z2921 116) 120),(R u120 (R u116 Z2921 116) 120)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4081 u14 14) u78 78),(R Z7690 u28 28),(R u71 Z320 71)⟩,⟨Z1296,(R (R Z5132 u84 84) u114 114),Z1296,Z1296⟩,⟨(R u120 Z2062 120),Z6050,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R Z6909 u75 75),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u108 Z588 108),Z4624,(R u108 Z588 108),(R u108 Z588 108)⟩,⟨Z1557,(R Z5326 u90 90),Z1557,Z1557⟩,⟨Z2316,(R Z6398 u119 119),Z2316,Z2316⟩,⟨Z3415,Z7084,Z3415,Z3415⟩⟩,⟨⟨(R u65 Z853 65),(R (R (R Z4914 u14 14) u78 78) u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u1 Z1675 1),Z5481,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2488,(R (R Z6721 u28 28) u68 68),Z2488,Z2488⟩,⟨Z3614,(R (R Z7217 u28 28) u75 75),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3868,Z7496,(R u65 Z66 65)⟩,⟨(R Z1127 u118 118),(R (R Z5020 u14 14) u78 78),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z1936,Z5737,Z1936,Z1936⟩,⟨(R u121 Z2949 121),(R (R Z6838 u68 68) u119 119),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4119 u14 14) u78 78),(R Z7743 u28 28),(R u71 Z368 71)⟩,⟨Z1372,(R (R Z5181 u84 84) u114 114),Z1372,Z1372⟩,⟨(R u121 Z2117 121),Z6138,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R Z3258 u119 119) u125 125),Z6948,(R (R Z3258 u119 119) u125 125),(R (R Z3258 u119 119) u125 125)⟩⟩,⟨⟨Z651,(R (R Z4744 u14 14) u78 78),Z651,Z651⟩,⟨Z1586,(R (R Z5346 u90 90) u114 114),Z1586,Z1586⟩,⟨(R u62 Z2354 62),(R Z6490 u119 119),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3470,Z7120,Z3470,Z3470⟩⟩,⟨⟨(R (R Z913 u84 84) u114 114),(R (R Z4935 u14 14) u78 78),(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨Z1723,Z5531,Z1723,Z1723⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6741 u68 68),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3658,(R (R Z7252 u28 28) u75 75),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3915,Z7539,(R Z162 u8 8)⟩,⟨(R u71 Z1167 71),(R Z5058 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z1973 u118 118),Z5837,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6858 u68 68),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u65 Z431 65),Z4214,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1443 u90 90),Z5211,(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨(R u108 Z2173 108),(R Z6210 u75 75),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z3318,(R Z6994 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R u71 Z746 71),Z4803,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1606,(R Z5372 u90 90),Z1606,Z1606⟩,⟨Z2411,(R (R Z6567 u28 28) u119 119),Z2411,Z2411⟩,⟨Z3519,(R Z7151 u119 119),Z3519,Z3519⟩⟩,⟨⟨Z943,(R (R Z4954 u14 14) u78 78),Z943,Z943⟩,⟨(R Z1762 u114 114),Z5586,(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨(R Z2637 u52 52),(R (R Z6761 u68 68) u75 75),(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3710,(R (R Z7286 u75 75) u119 119),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3778,(R Z7410 u119 119),(R u1 Z17 1)⟩,⟨(R u117 Z1058 117),(R (R Z4980 u14 14) u78 78),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R (R Z1844 u44 44) u52 52),Z5656,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R (R (R u117 Z2771 117) u119 119) u125 125),(R Z6790 u68 68),(R (R (R u117 Z2771 117) u119 119) u125 125),(R (R (R u117 Z2771 117) u119 119) u125 125)⟩⟩,⟨⟨(R Z294 u78 78),(R (R Z4055 u14 14) u78 78),Z7607,(R Z294 u78 78)⟩,⟨(R u57 Z1239 57),(R (R Z5087 u84 84) u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u71 Z2021 71),(R Z5998 u68 68),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R (R Z3092 u44 44) u52 52) u64 64),Z6892,(R (R (R Z3092 u44 44) u52 52) u64 64),(R (R (R Z3092 u44 44) u52 52) u64 64)⟩⟩,⟨⟨(R Z517 u43 43),Z4467,(R Z517 u43 43),(R Z517 u43 43)⟩,⟨(R Z1496 u125 125),Z5296,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u108 (R u107 Z2277 107) 108),Z6350,(R u108 (R u107 Z2277 107) 108),(R u108 (R u107 Z2277 107) 108)⟩,⟨Z3373,Z7057,Z3373,Z3373⟩⟩,⟨⟨Z811,Z4867,Z811,Z811⟩,⟨Z1652,(R Z5425 u114 114),Z1652,Z1652⟩,⟨Z2454,Z6678,Z2454,Z2454⟩,⟨Z3575,(R Z7197 u75 75),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3837,(R Z7450 u28 28),(R u65 Z34 65)⟩,⟨Z1104,(R (R Z5002 u14 14) u78 78),Z1104,Z1104⟩,⟨(R u117 Z1900 117),(R Z5693 u114 114),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u120 (R (R Z2928 u118 118) u119 119) 120),(R (R Z6817 u68 68) u119 119),(R u120 (R (R Z2928 u118 118) u119 119) 120),(R u120 (R (R Z2928 u118 118) u119 119) 120)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4091 u14 14) u78 78),Z7706,(R u71 Z325 71)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z5142 u84 84) u114 114),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u120 Z2070 120),Z6074,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u126 Z3205 126),(R Z6914 u75 75),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z615,Z4670,Z615,Z615⟩,⟨Z1566,(R Z5330 u90 90),Z1566,Z1566⟩,⟨Z2323,(R Z6410 u28 28),Z2323,Z2323⟩,⟨Z3427,Z7090,Z3427,Z3427⟩⟩,⟨⟨Z866,(R (R (R Z4920 u14 14) u78 78) u84 84),Z866,Z866⟩,⟨(R u65 Z1695 65),(R Z5494 u114 114),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2495,(R Z6726 u68 68),Z2495,Z2495⟩,⟨Z3619,(R Z7224 u75 75),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3876,(R Z7512 u28 28),(R u65 Z70 65)⟩,⟨(R u7 Z1135 7),(R (R Z5034 u14 14) u78 78),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1949,(R Z5762 u114 114),Z1949,Z1949⟩,⟨(R u121 Z2955 121),(R (R Z6842 u28 28) u68 68),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z387,(R Z4135 u84 84),(R Z7749 u28 28),Z387⟩,⟨Z1385,(R Z5195 u90 90),Z1385,Z1385⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6151,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R (R Z3263 u119 119) u125 125),Z6960,(R (R Z3263 u119 119) u125 125),(R (R Z3263 u119 119) u125 125)⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4750 u14 14) u78 78),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1591,(R Z5355 u90 90),Z1591,Z1591⟩,⟨(R u62 Z2365 62),Z6502,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3477,(R Z7127 u119 119),Z3477,Z3477⟩⟩,⟨⟨Z917,(R (R (R Z4939 u14 14) u78 78) u90 90),Z917,Z917⟩,⟨Z1732,(R Z5536 u114 114),Z1732,Z1732⟩,⟨Z2579,(R (R Z6747 u68 68) u119 119),Z2579,Z2579⟩,⟨Z3666,(R Z7258 u75 75),Z3666,Z3666⟩⟩⟩,⟨⟨⟨Z194,(R (R Z3973 u14 14) u78 78),Z7558,Z194⟩,⟨Z1183,(R Z5062 u84 84),Z1183,Z1183⟩,⟨Z1977,Z5923,Z1977,Z1977⟩,⟨(R u57 Z3020 57),(R Z6864 u68 68),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z450,(R Z4284 u90 90),Z450,Z450⟩,⟨Z1447,Z5223,Z1447,Z1447⟩,⟨(R u108 (R u107 Z2216 107) 108),Z6251,(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,⟨Z3322,Z7011,Z3322,Z3322⟩⟩,⟨⟨Z768,Z4818,Z768,Z768⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5377 u90 90),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R Z2427 u43 43),(R Z6598 u119 119),(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3528,(R Z7157 u119 119),Z3528,Z3528⟩⟩,⟨⟨(R Z967 u84 84),(R (R Z4959 u14 14) u78 78),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1768,Z5600,Z1768,Z1768⟩,⟨(R u116 Z2647 116),(R (R Z6769 u28 28) u68 68),(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3733,(R Z7310 u28 28),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3784,Z7416,(R u65 Z21 65)⟩,⟨Z1070,(R (R (R Z4985 u14 14) u78 78) u114 114),Z1070,Z1070⟩,⟨(R u108 Z1849 108),Z5665,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R (R Z2795 u53 53) u56 56),(R Z6798 u68 68),(R (R Z2795 u53 53) u56 56),(R (R Z2795 u53 53) u56 56)⟩⟩,⟨⟨(R Z298 u78 78),(R (R Z4063 u14 14) u78 78),Z7613,(R Z298 u78 78)⟩,⟨(R u57 Z1248 57),(R Z5107 u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2035,(R Z6010 u68 68),Z2035,Z2035⟩,⟨(R u116 (R u108 Z3105 108) 116),Z6896,(R u116 (R u108 Z3105 108) 116),(R u116 (R u108 Z3105 108) 116)⟩⟩,⟨⟨Z547,(R Z4490 u114 114),Z547,Z547⟩,⟨(R u126 Z1530 126),(R Z5313 u90 90),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u108 Z2283 108),Z6366,(R u108 Z2283 108),(R u108 Z2283 108)⟩,⟨Z3382,Z7071,Z3382,Z3382⟩⟩,⟨⟨(R u1 Z823 1),(R (R (R (R Z4905 u14 14) u78 78) u84 84) u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1656,Z5441,Z1656,Z1656⟩,⟨(R (R Z2477 u44 44) u64 64),(R Z6713 u68 68),(R (R Z2477 u44 44) u64 64),(R (R Z2477 u44 44) u64 64)⟩,⟨Z3593,(R Z7204 u75 75),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3858,Z7465,(R u1 Z38 1)⟩,⟨Z1110,(R (R Z5007 u14 14) u78 78),Z1110,Z1110⟩,⟨(R u117 Z1911 117),Z5710,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u57 Z2941 57),(R Z6823 u68 68),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z329 71),(R (R (R Z4098 u14 14) u78 78) u114 114),Z7713,(R u71 Z329 71)⟩,⟨Z1360,(R Z5156 u84 84),Z1360,Z1360⟩,⟨(R u120 Z2076 120),(R Z6102 u75 75),(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨Z3211,Z6932,Z3211,Z3211⟩⟩,⟨⟨Z625,(R (R (R Z4735 u14 14) u78 78) u90 90),Z625,Z625⟩,⟨Z1574,(R Z5335 u90 90),Z1574,Z1574⟩,⟨Z2336,Z6426,Z2336,Z2336⟩,⟨Z3437,(R Z7097 u28 28),Z3437,Z3437⟩⟩,⟨⟨Z877,(R (R Z4924 u14 14) u78 78),Z877,Z877⟩,⟨(R u65 Z1703 65),Z5514,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2500,(R Z6732 u68 68),Z2500,Z2500⟩,⟨Z3641,(R Z7241 u75 75),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3880,Z7517,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1143 7),(R (R Z5040 u14 14) u78 78),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1955,(R Z5778 u114 114),Z1955,Z1955⟩,⟨(R u121 Z2962 121),(R Z6848 u68 68),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4151 u84 84),Z7769,(R u1 Z396 1)⟩,⟨(R Z1391 u75 75),(R Z5200 u90 90),(R Z1391 u75 75),(R Z1391 u75 75)⟩,⟨Z2143,(R Z6179 u75 75),Z2143,Z2143⟩,⟨(R u126 Z3294 126),Z6965,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R u7 Z720 7),(R Z4768 u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1597,(R Z5361 u90 90),Z1597,Z1597⟩,⟨(R u126 Z2386 126),(R Z6530 u119 119),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3501,(R Z7131 u28 28),Z3501,Z3501⟩⟩,⟨⟨Z926,(R (R (R Z4944 u14 14) u78 78) u90 90),Z926,Z926⟩,⟨Z1739,Z5559,Z1739,Z1739⟩,⟨Z2585,(R (R Z6751 u68 68) u75 75),Z2585,Z2585⟩,⟨Z3675,(R Z7266 u75 75),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4006,Z7581,(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1203 u8 8),(R Z5071 u84 84),(R Z1203 u8 8),(R Z1203 u8 8)⟩,⟨(R u7 Z1987 7),(R Z5959 u68 68),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z3033 57),(R (R Z6873 u68 68) u119 119),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z462 u14 14),(R Z4306 u90 90),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R Z1471 u30 30),Z5234,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u108 (R u107 Z2223 107) 108),(R Z6291 u119 119),(R u108 (R u107 Z2223 107) 108),(R u108 (R u107 Z2223 107) 108)⟩,⟨Z3328,(R Z7038 u75 75),Z3328,Z3328⟩⟩,⟨⟨(R Z783 u8 8),Z4837,(R Z783 u8 8),(R Z783 u8 8)⟩,⟨Z1635,(R (R Z5391 u90 90) u114 114),Z1635,Z1635⟩,⟨Z2431,Z6609,Z2431,Z2431⟩,⟨Z3545,(R Z7173 u75 75),Z3545,Z3545⟩⟩,⟨⟨Z973,(R (R Z4965 u14 14) u78 78),Z973,Z973⟩,⟨(R Z1790 u43 43),Z5607,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2659,(R Z6774 u68 68),Z2659,Z2659⟩,⟨Z3750,(R Z7355 u28 28),Z3750,Z3750⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3760,Z7398,(R u1 Z7 1)⟩,⟨Z1023,(R (R Z4971 u14 14) u78 78),Z1023,Z1023⟩,⟨Z1818,Z5627,Z1818,Z1818⟩,⟨(R u120 (R u116 Z2709 116) 120),(R Z6782 u68 68),(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩⟩,⟨⟨Z247,Z4030,(R Z7591 u28 28),Z247⟩,⟨(R u120 Z1217 120),(R (R Z5076 u84 84) u90 90),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u7 Z1996 7),(R Z5971 u68 68),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z3055 121),Z6885,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R Z490 u90 90),Z4350,(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1479,Z5258,Z1479,Z1479⟩,⟨(R u108 (R u107 Z2270 107) 108),(R Z6310 u28 28),(R u108 (R u107 Z2270 107) 108),(R u108 (R u107 Z2270 107) 108)⟩,⟨Z3351,(R Z7045 u75 75),Z3351,Z3351⟩⟩,⟨⟨Z804,(R Z4843 u114 114),Z804,Z804⟩,⟨Z1642,(R Z5402 u90 90),Z1642,Z1642⟩,⟨(R u107 Z2439 107),Z6630,(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3564,(R Z7188 u75 75),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3821,Z7437,(R u65 Z27 65)⟩,⟨Z1083,(R (R Z4992 u14 14) u78 78),Z1083,Z1083⟩,⟨(R u116 (R u108 Z1858 108) 116),Z5680,(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,⟨(R (R Z2849 u53 53) u56 56),(R (R Z6808 u28 28) u68 68),(R (R Z2849 u53 53) u56 56),(R (R Z2849 u53 53) u56 56)⟩⟩,⟨⟨(R (R u7 Z317 7) u8 8),(R (R Z4075 u14 14) u78 78),Z7668,(R (R u7 Z317 7) u8 8)⟩,⟨(R u121 Z1279 121),(R Z5126 u84 84),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2055 u8 8) u56 56),(R Z6034 u75 75),(R (R Z2055 u8 8) u56 56),(R (R Z2055 u8 8) u56 56)⟩,⟨(R u62 Z3181 62),(R Z6904 u75 75),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R Z4567 u114 114),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨Z1554,(R (R Z5321 u90 90) u114 114),Z1554,Z1554⟩,⟨Z2299,Z6382,Z2299,Z2299⟩,⟨Z3390,Z7077,Z3390,Z3390⟩⟩,⟨⟨(R u65 Z847 65),(R (R (R Z4910 u14 14) u78 78) u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u1 Z1666 1),Z5462,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u108 Z2485 108),(R Z6718 u68 68),(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3611,(R Z7212 u75 75),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3863,(R Z7491 u28 28),(R u1 Z43 1)⟩,⟨(R Z1124 u118 118),(R (R (R Z5015 u14 14) u78 78) u114 114),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z1930,Z5730,Z1930,Z1930⟩,⟨(R u57 Z2946 57),(R Z6832 u68 68),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4114 u14 14) u78 78),(R Z7738 u28 28),(R u71 Z362 71)⟩,⟨(R Z1365 u28 28),(R Z5176 u84 84),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u57 Z2102 57),Z6126,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R Z3235 u64 64),Z6940,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R Z647 u78 78),(R (R Z4740 u14 14) u78 78),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1583,(R Z5342 u90 90),Z1583,Z1583⟩,⟨(R Z2346 u125 125),Z6450,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3446,(R Z7106 u119 119),Z3446,Z3446⟩⟩,⟨⟨Z888,(R (R Z4930 u14 14) u78 78),Z888,Z888⟩,⟨Z1717,Z5524,Z1717,Z1717⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z6738 u28 28) u68 68),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3649,(R (R Z7249 u28 28) u75 75),Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z156,Z3895,(R (R Z7530 u28 28) u119 119),Z156⟩,⟨(R u71 Z1158 71),(R (R Z5049 u14 14) u78 78),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1965,(R Z5823 u114 114),Z1965,Z1965⟩,⟨(R u62 (R u57 Z2970 57) 62),(R (R Z6855 u68 68) u119 119),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4182 u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1430,(R Z5207 u90 90),Z1430,Z1430⟩,⟨(R Z2162 u44 44),(R (R Z6194 u28 28) u75 75),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u126 (R u120 Z3305 120) 126),Z6984,(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z4793 u90 90) u114 114),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1603,(R (R Z5367 u90 90) u114 114),Z1603,Z1603⟩,⟨Z2403,(R Z6550 u28 28),Z2403,Z2403⟩,⟨Z3512,Z7146,Z3512,Z3512⟩⟩,⟨⟨Z940,(R (R (R Z4951 u14 14) u78 78) u90 90),Z940,Z940⟩,⟨(R Z1759 u114 114),Z5571,(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨Z2633,(R (R Z6757 u68 68) u75 75),Z2633,Z2633⟩,⟨Z3694,(R Z7275 u75 75),Z3694,Z3694⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3765,Z7403,(R u1 Z14 1)⟩,⟨Z1051,(R (R Z4977 u14 14) u78 78),Z1051,Z1051⟩,⟨Z1831,(R Z5642 u114 114),Z1831,Z1831⟩,⟨(R (R (R (R u117 Z2767 117) u118 118) u119 119) u125 125),(R Z6786 u68 68),(R (R (R (R u117 Z2767 117) u118 118) u119 119) u125 125),(R (R (R (R u117 Z2767 117) u118 118) u119 119) u125 125)⟩⟩,⟨⟨Z286,(R (R (R Z4051 u14 14) u78 78) u84 84),Z7598,Z286⟩,⟨(R u120 Z1228 120),(R (R (R Z5082 u84 84) u90 90) u114 114),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u71 Z2012 71),(R Z5986 u68 68),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z3059 121),Z6889,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z499,Z4419,Z499,Z499⟩,⟨Z1487,Z5285,Z1487,Z1487⟩,⟨(R u108 (R u107 Z2274 107) 108),Z6330,(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,⟨Z3357,(R Z7050 u75 75),Z3357,Z3357⟩⟩,⟨⟨(R Z808 u78 78),Z4857,(R Z808 u78 78),(R Z808 u78 78)⟩,⟨Z1649,Z5420,Z1649,Z1649⟩,⟨(R u107 Z2444 107),Z6654,(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3570,(R Z7193 u75 75),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3830,(R Z7446 u28 28),(R u65 Z31 65)⟩,⟨(R Z1101 u30 30),(R (R Z4997 u14 14) u78 78),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R Z1894 u53 53),(R Z5687 u114 114),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u120 (R u116 Z2922 116) 120),(R Z6812 u68 68),(R u120 (R u116 Z2922 116) 120),(R u120 (R u116 Z2922 116) 120)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4082 u14 14) u78 78),(R (R Z7696 u28 28) u119 119),(R u71 Z321 71)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5133 u84 84),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u120 Z2064 120),Z6058,(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u126 Z3200 126),(R Z6910 u75 75),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u108 Z591 108),(R Z4627 u114 114),(R u108 Z591 108),(R u108 Z591 108)⟩,⟨Z1558,(R Z5327 u90 90),Z1558,Z1558⟩,⟨Z2318,(R Z6399 u119 119),Z2318,Z2318⟩,⟨Z3422,(R Z7085 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R u65 Z854 65),(R (R (R (R Z4915 u14 14) u78 78) u84 84) u114 114),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1689 65),(R Z5482 u114 114),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2489,(R Z6723 u68 68),Z2489,Z2489⟩,⟨Z3615,(R Z7219 u75 75),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3873,Z7501,(R u65 Z67 65)⟩,⟨(R Z1128 u118 118),(R (R Z5029 u14 14) u78 78),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z1937,(R Z5741 u114 114),Z1937,Z1937⟩,⟨(R u121 Z2951 121),(R (R Z6839 u28 28) u68 68),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4126 u84 84) u90 90),(R Z7745 u28 28),(R u71 Z369 71)⟩,⟨Z1374,(R (R Z5182 u84 84) u114 114),Z1374,Z1374⟩,⟨(R u121 Z2119 121),Z6142,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R Z3259 u119 119) u125 125),(R Z6949 u28 28),(R (R Z3259 u119 119) u125 125),(R (R Z3259 u119 119) u125 125)⟩⟩,⟨⟨Z705,(R (R (R Z4745 u14 14) u78 78) u114 114),Z705,Z705⟩,⟨Z1588,(R Z5350 u90 90),Z1588,Z1588⟩,⟨(R u62 Z2356 62),(R Z6491 u119 119),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3471,Z7121,Z3471,Z3471⟩⟩,⟨⟨(R (R (R Z914 u84 84) u90 90) u114 114),(R (R Z4936 u14 14) u78 78),(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨Z1724,Z5532,Z1724,Z1724⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6742 u68 68),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3661,(R (R Z7254 u28 28) u75 75),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3931,Z7541,(R Z163 u8 8)⟩,⟨(R u71 Z1169 71),(R Z5059 u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z1974 u118 118),(R Z5841 u114 114),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6860 u68 68),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R Z436 u75 75),(R Z4230 u114 114),(R Z436 u75 75),(R Z436 u75 75)⟩,⟨(R (R Z1444 u84 84) u90 90),(R Z5216 u114 114),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R u108 Z2175 108),(R Z6214 u75 75),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z3319,(R Z6996 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R u71 Z751 71),Z4812,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1614,(R Z5374 u90 90),Z1614,Z1614⟩,⟨Z2415,Z6570,Z2415,Z2415⟩,⟨Z3522,Z7152,Z3522,Z3522⟩⟩,⟨⟨Z961,(R (R Z4955 u14 14) u78 78),Z961,Z961⟩,⟨(R Z1763 u114 114),Z5587,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R Z2638 u52 52),(R (R (R Z6763 u68 68) u75 75) u119 119),(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3712,Z7294,Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3780,Z7412,(R u1 Z18 1)⟩,⟨(R u117 Z1062 117),(R (R Z4981 u14 14) u78 78),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1845,(R Z5657 u114 114),Z1845,Z1845⟩,⟨(R u62 Z2789 62),(R (R Z6792 u68 68) u119 119),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R Z295 u78 78),(R (R (R Z4057 u14 14) u78 78) u90 90),Z7609,(R Z295 u78 78)⟩,⟨(R u57 Z1242 57),(R (R Z5096 u84 84) u114 114),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2024 u119 119),(R Z6002 u68 68),(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z6893,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R Z518 u43 43),Z4469,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R Z1497 u125 125),(R Z5298 u114 114),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u108 (R u107 Z2278 107) 108),Z6358,(R u108 (R u107 Z2278 107) 108),(R u108 (R u107 Z2278 107) 108)⟩,⟨Z3375,Z7063,Z3375,Z3375⟩⟩,⟨⟨(R u1 Z814 1),Z4887,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1653,Z5429,Z1653,Z1653⟩,⟨Z2458,(R Z6686 u119 119),Z2458,Z2458⟩,⟨Z3579,(R Z7199 u75 75),Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z35,Z3840,Z7461,Z35⟩,⟨Z1105,(R (R Z5004 u14 14) u78 78),Z1105,Z1105⟩,⟨Z1902,(R Z5696 u114 114),Z1902,Z1902⟩,⟨(R u57 Z2938 57),(R (R Z6819 u28 28) u68 68),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4094 u14 14) u78 78),Z7707,(R u71 Z326 71)⟩,⟨Z1341,(R Z5146 u84 84),Z1341,Z1341⟩,⟨(R u120 Z2072 120),Z6082,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u126 Z3206 126),(R (R Z6916 u75 75) u119 119),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z618,(R Z4691 u114 114),Z618,Z618⟩,⟨Z1569,(R Z5332 u90 90),Z1569,Z1569⟩,⟨Z2326,(R Z6411 u28 28),Z2326,Z2326⟩,⟨Z3428,(R Z7094 u119 119),Z3428,Z3428⟩⟩,⟨⟨Z869,(R (R (R Z4921 u14 14) u78 78) u90 90),Z869,Z869⟩,⟨(R u65 Z1698 65),(R Z5498 u114 114),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u108 Z2497 108),(R Z6728 u68 68),(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3620,(R Z7230 u75 75),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3877,Z7513,(R u65 Z71 65)⟩,⟨(R u7 Z1137 7),(R (R Z5035 u14 14) u78 78),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1951,Z5767,Z1951,Z1951⟩,⟨(R u121 Z2956 121),(R (R Z6843 u28 28) u68 68),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4136 u84 84),(R Z7751 u28 28),(R u1 Z389 1)⟩,⟨(R Z1388 u75 75),(R Z5196 u90 90),(R Z1388 u75 75),(R Z1388 u75 75)⟩,⟨(R u121 Z2126 121),(R Z6166 u119 119),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3291 126),(R Z6961 u28 28),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R u7 Z714 7),(R Z4751 u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1592,(R Z5356 u90 90),Z1592,Z1592⟩,⟨(R u126 Z2377 126),Z6506,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3489,(R Z7128 u28 28),Z3489,Z3489⟩⟩,⟨⟨Z919,(R (R (R Z4940 u14 14) u78 78) u90 90),Z919,Z919⟩,⟨Z1734,Z5544,Z1734,Z1734⟩,⟨(R Z2581 u52 52),(R (R Z6748 u68 68) u75 75),(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3668,(R Z7260 u75 75),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z3974 u14 14) u78 78),(R Z7568 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1184,(R Z5066 u84 84),Z1184,Z1184⟩,⟨(R u7 Z1981 7),(R Z5954 u68 68),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3022 57),(R Z6866 u68 68),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z456,(R (R Z4291 u90 90) u114 114),Z456,Z456⟩,⟨Z1461,Z5224,Z1461,Z1461⟩,⟨(R u108 (R u107 Z2217 107) 108),(R Z6254 u28 28),(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,⟨Z3323,Z7016,Z3323,Z3323⟩⟩,⟨⟨Z777,Z4825,Z777,Z777⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5380 u90 90),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u107 Z2428 107),(R Z6599 u119 119),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3530,Z7158,Z3530,Z3530⟩⟩,⟨⟨(R Z968 u84 84),(R (R (R Z4960 u14 14) u78 78) u114 114),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1771,Z5601,Z1771,Z1771⟩,⟨(R u116 Z2648 116),(R Z6771 u68 68),(R u116 Z2648 116),(R u116 Z2648 116)⟩,⟨Z3735,(R Z7322 u28 28),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3787,Z7418,(R u65 Z22 65)⟩,⟨Z1076,(R (R Z4986 u14 14) u78 78),Z1076,Z1076⟩,⟨(R u116 Z1850 116),(R Z5666 u114 114),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨Z2842,(R Z6799 u68 68),Z2842,Z2842⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4067 u14 14) u78 78),Z7615,(R u7 Z308 7)⟩,⟨(R u57 Z1253 57),(R (R Z5109 u84 84) u114 114),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2041,(R Z6011 u68 68),Z2041,Z2041⟩,⟨(R u116 (R u108 Z3117 108) 116),Z6898,(R u116 (R u108 Z3117 108) 116),(R u116 (R u108 Z3117 108) 116)⟩⟩,⟨⟨Z548,Z4514,Z548,Z548⟩,⟨(R u126 Z1535 126),(R Z5314 u90 90),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u108 Z2286 108),Z6367,(R u108 Z2286 108),(R u108 Z2286 108)⟩,⟨Z3384,(R Z7072 u28 28),Z3384,Z3384⟩⟩,⟨⟨Z833,(R (R (R Z4906 u14 14) u78 78) u84 84),Z833,Z833⟩,⟨Z1657,Z5442,Z1657,Z1657⟩,⟨(R (R Z2479 u44 44) u64 64),(R (R Z6714 u68 68) u75 75),(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3595,(R (R Z7205 u28 28) u75 75),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3859,(R Z7467 u119 119),(R u1 Z39 1)⟩,⟨Z1113,(R (R Z5010 u14 14) u78 78),Z1113,Z1113⟩,⟨Z1919,(R Z5711 u114 114),Z1919,Z1919⟩,⟨(R u57 Z2942 57),(R Z6824 u68 68),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u71 Z330 71),(R (R (R Z4099 u14 14) u78 78) u114 114),Z7715,(R u71 Z330 71)⟩,⟨Z1361,(R Z5165 u84 84),Z1361,Z1361⟩,⟨Z2078,Z6110,Z2078,Z2078⟩,⟨Z3231,Z6933,Z3231,Z3231⟩⟩,⟨⟨Z638,(R (R Z4736 u14 14) u78 78),Z638,Z638⟩,⟨Z1579,(R Z5338 u90 90),Z1579,Z1579⟩,⟨Z2339,Z6430,Z2339,Z2339⟩,⟨Z3439,Z7099,Z3439,Z3439⟩⟩,⟨⟨Z879,(R (R Z4925 u14 14) u78 78),Z879,Z879⟩,⟨Z1706,(R Z5515 u114 114),Z1706,Z1706⟩,⟨Z2504,(R Z6733 u68 68),Z2504,Z2504⟩,⟨Z3642,(R Z7243 u75 75),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3881,(R Z7522 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1145 7),(R (R Z5041 u14 14) u78 78),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1957,(R Z5817 u114 114),Z1957,Z1957⟩,⟨(R u121 Z2963 121),(R Z6849 u68 68),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4158 u84 84),Z7771,(R u1 Z398 1)⟩,⟨(R Z1392 u75 75),(R Z5201 u90 90),(R Z1392 u75 75),(R Z1392 u75 75)⟩,⟨(R Z2157 u44 44),(R Z6182 u75 75),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u126 (R u120 Z3301 120) 126),Z6966,(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨(R u7 Z722 7),(R Z4778 u114 114),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1598,(R Z5362 u90 90),Z1598,Z1598⟩,⟨(R u126 Z2388 126),(R Z6531 u119 119),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3503,(R Z7132 u28 28),Z3503,Z3503⟩⟩,⟨⟨Z928,(R (R (R Z4945 u14 14) u78 78) u90 90),Z928,Z928⟩,⟨Z1743,(R Z5560 u114 114),Z1743,Z1743⟩,⟨(R Z2586 u52 52),(R (R Z6752 u68 68) u75 75),(R Z2586 u52 52),(R Z2586 u52 52)⟩,⟨Z3677,(R Z7267 u75 75),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4010,Z7583,(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1205 u8 8) u56 56),(R Z5072 u84 84),(R (R Z1205 u8 8) u56 56),(R (R Z1205 u8 8) u56 56)⟩,⟨(R u7 Z1990 7),(R (R Z5962 u68 68) u75 75),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R Z3043 u43 43),(R Z6875 u68 68),(R Z3043 u43 43),(R Z3043 u43 43)⟩⟩,⟨⟨(R Z466 u14 14),(R Z4311 u90 90),(R Z466 u14 14),(R Z466 u14 14)⟩,⟨(R Z1472 u30 30),(R Z5241 u114 114),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u107 Z2226 107),Z6294,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3333,(R Z7039 u75 75),Z3333,Z3333⟩⟩,⟨⟨Z790,Z4838,Z790,Z790⟩,⟨Z1637,(R Z5392 u90 90),Z1637,Z1637⟩,⟨(R u107 Z2433 107),Z6610,(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3546,(R Z7180 u75 75),Z3546,Z3546⟩⟩,⟨⟨Z976,(R (R Z4966 u14 14) u78 78),Z976,Z976⟩,⟨(R Z1791 u43 43),Z5609,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R Z2665 u119 119),(R Z6776 u68 68),(R Z2665 u119 119),(R Z2665 u119 119)⟩,⟨Z3754,(R Z7356 u28 28),Z3754,Z3754⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36166 ok36166)
