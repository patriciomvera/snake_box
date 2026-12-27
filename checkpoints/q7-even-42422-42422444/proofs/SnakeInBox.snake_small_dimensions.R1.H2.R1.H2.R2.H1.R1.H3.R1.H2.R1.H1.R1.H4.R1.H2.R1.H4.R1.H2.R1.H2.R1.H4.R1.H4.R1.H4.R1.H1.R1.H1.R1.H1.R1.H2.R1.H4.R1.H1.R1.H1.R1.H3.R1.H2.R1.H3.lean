import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s27853 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1117018059967332363) (lf 57349) (lf 57349)) (node (lf 1026915284114751620) (lf 112155286782004) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 13758931085) (lf 134702523744288) (lf 13758931085) (lf 13758931085)) (node (lf 1007723) (lf 882809987549134910) (lf 1007723) (lf 1007723))) (node (node (lf 1269899) (lf 7527172385566955733016) (lf 1269899) (lf 1269899)) (node (lf 16040452263) (lf 918834386655871030) (lf 16040452263) (lf 16040452263)) (node (lf 66526426865689) (lf 134704671424600) (lf 66526426865689) (lf 66526426865689)) (lf 3277089)) (node (node (lf 10268876947) (lf 13422362682) (lf 10268876947) (lf 10268876947)) (node (lf 1581245) (lf 8412634137495366893632) (lf 1581245) (lf 1581245)) (node (lf 106993846205060452603936802) (lf 6272586616372495335436) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (lf 3490133)) (node (node (lf 1302559) (lf 819749694074175532) (lf 1302559) (lf 1302559)) (node (lf 117111747289283) (lf 9150611997831264501844) (lf 117111747289283) (lf 117111747289283)) (node (lf 69826438291503) (lf 828759099599880230) (lf 69826438291503) (lf 69826438291503)) (lf 83571339624459))) (node (node (node (lf 1204363) (lf 126454038577176) (lf 1204363) (lf 1204363)) (node (lf 1400875) (lf 954873077803057204) (lf 1400875) (lf 1400875)) (node (lf 14966972615) (lf 1103489671851704356) (lf 14966972615) (lf 14966972615)) (node (lf 17249018049) (lf 8781623065464292442182) (lf 17249018049) (lf 17249018049))) (node (node (lf 647199) (lf 9150539907251877609496) (lf 647199) (lf 647199)) (node (lf 864788446912544912) (lf 100064014712886) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 16711884953) (lf 1103512763743715396) (lf 16711884953) (lf 16711884953)) (lf 3211569)) (node (node (lf 1253401) (lf 136352327729216) (lf 1253401) (lf 1253401)) (node (lf 105565935485086) (lf 9150620994035402981440) (lf 105565935485086) (lf 105565935485086)) (node (lf 125909316706469) (lf 7453376395475658784780) (lf 125909316706469) (lf 125909316706469)) (lf 3424613)) (node (node (lf 14966841503) (lf 1116987273641410604) (lf 14966841503) (lf 14966841503)) (node (lf 8412670172895966150788) (lf 136347898544234) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1007715) (lf 828759099868315690) (lf 1007715) (lf 1007715)) (lf 94567328596012))) (node (node (node (lf 4630683653) (lf 900803493190074392) (lf 4630683653) (lf 4630683653)) (node (lf 26941055082509) (lf 116556688949300) (lf 26941055082509) (lf 26941055082509)) (node (lf 51132995625029) (lf 1103500667102363686) (lf 51132995625029) (lf 51132995625029)) (lf 3449251)) (node (node (lf 2214731789) (lf 112161729380396) (lf 2214731789) (lf 2214731789)) (node (lf 11437512784544503578662) (lf 109959619084346) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 6241820749) (lf 7305631303900850290696) (lf 6241820749) (lf 6241820749)) (lf 3440955)) (node (node (lf 88520954912905) (lf 13691240524) (lf 88520954912905) (lf 88520954912905)) (node (lf 106115288670369) (lf 8412724213885960978504) (lf 106115288670369) (lf 106115288670369)) (node (lf 127008828350631) (lf 7305703371390492999706) (lf 127008828350631) (lf 127008828350631)) (lf 3482023)) (node (node (lf 15100813465) (lf 8265060173910305767468) (lf 15100813465) (lf 15100813465)) (node (lf 40136939708425) (lf 1103503963624030216) (lf 40136939708425) (lf 40136939708425)) (node (lf 958565) (lf 909820590197129258) (lf 958565) (lf 958565)) (lf 864791188308672523))) (node (node (node (lf 40133852274697) (lf 819738703521300504) (lf 40133852274697) (lf 40133852274697)) (node (lf 4228259887) (lf 1116992771199549494) (lf 4228259887) (lf 4228259887)) (node (lf 14967054535) (lf 134702523875376) (lf 14967054535) (lf 14967054535)) (lf 3244303)) (node (node (lf 1812111379) (lf 15435874356) (lf 1812111379) (lf 1812111379)) (node (lf 9076653869361651925158) (lf 123153758814266) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1585320401457348696) (lf 1071931485487693832) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3227975)) (node (node (lf 1269907) (lf 15435907174) (lf 1269907) (lf 1269907)) (node (lf 15235342531) (lf 1008918473831350348) (lf 15235342531) (lf 15235342531)) (node (lf 1621361843598295112) (lf 7969903254934091546656) (lf 1621361843598295112) (lf 1621361843598295112)) (lf 3391869)) (node (node (lf 15235113123) (lf 9150611975841031946284) (lf 15235113123) (lf 15235113123)) (node (lf 972888033719779464) (lf 1103469879568367636) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16712130743) (lf 104465953521726) (lf 16712130743) (lf 16712130743)) (lf 9329164346)))) (node (node (node (node (lf 155655) (lf 136348770959466) (lf 155655) (lf 155655)) (node (lf 1368103) (lf 126450682773556) (lf 1368103) (lf 1368103)) (node (lf 6375989323) (lf 1103492970118201376) (lf 6375989323) (lf 6375989323)) (node (lf 1711434936395595868) (lf 972881980096708670) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 9887652990688889487364) (lf 900803495471939608) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 35737416622125) (lf 954863183674900534) (lf 35737416622125) (lf 35737416622125)) (node (lf 66526426767385) (lf 134706147819630) (lf 66526426767385) (lf 66526426767385)) (lf 3227943)) (node (node (lf 117108257235077) (lf 15301640250) (lf 117108257235077) (lf 117108257235077)) (node (lf 69823350956091) (lf 8265096213702441074752) (lf 69823350956091) (lf 69823350956091)) (node (lf 15504007363) (lf 828755799320117260) (lf 15504007363) (lf 15504007363)) (lf 3277145)) (node (node (lf 4228112411) (lf 7822239236948668891180) (lf 4228112411) (lf 4228112411)) (node (lf 125907840344261) (lf 116556689129556) (lf 125907840344261) (lf 125907840344261)) (node (lf 16040911055) (lf 855785095410728998) (lf 16040911055) (lf 16040911055)) (lf 1138746))) (node (node (node (lf 1597587) (lf 774702702281457688) (lf 1597587) (lf 1597587)) (node (lf 90068884532267570048622602) (lf 1117002666804314164) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1695945) (lf 972867687720615972) (lf 1695945) (lf 1695945)) (node (lf 3162371) (lf 8191327257303536304202) (lf 3162371) (lf 3162371))) (node (node (lf 1302673) (lf 1008889886529028120) (lf 1302673) (lf 1302673)) (node (lf 3557187603) (lf 1008911876090232890) (lf 3557187603) (lf 3557187603)) (node (lf 136904298930377) (lf 134703462809670) (lf 136904298930377) (lf 136904298930377)) (lf 3375413)) (node (node (lf 48930482233353) (lf 123158724870216) (lf 48930482233353) (lf 48930482233353)) (node (lf 35738356162593) (lf 1116998269160849472) (lf 35738356162593) (lf 35738356162593)) (node (lf 134155788124324) (lf 7969903243938975268876) (lf 134155788124324) (lf 134155788124324)) (lf 3457383)) (node (node (lf 53330676293657) (lf 7822284272944942678060) (lf 53330676293657) (lf 53330676293657)) (node (lf 98531217785703672605851654) (lf 1103458883646619656) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 811059) (lf 882806693443436586) (lf 811059) (lf 811059)) (lf 100059182432267))) (node (node (node (lf 11074084997) (lf 1035911484024455192) (lf 11074084997) (lf 11074084997)) (node (lf 97318390292645) (lf 123153758814260) (lf 97318390292645) (lf 97318390292645)) (node (lf 51133264076821) (lf 1103478677137915946) (lf 51133264076821) (lf 51133264076821)) (lf 3178761)) (node (node (lf 3288604689) (lf 126455380754476) (lf 3288604689) (lf 3288604689)) (node (lf 105015777091763) (lf 1035940071326974010) (lf 105015777091763) (lf 105015777091763)) (node (lf 12913288357932668928030) (lf 747672311913824264) (lf 12913288357932668928030) (lf 12913288357932668928030)) (lf 3277119)) (node (node (lf 119307280490633) (lf 14227947604) (lf 119307280490633) (lf 119307280490633)) (node (lf 9445602264933595545760) (lf 9150611991234194735176) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 135805189808295) (lf 972878684917268506) (lf 135805189808295) (lf 135805189808295)) (lf 3162487)) (node (node (lf 1335331) (lf 9150503889449974857772) (lf 1335331) (lf 1335331)) (node (lf 57730333745221) (lf 1103472078054785036) (lf 57730333745221) (lf 57730333745221)) (node (lf 2007269) (lf 972878686393663536) (lf 2007269) (lf 2007269)) (lf 1026920777309929483))) (node (node (node (lf 9740205143286557491204) (lf 954846689523875864) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 7449468971) (lf 8486367065097252634678) (lf 7449468971) (lf 7449468971)) (node (lf 1777863) (lf 1103489672657010736) (lf 1777863) (lf 1777863)) (lf 3178773)) (node (node (lf 1220755) (lf 12214288438) (lf 1220755) (lf 1220755)) (node (lf 105565532897432) (lf 126452293746746) (lf 105565532897432) (lf 105565532897432)) (node (lf 15101321433) (lf 6124985642184786214924) (lf 15101321433) (lf 15101321433)) (lf 3162443)) (node (node (lf 10403094669) (lf 1032298) (lf 10403094669) (lf 10403094669)) (node (lf 55530236715075) (lf 9150611993433217990732) (lf 55530236715075) (lf 55530236715075)) (node (lf 109412288176133265261609002) (lf 855785095276511268) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3506557)) (node (node (lf 55528357404707) (lf 1035922480751755308) (lf 55528357404707) (lf 55528357404707)) (node (lf 12175328513094792527882) (lf 1103490770289606676) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 2039929) (lf 1071964475802632260) (lf 2039929) (lf 2039929)) (lf 1008911876090232843)))) (node (node (node (node (lf 286739) (lf 100065759117336) (lf 286739) (lf 286739)) (node (lf 88859811120685952352403462) (lf 918839882200645684) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 7449862223) (lf 1103512761327796256) (lf 7449862223) (lf 7449862223)) (node (lf 17181868220) (lf 8781541999571487998020) (lf 17181868220) (lf 17181868220))) (node (node (lf 11610988677) (lf 8265060162915189489688) (lf 11610988677) (lf 11610988677)) (node (lf 1369129474381430800) (lf 8486511180285328752694) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 14564368585) (lf 1103500668712976446) (lf 14564368585) (lf 14564368585)) (lf 3162411)) (node (node (lf 12282175635) (lf 1032250) (lf 12282175635) (lf 12282175635)) (node (lf 69823216705567) (lf 954868682575216704) (lf 69823216705567) (lf 69823216705567)) (node (lf 55531981545509) (lf 7969786150348663422988) (lf 55531981545509) (lf 55531981545509)) (lf 3318163)) (node (node (lf 1319071) (lf 819749698637578284) (lf 1319071) (lf 1319071)) (node (lf 125908377247941) (lf 1026943868799320160) (lf 125908377247941) (lf 125908377247941)) (node (lf 17248936113) (lf 972878685722574886) (lf 17248936113) (lf 17248936113)) (lf 15033171979))) (node (node (node (lf 872488965) (lf 7822194189957278826520) (lf 872488965) (lf 872488965)) (node (lf 94569476931722) (lf 1026932871938015284) (lf 94569476931722) (lf 94569476931722)) (node (lf 1679505) (lf 1071946879522947108) (lf 1679505) (lf 1679505)) (node (lf 3252619) (lf 1071975465952804952) (lf 3252619) (lf 3252619))) (node (node (lf 1433739) (lf 9150620972045170425880) (lf 1433739) (lf 1433739)) (node (lf 12282388627) (lf 1116998268757737530) (lf 12282388627) (lf 12282388627)) (node (lf 14966939803) (lf 1103512764146368586) (lf 14966939803) (lf 14966939803)) (lf 3506485)) (node (node (lf 12416393365) (lf 136352864600136) (lf 12416393365) (lf 12416393365)) (node (lf 106115691421881) (lf 918844282260521032) (lf 106115691421881) (lf 106115691421881)) (node (lf 57731273252903) (lf 7969786154746709934100) (lf 57731273252903) (lf 57731273252903)) (lf 3391851)) (node (node (lf 87046201075363972919787536) (lf 864785693569187884) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 127007083520195) (lf 1103473177297993736) (lf 127007083520195) (lf 127007083520195)) (node (lf 2007267) (lf 7969849217236121141290) (lf 2007267) (lf 2007267)) (lf 112155286732807))) (node (node (node (lf 13221601413) (lf 819738698957897752) (lf 13221601413) (lf 13221601413)) (node (lf 846773498580123812) (lf 126452293746740) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 102762974708232082422267924) (lf 855777395943653418) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 3293449)) (node (node (lf 1187981) (lf 12214255668) (lf 1187981) (lf 1187981)) (node (lf 12819308727) (lf 1026937269984591930) (lf 12819308727) (lf 12819308727)) (node (lf 15101321375) (lf 7231979435594699227144) (lf 15101321375) (lf 15101321375)) (lf 3440961)) (node (node (lf 119309428072601) (lf 126458870415456) (lf 119309428072601) (lf 119309428072601)) (node (lf 4765294659) (lf 1117002666804592712) (lf 4765294659) (lf 4765294659)) (node (lf 1108012517094375590) (lf 7969903251635556663322) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3424633)) (node (node (lf 11208532131) (lf 9150539918246993887276) (lf 11208532131) (lf 11208532131)) (node (lf 13490512069) (lf 134702523580428) (lf 13490512069) (lf 13490512069)) (node (lf 8121147495) (lf 7453376415266868084784) (lf 8121147495) (lf 8121147495)) (lf 105562444922938))) (node (node (node (lf 109960827576452) (lf 83571339903000) (lf 109960827576452) (lf 109960827576452)) (node (lf 11879702699) (lf 8265042165009354391606) (lf 11879702699) (lf 11879702699)) (node (lf 2023623) (lf 972874284790382640) (lf 2023623) (lf 2023623)) (lf 3490073)) (node (node (lf 1466515) (lf 116560447045686) (lf 1466515) (lf 1466515)) (node (lf 1116998273120780440) (lf 7822320312737077985344) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 17248821465) (lf 7010429357724455305228) (lf 17248821465) (lf 17248821465)) (lf 3440973)) (node (node (lf 12684894357) (lf 900814488306352172) (lf 12684894357) (lf 12684894357)) (node (lf 55531042054213) (lf 112158642618444) (lf 55531042054213) (lf 55531042054213)) (node (lf 7315742821) (lf 7453376408669798318116) (lf 7315742821) (lf 7315742821)) (lf 3408255)) (node (node (lf 55528894275589) (lf 900819985864507444) (lf 55528894275589) (lf 55528894275589)) (node (lf 927853687049044106) (lf 765696607303057434) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1693419988130267224) (lf 972888582535184458) (lf 1693419988130267224) (lf 1693419988130267224)) (lf 105562445267008)))) (node (node (node (node (lf 1138821) (lf 112160387203096) (lf 1138821) (lf 1138821)) (node (lf 126455515504802) (lf 1035933474257109044) (lf 126455515504802) (lf 126455515504802)) (node (lf 1958095) (lf 134702523777060) (lf 1958095) (lf 1958095)) (node (lf 14093884496544902398014) (lf 8191264204709729747014) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 253969) (lf 8265096191712208519192) (lf 253969) (lf 253969)) (node (lf 106114751766673) (lf 1026920777712959542) (lf 106114751766673) (lf 106114751766673)) (node (lf 16711950553) (lf 1103490773510832196) (lf 16711950553) (lf 16711950553)) (lf 3391789)) (node (node (lf 1499289) (lf 123158187999296) (lf 1499289) (lf 1499289)) (node (lf 106115691372703) (lf 9150593972437638709312) (lf 106115691372703) (lf 106115691372703)) (node (lf 107598678076773038304280612) (lf 972878683977744396) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3490145)) (node (node (lf 12819095707) (lf 954857684640153644) (lf 12819095707) (lf 12819095707)) (node (lf 8412670172896167502018) (lf 1117015861346893920) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1007735) (lf 8191246172719034187814) (lf 1007735) (lf 1007735)) (lf 1032203))) (node (node (node (lf 1409392645) (lf 774702705905336344) (lf 1409392645) (lf 1409392645)) (node (lf 26941055131661) (lf 112158642372660) (lf 26941055131661) (lf 26941055131661)) (node (lf 1008919579920498832) (lf 134702523793446) (lf 1008919579920498832) (lf 1008919579920498832)) (lf 3318163)) (node (node (lf 1695919) (lf 100067101294636) (lf 1695919) (lf 1695919)) (node (lf 11363716796102272647188) (lf 1008916274136809530) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1654938) (lf 134705073422430) (lf 1654938) (lf 1654938)) (lf 3424567)) (node (node (lf 14563942553) (lf 125358016593996) (lf 14563942553) (lf 14563942553)) (node (lf 141300197744825) (lf 8412670170690432434248) (lf 141300197744825) (lf 141300197744825)) (node (lf 108202919607636519910162470) (lf 7969714100451206758426) (lf 108202919607636519910162470) (lf 108202919607636519910162470)) (lf 3244399)) (node (node (lf 106113677910169) (lf 8412616112101741101100) (lf 106113677910169) (lf 106113677910169)) (node (lf 1035941177416278210) (lf 1103486371437723656) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 1859763) (lf 7969885246033140170794) (lf 1859763) (lf 1859763)) (lf 136348770959412))) (node (node (node (lf 73735) (lf 8264961083723387158552) (lf 73735) (lf 73735)) (node (lf 846773498580074636) (lf 900819985864540214) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 134154915848388) (lf 972870986255499306) (lf 134154915848388) (lf 134154915848388)) (lf 3244301)) (node (node (lf 11879587985) (lf 13690830900) (lf 11879587985) (lf 11879587985)) (node (lf 12819292339) (lf 1026943867054456890) (lf 12819292339) (lf 12819292339)) (node (lf 53332690051161) (lf 7969885227341442498568) (lf 53332690051161) (lf 53332690051161)) (lf 3195205)) (node (node (lf 10404224882845061103626) (lf 126459138850916) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 13356277955) (lf 954875278302806092) (lf 13356277955) (lf 13356277955)) (node (lf 66527500755017) (lf 101165808025632) (lf 66527500755017) (lf 66527500755017)) (lf 3539321)) (node (node (lf 11476983971) (lf 1008900881645305900) (lf 11476983971) (lf 11476983971)) (node (lf 14564270277) (lf 1103500665357533196) (lf 14564270277) (lf 14564270277)) (node (lf 7986798647) (lf 972874283515314224) (lf 7986798647) (lf 7986798647)) (lf 7114014731))) (node (node (node (lf 221195) (lf 8265006119719660945432) (lf 221195) (lf 221195)) (node (lf 11745452199) (lf 900819989488533558) (lf 11745452199) (lf 11745452199)) (node (lf 66526963769429) (lf 134702926594110) (lf 66526963769429) (lf 66526963769429)) (lf 3277083)) (node (node (lf 46732801122309) (lf 12214681654) (lf 46732801122309) (lf 46732801122309)) (node (lf 11585104751532957909018) (lf 9150485886046581620800) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1859683) (lf 7969660049559096819724) (lf 1859683) (lf 1859683)) (lf 3375445)) (node (node (lf 103364831690900) (lf 1026915279751774252) (lf 103364831690900) (lf 103364831690900)) (node (lf 97926681115941660810297348) (lf 1008922871877861460) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7315693613) (lf 972867686445547556) (lf 7315693613) (lf 7315693613)) (lf 10200743947)) (node (node (lf 125905692565667) (lf 1116992771199516724) (lf 125905692565667) (lf 125905692565667)) (node (lf 12249124504285601103884) (lf 1103472079396962336) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 9445854497302812229816) (lf 1071975470918910040) (lf 9445854497302812229816) (lf 9445854497302812229816)) (lf 109959619084299))))) (node (node (node (node (node (lf 90117) (lf 125352782102539) (lf 90117) (lf 90117)) (node (lf 125355399856260) (lf 116553870164020) (lf 125355399856260) (lf 125355399856260)) (node (lf 112713499443340) (lf 1103486373048336416) (lf 112713499443340) (lf 112713499443340)) (node (lf 1007675) (lf 7453376422963449479230) (lf 1007675) (lf 1007675))) (node (node (lf 1400971) (lf 7822320290746845429784) (lf 1400971) (lf 1400971)) (node (lf 16040583343) (lf 918834387998048310) (lf 16040583343) (lf 16040583343)) (node (lf 66526963769417) (lf 118759604838488) (lf 66526963769417) (lf 66526963769417)) (lf 3195173)) (node (node (lf 117108257235091) (lf 13690830906) (lf 117108257235091) (lf 117108257235091)) (node (lf 1548461) (lf 918839884214009920) (lf 1548461) (lf 1548461)) (node (lf 15504023779) (lf 7969732107153134878732) (lf 15504023779) (lf 15504023779)) (lf 3539285)) (node (node (lf 2214846491) (lf 7084369473998944649260) (lf 2214846491) (lf 2214846491)) (node (lf 125907840311491) (lf 1026937271729553492) (lf 125907840311491) (lf 125907840311491)) (node (lf 13503516619794991923246) (lf 7305703377987562766374) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 425995))) (node (node (node (lf 1335435) (lf 10201415704) (lf 1335435) (lf 1335435)) (node (lf 58827831877675) (lf 1008916274136809524) (lf 58827831877675) (lf 58827831877675)) (node (lf 16040714439) (lf 1103490771363348516) (lf 16040714439) (lf 16040714439)) (node (lf 2105569) (lf 999907975907491910) (lf 2105569) (lf 2105569))) (node (node (lf 647215) (lf 954846692342661144) (lf 647215) (lf 647215)) (node (lf 3691421747) (lf 1116992771602710582) (lf 3691421747) (lf 3691421747)) (node (lf 123709622493385) (lf 1103492972668338246) (lf 123709622493385) (lf 123709622493385)) (lf 3244337)) (node (node (lf 18143619751945) (lf 12885934144) (lf 18143619751945) (lf 18143619751945)) (node (lf 864796144030826654) (lf 1035933475868033088) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 134155788370116) (lf 7969885229540465754124) (lf 134155788370116) (lf 134155788370116)) (lf 3457381)) (node (node (lf 1318945) (lf 94566456180780) (lf 1318945) (lf 1318945)) (node (lf 8412670172896167501956) (lf 134700912828448) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1007699) (lf 7305703380186586021930) (lf 1007699) (lf 1007699)) (lf 94565113888775))) (node (node (node (lf 4630814725) (lf 954846689523826712) (lf 4630814725) (lf 4630814725)) (node (lf 59926672416805) (lf 1026943867054456884) (lf 59926672416805) (lf 59926672416805)) (node (lf 51132995624981) (lf 134701315325990) (lf 51132995624981) (lf 51132995624981)) (lf 3514795)) (node (node (lf 3288473613) (lf 116559775957036) (lf 3288473613) (lf 3288473613)) (node (lf 1396180759832092722) (lf 954875276826345530) (lf 1396180759832092722) (lf 1396180759832092722)) (node (lf 1826911) (lf 720650714149552136) (lf 1826911) (lf 1826911)) (lf 3473723)) (node (node (lf 101715631349909) (lf 123159530176596) (lf 101715631349909) (lf 101715631349909)) (node (lf 141300197695649) (lf 9150593976835685220424) (lf 141300197695649) (lf 141300197695649)) (node (lf 135805726941383) (lf 7969786158045244817434) (lf 135805726941383) (lf 135805726941383)) (lf 3359091)) (node (node (lf 12953329809) (lf 8412634126500250615852) (lf 12953329809) (lf 12953329809)) (node (lf 57730333745223) (lf 134699302060040) (lf 57730333745223) (lf 57730333745223)) (node (lf 958549) (lf 972870984980430890) (lf 958549) (lf 958549)) (lf 900819990360948790))) (node (node (node (lf 9739988966106397196292) (lf 864774695634288664) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 7449485359) (lf 100064014319670) (lf 7449485359) (lf 7449485359)) (node (lf 16577716441) (lf 101166881923120) (lf 16577716441) (lf 16577716441)) (lf 3260687)) (node (node (lf 3422724115) (lf 868404) (lf 3422724115) (lf 3422724115)) (node (lf 106115288719513) (lf 125351439925306) (lf 106115288719513) (lf 106115288719513)) (node (lf 12986944728738600517664) (lf 5682263784414951669772) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3260743)) (node (node (lf 10805797013) (lf 136354877866086) (lf 10805797013) (lf 10805797013)) (node (lf 15235375299) (lf 9150593979034708475980) (lf 15235375299) (lf 15235375299)) (node (lf 61030211084331) (lf 828753601907441700) (lf 61030211084331) (lf 61030211084331)) (lf 3416479)) (node (node (lf 8338730055520019054755) (lf 1026915281496997932) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1663051) (lf 1103472078591655956) (lf 1663051) (lf 1663051)) (node (lf 2023655) (lf 909834889216999492) (lf 2023655) (lf 2023655)) (lf 900825487919087680)))) (node (node (node (node (lf 548871) (lf 8456585227) (lf 548871) (lf 548871)) (node (lf 10846928735012479320070) (lf 136347495383092) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 7449731147) (lf 1103500666699710496) (lf 7449731147) (lf 7449731147)) (node (lf 2105589) (lf 7453376426261984362564) (lf 2105589) (lf 2105589))) (node (node (lf 9887797105876965343236) (lf 9150485864056349065240) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 35737416605713) (lf 9150539923744552026166) (lf 35737416605713) (lf 35737416605713)) (node (lf 12691792317210304249880) (lf 130854232744046) (lf 12691792317210304249880) (lf 12691792317210304249880)) (lf 3260711)) (node (node (lf 14295408773) (lf 15435874362) (lf 14295408773) (lf 14295408773)) (node (lf 69823350956087) (lf 8412670166292385923136) (lf 69823350956087) (lf 69823350956087)) (node (lf 15504007331) (lf 7010528436916257636364) (lf 15504007331) (lf 15504007331)) (lf 3162463)) (node (node (lf 6375596059) (lf 8264961094718503436332) (lf 6375596059) (lf 6375596059)) (node (lf 125908377215173) (lf 1117009264277127252) (lf 125908377215173) (lf 125908377215173)) (node (lf 16040911023) (lf 882806693175001126) (lf 16040911023) (lf 16040911023)) (lf 12885426183))) (node (node (node (lf 1597603) (lf 774702702684110872) (lf 1597603) (lf 1597603)) (node (lf 90068884532267569981440010) (lf 109959619084340) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1843407) (lf 1103503965503078436) (lf 1843407) (lf 1843407)) (node (lf 3187075) (lf 972888577166475338) (lf 3187075) (lf 3187075))) (node (node (lf 1433745) (lf 9150593950447406153752) (lf 1433745) (lf 1433745)) (node (lf 3959873587) (lf 1026926274868150330) (lf 3959873587) (lf 3959873587)) (node (lf 123709622395033) (lf 1103512763877933126) (lf 123709622395033) (lf 123709622395033)) (lf 3391797)) (node (node (lf 1261056275853246472) (lf 125357748158536) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 175926223028272) (lf 7822338331533634011208) (lf 175926223028272) (lf 175926223028272)) (node (lf 1892455) (lf 972854492306014220) (lf 1892455) (lf 1892455)) (lf 3309929)) (node (node (lf 53330676293649) (lf 8265006130714777223212) (lf 53330676293649) (lf 53330676293649)) (node (lf 12027736542807803314182) (lf 1103463281693196296) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 679987) (lf 891813892698193962) (lf 679987) (lf 679987)) (lf 3892740107))) (node (node (node (lf 13221568645) (lf 83569997676568) (lf 13221568645) (lf 13221568645)) (node (lf 97318390292621) (lf 1117018059967332404) (lf 97318390292621) (lf 97318390292621)) (node (lf 48933972254741) (lf 792727001160351786) (lf 48933972254741) (lf 48933972254741)) (lf 3211529)) (node (node (lf 9731940489) (lf 11543593004) (lf 9731940489) (lf 9731940489)) (node (lf 101717107957927) (lf 112157300195386) (lf 101717107957927) (lf 101717107957927)) (node (lf 1576329145188204574) (lf 8781397851398063046664) (lf 1576329145188204574) (lf 1576329145188204574)) (lf 3350935)) (node (node (lf 119309428007061) (lf 136353669906516) (lf 119309428007061) (lf 119309428007061)) (node (lf 9445602264933595480224) (lf 1026930674659786824) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1108016365720846534) (lf 7453340374375221149722) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3252619)) (node (node (lf 2617548835) (lf 918828890439909420) (lf 2617548835) (lf 2617548835)) (node (lf 48933166948361) (lf 1103473177566429196) (lf 48933166948361) (lf 48933166948361)) (node (lf 2007253) (lf 101166881767472) (lf 2007253) (lf 2007253)) (lf 1116992772475125814))) (node (node (node (lf 9740205143287027277830) (lf 1008889885857628184) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 4228243495) (lf 864791191127326774) (lf 4228243495) (lf 4228243495)) (node (lf 2023641) (lf 1103490772168654896) (lf 2023641) (lf 2023641)) (lf 3195157)) (node (node (lf 10403094675) (lf 105565330604086) (lf 10403094675) (lf 10403094675)) (node (lf 136352328261814) (lf 136347495776314) (lf 136352328261814) (lf 136352328261814)) (node (lf 123710025179297) (lf 6272559594774731063308) (lf 123710025179297) (lf 123710025179297)) (lf 3195211)) (node (node (lf 12684845205) (lf 16644030584) (lf 12684845205) (lf 12684845205)) (node (lf 46734412128323) (lf 1026932873683042380) (lf 46734412128323) (lf 46734412128323)) (node (lf 109412288176133265261412394) (lf 891813892295540772) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3539325)) (node (node (lf 55528894275619) (lf 1116987273641803820) (lf 55528894275619) (lf 55528894275619)) (node (lf 13893214411) (lf 1103500665894404116) (lf 13893214411) (lf 13893214411)) (node (lf 13872496543863466164312) (lf 972886383511928902) (lf 13872496543863466164312) (lf 13872496543863466164312)) (lf 1008911878976176192)))) (node (node (node (node (lf 548883) (lf 10201022488) (lf 548883) (lf 548883)) (node (lf 127005875298467) (lf 954868679756480564) (lf 127005875298467) (lf 127005875298467)) (node (lf 1695947) (lf 1103473179177041956) (lf 1695947) (lf 1695947)) (node (lf 69826438225983) (lf 972885278631592004) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 13758472325) (lf 8412634115505134338072) (lf 13758472325) (lf 13758472325)) (node (lf 106114751783085) (lf 1008906379203444790) (lf 106114751783085) (lf 106114751783085)) (node (lf 16711885013) (lf 1103503967247908926) (lf 16711885013) (lf 16711885013)) (lf 3195179)) (node (node (lf 1253523) (lf 109964048269376) (lf 1253523) (lf 1253523)) (node (lf 96114251527134608588390430) (lf 8412724209487914467392) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 59930430971973) (lf 855785093665898508) (lf 59930430971973) (lf 59930430971973)) (lf 3342687)) (node (node (lf 12819112095) (lf 864785690750566444) (lf 12819112095) (lf 12819112095)) (node (lf 117111747289221) (lf 1035951066711900256) (lf 117111747289221) (lf 117111747289221)) (node (lf 1958065) (lf 999900283486847014) (lf 1958065) (lf 1958065)) (lf 15435874315))) (node (node (node (lf 1409359877) (lf 8264916047727113371672) (lf 1409359877) (lf 1409359877)) (node (lf 95668988559498) (lf 1035940071326974004) (lf 95668988559498) (lf 95668988559498)) (node (lf 1843401) (lf 1103475378334548006) (lf 1843401) (lf 1843401)) (node (lf 3260675) (lf 1071978764487688286) (lf 3260675) (lf 3260675))) (node (node (lf 1695883) (lf 1035911485635477528) (lf 1695883) (lf 1695883)) (node (lf 29140480991253) (lf 105561572507706) (lf 29140480991253) (lf 29140480991253)) (node (lf 1818826) (lf 1103503968992739416) (lf 1818826) (lf 1818826)) (lf 3522869)) (node (node (lf 14563877013) (lf 13422805064) (lf 14563877013) (lf 14563877013)) (node (lf 106115691421857) (lf 9150503904843137646664) (lf 106115691421857) (lf 106115691421857)) (node (lf 61029808136231) (lf 7969849205141493235732) (lf 61029808136231) (lf 61029808136231)) (lf 3441003)) (node (node (lf 10625756967207516176400) (lf 9150449846254446313516) (lf 10625756967207516176400) (lf 10625756967207516176400)) (node (lf 15503794375) (lf 1103475376321282056) (lf 15503794375) (lf 15503794375)) (node (lf 2007219) (lf 7305793452179133595690) (lf 2007219) (lf 2007219)) (lf 116553870114823))) (node (node (node (lf 11074183301) (lf 7084369463003828371480) (lf 11074183301) (lf 11074183301)) (node (lf 792728653582860428) (lf 136347495776308) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 102762974726246480931749908) (lf 1103489672254357546) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 3326217)) (node (node (lf 10805715081) (lf 475188) (lf 10805715081) (lf 10805715081)) (node (lf 135802505339063) (lf 116555346772026) (lf 135802505339063) (lf 135802505339063)) (node (lf 1827023) (lf 7305766411889671651336) (lf 1827023) (lf 1827023)) (lf 3522881)) (node (node (lf 119309428007049) (lf 15033253984) (lf 119309428007049) (lf 119309428007049)) (node (lf 5033730115) (lf 109959619362888) (lf 5033730115) (lf 5033730115)) (node (lf 1108016365720617126) (lf 828753601639006240) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3449251)) (node (node (lf 11476967587) (lf 954857687458938924) (lf 11476967587) (lf 11476967587)) (node (lf 110514274869385) (lf 1103489670241091596) (lf 110514274869385) (lf 110514274869385)) (node (lf 8121147447) (lf 7969885249331675054128) (lf 8121147447) (lf 8121147447)) (lf 116557561364538))) (node (node (node (lf 109961364447364) (lf 7379562404179991855128) (lf 109961364447364) (lf 109961364447364)) (node (lf 11879702695) (lf 8412616117599299239990) (lf 11879702695) (lf 11879702695)) (node (lf 135254830153926) (lf 1103503966308384816) (lf 135254830153926) (lf 135254830153926)) (lf 3162395)) (node (node (lf 1220629) (lf 123157516910646) (lf 1220629) (lf 1220629)) (node (lf 136352328261784) (lf 8265042170506912530496) (lf 136352328261784) (lf 136352328261784)) (node (lf 15101272225) (lf 7231790286609372577804) (lf 15101272225) (lf 15101272225)) (lf 3457357)) (node (node (lf 12684894349) (lf 918828887084269612) (lf 12684894349) (lf 12684894349)) (node (lf 55531042086981) (lf 1117004866230616140) (lf 55531042086981) (lf 55531042086981)) (node (lf 7315742797) (lf 7969885242734605287460) (lf 7315742797) (lf 7315742797)) (lf 3441023)) (node (node (lf 10773132750418740527108) (lf 954863182198259764) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1679437) (lf 1103478676064174106) (lf 1679437) (lf 1679437)) (node (lf 136905775325369) (lf 111063023288394) (lf 136905775325369) (lf 136905775325369)) (lf 1116998270033264704)))) (node (node (node (node (lf 1204357) (lf 116558433779736) (lf 1204357) (lf 1204357)) (node (lf 126456052375714) (lf 105560230330420) (lf 126456052375714) (lf 126456052375714)) (node (lf 13893198023) (lf 101166076616740) (lf 13893198023) (lf 13893198023)) (node (lf 14093884496544365527102) (lf 909835983359918150) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 385041) (lf 8412670144302153367576) (lf 385041) (lf 385041)) (node (lf 12953460909) (lf 1026920779055136822) (lf 12953460909) (lf 12953460909)) (node (lf 15101272217) (lf 1103500669115629636) (lf 15101272217) (lf 15101272217)) (lf 3440941)) (node (node (lf 1499283) (lf 125357211287616) (lf 1499283) (lf 1499283)) (node (lf 864796144030826654) (lf 1008911878103760960) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 107598678058756990325784612) (lf 101164465848332) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3514795)) (node (node (lf 14966579355) (lf 1026915279751823404) (lf 14966579355) (lf 14966579355)) (node (lf 7822338331541218279556) (lf 1035953267077333092) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 974947) (lf 972868785957175334) (lf 974947) (lf 974947)) (lf 94567328546860))) (node (node (node (lf 2483134469) (lf 9150359763266782461976) (lf 2483134469) (lf 2483134469)) (node (lf 24741897609229) (lf 1008922871206674484) (lf 24741897609229) (lf 24741897609229)) (node (lf 1522262859110170642) (lf 1103489671985922086) (lf 1522262859110170642) (lf 1522262859110170642)) (lf 3326211)) (node (node (lf 927837191354318986) (lf 11543199788) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 1387172460461588500) (lf 1026930672914726970) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 14899822746) (lf 134706147213416) (lf 14899822746) (lf 14899822746)) (lf 3522871)) (node (node (lf 12416393353) (lf 126457528238156) (lf 12416393353) (lf 12416393353)) (node (lf 106115691323553) (lf 954873079279550536) (lf 106115691323553) (lf 106115691323553)) (node (lf 108203214782563847118569510) (lf 828753601236353050) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (lf 3285391)) (node (node (lf 123708011454623) (lf 9150485875051465343020) (lf 123708011454623) (lf 123708011454623)) (node (lf 1646665) (lf 1103489669972656136) (lf 1646665) (lf 1646665)) (node (lf 135256306630834) (lf 891806191687614506) (lf 135256306630834) (lf 135256306630834)) (lf 9329164340))) (node (node (node (lf 319495) (lf 8412535036313332006936) (lf 319495) (lf 319495)) (node (lf 1433647) (lf 1026920777309962294) (lf 1433647) (lf 1433647)) (node (lf 134154915848340) (lf 134701583761450) (lf 134154915848340) (lf 134154915848340)) (lf 3260685)) (node (node (lf 1319057) (lf 14227767348) (lf 1319057) (lf 1319057)) (node (lf 12282388647) (lf 1035951066443415610) (lf 12282388647) (lf 12282388647)) (node (lf 53332690051105) (lf 891787499989942280) (lf 53332690051105) (lf 53332690051105)) (lf 3227973)) (node (node (lf 1270031589404983306) (lf 15301689444) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 13624713411) (lf 9150539935839179931724) (lf 13624713411) (lf 13624713411)) (node (lf 66527500738633) (lf 7305793446681575456800) (lf 66527500738633) (lf 66527500738633)) (lf 3187075)) (node (node (lf 12013854883) (lf 9150593961442522431532) (lf 12013854883) (lf 12013854883)) (node (lf 13490495625) (lf 1103503963892465676) (lf 13490495625) (lf 13490495625)) (node (lf 13798732086666477748278) (lf 8781623053369664536624) (lf 13798732086666477748278) (lf 13798732086666477748278)) (lf 136347495383051))) (node (node (node (lf 352267) (lf 8412580072309605793816) (lf 352267) (lf 352267)) (node (lf 12819226795) (lf 7822338321638029361206) (lf 12819226795) (lf 12819226795)) (node (lf 53332287332377) (lf 134703329247300) (lf 53332287332377) (lf 53332287332377)) (lf 3178785)) (node (node (lf 10182836929063844724740) (lf 136351656640566) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 11585104751532957843482) (lf 900825487046672448) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 6913040483) (lf 8191020978444014092300) (lf 6913040483) (lf 6913040483)) (lf 3391829)) (node (node (lf 103364831690892) (lf 94565113954348) (lf 103364831690892) (lf 103364831690892)) (node (lf 112713432342723) (lf 9150593983432754987092) (lf 112713432342723) (lf 112713432342723)) (node (lf 7315497005) (lf 6494019617145101828134) (lf 7315497005) (lf 7315497005)) (lf 10201686040)) (node (node (lf 125905692565637) (lf 100064014286900) (lf 125905692565637) (lf 125905692565637)) (node (lf 13758980293) (lf 1103473178908606496) (lf 13758980293) (lf 13758980293)) (node (lf 1121531563521802424) (lf 122058139566174) (lf 1121531563521802424) (lf 1121531563521802424)) (lf 1117004867103031372))))) (node (node (node (node (node (lf 286725) (lf 126453166358630) (lf 286725) (lf 286725)) (node (lf 1026915284114751620) (lf 123151745237044) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1695823) (lf 1103489671583268896) (lf 1695823) (lf 1695823)) (node (lf 1007725) (lf 891817186803892286) (lf 1007725) (lf 1007725))) (node (node (lf 1663115) (lf 8265042148516679974936) (lf 1663115) (lf 1663115)) (node (lf 8781505959783715651750) (lf 8265096208204882935862) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 53332287234073) (lf 134705074077790) (lf 53332287234073) (lf 53332287234073)) (lf 3162407)) (node (node (lf 14295408787) (lf 14227767354) (lf 14295408787) (lf 14295408787)) (node (lf 1564735) (lf 9150503900445091135552) (lf 1564735) (lf 1564735)) (node (lf 15369789635) (lf 828753600296828940) (lf 15369789635) (lf 15369789635)) (lf 3178841)) (node (node (lf 4228128799) (lf 7379517379178834346028) (lf 4228128799) (lf 4228128799)) (node (lf 125908377182403) (lf 1035944470984310868) (lf 125908377182403) (lf 125908377182403)) (node (lf 13503584176538449985582) (lf 7969786164642314584102) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 1138740))) (node (node (node (lf 1597579) (lf 136349643374616) (lf 1597579) (lf 1597579)) (node (lf 90067113590792198824411146) (lf 1026930672914726964) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 16040845519) (lf 1103492970386636836) (lf 16040845519) (lf 16040845519)) (node (lf 2105537) (lf 8781650087062056714310) (lf 2105537) (lf 2105537))) (node (node (lf 81605370723245044590002182) (lf 8412724187497681911832) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3959857203) (lf 900825483422728250) (lf 3959857203) (lf 3959857203)) (node (lf 123709622493337) (lf 1103500669249847366) (lf 123709622493337) (lf 123709622493337)) (lf 3260721)) (node (node (lf 48930482233365) (lf 112163608428616) (lf 48930482233365) (lf 48930482233365)) (node (lf 105015575691422) (lf 1116998268758081600) (lf 105015575691422) (lf 105015575691422)) (node (lf 134155788370084) (lf 891789699013197836) (lf 134155788370084) (lf 134155788370084)) (lf 3506533)) (node (node (lf 35736342749209) (lf 7379562415175108132908) (lf 35736342749209) (lf 35736342749209)) (node (lf 56629748359235) (lf 16443179131) (lf 56629748359235) (lf 56629748359235)) (node (lf 1007667) (lf 7969786166841337839658) (lf 1007667) (lf 1007667)) (lf 1116987274916986924))) (node (node (node (lf 9463472261) (lf 1008889885857579032) (lf 9463472261) (lf 9463472261)) (node (lf 11068532859376786292772) (lf 1035951066443415604) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 46734814781461) (lf 1103512761730449446) (lf 46734814781461) (lf 46734814781461)) (lf 3547567)) (node (node (lf 2214731785) (lf 123156845821996) (lf 2214731785) (lf 2214731785)) (node (lf 1396180759362289702) (lf 1008918473160097850) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 69825498701903) (lf 828753600028393480) (lf 69825498701903) (lf 69825498701903)) (lf 3522875)) (node (node (lf 119307817394325) (lf 125358553464916) (lf 119307817394325) (lf 119307817394325)) (node (lf 141300197630113) (lf 1008916276150272072) (lf 141300197630113) (lf 141300197630113)) (node (lf 135805726941351) (lf 8781442897289941483546) (lf 135805726941351) (lf 135805726941351)) (lf 3391859)) (node (node (lf 15101075617) (lf 8486421102795223040044) (lf 15101075617) (lf 15101075617)) (node (lf 48933166964745) (lf 1103463281961631756) (lf 48933166964745) (lf 48933166964745)) (node (lf 958517) (lf 855785096081817648) (lf 958517) (lf 958517)) (lf 954863185889493046))) (node (node (node (lf 79791760533807327459983364) (lf 900803493190123544) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 3154468903) (lf 7379562420672666271798) (lf 3154468903) (lf 3154468903)) (node (lf 1827033) (lf 1103486374122078256) (lf 1827033) (lf 1827033)) (lf 3293455)) (node (node (lf 5570207763) (lf 16643981364) (lf 5570207763) (lf 5570207763)) (node (lf 136902151184567) (lf 125352782102586) (lf 136902151184567) (lf 136902151184567)) (node (lf 1585320401457348640) (lf 5903624713299868942348) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 3293511)) (node (node (lf 10805797005) (lf 15436071014) (lf 10805797005) (lf 10805797005)) (node (lf 1017924579749298371) (lf 1008918475173527628) (lf 1017924579749298371) (lf 1017924579749298371)) (node (lf 61030076604459) (lf 7969759141945038684196) (lf 61030076604459) (lf 61030076604459)) (lf 3441021)) (node (node (lf 1351717) (lf 1035922479409578028) (lf 1351717) (lf 1351717)) (node (lf 12175202411205714526218) (lf 1103478675661520916) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 16577781943) (lf 972885284000301124) (lf 16577781943) (lf 16577781943)) (lf 954868679756480523)))) (node (node (node (node (lf 286731) (lf 94568200896536) (lf 286731) (lf 286731)) (node (lf 10847144907794593103878) (lf 8456192052) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 6375989319) (lf 1103503965234642976) (lf 6375989319) (lf 6375989319)) (node (lf 2105533) (lf 7969885260326791331908) (lf 2105533) (lf 2105533))) (node (node (lf 81000834017446539126980612) (lf 900803496814116888) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11215908654132681342992) (lf 954863185017077814) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 12691900403601361141784) (lf 1103489673596534846) (lf 12691900403601361141784) (lf 12691900403601361141784)) (lf 3309863)) (node (node (lf 954846693886673028) (lf 868410) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 69823350956063) (lf 954868681233039424) (lf 69823350956063) (lf 69823350956063)) (node (lf 1035953273856082082) (lf 7305676342096147333132) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3211615)) (node (node (lf 6375858207) (lf 8412535047308448284716) (lf 6375858207) (lf 6375858207)) (node (lf 117111478853765) (lf 1026943867457142880) (lf 117111478853765) (lf 117111478853765)) (node (lf 131407076245678) (lf 891813892429758502) (lf 131407076245678) (lf 131407076245678)) (lf 12885426187))) (node (node (node (lf 873787397950750852) (lf 7084324427007554584600) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 783720904639398026) (lf 954875276826345524) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1679561) (lf 134701181108260) (lf 1679561) (lf 1679561)) (node (lf 3195139) (lf 8781623067663315697738) (lf 3195139) (lf 3195139))) (node (node (lf 1695889) (lf 1008889887871205400) (lf 1695889) (lf 1695889)) (node (lf 3959840787) (lf 1035933474257109050) (lf 3959840787) (lf 3959840787)) (node (lf 136904298930329) (lf 1103500669518282826) (lf 136904298930329) (lf 136904298930329)) (lf 3424565)) (node (node (lf 10805780629) (lf 126457259802696) (lf 10805780629) (lf 10805780629)) (node (lf 175926223028256) (lf 8265060189303468556360) (lf 175926223028256) (lf 175926223028256)) (node (lf 61029942616135) (lf 828753600833699860) (lf 61029942616135) (lf 61029942616135)) (lf 3342697)) (node (node (lf 10625612834976808763408) (lf 8412580083304722071596) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 12027736546106405347334) (lf 1103469878763061256) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 111830139851395718072385586) (lf 972878685991010346) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 9328607284))) (node (node (node (lf 10000375941) (lf 1116976278525083672) (lf 10000375941) (lf 10000375941)) (node (lf 95119232770189) (lf 125352782102580) (lf 95119232770189) (lf 95119232770189)) (node (lf 102762974726248130400632900) (lf 134702523826218) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 3227913)) (node (node (lf 10805715085) (lf 136350985551916) (lf 10805715085) (lf 10805715085)) (node (lf 12416639155) (lf 1117004865827602490) (lf 12416639155) (lf 12416639155)) (node (lf 1843423) (lf 855785093397463048) (lf 1843423) (lf 1843423)) (lf 3375425)) (node (node (lf 101715631349897) (lf 14228111444) (lf 101715631349897) (lf 101715631349897)) (node (lf 9445602263833815416992) (lf 9150620998433449492552) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1108016365720846502) (lf 7453376403172240179226) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3375481)) (node (node (lf 2885984291) (lf 8265096202707324796972) (lf 2885984291) (lf 2885984291)) (node (lf 57729259970569) (lf 1103475376589717516) (lf 57729259970569) (lf 57729259970569)) (node (lf 2023543) (lf 1071957878195994672) (lf 2023543) (lf 2023543)) (lf 100064014286859))) (node (node (node (lf 83572548509828) (lf 1026904284635545624) (lf 83572548509828) (lf 83572548509828)) (node (lf 7449468967) (lf 9150449851752004452406) (lf 7449468967) (lf 7449468967)) (node (lf 1827015) (lf 891809491497566256) (lf 1827015) (lf 1827015)) (lf 3227925)) (node (node (lf 12013707411) (lf 109963377180726) (lf 12013707411) (lf 12013707411)) (node (lf 1116998273120780440) (lf 8456585274) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 17248821471) (lf 6493920523659648335884) (lf 17248821471) (lf 17248821471)) (lf 3260747)) (node (node (lf 12684845197) (lf 94561892728876) (lf 12684845197) (lf 12684845197)) (node (lf 46734412161093) (lf 1035940072937799756) (lf 46734412161093) (lf 46734412161093)) (node (lf 109412288167125515646877738) (lf 101166076461092) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3359103)) (node (node (lf 55528894341157) (lf 94566456573996) (lf 55528894341157) (lf 55528894341157)) (node (lf 13758980291) (lf 134700107366420) (lf 13758980291) (lf 13758980291)) (node (lf 1693419988264583272) (lf 108864000032838) (lf 1693419988264583272) (lf 1693419988264583272)) (lf 1026926274868150283)))) (node (node (node (node (lf 548899) (lf 105563317338136) (lf 548899) (lf 548899)) (node (lf 127005875364007) (lf 1008911876090232884) (lf 127005875364007) (lf 127005875364007)) (node (lf 1695943) (lf 1103475378200330276) (lf 1695943) (lf 1695943)) (node (lf 14093884496544902529118) (lf 8781623064364780814404) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 13758734477) (lf 8486421091800106762264) (lf 13758734477) (lf 13758734477)) (node (lf 11879702701) (lf 9150593966940080570422) (lf 11879702701) (lf 11879702701)) (node (lf 14564368537) (lf 134702925938750) (lf 14564368537) (lf 14564368537)) (lf 3260715)) (node (node (lf 12282224793) (lf 112163071557696) (lf 12282224793) (lf 12282224793)) (node (lf 96114251522628260181950494) (lf 8486511185782886891584) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 57731139018789) (lf 891813890684928012) (lf 57731139018789) (lf 57731139018789)) (lf 3408225)) (node (node (lf 14966595743) (lf 900814488306401324) (lf 14966595743) (lf 14966595743)) (node (lf 125907840311429) (lf 1035951068054077536) (lf 125907840311429) (lf 125907840311429)) (node (lf 2105521) (lf 101166210678822) (lf 2105521) (lf 2105521)) (lf 16643981323))) (node (node (node (lf 2483101701) (lf 8412490000317058220056) (lf 2483101701) (lf 2483101701)) (node (lf 1417261) (lf 112157300195380) (lf 1417261) (lf 1417261)) (node (lf 1646737) (lf 1103478676869480486) (lf 1646737) (lf 1646737)) (lf 3285391)) (node (node (lf 1433759) (lf 1116976278928293912) (lf 1433759) (lf 1433759)) (node (lf 1387172460461703204) (lf 918844280247222330) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 1818778) (lf 134704670769240) (lf 1818778) (lf 1818778)) (lf 3359031)) (node (node (lf 10805780617) (lf 116561923440716) (lf 10805780617) (lf 10805780617)) (node (lf 106115691389105) (lf 918844283602698312) (lf 106115691389105) (lf 106115691389105)) (node (lf 108203214782563847118798918) (lf 7969903248337021779988) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3457387)) (node (node (lf 10805829785) (lf 864785694911365164) (lf 10805829785) (lf 10805829785)) (node (lf 15503777987) (lf 1103478674856214536) (lf 15503777987) (lf 15503777987)) (node (lf 2023651) (lf 7969876238833885413418) (lf 2023651) (lf 2023651)) (lf 125351036878859))) (node (node (node (lf 13221666949) (lf 7379517368183718068248) (lf 13221666949) (lf 13221666949)) (node (lf 846773498580123788) (lf 8456585268) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 102762974726248130400518164) (lf 1103490771766001706) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 3178765)) (node (node (lf 11879456905) (lf 12885426228) (lf 11879456905) (lf 11879456905)) (node (lf 12416639143) (lf 1117009263874179130) (lf 12416639143) (lf 12416639143)) (node (lf 1826975) (lf 855758702970912776) (lf 1826975) (lf 1826975)) (lf 3547567)) (node (node (lf 7969822190145161560200) (lf 136354475212896) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 5570601027) (lf 1117002667207360584) (lf 5570601027) (lf 5570601027)) (node (lf 66527500755045) (lf 7969759139746015428640) (lf 66527500755045) (lf 66527500755045)) (lf 3473785)) (node (node (lf 12013838499) (lf 8412724198492798189612) (lf 12013838499) (lf 12013838499)) (node (lf 14564270279) (lf 1103490769752735756) (lf 14564270279) (lf 14564270279)) (node (lf 8523800679) (lf 891809490222497840) (lf 8523800679) (lf 8523800679)) (lf 123154631229498))) (node (node (node (lf 109961364504713) (lf 7527136356769936703512) (lf 109961364504713) (lf 109961364504713)) (node (lf 12819243183) (lf 900819988146356278) (lf 12819243183) (lf 12819243183)) (node (lf 1777753) (lf 134701986414640) (lf 1777753) (lf 1777753)) (lf 3195163)) (node (node (lf 46732801122323) (lf 125356540198966) (lf 46732801122323) (lf 46732801122323)) (node (lf 34638576050203) (lf 8412616123096857378880) (lf 34638576050203) (lf 34638576050203)) (node (lf 17248821409) (lf 7305577262904345001996) (lf 17248821409) (lf 17248821409)) (lf 3490125)) (node (node (lf 12684796045) (lf 954857684640104492) (lf 12684796045) (lf 12684796045)) (node (lf 97926090784102505085681668) (lf 8412724220483030745172) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7315742765) (lf 8781541981979301953572) (lf 7315742765) (lf 7315742765)) (lf 3506559)) (node (node (lf 10773348923200854310916) (lf 1008906378532012084) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 42336231399437) (lf 792718205067329562) (lf 42336231399437) (lf 42336231399437)) (node (lf 1153058410315284696) (lf 999917876880851032) (lf 1153058410315284696) (lf 1153058410315284696)) (lf 105561572507659)))) (node (node (node (node (lf 1335429) (lf 123155503644696) (lf 1335429) (lf 1335429)) (node (lf 126456052433063) (lf 1116998268757737524) (lf 126456052433063) (lf 126456052433063)) (node (lf 14966972619) (lf 1103486373316771876) (lf 14966972619) (lf 14966972619)) (node (lf 2105593) (lf 8781560015069509140550) (lf 2105593) (lf 2105593))) (node (node (lf 647185) (lf 8486457120597125791768) (lf 647185) (lf 647185)) (node (lf 11879686289) (lf 1035927976967716918) (lf 11879686289) (lf 11879686289)) (node (lf 16711885001) (lf 1103503967650562116) (lf 16711885001) (lf 16711885001)) (lf 3457325)) (node (node (lf 1499295) (lf 126456722931776) (lf 1499295) (lf 1499295)) (node (lf 105565935550638) (lf 1026926275271098432) (lf 105565935550638) (lf 105565935550638)) (node (lf 107598678076771388835266596) (lf 7453340366678639755276) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3162467)) (node (node (lf 1564831) (lf 1035922479140782124) (lf 1564831) (lf 1564831)) (node (lf 8412634141899923931268) (lf 1117018059967381604) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 974931) (lf 999890383721447462) (lf 974931) (lf 974931)) (lf 819749693805658123))) (node (node (node (lf 4630618117) (lf 774702707247513624) (lf 4630618117) (lf 4630618117)) (node (lf 59926403964965) (lf 1026937269984591924) (lf 59926403964965) (lf 59926403964965)) (node (lf 1744981) (lf 1103490771497566246) (lf 1744981) (lf 1744981)) (lf 3350935)) (node (node (lf 1187857) (lf 105564659515436) (lf 1187857) (lf 1187857)) (node (lf 1499191) (lf 109958276907066) (lf 1499191) (lf 1499191)) (node (lf 6510321749) (lf 5460866824533992112136) (lf 6510321749) (lf 6510321749)) (lf 3359035)) (node (node (lf 14563877001) (lf 13691076684) (lf 14563877001) (lf 14563877001)) (node (lf 141300197744801) (lf 9150539933640156676168) (lf 141300197744801) (lf 141300197744801)) (node (lf 131407143526599) (lf 6494019610548032061466) (lf 131407143526599) (lf 131407143526599)) (lf 3309935)) (node (node (lf 10805780625) (lf 900814491930394668) (lf 10805780625) (lf 10805780625)) (node (lf 48933166964805) (lf 1103490769484300296) (lf 48933166964805) (lf 48933166964805)) (node (lf 2007157) (lf 8781541985277836836906) (lf 2007157) (lf 2007157)) (lf 100059450884107))) (node (node (node (lf 581639) (lf 8486322012608304431128) (lf 581639) (lf 581639)) (node (lf 3288719403) (lf 1035927976698921014) (lf 3288719403) (lf 3288719403)) (node (lf 1098997070629994644) (lf 1071950178057830442) (lf 1098997070629994644) (lf 1098997070629994644)) (lf 3162383)) (node (node (lf 1450129) (lf 15033172020) (lf 1450129) (lf 1450129)) (node (lf 12819292327) (lf 123152416636986) (lf 12819292327) (lf 12819292327)) (node (lf 53332690018337) (lf 8781541966586139164680) (lf 53332690018337) (lf 53332690018337)) (lf 3162439)) (node (node (lf 10404224882845061103626) (lf 136354743648356) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 15235326147) (lf 954875279644983372) (lf 15235326147) (lf 15235326147)) (node (lf 1621353597059760200) (lf 882793494874718240) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 3219847)) (node (node (lf 15235080355) (lf 1008900882987483180) (lf 15235080355) (lf 15235080355)) (node (lf 119310502109321) (lf 134699570495500) (lf 119310502109321) (lf 119310502109321)) (node (lf 16712130791) (lf 882809992917844030) (lf 16712130791) (lf 16712130791)) (lf 136348770959418))) (node (node (node (lf 614411) (lf 864774698452910104) (lf 614411) (lf 614411)) (node (lf 16040452267) (lf 8265060179407863906358) (lf 16040452267) (lf 16040452267)) (node (lf 66526426865737) (lf 134703463465030) (lf 66526426865737) (lf 66526426865737)) (lf 3211553)) (node (node (lf 10182981044251920580612) (lf 12214845494) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 11585104749883086422042) (lf 7822338327135587500096) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 7181475939) (lf 666609717644263436) (lf 7181475939) (lf 7181475939)) (lf 3424597)) (node (node (lf 103364428988556) (lf 1116987273641361452) (lf 103364428988556) (lf 103364428988556)) (node (lf 117111478853827) (lf 1008922873220038740) (lf 117111478853827) (lf 117111478853827)) (node (lf 1957999) (lf 828755801064947750) (lf 1957999) (lf 1957999)) (lf 83572212269080)) (node (node (lf 94569074278532) (lf 105557411708980) (lf 94569074278532) (lf 94569074278532)) (node (lf 13758980237) (lf 1103475377931894816) (lf 13758980237) (lf 13758980237)) (node (lf 1153058410180837560) (lf 130854232637544) (lf 1153058410180837560) (lf 1153058410180837560)) (lf 112158642372619))))) (node (node (node (node (node (lf 548869) (lf 136347495776267) (lf 548869) (lf 548869)) (node (lf 125355869642884) (lf 125351036928052) (lf 125355869642884) (lf 125355869642884)) (node (lf 5302214727) (lf 1103490771094913056) (lf 5302214727) (lf 5302214727)) (node (lf 893021) (lf 7969903271426765963326) (lf 893021) (lf 893021))) (node (node (lf 1155085) (lf 8412616101106624823320) (lf 1155085) (lf 1155085)) (node (lf 1450033) (lf 8412670160794827784246) (lf 1450033) (lf 1450033)) (node (lf 66526963769369) (lf 16443179112) (lf 66526963769369) (lf 66526963769369)) (lf 3211559)) (node (node (lf 14295441557) (lf 15033172026) (lf 14295441557) (lf 14295441557)) (node (lf 35738356244535) (lf 918839885556187200) (lf 35738356244535) (lf 35738356244535)) (node (lf 15369789603) (lf 7305658327697637818380) (lf 15369789603) (lf 15369789603)) (lf 3227993)) (node (node (lf 6375612447) (lf 7527091331768779194412) (lf 6375612447) (lf 6375612447)) (node (lf 117111747322053) (lf 1117009263874359380) (lf 117111747322053) (lf 117111747322053)) (node (lf 13503584176538181550126) (lf 8781442903887011250214) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 475147))) (node (node (node (lf 1335443) (lf 10201579544) (lf 1335443) (lf 1335443)) (node (lf 90068884478223274941366282) (lf 109958276907060) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1695949) (lf 1103500666968145956) (lf 1695949) (lf 1695949)) (node (lf 17248821441) (lf 1071965570348154950) (lf 17248821441) (lf 17248821441))) (node (node (lf 1187979) (lf 8486511163792654336024) (lf 1187979) (lf 1187979)) (node (lf 3557187619) (lf 954868679756480570) (lf 3557187619) (lf 3557187619)) (node (lf 119311307448473) (lf 1103503967784779846) (lf 119311307448473) (lf 119311307448473)) (lf 3309873)) (node (node (lf 48929945329673) (lf 116561655005256) (lf 48929945329673) (lf 48929945329673)) (node (lf 1581121) (lf 105561572851776) (lf 1581121) (lf 1581121)) (node (lf 1099004218327990436) (lf 8781541968785162420236) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3539301)) (node (node (lf 35736342700049) (lf 7527136367765052981292) (lf 35736342700049) (lf 35736342700049)) (node (lf 12027628456416746422278) (lf 134703328747588) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 811091) (lf 855785095679164458) (lf 811091) (lf 811091)) (lf 94566456066059))) (node (node (node (lf 10000343173) (lf 1026904284635496472) (lf 10000343173) (lf 10000343173)) (node (lf 11068532857727317475340) (lf 1117015860944044084) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 51133264076869) (lf 1071947979034574886) (lf 51133264076869) (lf 51133264076869)) (lf 3383707)) (node (node (lf 3288473609) (lf 125355869110316) (lf 3288473609) (lf 3288473609)) (node (lf 1396180759832092710) (lf 1026932871938015290) (lf 1396180759832092710) (lf 1396180759832092710)) (node (lf 1576312652513787934) (lf 7305658325498614562824) (lf 1576312652513787934) (lf 1576312652513787934)) (lf 3162431)) (node (node (lf 101715094446217) (lf 126458065109076) (lf 101715094446217) (lf 101715094446217)) (node (lf 9445602264933595545776) (lf 1026930673317609544) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 131407143297191) (lf 909828290133966874) (lf 131407143297191) (lf 131407143297191)) (lf 3424627)) (node (node (lf 8265006124671624741008) (lf 918828889097732140) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 57729259986953) (lf 1103469879031496716) (lf 57729259986953) (lf 57729259986953)) (node (lf 2040053) (lf 891813893100847152) (lf 2040053) (lf 2040053)) (lf 1008906381418037302))) (node (node (node (lf 9740205138888510980100) (lf 918817891968040984) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 4228243499) (lf 8412580088802280210486) (lf 4228243499) (lf 4228243499)) (node (lf 16577667271) (lf 855780694478536752) (lf 16577667271) (lf 16577667271)) (lf 3326223)) (node (node (lf 3422773267) (lf 1032244) (lf 3422773267) (lf 3422773267)) (node (lf 136901614297241) (lf 1117019159478976570) (lf 136901614297241) (lf 136901614297241)) (node (lf 1585320401323098144) (lf 6051198665889813790732) (lf 1585320401323098144) (lf 1585320401323098144)) (lf 3342663)) (node (node (lf 12684894363) (lf 16643981418) (lf 12684894363) (lf 12684894363)) (node (lf 1613893) (lf 1026932872340865100) (lf 1613893) (lf 1613893)) (node (lf 109412288176133265261609034) (lf 7969786163542802956324) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3473789)) (node (node (lf 29140078338083) (lf 9150620983040286703660) (lf 29140078338083) (lf 29140078338083)) (node (lf 99740291179273090748661770) (lf 134702523645972) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2023607) (lf 999906881764573252) (lf 2023607) (lf 2023607)) (lf 954868683447631936)))) (node (node (node (node (lf 548875) (lf 10200973336) (lf 548875) (lf 548875)) (node (lf 10847144912193109417990) (lf 900825483422728244) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 7449731143) (lf 134700912672800) (lf 7449731143) (lf 7449731143)) (node (lf 2007229) (lf 891820485338775620) (lf 2007229) (lf 2007229))) (node (node (lf 11611021453) (lf 7822338305145354944536) (lf 11611021453) (lf 11611021453)) (node (lf 1369121227842879504) (lf 8412724203990356328502) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 15101272277) (lf 1103490773108179006) (lf 15101272277) (lf 15101272277)) (lf 3326247)) (node (node (lf 10671562899) (lf 16643981370) (lf 10671562899) (lf 10671562899)) (node (lf 69823216705591) (lf 9150539929242110165056) (lf 69823216705591) (lf 69823216705591)) (node (lf 1876069) (lf 7969759128750899150860) (lf 1876069) (lf 1876069)) (lf 3277151)) (node (node (lf 10805829787) (lf 819749697295401004) (lf 10805829787) (lf 10805829787)) (node (lf 125907571875973) (lf 9150612004428334268512) (lf 125907571875973) (lf 125907571875973)) (node (lf 2105583) (lf 909828290939273254) (lf 2105583) (lf 2105583)) (lf 14228217940))) (node (node (node (lf 1089541) (lf 7379472332187444281368) (lf 1089541) (lf 1089541)) (node (lf 95669055742090) (lf 1008918473160097844) (lf 95669055742090) (lf 95669055742090)) (node (lf 1843405) (lf 1103512761596231716) (lf 1843405) (lf 1843405)) (node (lf 3219847) (lf 999917871512141912) (lf 3219847) (lf 3219847))) (node (node (lf 1302667) (lf 1026904286380720152) (lf 1302667) (lf 1302667)) (node (lf 12282388643) (lf 105560230330426) (lf 12282388643) (lf 12282388643)) (node (lf 9150593986187708924056) (lf 134703731245130) (lf 9150593986187708924056) (lf 9150593986187708924056)) (lf 3473717)) (node (node (lf 10268876937) (lf 13422641224) (lf 10268876937) (lf 10268876937)) (node (lf 175926222913568) (lf 8412634141893413404744) (lf 175926222913568) (lf 175926222913568)) (node (lf 61029942616103) (lf 7969759133148945661972) (lf 61029942616103) (lf 61029942616103)) (lf 3359083)) (node (node (lf 10625756950164884619280) (lf 8486367059599694495788) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 12027736546106338197510) (lf 1103472077786349576) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 2023669) (lf 101166479114282) (lf 2023669) (lf 2023669)) (lf 105557411659787))) (node (node (node (lf 11074117765) (lf 83571339853848) (lf 11074117765) (lf 11074117765)) (node (lf 97318390243469) (lf 1117019159478976564) (lf 97318390243469) (lf 97318390243469)) (node (lf 102762974726248130400632852) (lf 101166479269930) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3260681)) (node (node (lf 11879456909) (lf 11543756844) (lf 11879456909) (lf 11879456909)) (node (lf 105015777091751) (lf 1008922871206674490) (lf 105015777091751) (lf 105015777091751)) (node (lf 15101321423) (lf 101164197412872) (lf 15101321423) (lf 15101321423)) (lf 3408193)) (node (node (lf 119307817394313) (lf 125359358771296) (lf 119307817394313) (lf 119307817394313)) (node (lf 1597507) (lf 1035937873914544200) (lf 1597507) (lf 1597507)) (node (lf 1071983720075411622) (lf 7969885237237047148570) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3408249)) (node (node (lf 2886000675) (lf 954857686116761644) (lf 2886000675) (lf 2886000675)) (node (lf 57730333745161) (lf 1103478675124649996) (lf 57730333745161) (lf 57730333745161)) (node (lf 8523817079) (lf 7305793455477668479024) (lf 8523817079) (lf 8523817079)) (lf 105557411708939))) (node (node (node (lf 900803498022609028) (lf 1116976278525132824) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 7449600047) (lf 7822320307239519846454) (lf 7449600047) (lf 7449600047)) (node (lf 2023647) (lf 1103500667773452336) (lf 2023647) (lf 2023647)) (lf 3277077)) (node (node (lf 1269907) (lf 112162400469046) (lf 1269907) (lf 1269907)) (node (lf 136351858475160) (lf 136347898544186) (lf 136351858475160) (lf 136351858475160)) (node (lf 15101321377) (lf 828743704692031500) (lf 15101321377) (lf 15101321377)) (lf 3293515)) (node (node (lf 10805747853) (lf 864785690750517292) (lf 10805747853) (lf 10805747853)) (node (lf 55530505183301) (lf 1117004865827848268) (lf 55530505183301) (lf 55530505183301)) (node (lf 109412288176132714901618730) (lf 7969849213937586257956) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (lf 3383707)) (node (node (lf 55528357404677) (lf 1116987274044571692) (lf 55528357404677) (lf 55528357404677)) (node (lf 13893198019) (lf 738675009538785306) (lf 13893198019) (lf 13893198019)) (node (lf 1693419988264583256) (lf 1071965575314260038) (lf 1693419988264583256) (lf 1693419988264583256)) (lf 105560230330379)))) (node (node (node (node (lf 77978150488493595035746308) (lf 109961363914776) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 100067236438178) (lf 1026926274868150324) (lf 100067236438178) (lf 100067236438178)) (node (lf 1827023) (lf 1103478676735262756) (lf 1827023) (lf 1827023)) (node (lf 14093884496544902529086) (lf 7969903275824812474438) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 7527046280383705464964) (lf 9150503878454858579992) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12953460911) (lf 1008906380545622070) (lf 12953460911) (lf 12953460911)) (node (lf 15101272265) (lf 1071961173174108222) (lf 15101272265) (lf 15101272265)) (lf 3326251)) (node (node (lf 1302681) (lf 116561118134336) (lf 1302681) (lf 1302681)) (node (lf 106115691372719) (lf 1008911876761583680) (lf 106115691372719) (lf 106115691372719)) (node (lf 107598678076773038304280644) (lf 909828289194442764) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3440993)) (node (node (lf 1302683) (lf 918828887084318764) (lf 1302683) (lf 1302683)) (node (lf 125908377182341) (lf 1117015860944126048) (lf 125908377182341) (lf 125908377182341)) (node (lf 17181819056) (lf 1071957877524906022) (lf 17181819056) (lf 17181819056)) (lf 16644137080))) (node (node (node (lf 4630585349) (lf 8486276976612030644248) (lf 4630585349) (lf 4630585349)) (node (lf 26941055131685) (lf 1117004865827602484) (lf 26941055131685) (lf 26941055131685)) (node (lf 1843345) (lf 792724802137096230) (lf 1843345) (lf 1843345)) (lf 3293443)) (node (node (lf 1695903) (lf 11543150636) (lf 1695903) (lf 1695903)) (node (lf 1387172460461703188) (lf 954873077803057210) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 14899822746) (lf 1103512765085892696) (lf 14899822746) (lf 14899822746)) (lf 3408183)) (node (node (lf 12416458905) (lf 123158993305676) (lf 12416458905) (lf 12416458905)) (node (lf 106115691389089) (lf 8265096218100487585864) (lf 106115691389089) (lf 106115691389089)) (node (lf 108203214782563847118798886) (lf 1071938082557460500) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3162479)) (node (node (lf 12953329823) (lf 7822320301741961707564) (lf 12953329823) (lf 12953329823)) (node (lf 15503843527) (lf 134702523547656) (lf 15503843527) (lf 15503843527)) (node (lf 2023603) (lf 7453376411968333201450) (lf 2023603) (lf 2023603)) (lf 136347495333899))) (node (node (node (lf 13221798021) (lf 7822239225953552613400) (lf 13221798021) (lf 13221798021)) (node (lf 846771849111306380) (lf 136347898544180) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 119311307415701) (lf 1103500667370799146) (lf 119311307415701) (lf 119311307415701)) (lf 3195149)) (node (node (lf 1187977) (lf 13422362676) (lf 1187977) (lf 1187977)) (node (lf 135802102669479) (lf 116556688949306) (lf 135802102669479) (lf 135802102669479)) (node (lf 1843297) (lf 7969876220142187741192) (lf 1843297) (lf 1843297)) (lf 3178821)) (node (node (lf 1269787) (lf 15033417824) (lf 1269787) (lf 1269787)) (node (lf 5033746499) (lf 8412670172889455689804) (lf 5033746499) (lf 5033746499)) (node (lf 57731273498697) (lf 972878685319921696) (lf 57731273498697) (lf 57731273498697)) (lf 3506553)) (node (node (lf 15235063971) (lf 8486511174787770613804) (lf 15235063971) (lf 15235063971)) (node (lf 13490512009) (lf 1103492968776024076) (lf 13490512009) (lf 13490512009)) (node (lf 8523800631) (lf 7969903263730184568880) (lf 8523800631) (lf 8523800631)) (lf 125351036928011))) (node (node (node (lf 106507) (lf 7822284261949826400280) (lf 106507) (lf 106507)) (node (lf 16040468655) (lf 9150485880549023481910) (lf 16040468655) (lf 16040468655)) (node (lf 53332287332425) (lf 1071953476592713776) (lf 53332287332425) (lf 53332287332425)) (lf 3244315)) (node (node (lf 46732801155093) (lf 126456051843126) (lf 46732801155093) (lf 46732801155093)) (node (lf 11585104751532957909034) (lf 900825485704495168) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1153045214564909216) (lf 7453151215494289850380) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3342675)) (node (node (lf 87971266199692) (lf 1008900880973856812) (lf 87971266199692) (lf 87971266199692)) (node (lf 97926681079912863791333380) (lf 8486511196778003169364) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7315693645) (lf 7969903257133114802212) (lf 7315693645) (lf 7315693645)) (lf 3539327)) (node (node (lf 10773348927598900822020) (lf 1026920777309929524) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 12249124504285601153092) (lf 134702523695130) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 1153058410315284664) (lf 118759604682840) (lf 1153058410315284664) (lf 1153058410315284664)) (lf 954873077803057159)))) (node (node (node (node (lf 1597573) (lf 125354526933016) (lf 1597573) (lf 1597573)) (node (lf 1035927981531652258) (lf 105561572507700) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 16040714443) (lf 855774097408770084) (lf 16040714443) (lf 16040714443)) (node (lf 17249018081) (lf 972886378143219782) (lf 17249018081) (lf 17249018081))) (node (node (lf 385055) (lf 954846691000483864) (lf 385055) (lf 385055)) (node (lf 12953460881) (lf 1035927978309894198) (lf 12953460881) (lf 12953460881)) (node (lf 14564270233) (lf 134703328591940) (lf 14564270233) (lf 14564270233)) (lf 3178801)) (node (node (lf 100066162573458) (lf 12885770304) (lf 100066162573458) (lf 100066162573458)) (node (lf 105565935550622) (lf 1026926276613275712) (lf 105565935550622) (lf 105565935550622)) (node (lf 107598678076773038304034852) (lf 7305793435686459179020) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3391845)) (node (node (lf 1826975) (lf 94565114003500) (lf 1826975) (lf 1826975)) (node (lf 8412670170696942895236) (lf 125352782151780) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 974899) (lf 8781650069469870669862) (lf 974899) (lf 974899)) (lf 94561892663307))) (node (node (node (lf 2483200005) (lf 83566776451096) (lf 2483200005) (lf 2483200005)) (node (lf 59926403964941) (lf 1117009263874179124) (lf 59926403964941) (lf 59926403964941)) (node (lf 48933972369429) (lf 1103492970520854566) (lf 48933972369429) (lf 48933972369429)) (lf 3416479)) (node (node (lf 1140957193) (lf 109962706092076) (lf 1140957193) (lf 1140957193)) (node (lf 1396149973036711974) (lf 1117002666804314170) (lf 1396149973036711974) (lf 1396149973036711974)) (node (lf 6510321741) (lf 7231844327605877866504) (lf 6510321741) (lf 6510321741)) (lf 3391803)) (node (node (lf 14564139161) (lf 136353133035596) (lf 14564139161) (lf 14564139161)) (node (lf 106115557105825) (lf 954873080621727816) (lf 106115557105825) (lf 106115557105825)) (node (lf 131407143526567) (lf 7969759136447480545306) (lf 131407143526567) (lf 131407143526567)) (lf 3342703)) (node (node (lf 12953329817) (lf 7822338316140471222316) (lf 12953329817) (lf 12953329817)) (node (lf 57729259987013) (lf 1103500665089097736) (lf 57729259987013) (lf 57729259987013)) (node (lf 991349) (lf 7969903260431649685546) (lf 991349) (lf 991349)) (lf 100064886734902))) (node (node (node (lf 1122313) (lf 819738702179123224) (lf 1122313) (lf 1122313)) (node (lf 3288719399) (lf 100062672142390) (lf 3288719399) (lf 3288719399)) (node (lf 134154714382484) (lf 101166881873968) (lf 134154714382484) (lf 134154714382484)) (lf 3211535)) (node (node (lf 1204243) (lf 15301640244) (lf 1204243) (lf 1204243)) (node (lf 16577454263) (lf 1117015860944044090) (lf 16577454263) (lf 16577454263)) (node (lf 53332555800609) (lf 972852293282758664) (lf 53332555800609) (lf 53332555800609)) (lf 3211591)) (node (node (lf 1302683) (lf 15301853284) (lf 1302683) (lf 1302683)) (node (lf 13624729795) (lf 8412724216084984234060) (lf 13624729795) (lf 13624729795)) (node (lf 1621361843598311496) (lf 891800694129475616) (lf 1621361843598311496) (lf 1621361843598311496)) (lf 3375485)) (node (node (lf 12013887651) (lf 1026915280154820652) (lf 12013887651) (lf 12013887651)) (node (lf 14564270217) (lf 1103512759985618956) (lf 14564270217) (lf 14564270217)) (node (lf 2040055) (lf 972881985465417790) (lf 2040055) (lf 2040055)) (lf 8456192011))) (node (node (node (lf 1155211) (lf 864774699795087384) (lf 1155211) (lf 1155211)) (node (lf 12819226791) (lf 8412634131997808754742) (lf 12819226791) (lf 12819226791)) (node (lf 48933972287513) (lf 134703731900490) (lf 48933972287513) (lf 48933972287513)) (lf 3244321)) (node (node (lf 10182981059645284720644) (lf 12885426234) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 12953559213) (lf 8265060184905422045248) (lf 12953559213) (lf 12953559213)) (node (lf 7181492323) (lf 8781316788803793485836) (lf 7181492323) (lf 7181492323)) (lf 3473749)) (node (node (lf 103364831641740) (lf 94566456131628) (lf 103364831641740) (lf 103364831641740)) (node (lf 125907571876035) (lf 1026937270387376212) (lf 125907571876035) (lf 125907571876035)) (node (lf 69826438324327) (lf 7305676356389798494246) (lf 69826438324327) (lf 69826438324327)) (lf 864774695634010123)) (node (node (lf 125355869642914) (lf 109955995090996) (lf 125355869642914) (lf 125355869642914)) (node (lf 112713566560397) (lf 1103478676466827296) (lf 112713566560397) (lf 112713566560397)) (node (lf 1040507) (lf 7305793463174249873470) (lf 1040507) (lf 1040507)) (lf 116556688949259))))))
set_option maxRecDepth 524288 in
private def p27853 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a327c4c02907413e1e040819b1ee93e16069814d00da006c7c1c19105aa047a7c0c1910175198e01583a0814b0294331873b0e1e131a723c0831c8d394e0258e529eff01240384f05808a3c127bec3d700e139860228e609ef7198c0524f0582763c127bcc0491cc1056607081589eef037420a80ba9eeb037437046858d0a02327b9c12f00d93dc60228f048cdf1cec3374f6f865206b27b6c61312c93dae45e88bb0612233a7b4c6350c913d9e1418f089ceb016473a420f841e029275fc2651d7d3d9609481ae8dd71b7c3ae86ea9ec7020c13880ba8cbb0164052865d0eb619240338005040d3d8614e80ba8dc3105c05d4661814a1974330875b0e9619243708065000e0e9a7afc0a50cba19843ad874b0c921b841d3800700cd3d7606e8f5a959315fc5644f5b84e602ea7acc121023d3d5e15e83249eab00c40464f5382420af408f4f49818e101c7a44e759cea3afa7a7cf4f01493d4606882589e9f198432680668ccf199c0524f4d8c26132a7a5c56507d13d261e3863180b218c27a3c65d0149081e103820c9ceb39d414847458ec61d142d64f45861223a27a1c059006a018a7a0c64d0d4501ae02c806a9e7f0ca41484ee7812a095a107cee7041d0c4e30983128d931cec36446dd81061b7236dc74b0db53cf60ff82031e77074c12a46e78d961b9a342c68501490936027824d1e73074c0fe465f8cbe0292793c0831e4d3cde78181ac9dbb074476e4f3580b202fc04480651e67193432c422585ea0892798c27506413c662df8f189dcb16247724f2f86120caa796c7710d7f1d8c35f46958e761a52795c0cf049e0a82794c7510da13c9e0ec827904653c96027817c8c6f1c4431b4f2384e6085a790c5ed1e3f18243a787630ec13c760df83489e3709cc75c47178e2e138a78cc5cf0bd93c5e2be85968ea31d4c3a846658cca029237dc7630df53c5624d84f68d9b171415282b68d7b0cac36686bc9e270a9415a4f1183320c92787c5551c893c36155830f05f11db63b7876d1d5119ae335875d0c953c2e0e180ba9e13106405d4f0783a207f2349c5c50d253c060ce82d1023d1a4e1528f008c5f089c052862f0d251a463ad86909e0b032c0364ead808a3ab2108c1cf0a660842344c74b0d113c0e33f864d8e961932780c2b503ba0be277fc76f0d793bf606d84f3038d3bee2e282b51d4e17b2350c6930d420a3a32bc75d0cad3af675e828e9c9316b43048e490e853be62df8e3f1d51191e323876d1d2d3bde3ae86929dcf3b9c3444eef80b63bba771c0a501161a1632e875b0ca918f60618241051d18e637380a50c7a199a315c6850d1a18ac31c86490dca3b8a77ac661014918c6052865d0cc218ac31886490dc23b8e77180669de71d2c3704ef18d1a1c443724eef839e0832776c6570d431d743504eeb808e01b2774c085082602ea773c74b0cc13b9620a854a8d4f18e43534ee3800e0ea2770c27f033a0b741924edf80c63aee0528ebb0c913b7613f82cf042d3b6e39d86789db30f441ce4ed78c6a19ea765cecb0d093b563ad86848ceb1d7433a46ed84aa0964041827b0dbb074c11946358eb61b72317c75d0cbd002e0ad86750cf218bc31a865f0dda029400583e49da70cec1904ed18cf606ba767c0a905413b36074811e9d971d6c3244ec98eba19aa763c3d708e53b1631c868c9d871dc4398c7630e613b06098811e840f1a3405286390cc907fe0ff801d040d3afe0e7820a9d7b029434f8ebb8eb6197275cc1d1042d3ade0e882189d6b173c30b8eb39c7a17aa758c01f1d5f00ac0fe4e578096395a756c0cb00e13aae2ea8e938c2e38fe3b686470ebf1d7c304431f8b9e38fa18ec31f016a0c7235dc5cb070e1162322c6450d75077674986bc83b7076c0ee85ba8c7f182431f87609d53173c74b4e8f9d1e1af2753c74f0d571d8c35546418ea21904368832a9d370abc01644e58c12139474d87609d4b17842e3862105ca17e231fc63f0e2b1c542704ea38bce17d62e3861d0be93a860eb802c8d9b191c36646198bae186274fc1a906593a7619682c30d9a1ad63b786b49d371d8c38a4e998b961254083845a9d2f17fc30c4e958eda3a4e3b786a89cd70adc356c6091cd61ab2748c3b506c917be2df85ee8e8f188474646fd8e8e16b2338c7530df9190e32186709d1f1dbc3a64e8d8b8e17d2745c6410d720b0a744c7530d593a1e14f829701753a160f0827d04593a0e2d88e4a9d0309e41164e7f89c21c5e3a887530e2d148e2e485229cfb006c014839a9cf709ec1164e7981aa01b2000c0050002097c1068e77851e39d6342875b0d3d17ee2ef85fa8d8f1d6c3634e7385fe1842738c5e3077139be059802c9cdb18243908e6b8ea61d920ebc1d503ae16ea734c5df0be9399e0a884ae9ccb036c0a783df00dd398e21280ba8bfb18842fe4e6181a60534036470b8eb61c2a72fc5c70bf9397606a807089eb13d430844ed89da184272dc41507a239661ac83b89caf035c1ed80709cab10541eb83b89ca7035c1ed806e9ca3182419587610ec61b3a727c5d3090e17ba726c3030c21392e18086109c931dbc3af4e4784fa08ba722c5bf0bda1464721c74f0e3f1d8c38f4e41848a182434e87410ecd38fe2f686171c7b1d3471dc76f0ed938e62df85d30bdd38de30182ab060e0bda71ac1d904f2087a2f5c5bf0bd5) (q (ReplayFast.packedGroup 6 0x8dc1135067881e14b41d4505588364152832c0cf012d418e74486d0a0c30c3c71c8e3d1d2d417e04a817ea0bb09d4192505b9f7e0d3282cc4e30e321dd2256c4ad09ed415e2f0861d0bed414e2e39052a0ab0d7c1dc43a3812a09621ccc399003e0e8a829c61d0c2141460688096a09f01441ff904d86b60e6a825c2a30d660ad2824c7010e85400e2b89002a08f1bec38f85170b4e1132822c48f08b5410e18482faa08315d43af86cb0ad540fe1c5845ca07b0a8c18582c2a0770e4429350398d8240de74486cca06b188c3085033838a0d22818c36708b140be1c58522a05b141c016502b8ce2113a814c5750ad9409e2e785eea04b1d3c2f750238c4a1842810c751089e16742f7501f8216117a80ec5070a0a00b280dc479089e03cc0bf81a309cd3d8614a8f60a0333ca41965017891e13da80ac14b02f1404e30485990bdd40463af82a51dfe0bf2807cf1f0bd5403615282fca01709f4804c1d30459400e03e807b2005401e78f85eea00b1d442f7500389fa15b2788c27b1e21400602d86e51de63b1477a800d04193ffe03e840b0e353ff600d81fc9ff70d5c1e38ff987523fde7b480668dc3065406d86e09feb17241014ff3806e031c1e680669fe33da40324fef89a612ca7f6c5bb03ae00b428282049fd70ca40c28f369fd313342594fe7823e11940aa4f0d846e3c327f2c1730c213f8e1ef80749d9714f42a185ba868b3b2c106433f868a0cfc3084fe182e616527efc41507713f760e58f431d96082a7edc62506913f6635682b89faf067405d4fd589de071a7e9c0651fa33ccc0454fcf833e047a2c8c5910c213f3609d8f01003601b20a3c047028d3f2e13b82a09f9309a477a4fc785423f1605c84389f870bd413386730d223f04008822a9f830bd40c4815c8b2b16543084fbf84ea06847ba4fbd8342398a7ddc4910d753ee61a883a69f6f0c0c12b4f67833a3d9a7dac1af0116195c33e4fb38982182216fc2df05b216ea7d8c25f0a5e160a731c2831cc538b633686589c5338b42088e289f5f0a9417b4fad834605da7d5c02b04053ea620a84389f4f00ac1ce4339867218427d2c69301f539de12f852f1cee08327d1c20d0d1e1b9c1d54fa18506165a768c44b01f919be38d8ed0828f051c03646338cde18ca7cfc1d704093e760338f9b9d963afa72cc4231cb13e66024806c9f170a0c7c1c42301753d561eb8f7e9e9b0a0c19146a184ba1a827a5ce6d0a393d26193831a9e8f034420080969e6b0d641cf4f0d84ba0734350c6a1044d3be630486d306593bc61ae85ba9dd71ad43544eb581a605047754e758e321382734c0db08711dbe37a87428ed7195c04447699de20ea23b3c0310111002e03e800a8d0b01dc342420780b6081a107c05b041d1d9603e8f488ec7097c73a462b80ba18aa112c07b04491d861308f3e8ebb01f47a5475b88223d32108c05d04211d4e2ff8ef88e9701dc79a431f8bfe0c7a3a4c5c71cd117ee2e385fa8e8301dc7aa46938c061a4a39fc6031e191cf62ff8eb48c3317fc30c406780b2019a031c05900c501a602c806880cb0164032456f8c0215ba2b5c6010ad515b6300856c8ad318042b445678c02159a28dc5c10a3514762e0851c8417016c105408d80ee0232113c07b044d056e03c815a82bb01e40ae43ab80ba0eaa1d4c05d0751022603b808887cf01f41f343a780ba0e9a1d7c05d075d0eb602e83ac841b016c10643e580fa0f92045c07701150ae62e282b8856f171415b42bb8b8a0aea228c5c308a111562e1845488a7170c229444f8b86113a15ac5c5056908ae03d822a87d301f41f445ed8b7e17b230ac5ff0c290bde30182f685fb180c17e42fb8c060bea17cc60305f117c62df85f0889b170c22646178bfe185a30dc5ff0c3508a603d82288a3f170428f45178b82145a28cc5c10a311cde2e38f8a8e6b04dc7c146fd8ea61bf235cc7530d711c863a987208e3b1d8c38e46998ec61a62383c74b0e0d19b63a5866c8bb71d6c2ed45018eb6140238dc75b1e8d18a63ad86288dd31d6c39b46d58eb61ba2369c6d50da51b1636a86c48d671b5435947198e361c62380c71b0e011bd638d86f48e5f1d0439a47298e821ca2379c7410de51c8e3a087228b5b1dbc2d646cb8ede1cba21dc6cb08751cee365873e8e5b1b2c39647138d961c4a388c7110e791cae388872a8e1f1cec38747098e761c22340c73b0d0118b63ae862c8db31d7436c46838eba1a0a304c76b0c111d0e3b486088e3b1d8430446f78ece182231dc7650c11176e3a485da8b5b1d0c2d645018e3a140221dc6f70875005e31d80168c6718cc00b462d8c5a005a314c629002d3cde06280591e6d3e5e13d82329d7f016c75f4f138b8a3c4a742c0831d093a060418e809cf7020c73d45fd8b8e17f204bc07f012d14962e4852487e302141f84233810608ca116c083045908be041822e8463020c118445b8b96116a294c5c90a51149e2e4852688bb172c22e44598b96116222fc5cb08bd17de2e385f68bf3171c2fc4f958bba17d272ec0491cb93e4e0c88137023d3cde79b80629f2306440968ecc82b301e40ac469d8e821a727c7c2ff04a13e360c88135023d3e2e24e8e689edf0984064832905191a560648f6e8cf31a5433c4e79809239e27b9c0471ee519ce3ad86728d1b01dc06182410076022231bc0170c6e) (ReplayFast.packedGroup 6 0x181627d85550bda1d3c38f87450c0a145a889c533222545be30a8e3d0bdd41de83b84e6a2db07f4293516b81e605da8b4c187035d459e1fd845b073545961e68c98a2c710f407e51618612453a8afc08702ed457601c80c10115456e01c80fc9c5b00e40608e2c89e313c4308408d848202328acc7550be1455e37d8450a2ab09b43425153844638da8a6c6b30575383e2f68ea7056d38368a68e0d079e383a8a6c3cb2299384e1e083c7078a384a8a8c1cf040d3bbe1328eeea29f1db478c50bda17a1b328a6c3cd1c3d452e2cf82b6a2931d3c8a3c6ab216545162ef84990c3e3a328a1c4fd0ae214628a0c5030a4944fe7ff8648a27b13ec28b45538d560aea2a7c5530b6a153a89dc0311dbd44e66d582391b8d44de2e48610a26b173c30a414b8296115c257513386123aa2898c35707c944be3a7912d8d560ad2861d0c30be144ae0f685790a3d44a63128e4a9c5b022c71680fc9ff300540028ff8a24f1874867437786ee1b6432551258c92448e31a83a6a1b3178417290d8a24303dc22a47478bbe1d1a719d0b50569388e7a0828e9b3f177c2fa4d9d8602071a6ccce231b3a36642968d9e9c4738cc711852f1c4938ce29885331c65447e1858619223b0cac73ac6d30eed1dd63ba84bf1ce9417e181905ea23700541d747f38c1e1fca88cc3a7000e0192315c62b0419445e1a883bd074d44560e5911384da0832888c045019601ba887c4230771443605680ab0b19442e070815aa213098c0618ef48ddf076c10b43e787ce160c38886eea20f0fac7f751058a6615940e7820d220a1a3a34bc2270d2e441639d8582a20706a4880d0190be143fe20f836307e143f636586a890bb21742aa885aa1f71d3c38f8516a1f315ec1fb50f78bce16ea876c57721d939ce3138e72a1eb011c03950f386e243c627e8516a1df16742cf8d48a1db0dbc2ad8516a1d7064c83950e98b9e17aa222c5a7088a1472873c5030a451bd637a8724a09b14942918057209943962f38472a1c70c0c04a8254a1c30dfc1c7802c9f13006c7c444a5894a116a853c5c5214d437e6628d8b0782363286ecd7d1b1e15946cb50db8a060ecc2a850d98c4217da86bce8905690d161a280669a3736bc68d82391b9543562ec84ff1c91434e25e85c305560c3c3e850d18c4a165a867c5df0bed43360428081096d432e0118216a193126472f50c78e021132862c3012181430e3a786ab0d9943062e59022a17f0adc85ec6b30eb217ba85dc07f0032020c011820304ad42e62518458a16f146485ac7230d5d42ce15182b69ff70c0403f80811ff542c67448f12a15b16fc187831ea14f1ab4789509b8e9e1aac789502189fa14627fdc1c502f51d0e25e85bf08f21d0c31d870120413c761808e8b8c423a2a74ec07f00420064040810d02f93a2e2e386108ad7088c2b54da7897e18ea6a4c44f0e070adc35987029a3306fc1774c8380fe020c12b48098062018a3f9cff504ad1fae39786c28fcf1bdc39185168fc7101c7fd47e18a0616ea3eac2570fa7006401182028fa3180c84d47c58ba61f123e5ce8b0ee51eb63d682c28f8f1acc85347c5858617bc3d6c6450eb11e96042808109711e6e01880651e661d0211fc23f004202bc08f807f010242b43e587a50f8a1e6c30687ac8f8b0084057811f016201fc040831b060206fc0bd47c38ba60aac15b8eeb05851e6e3cd83011e391eb63d6817a8f373a643e8879b06061f0c3e98c790c211f0e03f8081038205ea3cdc7d11d321f0c3cd87e708f211f43f584330fc51e6e2e982ab00fe020c04083070f7e369c68982c303461adc35c81770d561b44079832b056e08e43cd47c39d321f1423c847d0f8e10cc3e147d38fa611e43f383070f891f4e3f583070f8d1f4604180811a9236b417a8dde8f7f174c15583071d391e9601080af023e1f2c856823f01621efc306830306020c6c3d247cb80fe020409b813102ed1e960418e5f0f961fcc3d283071b4e088c40447bf80fe02043d087ad9f2205f23d0c07f010205ea11fc021015e047c03f8081215a08fc0988f910f421f7472f860d02f51e8611f8f9100fe02040bd823f0f5a1efc2e982a301e60c0415b87d10d521ad4161830b0fc108fe01080af023e42b474c87d30b861efc03f8083010205dc7c981c10faa12f4857860d06061e8472f87dd08f238e468c8dad19061d3c11f871ca15f01fc040817ca15b01fc0408133027205da855c2ff05360d32815d02b0c7542a6824844ca14f1d642f650a584f2076410c50a3879a145449550a184e63ada84fc051012d42764a2893506de249a755c5ff0aea15fc755509b8aea088c3af8eff05ed42660ef81e10b75425e181905087d3101c1ab83af0dd60fa284ac0d906820a82849c40b06ae14cc1d750918a660eb2847c07d08121c6a846c26b031a3bd2067c0cf0496025a845c5d50c2d422606c9087832602ea7ccc0d31f311db63b6874ca10b15647188d9b0a66387a841ce430bd9420627e851ca0fb0bc42ef819320f941fe7f883a6a0fb071c24c861f05d217e2163cff707590afe15f859f058d41ee029810c843f151c10f507984ea0a8283bc7190e853b460208ed0a0eb15942c25073810609ec05d50718796112c245466b8796112c032866b01f941be316864a8ed71dac325506d80ae00b2835c5090bca16ea834c25d039a))) (q (q (ReplayFast.packedGroup 6 0x2942514d19f1452291c23b8a3ea33f4abc8cf848314414abe511847d14754ab62418af091572a1423e8a70911722ac445847711414aae2e785d30ba22a7a78fc5bf1e3d28d62bd8a348f43029c05781c70f4139ae2e28e6a819b05e40be80cd038d404e3ac9012a5530e44953c35b07e14a963b790f896e32dc42b9857513952dc64f6857b16e14a8e243848325433a64446529fa53e15cc2ba89c8a53f27ac2bd8b6ea53b041c253845ca537070c1a551eb8b5647aa8d8c0f3236144768f2830b223947ae8f5845e9df7079477d52998ba6481a94bc71d0d9e0cba94ac5030a4d279687d89e4a52707b428e52918b9e174c550528f8ba2403a896cf191c8b39143a785a922594a362cf8e328aa7154c2f8528b88ea4a26079845aa50f15e487d4b678af22d9a942c1ed11894a0e2498458a50318742c5854f04e6165a5b3c1ed16cd49fe2f2850b0b7549f60f688cca4f716fc80352798ab6244a807c5bf201d1c5e38b85eea4ef0d9c84152759c8617aa939c055073949c607990b2a47b48f4840524d8bc645fa85bc571249939d685b82ba89bf0c2c93884df09b20cb473a8618a4e30c2c71c91f30e9a136c71d8618a4df17948bf526d972212fc5b5526b80ae014c22f4b678b8a2d9a761c57f24463b0c84552698ae615c45ab52678b8a1c72932c1ed1289190632085eca10715c484190f0a4670a1c91952638af21c72863d0c70e4949860f688bca4bf39b4878525d8e221b92928c6b324a1496e2bb83732151496602b839ea4af174490352558afe175430a502585461d14812525386e6411a928c59f0569493e07b91cca49b15d44d647038b6e16e42a544558e061152925c72b0dc93c8e2a7850b1e45492626086f68dfb18042e186fca48f079491f46fd8ace1ccc3978e890dfa1bdc22182b6a48b15e40f68f0f89f617447875243854617642d652418ae215d44bc523f8a5214941ca902ca47b42d415d523b8bfe173c903523983ca14923a4c4a10e9148de2dc85228fc3179c3f050a98b8642a291ac1ed225f44bc71c523383460cba90aca570afe293a50fd215143d48c62ad90f2a45f45b490644a9895217d2905c5d1241548b623c9206a45707b4914c2a3056945368a68608a44f07948a0522583da0aea4e1c571138545b6015801f22d9488e27f857f0acd48862ba857312e5487e2cb921d84e6412e06e82a096cf412c30449df93be15e42bb89c693bf277c2bd8b66938715d42b989c2a2db0d8c1ad916ca43742d415c5219850e094290bc479239b43bc8e652158afe2862909c5730ae22d7a908c5730ae22da2907c3630a19483620983f0a41715542f644538d621acc38086090b46114a904c57721f5481e2e29006a093412422a520586be106c1f8520391c2239c471857f211548062b8871ca3ff180427e85711cda1462897c2a3225d47f62ac8958a3f7154c2f74ea79d4e17c280fc393203d401636085cf200947e617f8e8aa06311d48184a4b8b7e170452551f782c613da8fac307237147ce18591b8a3e3055c80651ef8052007c08651ed88f2406c2f851eb81e60ada8f4c0f7056d479e1798c18a3cb175c1858616a3c7174c2f651e1836a02ea8efc0f302ae05f280dc74f0eae1bec38c901aa3bb178c23951cb8c0213fc2e887452395476e0ee8faea3b30c2478c91d79d1e3eba8eac6cd1d4e3c628e9c36306b6148a8dbc1e103a614923b9d1b70ee5474674a8616a39f0e2487351cd8bde469e3a786ab0df6469a227c5ab089d46be2ff91aea3971d3c2f6514b8e3a18ec3a78e89229617b28e4d04908a5154e2a9874ea38f11cc08984aea38b015c10151c3803e080a8e0c0b5038d46fe80681dd1e2546f63b685ee8adf13fc2bf856ea3771acc15b5149a29238e28dcd0191c7146de3a88f18a36b16fc2e18a3ea367063c05d51b183ca0aea8d7c71d0e9e3c62349c3090d2546b62ff871d0e9e43a28d5c47708f22d225a8c47708f22d428d4c74f0bd52b861ea854e95b72b6c2bf8ae0a34f113c2d582b6a023180c80851a58bfe468e2e790069e3f3c7c2f851a185d632028cfc47708f228a28b5c5ff22b7180452a484d88f211ec4265109834645aa1f3c40b07cd441612e9104a207121c88150618bae41827f3c19f1fcd43ee2aa90faa11b01dc8844f6580b64232731c0c51ec91d8e06387629c2701fc731408d81c2456a01dc03b011938367098e0ca1e715c4879519d8b9643da256c1c1095942462079090a11309d4844422584ce08923b0c0c90ec11d76205875c8eb706343ad421184d208423a5c0310e950c7e2df831ea157189485550818ae2420210fc281043d466e18586189e9b06847a64741817e1d02727c5bf1c9d432630f90c8a33314cc3155197892211628cac07900f640328c9c42504fa02ea8c8c5ff0ded091e0f68246a0831804820518f84e6087283fc0270036080a330c6610006003c83f518d83a2086a8c5c5b90aa141f619b907ca313048c0198feaa30f0d441d54f6f846e3dba315cff90c5546166f98dfd0aca36ba8c1c37306e224928bdc03122f5398e0658e62a303072c135820aa2ff16ec778917d8a1600b2759c5cf1d661852740c1d91d0145ee05f876b00c545e61688f109e0303bc780517781b2071c1509175860640d2760c0e9059a3b028b9c5e30a9545c62bb8516a1f7174427d90fb0bd9) (ReplayFast.packedGroup 6 0x17241819035238d4d7e9b0802c9cdf39bc21c4cd9877e33628e3c09526ce4d7c2838091011e4aa4873807f1fbe16d40169343238d4da69548528a6cf4aa429153659bbe37d43098df8a6c305849b09363a58612e29b0c4b3096a0fc40b08e6ea6bf4aa49aec5050a453bae9148eeb20794d6e0af84b4a6b317c459193578e9e286c3558f13143d4856789921514a529de5378a7108f229da9aad2e3117d4d4e99390e4a68f4d1c2cb53518b9e1eb4813534f961e2b545c38a3f262f088c98b531b8bca4a3c2dd4a6da63629b29a6c30914b14d2e78988d4a69300cc03253419bf237dc6d68deb1be20d5c296856507cd495e2e1877296a72cfc5a98b4f168a28ac25e86010aea495c5aa533fa67e12ca995c30704462a82755d3411e8a23aa5a8ca5d16092d3623b8b511d562d3258acaf906122c549958adea6534ca44a18483156d46b6854857512cd2c56587830915a9297e05580a906411dce1848eaa847b16fc78c877326661d3c58a8a1b14be1aac15a823d235a12fc48a53458be21d5c38c895716ba1382954d2a91e8d4b8e97188cca67f118c0eb52e38ab2232295dd2bb13dd3ace7598b22a00f16fc9559006a51f0abc9a24e9b82363a6c8ce4f4780a23d1a8b0c2cd0b7526ee4dd89db08ee2742759ceb322c227ae4ce857f133d279e23585ba8eeb4a3c3ba8eb3266627ac2bf89e69d674b8c4d847759d66272430d877513b54a3e4d189dd13de27a45b8860316ba4a3a8e5c9a313de27b44bf89e9054a16fc8e552a9a67e413c717c413255138267188e090c2638ba9a3c41908714d16158802ca687105c21c534186160c3c47f533f8b920c0c81a808f012a45ba59bd33f1106121c59b533f890211e44424e3d8b9e38f28b7cfef0871186e30a861b0baa2b9c1848b209647173c8b746ad897a3c4c2b986ac95672acc5918b28a67b1674226533b8a0e149299cc1a9097e139a536cab1061e29b299bc48511694b46872811e9687130c259488b9686222c9688b7a962b2c5c2bf8b1495bb2b745838773143a0a945584b0794360a9450f4ab396522acc5838b1b164e16fc30184bf0ae6401a17dc3091d2e3cb417d53358ae62bfa999cf191d66453c3ab83090e322b2456d84bf09c138fe1cd85050a492c16759914f14d20c3c50f4a6994d615fc5344add8bfe297c5928a1d16322c8458285c524aa12fc2b98e3e94bf3c64759874f0d7e0bf450fcaaf0afe2ab250dca1f1435297678c914f0e9a0c241858e3b14be495452e4adb95b62b72564cac915952bae575857f15cd2d7625e84bf16b9403671b900d13f546de8db8232a663243c4098487120d4cbe1758df6a65b00b4082845aa65711dc55f532988fa11e455c532582320baa991c91d0ab2244a958d32526464ac2993c119095d4abe2e29010a55b4abc5454af9a55a2be4587847716314ab6956847d08f22bca992cb55171611dc5cc532388fa11e45a2532186120bda98fc30710e1198602e8660a63b0154086531b86160c2453040ed81da16ea8f0c0ad016e071a0dec1bd23c14c660bd814502f94c5e789830923b54c560e3817694c748a453152e5a1363c628cfd2e523c92c8e2e88b22a26b17b478c919e8ee71dcc89a4e758b9e17048418447235d289e0f68e749097289c244884a905f4c5423e8481105d4c564db848910614c4e989847d09022222989cb3b0912227a988c5e30a993f3e7e78472a61f13f4876512d83da44b2986c22107c615b2191c0ab01520c8a985c27506454c26185832aa60f0d9c87d4b3386e62cca982c1ed118512a62f084a896670dc459953038c4a0d2a980c4871135486e1519301253142060f6921b21013a461c08e90a60311d422d80f31cd54a369468518a5ff178c2dd917d8a1245f297ec48110394ba62bc92e8a37b173c8de5159a2b21462818c57903da174c15182b50d5e1acc39187590a3a40c42f74e339c664202974c5c103da18ec15dc7211d120aec15a80f30b524ba422f50218ae2408297dc47508b54be6248845aa5ef15e42b889eaa2b31c8c8ac4e439c8617c297ac55512a140962e99024a04317ac721ce4320414bce30e8670a3d30a8c8f452f183da233a977c15702f14bb6249845aa0b3416474b52eb85ce17da338c5df09263a32227c47b01ee18ec7358671089d4ba61b3851ca5cf466c972ce9524514b8e2bf89aea5c313f42b4525f8c02497a96fc1ed1c66408296ece9f25b7418c15b484b9d32212a4efc1a91069270e4e189dea3ff17048ff52d9809a043296bc2810ddd4b5629192d380ae07f271ec5ef1c7a185a968c48516794b3e05b8438a59b16fc8d252cb8c3a1cda964d0e10a453abe02b8eaf073540560a89014a58f07442a852c5897e12f45164ba18bfe18045d052c3883a0fc2960c4c309c14af628192bca57f120492752bd876645ca910c47706da11341fb86f30dfd261e4c3857b0ae6263a4c3ca810aea261a73fce7f0bdd28d651a857b0ae6273a51acb590aea26fa4bdd221146a25ea95dc9bd0ab227a295cc01d00560e6a5b0c59d21511f862e487e096572cac25f8b3693b327642b98575138127665b0857b13b14ade4a38559124d2d0e5a1888aa56b11e423e848111094ace28381fc968711ec23f8b42a5632df42418b3e91472df424388a2a55f2a5423b8a7685830a8c2e982c0a55b4ab4584519f8ba2)) (q (ReplayFast.packedGroup 6 0x1dce11b8fae8e2b38bc19746fd94162b342e2857b097e4a92365c2211f5d186e2618714865f0cbc4b5861b0b921b2c87389eb22811b2e30d832f174239bc6a188cd0dfa14a420181e507c61b2a37ecba11a720d9c4aa8921129612f48d685ab15451b2e69c8a6b0dfa295425e86cb1416293c3b98a528d97259c2ba875f0c761b2c74492231e262b9a551c90f12ce298e18487d094ab2b7c5239317172d1bf65928a1d16422ac42ba82a50baa13fc2bf86fc8c370cbc4b5832f174239bc94f8d390ede18ec744871d0ee24dac9178a550a52079425984c30c3648545754a55a45e39bc9b58d431d5e1494282839b00aa12cc7e3910d082e39a44c8c60d02fd1dbe3b78b7b097e2d6a3b7c4bd09822d8a3a1c1572211156625e922107ee168c3b744e39bba379c3098de889c32d745be84c116c9108604291b4865f17245318421065e350c2e485590be213843ab871909c6100c1ca8d131a561d0c99f81fc89c7156425984c326891386197905507c639bc2108d430be21d3c3ab86ab0d7e1cc438c8a5509c6264426184e093231d3c49186bf132207944c144218b921084531d0e722824dac4f5c3950e7b3ff496a81fd00464932231c1fd00464b547fe85c92499108673790270e9a38ec2e7832f1a8610842618b231d2e15f418285970c1a105c231873d0862100c1ca874326ae07f401181d1050a02ec370815f02f51d0e201838309721e940b0923e8e7b39a43a18ab288c702148b692c309620fec0be85290a46014c7fe902c884312cc197846326e243342108e6f204e1d3c39883e322da41541f589a5247e4d5c9a9873d0afa10c4687473da04e1d3471d8e3d23ca3d12231d22f09651086737832f1a86172439e84c316463acc5a8857d1a56165c25784630c1a1e9498c815709620584210840307060e549478fed14c5108699984208e7b12cc9b890cd1cde0cbc6a1916d20aa27ac91f93570e7a4d4c1758d1a8e7b4dc473790cd22da27ac91f935703ca0fac82a90270e9e1aac1978aa30862343c9a9857d13021cf24f5c41313d534ae6ec8d2b048208e46bc93571b85344e4e989dd097a4b0425944e192ae1384688c4bd1299340e6818da51a2208ec6b34991896a4d4c0ab831d05d62444806932b1a25138e4d189d313ba26d48e586cd054a110c07b80f3107a264426184b11f5a138a4c8c4b50232055c4c8830705f1343e86684b526a6057c18e918d050a02ea681cd03046e09046874d039a0608e46b2498186160c244c04d9b86120be2551c9931e2625ba52fc0a701620a824f5c3f10a0a4132197c9eb1546297c2ac8e6f13d6350c19780dd054209cc12d80b10b92100c72d839507063f2c1f9936f14c6366c0fe4a5f9cde27ac6a1832f01ba0a8412d84031cb63f2c52f83f326de0a1c81387590da60cac984830911d24c9c6f093409b374cfc7158e1f1b8638c46cd8b5386ae159429983e694c748fc0b084b8865f0cbc53185ef0ba22592531ce6f065e41541f18fcb13d61d3c355873116a607948508a551e26298c5748ac1264e421252aca0d14a229544bf84ff044640a2197d055010a297c4f582871a86172481387590da60cbc0d18b531ffa4b541fd85230b6a4c241958fed0612014c0bb84b126a623a26fdc2e11bc304641794b5387f614a2582c30713f5297e4f58a5f1547439c8a08503072a07f40e885932621297e73789231cde27ac6a18a5f08060e0c06e82a101624c8c25984c309724d640b0924694bf39bc813874f0e623f2c52f8ecf07c62a8c06c81c7160a269655689a5123e2474111856e960b2d4c261811916092d4e70481511bf637f43098de09547021473790270e9e1aac7e589eb14be350c2e483fb0a52148c0f28ffd25aa16d47f6805302ee12c4551934b15592a8e7049359154612bc09f86131bf927ae7378fc68e8705fc07984b309861d0c9a28559a5762d4c2ac89648e8717fc81385cf26662c8c3a692b71c763a5c1848ac913d62b6c2bd874295672acc813874f0d5605ec0bf815701e612cc2618b2308424dd650d86cd15594dce94790f6a6e3058425a536f84e208ba992d32505e54db68b683f0a6cf02e49b3536ba1ce3abc8a0510da68e44342cb4d139b8a344c1208d68a6d34adc23c847d12513b3e05a8ece94bf297c83c4fc781ba3f1a7e5d10d1f9546962df857b23494d9e05682a0a6af074c11852d58b72075496a534f832e4b8e077811e9f8b02ac7e252cf81524b3a7fec0271ff94aa62e790270e9a38ec78b8616a407015c29151b586b600b2856c29b04b140f623c8868844f15941134e6f8c4a0c0489b4d439a8617247378175206939be6a190452159350e95485291a8607e40478095009e42b495485230a0a117c0828e6e9a87013c81e48ab9156120c53b4d398b8a46d2583c2830b19154e78c85530e9a38ec90147759a860ca469c442195ba1dd21dcc42107712b7656e823d164a088c558423d96462c1c11e4aad955a156455249a5a5c626928e3c19102f142b69b4804f238e40f695481fd15df141c2914aa39e324d5c18f4a6ba69e2742534c5d72079287e57783071545261e184832c93071d3c35588e71e2624422b5cf1916a21d3c26186bf096612d41f181570ad629a439f8a1e8ad73c643a787310ad6264c5568aaf09fe15d42b3456b9e321d3c39890ad130e29ac2b58982a38f) (ReplayFast.packedGroup 6 0x34da8e0c01f00e146d66798ce919ea103c0e58351077a335a8d6c95d24fa2392865d0cb0175468e34086a485af087410c82d703b54606180817a9e834264116428d9e820a328a3d1470c9d45b6135871aa28f1c24245510d80620192884c413254d43f61f184b2a1ab006c86a42f985560be2878c6a70ec1340603d80791a014356014839ca19b09741484fe381ae3f8a842c0d320df06440e341d983b209e410b504da38e0332824c04702191cb629791150d1e1cb42ae502da0020ea4814c00f002a081a812c35b2585406692e8582a023016c1624e459c8a166c9464e459c8a17b2806c0c71c46019a783c5c52049081602b820490670ecc2f1850321ce45041c78f070aa120c628483b50aa118562e8857f0c290d8e25a84b906c64b0a386c70d106611e44184fed93a2276c23d883a8e1b121c24089cc898f131c0ad86750e19346e27e87230e5e346c28c4fd385fe0a6c9814fc780ae1082775c5d71dd51f2e2eb87cb0c312dbe9088b9d0aee2dba7d6c6e11da71054239419383263b4a7a7c0591e9d3d1601980e1018a056c56d80649d67103488b4e97810609e405d4e95880e0d5c1d34e6d81c2060c0ad4e6387960fd47e94e3f89ba061c731466b806619aa199c33d06661842717c351077a112c1ba4e2b87be035c2749342835b06140d64e1f818e019a709c4bf0aee49ea706c4bd242d38268a387709bcf3a543664de1897e1c726eec2a505f106b606281ad1e0601926ecce6d22e11c5e25e84790e2d370e3558603054a47ac2d64d79a0de019a68dcd1b03ca08841284d678c4a0a6c2cb4d658c4a0a6c78b4d438c9a019269cc38b21cd34ae84c82328c6f072c31b9180880702542014d1b8ae24b82689c57121e1343e0d08e128077030c01d44ad8c3e12b237ec5ff0df9292e2e28a4a99bf180486a46058b82181266cc03f07860d4428a844b06f1335e299876922252df621783f096cb17049314b5d8b8641225a8c299052602ea5a6cc810c212cb602a839a9657036c7844b29a03217b2592d2db130d1db63b690e89643012c0394b1580fe02142014aef9c1a335c66c8cde85a70b4c2dd40af810201fc05380af26292bb61db858922e52bae14085968197032c04b4ae78a0a0e142914add9c7e14a256dc6750c9515162a285ba95930c040e2817e90a30c244284ab383420c8252ac4b309723fbc0cdc19b0175293e59584bd09822cb250dc5e50aa122ae45592ac847b08f418185c9206a08f46a1830314aa286c0fc8e6f149e2acc0fd845f020a4d740164a55847a0c0c2e490351cde08f41818a4f1566350c1c28aad072e00b40828a54956742bc08387a0955b141c0fc852494d73c9c2a68a538b1608ca527c23d060639bc6a185c9149e294c551903503f20c0c5358255046602ac8e04aa382fe05ec075907a94ab03bc0be4a1f943e2ca2527c23d0606350c52a81fb03f22a8c12a8083149e148c2828aac949f293c52a823d03f2350c1818aa304aa020c0fd8383155b044c0164aa3847a29ae2e483030b29293e11e83030b9240d45274a5d8f4a4d7a527cd43047a0c0c52981f90b92293c2ca825494ab08f41818d4314a74cec4f54a4f9f8a08ca50dc25704b2149c14a8507046527ae12b8259052a08ca231c223202108f6231823c93070c248e88f1290974d8c25a45538446091211ec5c90aa6188c11e8475206a059e266873d02ce13da39ec4cd0969154e11e84750aa61cf49588391109611745cc8b55020e4cda39ec553047a11d44c08e6f1a8608f42a9873d1262255423b894a8e7b11d439e8981872211622a9c23d0aa64ac44b5884ba546255a2a9ce6f047a11d46a1855308b22be439e89bb130225522a9ce6f1096154a4c0ca291a721dbc58a8981169a2b52425ce6f047a350c39e87a5070a0e5c71784b30972130c0ab884b08ea260a425c47508b6041c2e785c90a4a079496a90f713d629749aa93310d260bec111884a93d72464241848710e51cf657c8a2926d23c643a787590d7e1b4c39e93289307141c9964463a282439c02b8462847b08f42178982934b43f42b44983847a48bc7f44981854a252c49f84c115451d0e1528d9a8e7b475415289870e86366a252c10709491c5611b832a8b9b126c197c4cd09ed08f6197823d08be148c294810b256508f611e832f12d60e5c1c285c90f4a38bc25c8161005a141c29281e503ae17344c185ee8dfb180c3008aec847b0cbc2e4823d21ce45041cb873c8ad715ec2ba8aca847b0cbc6a1823d0722100c042916d08be407c0828aef005908f6737823d0aa7233449089550e2a243a11ed0270e9a38ec2a9823d245e12cc2618b231d520c242df85ff13d508f62a9823d065e39bc22f810b020a03cc3d290270e9e1cc437e83e322da2694016856b0a0e3a6a37ed0270e9e1aac25984b90986055c591937515b9154e11e832f1cde117c085810501e61e942e493551d66130c259916d005a141c293937303ca15ac4c08552847b17fc7378367047a233494f89210dfa255438ac715097e24fa37ecadf14162b3437e85c5097e186e1f1871d0c3612ca38ac8e50b8a0a94551423d865e0e5c1c285ff1cde16fc813874d1c761c543d284b30972130c0ab816116463aa40168507047a4ccc184935513d72b2456d857b097e468a11ecb23204e1d3c35588bd047a286c55692391e25)))) (q (q (q (ReplayFast.packedGroup 6 0x321a3f9c02b003e1fca956c29507760a74038801900ea045c7bb507584d241d2428c85110a54a1696a81fe931727d44c581ed151d49d63d280baa4cb054c7f1526388960ef444152618a2a2ce2918c30b2699484646a9261123546ee2f092eaa31706a45925147809601c2102c39f0056081289cc0190046080c7704fab9c723a3c71b439187222c52799c48725993b8603f80831f6d3b4e2f48ea9886608f266ec5732151301e1c59196974b085c2a64b25854a2c925bbc53119b922ae89c8d14909b16dc8c547c799ce145467940b3816202cc2c646f58722117a2d4cd1321061c9c2cf91ba8a3f095c7b1825889cb49d468944d38ab648c2212c3731a250936799874083c7108c7c041b38aee3912048c091109a04dc2728c86835b174c3e39228812313942e485cb16ee112c0488433193e10bc1cc409196ee02442e388dd08f2239207cc0571f560e7a048cb77089611d442680f3174a055409084e50b92183c2e385cb01f21094175823f03660c9c0bf92110a3e078c269905f011e02440d6846d049a0d641d0424d993a30145dd81871e6d06b623a85c90b5e183c3058473035a30846028bbb193209341278203018a314c1a58c6903a20f1412e8fbd1876466465041ad864e172430785cb07420e6401583bb040606b419a917904a1134e2e481ff1859078e23a9211032e183c0bf823f0b8e055417585af0c16078c1a586f50b5211cc2698e868deb16bc5a884d31da5078e0f282a30b8e0bac23a85af0c1e0cd40f184730b523c4412845a98b920dec23c8c0713750dee942894e83c70cd418281e5032e03bc11f85b10b66183c2e385cb098611b48bc8251064a3b84055825b0506078c2d48051213e00b41bd87cb256116a66028c3b19422eec64c80c5078a466228fc60b065d109608c884c87f315dc1fc86f50a3d06ce5bb884d174a13940d941ad975e2fe40d68c1c8367171c0d9847911f50ace2d482b4836703cc23a81550b8e0bac19380f90242182c15984f708da303c5e18ca9018a0f140328f0303650ace21f844b08ea17242e385cb11562a3c54a82b3084a2a425bbc84d16ee04642e588f096ef11d427291470b5e171c2e58b77147e11cc2e984c30bda1d3471d8a411d520c3c5014b77a28e498c15185af08ea11cc26185c70b960af45c58b770f95498e1518475109a03cc5d282bd0b8e055417584e50ba617b43a7874d0d561ad4161830524523f4c92fd25f0b96230a92fc5c90b9649928a3d14709ca172c2368943181e137465c514788ea182c27b84d708da2e94426812109ca303c5e18ca9006603141e2914700c92e9642684e50276321a426c84d09ca2e942408487024e0494079925f0b96250a5d2c127024a498c5d285cb0b8e252a931c0f324bf171c95681c515923dc45d6484d909a171c412484d89ca11d42e385cb24c6210c4268845089611f492f8840a4c7498c2e5881aa4c711f4225926309ca4acc44685cf21062222959d26309ca10cc21f844b08ea0acc21286f0a55b0bcc643526389ca11d42e485cb1136112c23e8479110e229492fc4cd0b5e301c23946058af2498a21dc1c509ed005e21d8016856713ec2e885ed0c0a1d3c159871f0a353eb632b915c980f0f4464f4bfb8ae2497a594c5d316512d4e6038c1117fa2fec5a98c08945306442d78fad017526ee2e385cb145217244dd81ed23572e048d58b8ea19711f486552938b92171c2e58b41968246ac59c50cb89062dd2857c04b1e692e9e2e485cb1e692e962e3847b01ee291a5bbc5c70b962a2c5c5830f15a9229e2e488a70866120423c86f10aaa2292453c5c90b9610cc44e855526022dd244ecb77090e2272378c4790902229a272c47509ca112c95344e588ea172495384e508fa11e424086f1102e207c2aa842510411bc60798ba5125207043784ba581e6183c85785c9255a10cc3cbd2f5129d1bc630790af0b9224ac2aa90cb1259139623a92a7089203cc2e4860f0b8e16f4472895d01ee209495989630aae13ec4988433022e255421486f1010e10b40bf893f0aee13941e883d7174e2eec37b917b0e464a4a272c1a30b5e16f4239813709862e9427246f18b8e17244ae879711ca183c30592a5085a24fc2bb83f90de21c8428e81e503da23347b0859704fa0942959c5c708ea4a9c47280f7104a1e5c07992ad126211dc4aa81c121954ab607985b10b5e183c1d984730a96154408b92b2884b16bc2d883b30a9611cc212819f0b1610d495650cb8c1e171c0bf8ead02aa046408b82eb0c16034486583b725773a1c05d92b78b16165a865c5b10b5e11cc2a58551082e162c86552b3884a0a0495680d1037a05fa956c0f30c1e42bc05d52a78b9216c42d785c70b9625143c7894b0ab6155449389470766152c239819f084a162c952c435017538be0208e2e85fb0a9411182fca4330c1c71b832b04424862951c5cb1c994a3613f86ee9d4f03cc36684751d4d498e0f68e44a08f411c8d44fa7803a3e9a91cd23908b50a361468f42a25b173c2bc912ca4bb172c308524d80720304044857b22b9032e02280caa46348c423e9274a48f4114247923980aa1162917c30f05560bda910c3fd009a414290ac08304fa2caa908c60f02f14666207919886ef00dc1a983f506ee474605f8066a39709f411946bd9c6e0c1c35e51c786de45c269bc5310a66) (ReplayFast.packedGroup 6 0x3dcc0da81f502762f9c14d829d1ee606d40fa813b03e507d62e382f3174e07ce0488c80836b068c307813d1ee205fa0a8c5c702a60bca073cc2701222f8a04dc29b0b8e4c940a8829d052a0a6c073809b00fe3e0421591e081370544073816f0496026c14a829b046a31340e68be702ca06d45fb80e1064231e411286791f81039e0a8809b021e172c14d80e725b22e9c048930081cf048460080c5013605441258c4d039a00d4143823500c6192432586910ce61a0c0fa81f304ae0924079816917ee08940c18f3706561b3c35586cd056e039c0ae424980be05541bb824918f50dde2e485cb07b20e6212bc249080231ea124c515190d05465d2809b006a0a6c11a815102420ec405f876b23a105465d2829b046a05443a583b082a32e9411a81510e9604c45e84151974a183c04d81e504ae08d4124817f01060a7414a8151145109263a58bd08423015c1d041bd883e0fc208ac5c706ed026e04d821104921fcc2e485cb022a4bac02b842d074104562e482110fa6026c08a8295174a06f41f3859317be10443708bda87cf2e9414d810f022a08441f382350e9506f604d8211022a06f42c985b117ba17243e985af052a144c7bb854b21421ab421487d48a27063c0ca84b4837b0a6c087811504220f9c11a80bf037a1e6a1f3c5c70b960484179907b174e049c9818c80837b026c10882490fe617243e98059052a0a6c1f981bd179a2f4c2c9807b006e2f745ef920d04d22f5c1a983b10242019432486350e36419c0c08f7717a90ec62e382f317a106f61f9809b042209243f985c7053608d490681bd07ea1d2c090837785e631ea0dec1bd0b8e0bcc63f421181360a6c11a8bc9174a08420dec1210e95064e2e391e68137026c127824b182a01fc08a82950b2622c45d28c2f04d206f4611840f032506f603f83768137093c03f8115052a0a6c04d809d0b262e940de819306ef4b0437084b2832730842c98c2f185a308c1a890670a5a1b9438886e10b0e30ac3098193183906f603f85c90b9610041cc816f07b20f442148be3184e06f409388a6822b0a5414d8115018a02fc5fc8f2b178d08463a585c70242479a08ac0590b6216bc14a829b046a164c5d288b1022a2fe46028c111e56092401b8bc70fe62ff4134821118160ddc21683d5241a152c60490a107ea2d4a1bbc0370b8e172c1bb83f3085e1d0425786590242350a108c593182209a45e38c0f180a2e8c5d285c70b9616f414d828708ea08441bb842f15f24a4c9538513088e4a5a1bbd20d18120fd42b28b308423164c6088235085a10a490687d51812060420583f50d0904564588ba50b2616c42d78295053608d4108852b0a9a152c20a87d506ee10b41d883d5022a308464d8f2b02521d2c5e941158302016401b81150496093c60a8c2f184e09a49608129184a44fc03241158b8e0f9c0e88f1b1fea014c906811505e62e9c6408c7f17a2048c317c0371cc50f9e11a8c27179204a43a5437786ee047478d437798420ddc08e81d886ef30bc2e4860f0b96095c60a8269258230941a98565168e2cec1b983e684232e942c98059052a08448508219214a30b4617802b039230541bb8fdf184614b449643778b2630bc134807b046a10b4214920d0faa30940c08565081618ba108c8b1174a164c14a829b19123cac12487f306ee3f7c3568c9f256632ec6218c5b19520af41a8840f042214cc3b446ad987a24b21bbc593174a22c4644824905360a5479587f300b208d4219842d08520fc43ea818106ee327c65d8bdd195e310c01b83f5081645521bbc5c711c232845ef8cb106ee0fd43568555127d23863568059187a14bc1ea8c41179630cc61f8129221a09a489f46ad8b9616f44a388e112c2254449d890b0c021ab2644c5c90b9630b46178c13184214bc4ac892d128e10b41b9893a91632e942c985c90b6216bc2e5829526120e641e8854b0cc608648e28c2f1846304c13691988cc717242e5801d0cc51976136865c8fab1724307829d1ec23d8c03f87d4914f16c42d7854b0b8e0bcc6438c89190231f4453852d11614c265d2823507e610b420092eb04922f2401887410cb21934033507f924e311623c8928821f03a4087829b0b8e044c1798ba70b9241fc60c8c452603320414d85c705e62e94643930102463004981c1911df94c062e4881f102e14541ec8c7aa343171c8d04c45853602440898ba78b8e0bcc5f3411181222f9a087c29d0036044414d8ba7052a006c03880210852043c05d4c3d987a14bc2988caa987b31142968c3c82230a6c14e801b174e0444956414382a2050c96dcbbf01222eaa956c5c705d62eda5d3c06d25852e969568ba5174e327c64c83c3078e326c9708bba974f2e9414d92ad174e0eec2e485c70b960a741cc8e57084e100496d82f325d604547b152eb8b92183c2e582570fe6496296dcc7d190e0f1c5db4ba78b8e0bac9598c7d18f60f1c72b8bb6974b4ab41dd85b10b5e171c14a829b0b264b6c1758c7b174e396c00e8ba4a5b70a543d2811d1eed4ab62e3829b255a0f2c1e68cb525b604fc17952dba55a0f3464352ad87760a7496d8bc300ea4ab465483bd027a32d296dc5c705360efc96d82eb18fa4ab45db52db87920efc96d8bbd194a4b8609e8fe2a5b71e9414a829b255a3ddc08a92c38b8e0bcc5db52c187fa4812959c5c705d6)) (q (ReplayFast.packedGroup 6 0x2c1c2958ecb19ea083c67b843107e1083e0108c25097602ec05e868519e20c6c67480ef19c60864203820f19f61a940c18bd28d4b1e6c816420f80f2062c7ab820e897703bc20b841309751a163428edb01de338c01382330312037c17a815c8d0b00a407886850c9e03bc671818900f2086418d8ce900b622c47bd8021184a101405d8bcb19f61a9406d8f7519ca3cfc6764bcb978a103467a8ecb1796443a458c021184a02f47844685863633a40108c2519fe1a1405e80bb082a105c2098cf519f622c467b4233846633aa458d09311621d6a342ccff01de338c0c4831b19d2016c03c8219178e3dec77a870f1de6044c6508cf50d0a424467983bb16422f5c65e4ca188da1d6c67d4bc78822103c67d87d588da33d218dc8a7063515262a085490b75151e5e2854519fe103c295807919fa0f1c3ea86308637009c10b42198636096c01382170636086467f826f17b9086620c831b04b600840138c25017608cc675826719e208642a38bc68a8b14fc2a2431b99d20994675825b004e08ca04fc09f031a0c6c1688cf09913108c61282770f4a2e92626c2771e1130fe062812900c92ff609c8efc8e6b1cd4677422784d2089a396c72d17f921869328cee8e5b035c20b846d19ea072c6728c2519fa1e941e180bb187e33b4064872d10c20a0413e8cf119d233ac19485311dde1a2435190cc8e5b33f406b8cf519fe395c7bf872c987f105c06b8c250f4a02ec67a8f5b04ee33a469b854f125930f6612825b04c62e946764bfd97fa33ba619c26d000530ae1fd9204984b30940cf8cfa984b130c9ad4c1d8192031c67281cb19793046131829098130f3c67e4bfda4ca33e23a0c74100d92fde75984c911631c3c37143458f4a02ec839825b04fe09d46758ce919da073c5fb820d018e1a3c39d8fb10aca0d1467b489988523d6a32ec7a5113233c4458865d19d52266130826f113122c612e8269113333b467f80dd08323d6a396ccf306a222620e5c1cb1f0a33ba0f1c28103c50f4e1eb91c11ca9072e6748cfd01a62ff467f81cb19da22c473c807500da339c1dd804b0e59072e45881cb19ea33f406980751f320eec1e98ce70e5b1f1c3964bfd99d233f4069859319da072c67a8bfd116201d47cc83d30f8e14a450f41cb916233f40a08cf91cae33cc1a883c30a62097c7cc8ce703963e8a5fec42301a6020c13e8f8097ef1e94298852f19ea3e2c67f4bdf830a2f7616e8cf08a8f151c06b8cbc8a8f151c67a8cfd017a00d41e380670ca203743538ced17b7097411b828e851b097411b8f4905192f5e1e38cfc97a7036c6724bcb877602f406d80d707aa339465e8cf9025201aa5e3ccef1dba339a5d3c52f19f92e9606a80ba97470f142748cf896a70614130871a968f01ec1338ef4966f04dc6774b319de241b257cc46519f12aae2988cfc94db035c00e8f7c943f33ac6738ced04a608dc46348e1868233ba458c14d19dd229e16a8cee913314b467987c7077e419c925855c8e733ae4673469784d21a5a32ec1d9045f0b3c677420780f645420c0c0d703020eec7bf4181830203246728f7919dd060667e826d081e14cc44587390b0e1a8c06b8287205a0a440c0830d19e219741178cfb19ae105c1ab9073040e33da445c533081e3bcc34483a9002a444a103cced19d609941038cbd018e46641e0885199e60a161fd9108840f104c6768ceb04ca073c299820d0d121a8c347873b081e15f4104808501ae012467e8587040e33c414287610c2602ec672819519f5081e3738533081e081c67d800d19ca399467c83c30759003606481870019081e103888b10a23392445c6e71cca42441e18cf890c3035c3d28fbc840f09740e78531041a1a3c373807b081e44141038cf70192105c67284ef21220eec1df8e690d5b0fec679465d84be14bc117820d0d1e1b9c208800d030e33941d68cf507ae1ab2117c1c9039e3e5c675400d8a5e081c03d800d19d639dc13d8235045d081e12f805b040e3af40e481cf046a39ec67540038a5e000c32e4345883614bc8398ceb039e3bbc73b8ed5046e1924673920507f633cc7f98f551979000e001800d068921460c187f38962338a3eac31b19dd1e6e2328cf9078633f23b5ccef0ed304ec09f8cbd078a33e218dc1810ed233947c9813701de338c0c48cf1066e41f4055831a8ed3060c0c3818519c633ec678934f024204ec09f846d197a33e467a83c50ed23bcc32691188ed311bc5e286a30ed24a34674476988da45e46758cf5269e04ec65e813f19f20f14090876919fe3d341938335052233b23b4c7692122001c7f84769881e073c66b4741827633ba356c0d3026a01d2342c53306a2103c1d74679a07237722dec88b166e4ad424484831131144e2bc857713951356240848716e9119e56a847b15bd0f9e1948d5487632534184890486ef2c2c1848ad084af2a6c58f830715c9092e1248a67061e2aaa124c30b0612296a0dac4670b7505460a7931f10fd053e4288860828f29b450f414389aa4d6a088c70d1fd9043e0648f0c81370a6c04d81b5021e4b0c5d6814301362edc087c10f036a171c14d811105e605340a88be10122302a088c1b5180204446408141829e3f8a088c111021f06d408785cb053a051c8248141180108961a8906683eb044464041b5836a0a6c04d92c302324ab20dac29d0536) (ReplayFast.packedGroup 6 0x2c47e38cf3079a3fcc32880b90d4e0a3c11189008173003465e828519e60f3449740b183a2072c0068cbd013e09e4675828119fe096c05c80b102ba33dc2b2830d1fe633cc02b802d06b233d41e3892e813f30947748cf704a6027c67a4253984a105493a409f984a027c67d841724e9027e67e8407039630740068cbd184a1e9405d841919fe14b41318765013e33ba10bc2351d01072e6768cfd001a32f43d281cb0a56085c674879b2142108c6738035082a33d429683c719fe019c20f8649097633da10bc1cb0f4a3094297853119fe33d413b8f828397085c67f87a5184a09b40e58ce90a9e094c7b185470175072e136821719fe1e940068cbd02ba30947ad8405076e33d41e38413082e197467b8cfb06ae0c6c373865303963c6c67380351eb201a20e5c00d197a0d5c18d86e70ca61b8c364807d078e09cc3d28c25178a0af42f287d5039618c403480c50242339416e831322ed09b63d28c2504da33a43cd82732142339c21182c71eee33d2211c00d197a057406283d38e6a3392163c00d197a0f1c01a8405058d09b610b8cff0f4a003465e8c2504da094c7b180bb19d6152413a8eef19e21a2c3878ca119ea103c1d4425384da003465e840504a60ea420a8cf487530f1c3154253801a1a1465e42178f4a309410d41cb801a32f40ae8bc5006e00d46798ce71e36074416d8b30801b035c1d4800d19fe1e9461281cb043633b20e5cce9001a33fc3d28c251e1233f41298cf50a62003467f81cb19ca09f41418ceb19e2085c77743a9801a33fc3d28c250502035c784425381ae003467f8c8919da108c3d281cb19ca309405d825b050209f41418ce919d633c40e781810a56083410bc6890d461d82006ccfd001a14ac2968cf50303035c1e9400d801a395c4308cf904a606048da8ce68303003467a840f19fa395c67983bf06a20ea43728ec5042e094c67480d7184a060467684c91dde33aa264c4291ec5094e2648793042e003467a840f19fa395c67983bf06a20ea437380d700ba1e940e58ce5184a4294675826904a62f7c3338c1d113233b2129d0a519d6463c8c68ced04a6339c11b88c8899300342be87a502ba153c264804903a200b42849172899315f4006854f042e395c06b8c25252a13242148e968b0f098c77a44c999fa395c3e3821701ae1e946128899143d085e67e800d19ea395c67983bf10c233e4207835107521b8c38780d7039633943968cfb030e1374264861319e23f34677400d882a1e94612800d19d2085c67680d51eb5085e0068ce914da085c67d83d70e59085e3d28c3d039633942c3821719e1161e20886130ec2161c374869e801b1e9461e81cb19ca11b467d8187001a33c439d8ced183a22c43b0473b88da33ec0068cf10c2610443d28c3d184a03547b18ceb1dde1a3c39d8586801b104467e87a503963394612800d19da09d45d248b180b61e940ae86a30d3e1a247ff820d222a33dc0e48ce706be0124016488b830e33923eac18d17b91e6e6128f5c851b02ac75b8ce70ca21a9c1468cf105aa38d467580db1ede3392146c0ab1d6e339c05e8c25059e38d41468cea8e8300d4352c0bd00cd001612f8c1d02ba3094326868900d63d4c0024687827e047c2359160862733c419383128d0b03146728b370d0a1e9460e8ced184a017c2a48f771eea05749684685818a33946128bfd183a33b406288e119c9152665e8c1d19da09dc139827119fe33a4675852f1dde1a3c373854919ea0f1c8484549983a33b41398ce904ee33fc29782710a8f33ac777868b0e1e09d46508cf0897718d474a431b878e419a186cc251d2e33ac32886a70c921ba402c87a501763d6c140827f19da33fc6788c1d08163ffc608830d20e908ce0c3908e845f137419481b08437037462642199556400481483ae842f09fc1178216800b387c002820a82bb03bc0ae8cf5041f11b425a415d841e086c67f828119d2057413e8ceb039e0864555820c82bb083c10d8cff01de338c1418cf104fa33ac17a831b01be0574343421b841e086c676827104e633ac67482330d0e12ec2958eee897708cc343820f043633b41398ce904e233ac0e784bb222633d225dc20f043633b41398ce901de338c13a8cf104e233ac17a846d19f633f4309852f15d108ce0778ce3041e086c676827519e209c467582f50636037c0aec67502b9086e0788027178a08cc67484bb19ea152408d821a897708cc6748c1d097632f467780ef19c603c410c802705aa151c10d44bb841e02ac00d87408467307418d820f01de338c03c8219046633ec20884bb197a2e9c0e58ce500b6307433286a7040e33ac13d876119e112ee18d805b01de338c03c82191dea3bcc3328ec5097633d4299911b222512ee18d84bb19fa11a41e78cf8897730cc67e4233978e016c60e831b041e03bc6718079043219943538ec5097633c41198cbd03961d8467242338636016c0778ce300f2086477a846d19ea08cc44544bb84f633ac0e791130fa90c6e10780ab01de338c10c80210132062c0c1818919f633946788fbd039609fc67f8cbd19d211b467a919904670f1457c420f8042309425d80bb17a6083c67f8bc701de338c0c186850042309425d80bb017a0c6c6748219004e08ca342c20f19fe0c6c5d38ce88467081c119420f8042309425d80bb0d0a33c40788029178a))) (q (q (ReplayFast.packedGroup 6 0x4240164a1f8306287a3eac5770fa91dae06d876a912306a444845878306161a20fc037083d30f6180929a8aa715d42a94c33818e01aa612c1951fa92e9e0138ba6983b101c8984af987aa2be221dc62708750d163128344851b178c1464bfd83222ff2608c0bf2219302614d8f8e97bf00c48e84bdd826a4212418c5e310612f6e248903e97af0f7c0a44bd380ee34025e5c5711ce915662e18558978f16fc80944538b86114a5e2c58916f92e9e00d936082cf18340b34ba58aea4b7a123c579048d1f8e06387e297470abc93f4b378ab647f257cc4150e1d2aae1e88fa894db014c7504a1f818206ba3b3c2390ecd2386028835b07fe0e72458c19920e5229e1ea873d1f5108961df8224913b042c082917c91330d6476c4897897e0dcc23c90469123261c794868a911f1c7c2df84bf21da15dc2d0871c911717a411e486183a6472a428c29b1e7a42b23f9c30320a50e8e18183a284a7189c180905b04a51fae07992ee8fab130492947c7876647723cdc5bf235d1dae20c80b88ed3172c81a47659e52261a117c2ff0c4a08ba102c05704091d0687d836724161d3c6e1874c8e7701dc02c80bf22751ce60a680748e6b15c42bc89b08e5b061c0c2876c8e1f13cc73447079f2213da06cc0d9038d1c160748fce8de318743a446ef80aa115c73e810c85730a9415c46e9863a377a372c4931d491b262e1902a86bb116c22c8055073a00a41ae835908e6067c098811f1d824672356c5d30d4716fc790468fa29e136426d91008a3315e40f6871f0d560acc28c468986124b3481391bd0eb2136c344468b890e409a344c6d3130d1a1684d90268cbb12f4916444f897a1714227431380ba0c4a31cc14f0a9918c67438625001d18ae175874905d1161e0918f448b0b16e415882af259113261c48528897712ec26489388a9301548f7839e8a8f009c01592b9247e0e7a264d09d09760db449544bba3064272245c48b0e0a1c1c31a867f074e028404e81ae88c72ae40d48aa488470c1c1878afa883f0f2c71f8f03187d0f96070866a82f310241f2404d82f601340bc43d380a63c921d7c63b0b42145a17bc5690fd60bda1d4c5770ae62e7a1a2c2ff24b90c8e23c900e8627089420786388293052487a4311809201ca186c5c51ca10b1e11082f685430c0c0bc428d8a120ed42a542798de22272136c88f112211e444b42658b8a118a129c627060240ca117c29b068d081e13282068433173c22d845f08ea0d9c27241cb82ae0bd425c83e31d8506c624a845a82bb088c91741518702117a0a7c5b90b6a0b8205cc283210d027e89482a080cf0f74996402f8192161a00ac14f02a20c2c1878862801f0c041a5400d87fa414400f920c800f074485081ff25a6439a002c0510841000e00180dd000e33d42348cf9001a32f4604800d197a33b40078ce9000a19fc0038cf508da33ec2348cf919da003465e8003017a036c6728129030e13740d88cef064e0ca467882d10645001e676800f19d2097c01786490c6a3b540038aab041a00541d54007805e1924676800f19d2097c0068cbd078a33e45558465000e33ea017c00d197a000c05e815d184a00bc08f81210ed601aa017c00d197a33b40078ce9000602f4053815d178a179c0178cfb08ca33e41e2874100ce01ac6738037045e075c5988cf2805f097c001840d005e061c5e9402f800602f410c400f82ba309400788a7023d003e00180ab178a04640078cf508e21bba007c1190242000c05e80ab001a32f400786491e861ce2007c119024233b400180bd0156003465e863519de1da475c8e9519ce33dc7a1828d0a56461c4284007881a18d400180bd001a32f402c83af001e036c445871a800700bc0038cf50396027c674825f001a32f460e8059184a10540018cfd0f4a02ec13e8ceb00f602e477a82070c9a14ac7f98e5b19e502e6001800719ea105461287a501760a0c678846d031a33ea001c09f000e33d40e58cff017233c40178ce904be003465e8c1d08d211b467c8cfb031a33f41e78002845f05746128121023e0b3467740b9800e33d420a802f001a32f4612834519f900be0038cf5001a32f40e5809f19d205746128bc50172047c15e846908da33e467d8411081233fc67b8cfd0f4a0d7c77483cf04fa33ac75f8ed50c92387c7f9802f19e64a3c9378e5a817302840038cf5001a32f40e5809f19d23074090846908da33e467d841119fe33f43d283cf1ece0014678867f19de04dc1178ce4800f001c0068cbd0396307404f8ce904be2aac1d48cfc800f101c2068cf719f6105c0068cbd184a3ba400383bb07822e8c3568438800f072c04f8ce904be003465e8c1d233233fc67e827d0a6233ac777868f1daa1b9c32483ab000e387a058c0591ebd027e04f81cb0162096c1408cff04f233ac13f8cf104a6057413682c70d3e02e2163c07b183a003465e80590d221b54374871b0b0a06340c4831119f6338c11584b1002a1d7467b426d850233fc13c8ceb04fe33c4129800d197a103c205841119ea33dc67d83d119fa33cc7f986491f861fca129c00d197a30741dd815d0aca33dc1428cf3006e019c32886a701731d841e940b1813e09e4675828119fe072c60e800d197a33f40588ce71e1a2f6c2b286a319ee19341428ff319e502c60e5809f19fa003465e827919d6096c60e815d03a2) (ReplayFast.packedGroup 6 0x156c4364abba48e123c5524ab5a48e123c2178aa5873a116253bcbc51fd129ce536845e94df27fc2ad8a0694cb28ac2ad8a4c94372e442ad8b44941f2cfc2ad8b82911b22bc2ad888c9373229474b8ad8936f068405d499581ee17bc8fd90bf0e9e14542d59156930b180c5b24889820a29b231cc5e504ea09dc31c48879e26418c79744ab85c612ac12948858426286a440c4bd249d1f16082845e8f8712f495f4717897e12f45ab47078bfe3a4a35bc5ff0c022e7a323ca4d0d16211a1aec5e306b9188e15089308b9b0d9c231c48f08b110ee8598a0e865f104475e42a18542431421d907f08c624cc197890089a315c468d446388760a847608a7914e629645378a7714e2409c25e874f08c60c145b289851fa6068c0df85cf14e229bc38b84c3099f4d3c25a446394f229dc813874f0d7e46f426184b502ae37744f8443b85421e94476893312020714312832f08ea10ec26784d1086e18c47438fbd0b2d0cbe18782ab26a10a862118a65065e0a8423185cd0c462bcc74c88730d163cf43a646238f8a3a6423a845b01e6188c4428841195e1374592462391221f0c51145cd94ca118c1558423065e0a842e986230b9a41142478a0f01e6191c38345cd8c460aac2e68475208a220438345cd8c4641843b284c30b99118e2118a65065e0a8455286b715723a644328463090e46e235bcaa50ba6188c35b8475208a27fc07987070546191e15b84c30c8e1aa235bc623237a130c8f985cd8346405a150cac116962bec2e68b450542121c95042a19c7247d43a781a303521afc44682f9020e055c15089bd246a28aa2e6cac1208a28ac07987c2865f29942118995065e249c62287c4865f265418e842314ca17342e98623110e1adc5788a0f1d2e21cc0e0888908ea0cba444c62320c2130c78a46b78c460aac35b888914420bb463c9175136e07b477546b78c460aac35b888983821f1423a84f71103130c3e547c585561f1235bc2ab0b7e3b044dc848111121adc260842f110126e61558e390e9e1afc6cd81570e79221e31185d316722bd45128e97110e070455a8abb08ea13dc2618caf19d64b9c88f80f302ae090c70f89b89577174c71c8cd7225e42f43a7875902ae03cc35f86d31c3e1c544dc4ab58c462ad423a84f7098632ea55ac5d31d8249ec260842f165d26562118a650b9a2aec55b8aa5156a2afc55c8e39097a1d3c4ca89ff23e648ec70681a30aee03cc79449959d82265255acabd0c462ad423a848110ca07041974ab58ba63b0493d84c1085e2ad22e6c5d31d822b045a58b3f15f617349588b451c7247d425e874f034649ec35f8b650aee0be44de8b3502ae0c0c79fc09502f517363118a2b0ba63a5c44681c10b993a5e2408e9694cb29e45398a5914ca3cfc7a18a7111223a6442a4f4394f2296479f8a650c4627c4822848f01e61c1c2618cae9e7f173c5328f3f13e23d0c0e085cf1e863d1631185cc9e8729bc71b8e9710a93cfe53b8a710d1215c453a4f3d861e38ec77f861909860be4795c15709693ca682f8ab49e4b189c0e2800e9c6f29bc240885484a707147fd8253087533d671b914e8d6f175c38e86b6884733d45328cf508462a9267accf5060e48c453c4f21a13208c23a0c4fb0ba216fc3a04f1b89fa40c2784c1a923e93c0e1b3845c9dbb079476e4eefa45242cc0f280f31db93bb61b38ee7a3d63c1a76ed05f24660e8a721ce4311c53b6e1818ee69db34d3c826499596ca26522cec4c106e6225c2cd859d218e45c2762c7d523512afe9948abe957b15c455e4ec38aaa24b25a4c4791e3d2cce59e8b3316910e4e1c984589d83180c3008abc859f0b3c0ec429d8702116214ac09507460a5414e905f02fa109c72a4207830e081a75cc35106e93ade1518e0f81e6383a74bc0f7217938de261843a8e2b0c1c38a8e369cf315cc351463d854618f244bc577112d37662bb84fb1bb139de22b931c8bf317742fc43f986de0fe2381c93112ba155c4b145b78b7216dc2a892d70e0539d615582a513e9114e22982b70b4a16ac8e444a7894e40fa0e8c50703a21492023c04700e139b65c6822315b10dee1bd88dc9cc70c0c1284e55810246ca71ac60b0c1e0d32306c3030c19388e225804106f1387e0e082a09bcf013c1014adb9cda2b6c680460d8c1a487a6c1c0832325000612f80c7000240326bfc0c71c463fca6a1d09b0bd534c697888e69a5f000c69782391a6134de5c5847b17310b4e94782d29a0f341c6c182391afd34ce0ce81911fb63b3a680c033018a048c0314cff80f6097477a4c1d91e623ec23c88f08dd730743758e949943328455690e0973b16dc2dc854c93c34bdc4f08575173933f62bb88c099f707947894cf98aae13ec8e34bfb8b822fea31ec5d31c1d00ee01d8eed0c7933de2df914a99eb48c45604cef861233ba679c47508b616f235bc6b7058533c623e893299df0cb47948f18994332842914ceda4f2246a650d01d03f614a2404c0bf10112c162478ca1208928365828a0c99d744cc796874299d30c1c17c4ce7958611e45624ce580da0f82444c8870ae22222671c0f71a65335e8028742997b24242b8890c8ecb1d948134cbb860e0aac3e54cb184d6099c6be4caf9bce44ca349c1e50d25095e18491bc8497092c12b4ca18e7a13348fb4a6b8b7216dc84c8a6a99130c3c30c4c4d8206)) (q (ReplayFast.packedGroup 6 0x14e027805302fd0f9e6d883e71b4920ae1b684c119b91f86911859f898643f22b5c4810912249a19cc951097a251a198c3310671027e04f843310c9006e00d839714de2b9c2e487a50a4616d4539409f90ca027c2e487a5156a15ac1c5902f15ce16d4444845e8ad7027c432842d0fc2150408c8ab7156a07943d2811b19421bf42b58b7124f62f1c2cf85d10d660ad4528456b95924b344bd8a350d0a03dc2b5882a8a83150442889429593173c96691fb12f52ad604f8ab510c92afe3d285292676438255bcab71286121c40d4ab788f24bf255ac7a50a5214941c7811b20391f8604f88650b0b1e942c287e0956717942c582150a992a964ec8479146929de2b988e2866b18941828335255129be3d285290a4a0e5c80e49b98b7226e2188c311164214a2529c3830a45293e3d28a1b8a520e0c91f49b9a5aa14924cad0ab0f4a359c3b5822e92cb141c626493b8862109c05d48658bd208f404f4773a04e1d64369874f0d7e0c2434287731e5d1d964238891140d06ae81387590da61d3c35f83090d0a1a243b28f2f1f5e38f40d585631e1921361be932c9097173c2ff8e12842715dc6f0409f813e081c219821289ab212c40f894f1212224448d4213813e081c216821304aa046426a884b103e253c49c868b097e1d5c38c84e70352246a425c55525ea242c41088911239135626a855525ea121c41044d5903e121c4a74437862e10dc97a83491cfd10de4a78e7f06ef11e44a243498aaa4bd423c8946862f1524146c717129d0806015801f0401084e109809f0866081a12ac4d512bd084e3d28213013e0c5a109c213068a027c1038fbb023209544af8939103e253c24384bf051909562aa92f509aa21342a48f331041084e04f8119040e084c2c9842d06923f4c17f81b7242a0ddc12a802b02ca212a1a4c2790c4a0d2400781a30dfa270c21b484d8aaa19762bc88c88b1324e42bd88c6862f0c5c10345498aaa4bd425f893a869309e427090270e9e1aac1a48541897e12f449a44d58aaa259221bc5bf259a41dc4ab434986f64bd45218f1315b101360db830102be013404b918084f309e42aa82d389aa207a164c1b70691084e8688297013e1e944dc8207966e3b0c59b892a8377084c480409f82320b2410385e5086e10ac16981bb016a0c6479283010b26027c2d8884d0a990b4e21b842b11010b262a082070c4a17a4164842d084e10c487a8881016a0c6432e8589095e0b4c0ff8549036e003c04f8c9b177e428c61342d386322192164c11d040e150431287a514360c8416491ef0b1248342598fef09864d0c743899523790b261038a1b0a8218942f287a50b960c0444e810b1dca3a1c734800f069a0b2483582d2932b0c1461e4541840e15042138431023a220631287a5257521960db8fd28a83081c2a08437085606ec564800d1fd106ee3d28d670b1602ec18c81bb1fa51506103865d0f4a265452783210b124b3c2a084c3082e46f473488808a83081c19085410b12219487284151cd1293e103811d143521964e1839910ca3ab40688fa9259a2bbc52745418c4a150250dc4290c4a1e9424d8e87256d265632e85e90f4a12bc4ca89b9823a126a4cac2150b162b82440c3050c612196180817e90a312f42608936909b0b5469945418a820a6c17f801d10a203449a3465da18a081a306c2ff10a1150614d8d6714a60dda18bc319062e126a29fc5cb0b75126e21492a4840f046410343b780363e24672428d93864b32103c20708520a321bbc30304ad0a361468215040e1e9408e92a4851b081c1d9884d0bd20bcc2f287a50a9e0b842c584351fad095e1288de704a9084e2ad8908840f081c2e582130a7e081c109857d076e0c842f4811905e638f418285e50f4a20c4170814f109a11a457a42138232081c10984650a81084e103828d156a095c10987a5023600b480f810b08be0144306817f096647841f842579566046c57842078232081c261849b076e33b419085cf237a095c1bb8a6f10ca22044ca89b8840f0c842ff849b076e081c2be8ced0b9e38f4184837714de32f432e8906840f126c2f49327040d138e04d8ece864324cc2ad895e85bb490447142078232081c24d83b70bd20bcc19082dd26c90c8650d8a65111a2204507420789360edc2f285e9173a046408e82f31bf237d417084110642364429580ab0c7209ec0e38dc91b5a355c06482068937138c552849b14ee0b6c2178399097604542a24a77906229da271c42f154a126c2f482f309d22acc16e83990976138c473888d141e2adc4a04ab388d2153a552c42f076e04641cc85e905e612ec6f2453da48e2a921dbc4750bd20edc2c4853d0a82162c08c85cb0a7e0bcc559453f8a7e0b6c87b4ab395662afa2a0cafb0a812bd62e58af495f7084c14687a5023648e4016454188da153a29ec3b70b12172c23a85e50f4a11cc08d83b50a822bc429e8af5a4724c6a2a0c5e505b615042dd4af18f4a4c4491c917c8b132b0483f43b788ea10bc1db924708b20e742c4828c876f04642c483b6957f1794170846d109916262c585890f4a10dc55f4ac18ab611f44a243b78bd20bcc1db82150f4a10dc2158abf823a02ea1dbc28d2622153c989814f076e04745be842f073210dc83984bb1b52378c2b28de8957b120423e8840956f130495f437786ee156c55b486590ca) (ReplayFast.packedGroup 6 0x19ae093866a8fa3180c85347979052454c41f46e980022a64302898e8d77454c50044039db64c34201468b8be21d3c355871f0c0213f47768d128c8f381466a83c11c0116de8e5854e8b5b0004351454986e20dbc561453d8b7e13f484184410b5913563d292fe886f2e0c25e8b90876f2a1c25e8a8e869306e442c89f5249e2a1219acb8915ae2c448a989d285431334267424f849e419212ac85b1621070e46e847911b506e619a8479090e215a026c9f508f227ca000c001009a0d140e181b90002301c21984d504a9094e1c585288387027c0dc837f00032294026800103721e940d5cca1005300a45d34001837210d4026809f0bd21e940008d67132a0bbc0df8f671fa500060dc8429009a1e9400081431ec100060dc8433000215043cb8349013e10a40268303255617bc21b875709861c6427381a30356014c101802b07e212ca0d5c09f06924aac2f7874f0d7e095418182510442248c91781aa8003027c0dc80010bc60ecc0e140018372013412983030002178c1d982a10a164b1a150d1cb04ad00060dc843508521e9402682530b1602ec04f800108ea045c1db40018bd2027c175804d060609440ec81b90a5608d41dd853d063a0a846e28d8907be000466642538606027c1d9825286ef16cc2db42a1813e14f43744253a2e6153c28581d904ad074656884c1158d02b658984bd161501360dc8433037202b460381d1114a2dc427086fd009a027c1299006803740bc1c5801b0f8a40720e8c1b908660a8455b81d0866b21642408a8483a302b4452809f009a4aac0dc854103a10a8645280ad009a06e404f854105420cd40f28113157d0cd619a85bf0a821bf4552863b1d1248a443e4335813e17a460e42a1a5560746214936d259a27645a18e7e815b013412a81b908660a8402684d503720a840e884750d76270c026809f0f4a02b419a845b06ee03cc2a4864714de1a2c52186cd1e7a1aa2345c487097e224a323c9c30bfe16fc323863b148640dc56c45498aaa152441b848713ad15262a4868b17263c6c522468b890e12fc44a45498bfe16fc38e8b670e9e2914345884889ab3a6426a41d1809a06e421681d113861e5c491830f0556152449c84bf259915262df85550a9223243e8896083a3027c95589c30bfe074493d4923921215544854317a40a0a141f042a1837210cc0268349085a0c5c150485d9706120445747cb813e2a6c2aa8a9e8c8f16fc4e185ff0e3a1d3c90d864686ef027c42e848715221554547434986920ddc3cb404d813e06e4026837f9d320d762f183b309221c1497c433586024a7408381bf213e05fa0e8c09f06ba12fc479404d809a06e4873837f239e1e945d381d121c108269628a3b098228ba026c1b9086606e410483b304a611d419a809f0bd207fc216804d05820bac18e853d23ba35a4261837b0f960a8c962486395061304546485390c6214a104c1b908660822160c2c114fa13045424833952612f454442c1897e12f453d427f963612f45884209866a06e404f827f063a14f43a9842d013e17a40ff82eb1c7a409c6ef8d690afa1d34570837b0d6a082496282c103551d4e688895684ff2294026c7a5013e02b402681b9076610a41808625013e17a43d28e870176162c2a7827f068e34643184335866a10cc0dc454b952e11e45464335866a22940dc854b154a1d4c129454b914a06e441982a18dfa270c1504335837220cc49141d183a20cd20e1c5931e46152a056c0ab015202b40e183250c61248e45289c30dfa06e41508475013e10d449183b684a7094c4ab43b78766178c1db8fce924710a421a81171101229621681b890fb283c46d485b90b626a2431c87d105a05744314889911226342b8898e911315d42bc8a9890b72a9c0ae8b0c8ea714f4966875308ea130c3e3456b8e6a42dc58e453d813e14f44918911060e23f22adc575173d14f604f8eaa876b162c2a7435d813e23ba1a5c5ff0c022a8219ac5e321b50a8604f92cd24f6174c47e425388f225320dcc1b91116081a0dcc88b0372027c0ddc5e9054106e60dc81bb04a60c86181876884a7222c129855b066a33b44a7832109060d2a129c1bb068a06e20d5c8d111e623a40d588ea8377222c0dc81bb094a094c04f8475085e178c822853d076a1c12129c2530ab606e40dd809f06ba25442ad897a86bb129442d84890ad506ee12981b9114a156c19a89511c723a3c0dd42538372222423a88a5085e0d7412948a5890612242ad8e991149123e2f482ef091e094a537cad9097e2b1a444c889064129962d1844c8373222c0dc42658aea0992507c8e3116e239c46990d311b906ee463895b02ba06ea4bdc34b19d9254658f8b9f13c62b94446c2231f5515ae5378a9a837306e42b58a0f14ca22344a8809f10ca2a6a4a8c09f0ab629e4432c5d3054603dc24090be8ad706e42b581b914e6409c3a786ab10c906e619081b9013e17a44a841b992f60c0c53981b919da0cd41a5d0270e9a1ad453488de866b027c47a41b98f4a359c4ca829b0c4a162c19a834b03722caa539c5e9013e156c1504a6f94b6299c4fb8773131915368be854c8ad72b042b5881690cb219446f894523d2207a4bdc3210bd2027c444895195820a82444c09f0bd20a842ad81bb10ca237c4ad88c7061e088c8eb902690cb027c476855b11e921463018601133d))))) (q (q (q (q (ReplayFast.packedGroup 6 0xbb408a80010eae174c2f6874d0d6a1d3c35584810e290bb608a8481122e092e125811508ea17a411e838b08b1092e1258015022a0bb42e980010bda1d3c355847508b603cc1aa90b3108d0d562e980010bda1d3c35f803f0f2d0bb640a824b822a00042f48489090e0bb412587571d52301c55c424b85da045424384890ba6000424b9045180e03cc2f6874f0d5610ea01fc5d30bda1d3c35590b3035a1d3435a82a3202200fa00ac5d3022a11d400080150bda1d3471d842304960d544218abd109e466c8f284c30afe1f1c42443558002045400a84230496174c2f687590da61d3c35f86ab060648a48598eef03ca4864434886710e211242b9879a807f00fc2f6874f0e6218042df84fd2006420c0f5874501ca0d543198ed08543210c23c88448497174c00085ed0e9e1aac23a85e90f5a141c3be824b0542211a125c00104951eb62e985ed0e9e1c7c23a87ad108a120c420845907160d9c68988468f5b174c2f6874f0d5611d428344238ba6000400a85ed0e9a1ad43a786ab022a120421187570e2b1c5450147578ba617b43a686b505561c6618382c28e2b1204859812514d21efc56b4423822a12242e98001002a17b43a686b50e9e1aac1768c0708462ca409290b305860aac4ff4507a51242ca176c115091200042f482ed0866188a176c4870ba617b43a786ab0e3e11d422d845901e60d9c8598d13148500562f482ed022a0004283871510ee11e443c831d002a31e48ba47158ba60c8443c848310e6301c8cb927710f5141e2e98115000212042e68507154e2c442f6830f0f59141e08a8487091217a42838ea9092d141e08a84890bd2188c21985068b9b0a8c5064507822a121c2e98475000228545548e751c1e116a24bcc0715e5092e2e69082822b045447c81151046092c24b80010ba617ac3ac86d30e9e1afc355811511c6139e91488cb0e2a2432125c11511c6125c00085d30bd61d6436987570e321d3c35581150bd23bbc91491e903ca139c770824b05422de499c8b5889cf00042e985eb0e9e1aac24b91e9022a252400085d30bd61d3c35587590da63bbc181876912d2254c4ad884b1279125e08a891e86930c8c2d188a4822b04544088349022a23ac45c88d111d21dcc47e43498a0e000424b85f10eae1c6418181150bd2092c3d082a10eca0d240d484e68ecb0b04288c42d0479141e08a80010be21d3c398871f0c0216fc47a857109fa456468981e506ce1c7420188ef261e12fc3ea88ed11e623c42518a6a892f045447541d190363b1440c4115822a3b4c0e8424b8b9245d20e8c001092e144408a85e905e21d9412585e905e200040e8424b8002092a24bc4970002174c2f5874f0d5617a4178850703ca4d5c91489fd12de088c6d74507822a17a4264c23d0a4a14a426485070a0a0e3c52e4765822a17a4129823c8a2307940d688d3101e3c2446e44978bd2045418187a1060608f465080e91db10a8611e8ca107161f12125cdf707b214a20e8c4af1bed045628889150002174c2f5874f0d7e092c0e88979108e0a845218a6b092e10bc5128a3d14620e641b6811522e90a860d491f5140d07461258511122a00042e985eb0eb21b4c3a786bf0d5648a40e882a106f621b43e189d915a1074691481e50c020c0c777921903a24a642b9926923d2224a345c71716e9092e28889150002174c2f5874f0d7e092c4bc83030ed229343b28a428497144448a80010ba617ac3ac86d30e9a1ad43a786ab0c0242cc079904504963bbc34592990ae6484c4498b6b06163a7a345ca6924d9144600085d30bd61d3c38f91430ae2245435f86010a22275c4fa8f1f0d163b1425e86bb085e0dea4fac001122a14444eb80010ba617ac3a7873109ca1d64369871f2286079435f83032432280c7628a008a2300042e985eb0e9e1c7c6898367122a1cc435586010a22465c12584e511b24c3c46b49d78ba617ac3a7871f2286344c398874d0d6a1aac4fa89d6922b000448d85d30bd61d3c38f8a530e6215c427e91431a2607941b38403122929ae8d09174922b344c1b385d314d6465c48b8ec5122929ae48a930f1225294e48d9211228528be0a18ecc931712f44c54a2995c63b145654a0f8aea15cc4d34a0d855627f24fac5711c721d3430085d3054614f490342558d7e0952345c0010ba617ac3a686b50e9e1cc435f86ab0e3e344c8a189d712ea454c501424b8002174c2f587590da61d3c35f86ab0d16092c4bcc97922a6281a125d0b301e64114125886d906a454c436424b93b22b641258e9e93b322341838e9f13a91a2e00085d30bd61d3c35f871f0c0215c4689868b0d5a0d9c3cb846313b225dc8a98a0493b3000488184df14191aee35d897293af010c80184fd0c02174c15190b303d63c1c808801786aa039400b44e58ae213924c4c9f3150e18144c444e5a04213f427289a983ca263e1b384028e0712fc3564511a25e0d9c2888ee68c5f02fc317463984e618e22cec4790b390a561818294840f081c381498d8b6629aa3b3c0bf0ecd0076011801c92f7036c61249518a0a294a491c5c51b85229625e91ec912b12f480d43af8b820eba43ec0591dbd18de02d86368ab301646bc4323897a0c8a033c04b00cd131e0c584c68a8f0db42ac401d803a151a1f2c12707c9216e0648b5290b310345fb483f8b8a490a414c0db1451) (ReplayFast.packedGroup 6 0xfc7f44043802a010c191801704aa01341a485e90ec90d2600a81070de901361918607002e0054000834906aa3a641db804d1312262c722435586920c8c3038017002a000474c83b7131213f44c5915886930c8c12a8017002a00042f483491d3230721a4ce990be21d3c398871f0c0e0edc27e9159066b26a46894323864610ec12a43238e2a005c2f48c1d0e2a095400b8601000216fc2f8874f0eb21aac38e86d30ae222245338a8f13ee2a1c08a91cd0b5603cc76e82b484ab005c00a8349002e1c5412a83350ae6005c000832284ab000400a87c3002e005412a83499d320b0219aca7b08f229f212ac01704aa180400087151e3e0c8e3cd854a84ab15c42b98a7e802f005c12a88e30ba600042f6874f0d561d6436986bf09ce247a163c5ed0e9e1d4438f83ae84ab005c2e9800104aa17b43a787590d561b4c1638eef11c50b1e00a801704aa174c00085ed0e9e1aac1aa86bf058e387c0ab8ce9159609542e980010bda1d3c35f8015058e005c35583551c3e055c67485e906463aa42bb8ae2864709542e980010bda1d3c35f8015058e005c35583551c3e055c6748e9915a6130437e86ac858f0b1c00b80010bd2111c47142c7802e095416388e30ba600042f687590da61d3c35f8303035a079490c8aca858f005474c80170ba600042f6874f0e3e1d441638b8d16f215dc1b984c1075d0b1e12a8017058e238c2bb85d3000217b43ac86d30e9e1afc18181ad03ca486457142c7897e005474c80170ba600041918479058e1a8a191c4bf002a005c2e980010646225c35b920711c50c8e74c88e325320b1e3018ad284ab005c2e98015000217a474c8b0d04aa10bc754843316062c7457b847d1d89095600b80151d322c343f883030ba6000458b84790bd61d3c35f82551606025444a8b270b56050c8838f61155e438c18782c684ab174c00b85e90002005474c8b0d162e11e4762877d1639005e00b843b04aa0d242e980010bda1d3435a83230ae215d416e899b05461c62191c015002e09541a4842f1d32174c00085ed0e9e1afc30086ad066a0c8c1ae8ad922a627521aec5d30002108c4eb835c866b005400b842f1d3209541a485d3000217b43a786bf0d16137c19a4349802e095400080150606174c2f687590da61d3c35580951d3210bc77786330ba617b43a68e3b147a290c5038a4d08f20d247d5856323c918ce2b885ed0e9e1cc438f85068b9b125422c450789fa420c4d4914284ab005c12a843b8bd2144212ac43b0ad6005c30085d3002a000474c842f0bda1734351874f0e9a02b429e8254887717a421d8511002d10ee00b8001060642ec2e98143220e3d841d181e50bda1d3c38f86ab228648a450b4017802e0054021c1c11e8900fe90291dc802f00fc00b85d3002a000474c843b0bda1d3c35f86330d16141c02189c08d1727348a98ace8c67174c2f6874f0d7e11e431989bf0087454c673403f802a3a6400b81210002010c01f46338c0215cc381403f8ba617b43a786ab0c0218cc90986ad041200fc859844988922dd2319c60108f249a43568209007e1c5a21dc017002a3a642e980010c0217b43ab874f08f24cd43d64017802a3a6431980171c721d3c35f80010bd21a2c21d86bb088f06b40f2933b088e08f221dc6010ae6141c3568209097e10ec567468b8002270c3df868a8c67005400086330f8717a43bec77d047918ce00a8e990606005c71c87590da61d3c35f80010d16141c3df8571146206b40f292190c651efe28386010ba61ab4191820913ae2d7a283c6010a0d1a2e30092690d5a08244eb868a802f005474c8017141e174c00086010bd61d5c3a787ad8b7e1c7419184c115fd1e5e00a80010bd21df624f932e8eaf18045848afd0ae61d1625f86a2802f005c021c5e9008507ae7708f611ea202ea021c0290f4a328411e401780021c5430085d3002e02b473c8b00802f174c2f5874f0e3e450c27e85710a2e010c39890030e9a1ad4300900f04120a8c8a481eb1e0e404429e80168e2b3a6400a44238c0215c421190828c6715c42b98ac68a0f15cc26086ac89cb13044e044478052111a24bc4bf1585111e29487a521c110ee2e985ed05461d3435a87188847111c351435d8ba600042f6874f0e621d34300820909ca0bb4155888d0a7a25d2176ca03097a2812125c6010b7e480208ac303012a229200ac115002a092c42f84890902121c53a8a8915263eec231835d1502301c1b38a9d24122a62125c015022a0bb4125889f262611e421988a886ab49c447142ed822a121c2408489002a092c59d843316f1092e08a80150ba611d4000845b1d6e238a00ac115002a092c176885708fa215421981b885db045423a8a2f08b5092e08a8489002a092c0dc84331c6d092e000811508ea0054244824b180e116c4f88a7901e6475452c424b822a11d400080150912121c125845b01e6118c1b382ed13ee2a6c8ea8a5a85db420c2d485cf13f5092e5478a710ae20d748cb930715210056176824b002a174c08a800106aa17b43a7874d0d7e38ec211843b22a6204a21dc82f107a47942be857f257a20da211c115002a0bb41aa85d3000217b43a786bf0e3e1804211843b0aea1ab42238d1310d910ee0008835179620f2211c11504960bb4000889b007e210a1aac2ed10fe00540008f190e9e1afc42942ed8496)) (q (ReplayFast.packedGroup 6 0x11142d085a3218e14721fcc75709ca27321e9c1ed101d0cf652484bd14810cde58684bd162d02de2879210804b3e5c79382e080330064012839f162902d605a80b70b1908be42684588373003c00a4053890a228a007c001218a014c180800f037208bc19e833b21c60e8c7268f1103a60f4c7fa422f837206fc00785e905de08ba192c1eb14d906e6029800f012a460414d8fd31e22438a007c00f064906de3128e82801f0fe40df8425036e014c18085e90c4a003c19b848e836f17a40dd811103720a841558ba4801f18942f4800f052e06da247c42d095e2d320dbc1b700a61e9449d442591c64a443028839139e3a5c4cf43258286014c31287a5084a41747d08324884b109c31842a1854212042438a3a87f310bc02941eb8056470a0ddc7190e2a2b3a002cfa721aa0012029c50f00a60d141d4405383a2079402981eb1e321d3c38f91430e05014e2f4848f05361894007830503a207942878301038a014c3068433010e06ec21284a50e9e478c541886307f1129638f86ab22862a8491488e2884b173c78c8cf50e9e11d438f86ab084a3c4c47184a509a628b2247c50f075110ae3028998884b173c28786eb0a92420a1d4c1ff03a10db62e0857903da39021a5c57706e60b1e2df82c70b3616643f343138af215dc4b942ff804a0d2a136c3bf0625019e1be806683a30004268838f03a209b417f836d12820ea437e895712d212fc67b8f1f17f603cc23a8f0286db2dac35b926d07521f0a17fc26d03a207ac0e8826d09c20e3c5b586b717222e0c1d48b4884db123c13682ff0ed109b613681d1128225344b484250e4a1c042198cf10ec909b63138b0509a207441c78b6b07521adc5c184c10b121ab41b68a9b09562d2a0f5c941129a16744ab41d1891e189495187ad091e13440f585cf071e17a42158745126a09b40e847459e321d3c3aa85cf0bfe15dc3a247558bfe250c49b871789821d520e8c1d10e2d1eb62478345091e1eb426881eb071e0b4c2e785e9121225140e8ce9703a11eb6247842b8c4a0a6c0df842b1fa51d562bb926689a31344473470392a624f42ce894889a3000424787031e321d5417f86250536134447144a5a61e1094510442b860a3c5c18f41eb98120a6c17f84a51e4a09ec18c842b03d5134678b84d08e070e3c46f44a5838a0bfc2f48c091fa642ac1828f1105de405467a448f891e129438187ad013e181446747ad8e06239a3b2c4c106e64cf47624703894a123c04f8703225a23041c787ad013e44b43b288c48f5b027c89688c1013e44b478c874f0e3e10cc45f930f11951c0e24784a50f5a1c0c2bc809f1e321d3c2ff85bf0f891bee04f8f190df61d3a381c4a5091e236404f8f190e9e1c7c219870311ad1eb604f8f190ea217fc2df89730aee1eb46d389768f5b25cc04f8f190e9e1c7c21989710e074c3c47146fb8bfe2d92252c38f094a257a2c4cb83115e21743df44a5891e027c1c787ad071e12943138b04894b027c2c4448f8002123c1c785bf094a270c3e385ff1e321d3c3f885ff118a230438188b8894b1eb43e3426d8bd21204136448f871e1bec24784a50df720bc4a688cf12be250447e88e706e61bec85a912a905f270c2ff8f190e9e1c7c2c4882f225a236c46c842511c520be46088b71186130493345899272251426085888fe344b43e2c7c511b91f1e467895f0c0a239a3d6c94f12721d9625f8588801f0c0400746fb919e257c91588e6801f003c68c83468b7307b44644385860644da1b6c4c108fa0db41c2438f8a52222c1c785250b7216d42e480290f4a1d921cbd16b1e3d0e162df83850e9e17ac2cc8b60870b1bec3d64043872e0e1402147bf81ee1efa3e2cde111b11f0e67b928b1e3d1efe87791a70bd5093612688088f5b299438e479784823452242c47909091df61d889168b13173c2ff8f190d461d3c2c48b6519f91dae46284bd11851d9680e85ba8047008c012850c8eaf12fc25e89be849f013c1274719890e40f238bc905120e225c4814715890221aa375c00114522b4a374c3731bb11aee06e84388d6b2dec1b98b628d17139c59946478b823d2a2fccfa71de21432289c5130bf118ce25e8ad88c43130456745f996d615ec4f145b78aee15e44d345ad8982496a2cfcf270b6d158e323856319a20f1c6ff4563879a0efc66944458dee2d7485487230889152e5a090cb2355139e2738b8106da0dc45b444e786de0dc45ad44df82523562242c4811159111e69b88b48697050c1a58a5488470dbc1b889be87df0fd437543af88c2481425941d1903e0744412435d905e274423f883a86ab0d54412848310390d56244848512a90d361a6876b068d0d2e1f780ba869318842fc4323864614bc2988dee864736342968d9684ab0954663852d19950a5602a839e84ab14bc5bb41159ac6341411d8d7c800700cc0188002809b035c03a4043a03a3a6a00bc6072446167c92a4015802a10bc0264015809a010c00b80151502045426084a5151104560218017009a17a408a8ea9153104560218017150215dc021801725220d2c2d6404d802e010c54980150bd23a6441982551502013411e80170086005474c8a890002238c3749217022a03cc94885ab1df60a5212ac01700862a4c00a8e99151200042f4859d153208f4026c0151d32005c0218a93151211e43cb403f899a) (ReplayFast.packedGroup 6 0x150430e8597084e10c42be8143052602ec2c5833885330a6404f85888533150428882990542057c15c8631090a0a945d2859c857315040af85cf1e3218143a682ed051a38ec677913309b628ec471842d09a6288a150c20902be02b41fc869305820c248ea868f08921dca14cc15f063210dc302833c8527057c30381bf0442088c27f85690e663a2478988db097a2372146c59f04130a64149815f1cde0a34007809f0c0a082214cc2930602057c11a8299013e39bc312861103fe30b414dc15f046a13441bd84bd12890a663128293001e057c2f48301226e0fe41db843700020a640ae8eff085a1d342a590e885270a4c78e8484852739bc1498f1d0d250a665c684bd16fd0a4e0af81ed06023a2c312861102be08d4318859d04460a642cb936f05250a660af82350c6216741118e47052707fc60a422192a612f44a441bf920e12f448241ad8aa642c434d415f837e0a840d6876b0f4a0884305829b05c6057c30a8d6682bf0254180829905260d0479f8aa302be16441f5851e8537025418082c90536441c5a8429b8dda0d1a110d129054106fe15081ad0ed60a6c2f281bf086e003c18c41bf8ed6179415081bf001e1f0c2eb8631061e08840ab873f0d8a1ddc6b28616844317943e187a5035a1dac04a82a106023cfc0be80f3096a1b8414990e3074608840f28631090a0ae491741bf854206b43b5829b0bca1a4c1db80010b9e06fc16985eb0e9e1afc1d783f98c662b421d7c30f0eda130c795873e837f179415081ad0ed60a6c34981bf20be03cc31e82c1948612f451e41ad85420fe43f9876f035a027c270874f0d56125c10483af1e2506b600782c1051a0e3c0f281ad04110a86150854089c31dbc78c84e0888b05f411091f085431794150876b0c721112150c5e50ed61424320830303720a8434b862685430c0c150869783ca0e8c04d85948543181c72281190541189e30380728a13156c056862715b2290c2ad83030a1210da313c4bd0c4d1a4e5c084bd171d190600084450ede18e618184850c62142418c463195aa12f456f42f7a39e08f20e5c2a50612181c2bf84ff21160bdc3b886bf03961d0a313c55b060602b421b8ad10a1228f2310c8f1097a23ca24bc4970c422b1224bc4bd092d18561d1886121c517962e3861d0c220c0c3b5416182c2189a2d4c6070fc218521c1c5e10b8e439c28183830b75167e50984bd142916467c384b28ab70c0c82985108537156c14d90e28ab746dc13e8d668a8b171477c830d0c12068c14386b320be46c41d145098612025428486cf0d561afc36691df1bb914264c38f2f03460a1c79f83a302ae1a4a229c5c308a5006e00d823c89bf034c39c44a3882e26da244ca19109206a4522446780f63f221d6cfb9075a37a42998d8a888f3c2c31844218ab6278a1f6c60924a21a8a1f4d1db0d990ebe0f281d086ef0c3c17b432f8aea088c4d286cc85b70c242aa8cef23b2181418f914f0c8203240c38269065d0b5e04f912c835b00040d641fb80021e6a0fcc1fb03f200b20e6c2e90bc20bca001c00300c906ee18781bb08ce0732165c053088d086641288131a86203a0e6c8b5061e21ba0bdd1d32419041e490890f061225aa075c5230a0a483205bc28105ae1514165837680db05fc0bd80eb2091009600081b90bca3a64012406780ae01444f5402580ce0d141f6806700da0d9c01292fb037217c43a7871f1a2617a417983030b96143c30892f908b62e8c1d7811d060614ac2cf8ded04ae0fa431c91771be623844c8406d804a117a033c02500ce12ac10c8d3080cf17a41f6850f03fe07441798d6c804b041c0128303060205c4033806c80e73914721406d8bd20bcc28781ff1ada356405b83d30352118c1bd4067820e17a4012830105e6143c18181ff02e206e42e584571746019c6b68df7199e137c1e94025820e041408583ed0372172c28785e905b6128c179806d1746080c21081b90a5635b4039898d004901ce6fe8df3081636bc8c281cd11c6181434b406d820e17a428781b907da0b6c25182f30b96042c22b836701e6162c5d185911a56080c0338d6d1b5e372c6fb8ccf046e09740e680c7006a403435084890b52203a033c107021601b403980a700cd0b6e16d8458894704142e587c485b7172c0dc810507da143c3e285cb0a1e128c28485bb05b620c2251c1070f8e1e842518aba8f8f042c2e5889d26351f160e883258fa60c921f6c5cb218a1e9480f80150f8a4c6c1f68e908f8b1e948628015203e046c8be47158e2a0efc1e68cc08f872a2c25e8a948f7f15c42e08bfb23fe1bdc1b381e50e5e100a1c4c38904791eb62e192488ecb07943e847578b8a45323aac0010bd91d1623781d68e33030c67f47159ab60f1c65f4703935a277c4ea46eb9b1a10346c946e9813e0c7a356c94b124225ac4878963119a495c4b3462787f612e215cc1dd057118361c590b8894f40bc2538ae712c916862e288de87070e0c1ca928e84271704109459d970e12f45cb458992aa12f44a54549922e12f448c44258b821092268c50f06f612f4268876a89cb0c2448044d183da236a255c8e303da232a252c81906e6206a1e9c3d3101908be248822f071b042c1c6845e86332e6425e8b8a85930c0418c82c8891f170426086e887270a741c9932c890b291c25e8a3e888b2c3c25e8b18884b))) (q (q (ReplayFast.packedGroup 6 0xd64016901d003a36440538d95228e33141e78927125211e42fd8930803b024c61c801d03aa06d2023c0a7008d024e0538093029204948b741719b1a0f5c66241498126029c2098439024b04942488d90824b049423a8458824b0a1409283db198a0eec04980a71556363422b8d9100aa363c0058c391d2a0a6c3738d050ca6425c61985951b01049604980a71556115c21c84191b2a17ec2a78323020700044b14093814e024c6c881031b1a11641c380551cb63e5403882931989040e049845901263644005840107f634146c78103021304bc729410385363312049c09307e610f422b810302e24972081cd8b17ae33140928d5281270fcc0498103028a05246a941038126173414e8d910126040c0848401070e0fec6c7812f05190a861e18d94851b34140058cc5051a363414dc3c505330d5c203912518210a3620a8e5b1ce2163c3d2854c81270fcc0498d530292364422c8e5308020e1c1fd8cc51a0a363c018828d1b1a396c7ca82939b2a0f3c0008930851b0f141ab8407224a30fa0a4c43d17ae115c6628d8b024b058406280370016019432586d91d7206fa049cfbb01260fec259862512f5024e87a8cc50016362c6ca83cd102d002e0538121024a354c0498cc50016364409381911a5a3e440a4828d038e367475290c10b790a360928d530016024c6628d91024e34b40b88c3909e9052661c80a7024204946a981910866071c6ce90228173164c6c0400b812633146ca800b078e06fa005c0b9024a354c279800b1a0a024c6628031017e0a34149814915f10a4e6ca854f064624b2146c00b1a0a024c6628031017e04946a984191cd205265ef83f31fa102e60058d050126331401881251aa6029c1dd83d507b21e9421481490b2602e46c08d8904c2403411a827f847209046be93571ac505266c58d8d1b2a0eec0058d05012633146cb82250dce194c5ef409382423f8c0928d53012613bc6c98d910242394c6c5814907ae36546c68eb30dbe1b6475a8f991a5a33646b1417d9d6a354a049c1251aa6024c75a8d2c8127048472980f3024a354c6c8845d014e06446ce8bdd1b16002c682817d269e3a942de83bb07ae43946c684b107de363a005c1251aa604840b78d2d051a0fcc04983fd0802363c6c58353001633148888e6507760f5c6c88d8d080e38bc89186d680170a341fe8d8f07e604946a981651a7605bc69680e11872049c6c88bfd04fe1194199833f1b2636246c0840904c2031c005428d851a04946a9816f1a5a05cc0538c390526331409380331b222be46c682990872104c20c85951b1e365c6ca8d810a5a1f8a14cc1251aa605bc6968293198a049c6c88bfd08ca364c57c819100fe365414c821b0676365c1918ae11eda362214cc1251aa605bc6968293198a049c6c88af91b1a0f646c583511b2a0eec23286eb02ca34ec13f8191006601e4070807f1b02031c2ac8f4f1ff2096c595832285270a340928d5302ca05bc0b9812101962654826428d824a354c0b78d2d024213cc6c881271ee2331213fc18b041108b60748e7683bb09f411641bf88d236320a4c12100e904960908149198a3f8c0a48cc5014e36440928f731a5901d60538074829304a46c8846900be04a46c884650dd636340918d2d01d203140908e771b16437c01b8ff71f71035e0748e7700be09fa054c3dd0291029e06880d71a0a331405380a9101105861e68d94817b0f1c6ca40ab879e3652054c64b0cae02ac6cb80d7198a0344682803101ba360405e80890d1a1d9c6b18235201635f2053c0d7198a01640688d05006201dc06d8d5301ba360405480a718720484094812302c2364469680e908d211946c686eb1b26061c0df86a50c92193431a885b0e323ee41d38d891afa362c1a782df03c2015401641bf81ae331406d8d530252364409081231a5a11a40748e7721bd02ae0558d91041202ac6c881bf01ba36042be80d7198a01640688d0501b6354c2088187211a3bcc0ee827f88d2437a0eec469075a3632055c0bd01ba035c0688d0501b6354c0df8d8b198a00c41e58c3f03ba192c32b8d8101561d9c0448d7d046a40220eec28d0c9506fe06e8d8104c6035c662805901a23414018807701b6354c05e8c39037e363420781dd1b220f1461f86490c9618d442d871b0cae36240c381831b2634ec13f80ef01ae036c05382931fce179c16c874516610a4e07780a708de0e9c1a78a6c851b195c6c0827f8d1a358a0eec0db1aa60774110c187041311946c941dd837e363420780dd1b02098c06b8cc500b20344682803100ee036c6a980bd01524234326887d1a0204840b08d2d023639da0dfc46908da035c66280db1aa6364409480dd1b02098c02c80d11a0a01dc05e8d9309ba10440c3866e82c3354c66281231d9a34b20afcbed0c2102b60b081bf0412057c1109153015a088c35e81dd0d8a1ddc143861d0b2e15f48f2833c841302b414641dd82c20af410480150b1102b614c81bf02c208240af829b04fe0a4c056815d03ba48aa14dc221053206fc0b0815f22a61b04744829b1e250a66104854902be06fc110875303964c5c913833882c30584310429384120cda0b0c7530f4a0a642a082a107060a4c0f28a4f02c214a2150c15f046a0a6414d87a504120a8482582b905270ce4110857f05250ae62f0861d1d1a11a494042a18536) (ReplayFast.packedGroup 6 0x1946c9808d0096354c00e8d2d01c2060c084866d012e035a025cd91010a002c0258cc500de36341e28c1100c601c469d406380960f8c03184b11b2501be1f1804b00c6364c6628d9100de02362588d3a80df02fc00e8d2d07ca30ac6c5404b80960f5c080404b9b1a02346c8801d1a5a002c053813500de012c6c5845d24c502366c68d91003a34b400583bb01da362c6ca844b026a04346c98eb30dbe1b8c7648709011a123469d809f269d043609a897b0bfa117400088a080cb0f8c031801d1a5a00e46c8800b014e30e4060818709ba3ed40d783f301da19fc6c58ef31d6636341eb8064820330e4053806507f64154236810080c7331405f80628203364c00e8d2d1b22362c225845b085e3e5487385bd0a9604640dc8b3d16f60f2c26e8cc5026a354a032c41b0872059c81a40639b1e364400e8d2d198a00cc00580a70826018c0808439077601943248635050a36446c58eb3240a3632080c01d1a5a00cc00583f307fa0fec6828d8b079602a2031c4d71b2200746968cc50066002c031864f0e120a148388d8a81d700f400e8d2d0072002c0548c110e960fcc324864b0c6a3b240758d8100ae0074696800b0b26365c08088991b1a0c6c1a7801322c60842080cd970a420a146c781011b1a4c4472d410186ae0c6a075c23500ae08e479c8d7c800b001400e845b014e01441ff835b0742021484f80eb26e207e480e852481d70ffc812400587fe0f648278005092608f2052c3d91856104c1fd80270e1e354a038c01d1a5a03840384093803a34b469d8cc5017e038400580a71b160f946c888a721be3044038c6490c9619cc32b815b014e062c0c48d931b121074875908901d5009e6c68413014e30e40498027198a0f7c71584391b260294682804500e1009e0498d8d018a0434324864f0c6a1a0400580a7024a362c6ca82251b2e164c11081011b023ba434a8026824b104c00580a707b212c421c8d9309ae45a2086c0c5003a34b40198d8d001602f40324093803a34b469d80e10306025c6c68093198a031400e8d2d006634ec0c184130016029c0d784d708720eec032864d0211024e69d8413014e0f7c71584390126364a06bc01d1a5a03840058d9101ae3b4466280ed1b15042600e8d2d01c2060c33b815a8203002c13b82831b021a546c440ed86b6012c1ed916681af00746968e3f1b2611b46c683c50b0d029620984d7010a007469680a70072035c6a984f3031e395412d80a5013206346c4827b211235f46c082390112364432c8ef31d6603b2052cd9100ee104c04280a50186360410d90891b2e3624309885901db0a146c540a5881a017405240d780ee103402e800b014e061c060866f04b6065c774409389ae024a04bc67d0cea056a049c01d1a5a038420684c6811700dc61f40278332362200ec0271a0a00740ba8c39206901c68ba8096807b395c6624027812634ec0b580711aa600f466280271b16015400e8c39011613c46c8408b810202fc26b800b014e022c06b8d8d078a3044325864f0cae1a040d78e3f030a364c6c4841711623efc075cd7d0ece360206bc3d1219208f444c408b806202fc61c83f3011613b432d8d930d0238fa049c0711aa600f46628031017e009c6c5801d09ae002c50f867f0cfa193432b8c1101160eec1f9809301563642049c1330ddd01c600e81630e7900f601381091b15009e01380bf018205f46624027804e364400e84d70016029c09984651b263dcc66284f31aa6061c0d7867f0c9a035c6084027804e1cf400e4027803a029c61c816302d6354c7b98cc5083e13b46c9401d8016029c00e83bb004e362c038809307e60ff4682803d01523dcc66240a9982202fc7e8409380e2009c6c5801d0126002c0548d5302c603ac75a820f07c103ae0a280eb01d902a66ca81011a0a009c6c5801d0776002c0548d8d06a204346c88bd7198a30443a58649046a18d48338d970b2609fc6c0410d804e362c00e80a7015211d47b983e081530f541eb8d9101523312080c071004e362c00e8c39244205bc0ba8169046a354c30885951a76060c6ca858f1b0201e46cb80c904c635fc136817081db129440f4071804e362c0538f73198a00dc6c7801d0776002c0388d05182202fc1fa8fd080e301c46c8846502d212da038c0a71ee6009c23a801d07c201c46828cc51b1605bc6a980a9883e11b46c94071814e3dcc0138cc51b16363c005862e804f0a1400e83d11b1a0f6c66283bb0016363c013816905323412013c0a7012600743d280711aa634ec0c183d11b1a363c20383db198a03141ec8d910776002c0138d93082e067c05d825b0cc1009e0138e3e80e30154074812d02190076893801c808f029c1f983f5259e3f147748d8e803b00740498133095d007600e8d8b1b22011c66283cb00e2024c2fd85bd0232188a038c5fb047900760498071015200741cc80ed094208f2076c09301d24c7200ec01d1b1a331400584011a0a0fec6c780bd053101c600e8d8d1b2201c466280ed001610041fd8d050536363a076c01d1b1a0f14049800b014e2cb41ad8d8f05363a5468286e302de1a046a98e3f2686364a038c055014e01c2013ced71d2900763d2801d0202009c04980551e6a0d641cd855b001603b4281823120aa396486e882281db015479a8359073630e407685df0711007604980551e6a)) (q (ReplayFast.packedGroup 6 0x235c08081e501d62494497857312620004760810901d90406075892f126200040808015071e24ac49984fd0b9e0384841874f0e9a0d9c25d88d712462402084c1b3125612fc04689288203235c49880eb03a20794480800125ca24ca076c5bf07d903ae4988001126603ac11e892a81d724c446b8f190e9e1cc438f85cf0c0a22fc49785710a0d038604f8f18818715fc4c1404183da13f42ba82a504463c4c8df8e330d5e1aa4020869d0e5e3bfc12385530ad215b47d780c307ea09bc20581891dc5035e0ab8678819f172c19840cb99520f0464f40bd9abe35741e08cc2817312fc97440aba0760e3a054c2130e9d029e979823c814b029420484111c39029670c840b1c4902669018524812f15d40fd409391c615fc52b408981123ac47ef408d8866451411e40899fbe396c1b0852680eb15ec31d407191a222e40f688f480df34c44af4069826608b2032c3d3103d018e8d68d6c8097238c0009082808f148422f40458d0a409c0f2874f0d7e00f61818095088a3b6a014c3090dd1009e494847b124d00762ba822305560dda005cf9b17bd0026098907a8007009c014800307a2362a001c02707760074696803d198a00cc00580030c9601a2001c01d1a5a01146c8844b001600f466280031b1e0d4c0138033077600246a986d91d920dd41fa8d0502ca011c7684045804e0f540144027807a33140138d8b02c200a423480271b1600a40048d53003a34b400580a71b2211742258883008a0fcc0e08fa8808b00740138d2d1b163644225803d0006363c0228d9306a6331401983750dae1b540bc404588da00a2013c0291cb610546ca87a5003a34b401e8cc5006600246a980031b1e01f400580a7032211b423480271f02364c2fd825b081201146c4818d0096086c6c080c710f9012e6c48d931b2e4c443098503029e2d540dc8b4a808b00a420a87a50012354c00180a71ece43ac86e892e807b00246a9813500520f5c03a40298012354c0018d8f003a34b40058d8d080e00a409a8e531b1605046c8845d0896445c36f8d950bf63b244508ed1013e037c7c640299b1a331405e801d1a5a000c6c78d8d0012354c0058c3905323a5468286e70ca64d240638fe11b01002600484c3000612ca013c3cf078e06fc6c840099b26000c6c78009080e018a004c0091b2e009c6c48d93014e00f402280291962067c6c140459b260174031403d819202e2014c0091b2e009c6c481850006363c03e871b0cf6002c34a80b88013009c6c48185041236440018d8f00fa0074696826f0012362c0148d0500720304022803d00b2012a031c46d1b1901161048d911b2611b41508d8c805300246c58d93014e30e402283bb082e3d1c2008028808b009c6c4826f030a08246c880031b1e01f400e8d2d008a331402c8033018a012e75d8c3e808b00246c58d93014e30e420b8f4708020f6c014c30309da10e2004c0271b1209bc0c282091b22000c6c7807d003a34b40058367089600a46628045001201746c680631a0a012c22e83d70fed018e1fa8e2c808b000c6c7807d041236440138d89030a09bc0148cc5003a34b4022804b1a0a03041fa8fad0cbd012e1dd8eac808b000c6c7807d041236440138d89030a09bc0148cc5003a34b42258367008a03040648d051b02365402586d70c6a08946c683d71cba358c294845d24c1012e0018d8f06a60074696844b0082388c1ba851507e6093c6b140458006363c03e818504de00a46628353003a34b4225804100163bd432f8fff0cda1b6c77b867b06ea0fcc1fa8d05008a032c11a86951da2360400880cf044e35f2014c0590796031475d808a804f08246c88d930006363c00e8d2d014e068420b90731afa009c6c5804108960d4c0148cc50796022c324864b0daa1b641ba83f51a0a01fc7de875d1b2d00a600e8d2d041236440138d8b0896364c0018d8f0016029c0148d971a1e3ef4682808107ea38b4023c0e11a7500a60138d930342029c20b9073041235f413480031b1e159400e8d2d1b22362c2258d95079200a46c683d708ba2cea014c2250a5a4062013c03d0412364405580c5003a34b40198d930342029c20b90730412364461f864b0cae009c6828089022a03ac6ca40278c963b2432486910c9a031400e8d2d006601640d080a7082e41cc6be83050006363c005807f1e8e3ef42518fbf046a365c86e825b1b02089c233822920d200440c18fa4800b1d8442d869e8007012c0238d050006354c00e8d2d0052362c02080050016009c1f992e1198a437c054404787fa000c6a98005014e30e401383d5114e3ea40b690348007007469680291b1601040028c390006341420983fd15f21c3c6c683bb07be36540318d97008e0892031c58f1fc9011e662800b0dce194c0344003800a050466280bf010e007469680291b1601040028085001630e4279804b1b1a437c1a880a900060fcc0238649093e024c31a8d95031e0eac1918efd0b1e392a025c469000900a60528005809634141fe80051b16007469680631a7603846c8800b18723b44334867300ca354c014836302b602640c4866b1b12331416f8f8c80cb00746968d9100c634ec070800b1da219b40844005809600146824063809634142588d9307fa104c6c881651aa60fc426e801d1a5a002c1a7835b06be362c6c6844b077a122a025c04b1aa6) (ReplayFast.packedGroup 6 0x3474361816d0e5e187489b88032006202a0bec105023e0c7403c807d00ee0c240bccd4b031e347208fc0790f9e1fd43e0830f0e7e1b143bb8b430c31041603c817909861e640be81050f9e1f0439f8f2d191104160be879902f2130c03c807b023e1eac08287a8823f1fcc0bc84c30f3205f408f878700f201ec17d91bf0baa175c0f281ed0f2645043e4411f80f201ec08f879e82fb1fcc0be85e10b8e3c820bec179096205f20bcc4b502f2063e0b6905282f312d40c7879900ee01ec0d08d0b063a05e47808d0883431e341848786831f1fcc2e385df1e41062e138904a83130ff4828417d8fe600345e9417980ee01ec1738d0882871f3c8ca87ae823f1e74082c5d705f501ce78e87b7100e1f6c8ca86c30e5e400c7378800802f041408f80170af208d40dc809f02860d9c22c84751a6201ca0a1c1b9013e18143dd85cb250e29445d1839308ea17c43a7871f1a26238a08fc017020a143c08f814302f22db425f817d0e9e2614574417d9d3222cc72784870f9617c20bcc0250209050e08f8105002e00945ca411fa48a005c0828a39250e0dbc1b391971455005e00b90c50209005e082801703720b5c070874f0e9a1cc471d811f11c616a40128a18823f1bec0dc4017802e027c0dc40178b9e17b43a68e3b0e9e1cc42bc85ff0d4644b408288dd004a042c504801711c5042e34484d9226504160dc809f015a15e430288dd0f36290423c8396812b172c25785bd1901010e01183031d32010c82283451db1023e79d825880a3124422d80439d32008c0828143023d008e2e585e70046075c047926b0405008e04780430bce172c04a8051004616ea028c051232e0df41c692f9020a179c2e5802d03b601448cb838d06fa4be4082802d02161fcc02185e70b96047484c85e71bf63cc4731410b8b96179c0288043012a023c8ce8023045e4264604409580a2172c5d1822f011e44e2028c10b08be0c0c0bc8043011e172c04a825900a241ac1d1839c812b05f40bc808f00a2010c2e5906b012a0e720bec5e70b963edc1388d2a82f3042c04780430bce172c0be8151233a05e4286417d8216117c04780430bce172c2fc919c82170c0c641808f0086179c2e5811b02160154778839d005a05e684c8eda82171164232810b0236023c02185e70b9614fc26a84b3096a483c0b490991f6d023e60387f30479010e0478043246d023e021845f0562172c2f3832506060abc4f5845908be05a423284b4808705e415782b1008601fc0168321011e0df41c08fc505fd010e158817d0f4a010a0bec2af060627ac1018179855e0c0c03341758a0a0d920b8cbe70c2105ae7b88eb500d9059e85a913c82c70e7c028825880b7016c8b6416188b202b20aec5c10b41056e62f8e50829f182432386b30565052607b8452828b3c4c483414191c600048a1402f830e104401741359d1a073472f4125813e17b2086c5c5061a1f44304828703ca1b143658250815726041c74099904e04049798823101e02ac04c81010b8e02b430f8813054a393403282b50d523bfc406931702ba205486c8810820320940558607101e026440f8823000213f472281e500ca209c2e78f1921061d3c3a683670e62040420184a48203203c49188128157026440f80ab103215dc080882503f6209a080c0ab0132207c08684a5103620642bb880f08a6026440f80ab103215dc0808475104e17fc2e0875f021a206c407843f0c3a3e5474688210bc213ec41f8810821b026440f80ab103215dc9798825004a20842aa879b104d0406080861d228a4b2c338881d004e206c41385ff0156206404c881f0aee170430d8546820320940558099103e20642bb92cd104d02ae04c881f015615c441140ab904e02ac40a8099102617fc40783090fa2151403240ab901e026440f88230ae202ac03287d1102502ae04c881f104613f430087bf000247e44124099811a209c055861d0132439c2918821104615fc2ea852903ca433c0808e830c550406172880f102a260c40940998bfe02ac086861d0e6e009c0808475015a206c3bd83670132140c29088211046049422686f91c76495426184b501de286c4158818824b208c080881b0b5602ac30e85c3015a1724725838510262054531880c813302ac2ef861d0b92149404c81d7070a07f2086cd9f0155040697980ab821a02ac1aa8c07004d02ae0868825101e04943a786ab0156000440788251026086485e81e501e61bd41c740ab8ba220842818101015504962f785f10ba6027c408410d904a144455b80ad104e20643bd810d101a04560d5823c821b46944124109885a12ba080ccfb102502f638a80bc81170f2c04540ed8a162212075c13f095d035e300853c819f0eec1ae40278202244c01384e51265009e07580270de2205a013c0ed125203ac46b8027019e249c249845b0dca03cc48992dd054a2402067c02711ae03b449480eb01ee12f423d80cf098624cc86c8913035243bc82c40cf819e235a013c121004e133a067c4b501ae2402013c8d711da009c49380f70986235c4998e090c31009e01388d711da0a8c09080ed125203ac2ef92830926116c079870525ba0d641dc8913019e0d22013c8ed01d6009c249892701da24a446b82a301ee4b7448981019e3a03aa013c12101da03ac2ef88d708da1c1422d8927004e338a076d14501d7)))) (q (q (q (ReplayFast.packedGroup 6 0x376a03ac05922f6061c01c8f371a0219243258ec90cae457492680c10c9e1a040d784bf000e000c204854701fe050c20283bb010600bc26b83f30d763732009c3bb0d7603d2001c073000e00bc0c380c11a02193c34081af0c96195c8ae84bf1c7e4934328872b0d063b243248ed522f600e479b864d000603ec07f80130022039407185c300ee1eb485485ad0c8a1ca439783f503ee01d40b682390512410443e840d098a021416182bf0bb20832042ced50416021203ac1871e6e3b54363869100b23fac7208b47081a131403a830704463afc042c08502f249ec2b0853a82f3166c2e885610a7102162ae85011e3e176c724407584ce08ac18a8cdf0ace08342cd82c48007061c0608d010c9e1a040d780030106001c017864b0cae457425f8e3f249a3b2436c86490d8e45ec01c8f37064e193402c85c500ea1bdc74486f3028605b456d8179010a08ec1338b470fa248a42628314810b17141b68e4103ce02120bcc4bf046a43e4119825b04d6056e82580f59a8a376c0ad8d86810b021400980f506f10216039808501f9050e03985c50dee1bcc03a8e89018200e4120828902fa0ad411980f5054e0fdc042c36b0c51020e0398007030e0304680864f0d0206bc325865722ba12fc1f98e3f249a3b24324917b00723cdc02c81a302f20a1c120823923120a2443e8233081a2b6c0be80770f5a151c35986f300060fdc1b5808301f6156415382b4810708d407a818b004e020c6b7900b07cd020e14180831b7e34fc042818e81070a0c0418d4f02863542041c083031f066424d418b827e203a0bec0fd01fe038c2e290d700e905e60018039030e3cdc680864b1d92195c8ae924d0182193c34081af097e001c0b6859315b6061c0608d010c9e1a04325865722ba0fcc71f864900723cdc32681a302f205f42068409031e062c3ba418f831e374c9028dd6832f4d3c16690f6831f05ec87f84691ba105f6039830500b2016c5a38d7b07ce056c69e417980e645ec11a8e851a02192c32b915d07e6193c3408e3f030e0304324805902f209ac02d8233081a05f40bd818b88d235020becdd30286375a0bdc0ef032e1a1c2348c6a82f3340432786811c7e45ec11a81a301e6457c0bc8e811b0905e611a8e85042e30d40cb80ef0d0d056e16a811f827e4d3a003c02f030e0304680864f0d0238fc32486c70d2200e479b83270c9a45ec11a805902b63fac00381790b2631c40bd8e81023d05ee039805b081a11a463641798b26180430185ff1896099c5a383150456103415e81c9039e31b410f811e800f18043018691046a31dc0c58c5d0476099c618822b000e073c623415b95b600bc680864f0d0238fc8bd823502b6090411c817902fa05ec80581d31cf6325a0bdcc5118b205ec5f8417d9852307c0bd8bee82f3322c60d900b189d056e0178187018234043278681035e192c32b915d097e493401c8f3702f2056c2c98c8a82f3061c0608d010c9e1a048bd80391e6e0cac36886b90d9e1a6456d802f0c96195c71f924d0c921c2c76a832702f216942cc85ff05863afc1228fdd0146132a0bcc11f02f231c46338bf502f70b4409f819d25c505e611a921c823f30dc2c98c46805f01cc0c380c11a02193c34081af0c96195c8ae84bf249a3b24324870b00723cdc3268059082200bc39d826f02da17fc2654003830e0304680864f0d0206bc8bd80391e6e000c08f416d86561b4c186807701fd056e631815a800708d4680864b0cae49348ae84bf051205b46318c5f1ca209ac13380031d0236820b6c25b064e08d4825411f80e6061c0608d010c9e1a04325865722ba0fcc71f8649007245ec02c887d04661044206811f1bd637c46fc814386be06f208fc235010e11ac2348c7d1bde164c455810584fa3d02070c1e103be279a03eccc919b614cc670407b882e066a03cc625070901060398040807b03cc01e40778b863eca039c07900e601dc1938015000201ec80187330ea21c8407085f11a2611d41b384590ffe120408c878080f701cc03b8327002a01ec3a7811e80f71afc082407980e601dc193801500fa01e403d880b01c21d3c35f90430fb101f60398077064e005400081430e661d4407081250be2200c2e8879300fa11d403991cf13021fe423e87fe828701cc03b8327002a050c3c9807900f605b403e880301c205e43a7407d80e601dc19380150a0645045598073000201f403d86dd02f637020b6c07300ee0c9c00a81430f2605b4401817d0e9e03820bec07700f201ec0bcc6bf20861f5a0b6c0730bd20bda0a1c07d00f613fc2b7856d100615d42b987a70ab61ff208fc0e1101501de0a1807300ee05b400787c90ba6047c3aa416d80e6047c07087988287047c039816d000245040a1416d83ca01e403d8783237e1e1a0a1c5ed0ba21e4a08fc0771cde1d3c39886bf023e400c082411f8f6a46543eb410591c646543ec407780e6005403b808d0fda01cc3f790030e661d4407087f480ef1fa403b874f0d7e050a03bc073000201dc2f8877f08f23a643f2407780e6121c72785f1013e1f02039c79500e645143c6811f020a01e403d878700ee0b9c3cc904306121afc36787911d3e1de203bc07900fa01dc68b818f1a8d047e082807900fa01dc18e811f02da1f7c3de830b02f105b6082811f063a01e403e807702fa1f3418382f91a96) (ReplayFast.packedGroup 6 0x27c04d85c900ca12041d485c70b9632d42178108801f171c2e481ff0b960bbc60c91ad00e20194007894510ca237a041c09b0b92171c2e581210232020c193829703fe02240138207178630b401a91ad00de003c6438945212a11f4607872d1e6d022604180670b92026c0ff85c70b2610b41d48963235a304c616852f185d020e08c809b0b8e172c0418433015a00543564083823217242e38207256501f602a8f3480cf4284139821d00fa027c033407d813617242e391ad05aa3062033c2d5190d018e260814880c30a9406b404f8b9e02c2017c47d005d011e42880170d6d00fe0ff8062805b49640b1400b81a23c74005401f815a1d5a005c02d00160a1c30e808d26ce3b3c52f80b72376178482b80d91d1a26e423a849d09260c4400f82d5008e3f7c08d806709f240747e582d1007e1aec12d83951436079483d804f0132009c2b180bd02ee06147b5815701da01844b08489035a242a030cd9900fa020c3ad805900c21c4c042407d84aa01f2033c02d0c3a02dc2f08e8d137217244f340478b920382005c61d0de2002c3a381348017187439b802d0de2007c30e8fe30b2e10642be808d224e17cc06f90d900ce10c407180b30112039429485231ffa13e458380b50016071c02384b502ae03b60568099004e158c05e8f6b0efa03b40d488dd120e09944a940ed91aa23fc48f80f7065d039605985c9072a046c05a901d0d0d038e01689b90b92439c8a08503072a07f40da80ec80cf00b403390e72282124c75740e18a0606d42a840df8de2449c78e82e880cf18742cb8419011a3f142c6401f803e3ac4573895115b900b630e807900ce16d42fb802d05ce02da016c0670b6a01e430e85f705d20c0c04687a10059019e37892f30ab6148c30e80790b921cdc6cf8e7d219e0ba408e8686805b046c2828aad03f200b4033852881a311946cf40cd828a2372061c5d5018503062ad8114816f18743a4861d05d2433a029ce6b0b561b2201fd04b0b2d00be241894280230044217809f005e00442f88475007d00be09285d1013e3c64008808d173610cc09285d1013e17c478c8b4f226a11f43028b85004627a2008c5e9005e00440178053024a174404f85f11e3203045ca8487016d030601785e90b0a08f205bc8b3169e2014253402f80a6008c04f85f1024a174478c80b70906030401789e9002e2e6a060c92b002e26f205bcb91002e2772017c3b3005e04743d2849a80a7027c2f88f190232014a039c42b140500160398004816301cc16d40a580e602c2051c0730c6d02860398f4e813b01cc7b2408780e618b2042c0730ccd01fe039865e80b701cc77a403980e61992017c215076900ae0f6842480430a8c8404011877608f2006c00d04760904624400d982a08e460b400ba0f6172c53640098106164c004846b081a10240108469046a00ac723800d005e02dc2068409004211a401582351c8e0034017800b0aa20042005c40d098610240108469046a00ac723800d1a0e0a1404e84b5023e0af402d80391b4637540058dce80b734946868d1f006e0f347ce4039881a102401090ff07e611a411a8e47050a027401882391b7600e46d9402f97aa315411c8c6a805708d46e3802b201600343cb8d6a8057371c11a8dab115608dc02d8d6a804311a46e8802b0042037c07880ef1a9a11ac65182350b763a146db82391a4203447a38f671c16380c7e08e1b0cee19347f9402b88d2374401584691ba2328c11a846b005e36dc11c82371a4235c403f804f1d4100be235846919460412015c02b08d208d4235802f03ba36da017c01f194608d411c82371a4235c47a381751f3d002620480091be232b46eb802f1a5201fc06880851ece34d470391891ac204dc0c8817302ca13d430883430199021611a802f1a523d1c0428d77046e391c6df4085826203a422c907a805f08d412082391aee402c6df401383224852004c0a1002632d46378c810b6208d4006828517b20904004900b184d004e2068409002602140179204810b08d400685431d9604149428d028107104420684c30812020c142808506be11a470a8087079a38c2042c085046a130c208840d0812020c0068d271b7a08ec208840d1aea0a147088e27079a021c8e98200810f10141f8842d004d0216208840d010a08d40438e2101c208c2043c23508e23c82041c0831c51021665b84691955020e23480a480eb0f34013405b809e0622001c123000500260438d03047236d422c8ff30c9219cc02d8d2f01d2002202dcc57221634fc0cb8121026e000c6aa40399fa23fca017c42d20a9004e11a8e171ba6004c6918241047235cc8058db8802708d4006400b879a002a008c9e701e202d434340078a5600042af4003818200e40c3917b1a02192c32786571d921a048ae924d035e12fc0038003002610242a380ff02fa171411d8010802701cc00183bb0106001c0178187018234043278681035e135c325865722ba12fc1f98e3f249a3b248bd80391e6e0c9c32482350e76096c144816d15b6016c0ad8dcd0d7610546fe83c71bdd00460038d010c96195c92681870182193c34081af22ba12fc8bd80391e6e1d7c00183bb010600bc26b83f31c7e3b243248ed50d8e016420280a3081a1314204854715b603f407f92af002203940a1816d062a01d4009820d107e13e435d8d4502f6)) (q (ReplayFast.packedGroup 6 0x3480688c51186233423c8c6e806300cc0188035179205a45f1402d80060014003846507c1006629881028027003c30585968013001421a8003082e003c305819f15d649d2003c46d000500160028013001210bc0034005800a009c00c800880270014001802700120f140094019879e0152009c0910b96171c2de846d17d204c463e4009800a033c0488bab02622eda002c005177e00240138071002617242e584010731004e2e585c907320fcc00280f91752003c5da860f175e096401d825f04ba2ec47408bb2800b000c2368004801311840014005800a001e01385c90b960e6402f4005804e017c1f98003001e17242e385cb000a329463584e9080212bc5ea8121049a08d412082051845001601383c7196a1194001c5af000a11cc002800700ba000c21780270b92172c1cc8008800701740038027000a000c004c09b0111000e00980050012001c02e800f0b92183c2e5839908020d641f98019052a496401680e7016a2f645f5803b0006096c4148c0a80270014003802700ba003c63783cf18e9001600380050b92183c2e385cb017e004c1cc8401085e052c0bf4013800e0174234805f004d00260038027000a01742e485c70b960024659846901d602146534009800e009c02e83cf1971001e002805d001e182c21a800707b2165c0048c73193a32e40638ff30ca21a9c0078c73006e324c1308761052230341938bfc8013003c305859707b20f5423a8435077600dc0048c6918d631941a8840d031a0e9c36f8ef30cea016406280bd17fe004c0b7816518922f945f982f502b101660c68059001e2d1c04e8c4905aa0762004c059018e0024206805b193e32547dc818d04c2019202dc40d00b632347dc8f691fe5016e20680c7031a09840524009818e016464c8ca9191e3fcc0c682610c9a35fc004805a800f16bc239800f0c16165c1e88433086a001402e8037000e31cc64e8cb91926031c1308ff30ca21a9c1488761064e303409b906e806f0b4411f8f66800f017400284350866003c305859700d60f442148007191a31946018c95018e3fcc09b81910f4a19440e384470d4e0c9c12d8290800f017400284350866003c305859700d60eec0c6807d006e001c63780c704c2403400480a0800f003c3058597086610d4002805d0c1e171c2e58007181e31d409b819100260b2c0e38e9d18b606ec19381e30ec6310a003c05d006e003c3058597085a10cc21a83bb000a171c2e587a5000e2ffc09b801303c60b2c05b8c49186a06ec0b780bd1f39001e01b818d018e09847f980a10ca21cac003808b0122032a045c5c90b8e172c1658279098a1ad42b0407d87a2003c2e385cb18d2326c60287a5026e064400981e3038e0b2c6298c3b064e06ec3b1406b87a20eec00780c500fa31a464d87a502523d9c0358c8d21e2194203ec00f083e31bc65a87a51fe63d9c32890f11921001602e800f0c16318464280b3180201f421a8005190202c41e88c7b0b2e022c3d286511ece1a9c3b08c78816316bc2394005886a003c63080590c160f542cb8c7d0f4a10347b3800518f101f60598c01190a01742e485cb004e01f4058842f073231ec1e0846918f902c60138187001e318406380590b92183c30585c70b9602540998469022e1e940b88c7d078231ec1cc83fb07e602c449d8c7f22ba096c847865480fb009c059805d0b92182c2e385cb190213dc1e583c5012a31ec63e807d02a902ce02e80b317fa32040688027078a0f3c02a8c7c81a32ff40c880db0866071c09681f48167003c71a80d1001e183c30585cb1d3a02cc2cb40d18c1e182c068813903e605c2042c3c1085e0e6464e405d9782003c5da860b0b8e172c06a80cf177e11a45de805d081a035c25783bb086a10a41ec859717862eec3d28fb91ece1b9c5dc8261031a02140648bad17fa064459588810502000405d8bb081af17242e58433085e009c1cc807180e22f0a067c00f176a183c2e385cb01222eac07492d920f62ea412c8baf048204440678433004d03565db813f02624b6a04ec00f031a027402d8261186903460078131025a38d2065c131026e2f82006c00f001a2f3c5e48237179902fe2e385cb09e6399a05ac0270b9600bc4dd40558c1e182c013809b016a0154048815e817b003c06380bf179d02ee2988962816f003c5f28127013102d62e485cb07a23cd202bc057001e172430785cb03fe07ac7fa83a10802023a059c00f0c1e182c1a640b198f610045e8405f80be01c4065409b879e0f2c64f408999360f3465a407180e245945de4071877e0f1c5dd406d9ee201b2034c09f05dd01963738084801f026c034829f0f4a0a5c2d8800f15da019405d406980d2026c27185c705d617240ff8c19242201c4985806f061631e2034c5af0b66171c034827504e637ea034c09b2095019e2e485cb05a6005c386400f8f4a003c06a8f7325c201a400780670b5e16cc2e3818108e6105c7df8e871bf60bac0fa4083a35a2f8a034c09b00cb183c2e38117023a0bbc699400f80ce020c00785c7013617240ff819305e646b406e85af0b6641e41708014801f171c04185c9013607fc14b860f0b96003c0328099235a2ebc60c909517f2048c094811d17c6309c0348e9d184224ec24d868a80cb026c041800f0b9207fc04f8c2d0136020c00785cb00ca497c46d40658106) (ReplayFast.packedGroup 6 0x237c00688e7000a135c0e190270ea21bf405685bf0c7629dc46c400d91ce001426b80ad0ab622dc04b88e2800b00b40018005002a237c006891b000600443a786bf12b6005c1818909118e0a94111932112bd005e001895b0c0200443a885bf085e24e42b9863b09821da44a2400d8006005446f8005005a027c18081c5003e257c463895b001a242200ac08d000b00b4008874f0d56000c46e894f002a246401288c5002e241c06682a503ca00140568957012e001a00bc003129e00b4008874f0d56005a012c003129e00b4008874f0d56156c00bc38f03ca033200ac003129e01e44a989570006253c01688dd00221d3c35588c5120e3c4c04b81e5015a00141c740038006010c00a40038372009400b850f0976005c014802500221d3c38f809f1a26005418180031286009c008874f111e2d62014c015002e0c0c0018025004e00bc008874f0e3e027c87987d51279009621980ad013e005c012879b129a0d2c4a040258ae215dc49e8017805206e4008874f0e62009430384fd002a005c04f8e4503ca1c7c4c78d128053005c0dc80110e9e1afc35580290029009600b81b900221d3c35f86ab002a0094014c03d121900960dc801104961d3a00bc1b900221d3c398871f013e005447181410ae213f419a40158032143c02586ab0372027c008874d004a005c01480150ae20b744f6899f054a001c7894015802e009437e804b0b7e1c74056801512da266438b842f132d0056012804b0b7e1bf438e80ad009606e404f80110e9a009400b80290dfa1c7c219842f004e00542118d13009900a637e85bf0e6a26d44c9896f1362245c38e85cf00c1005e00b804b0372027c28c842f002900960148025085e005a012c029085e00940dc80110e9a38ec04f804b0a1e00e44b6896f12fe0b7402c810b11b900e601c850f0ae219742b589ed0f46013c4cf40398dfa1cc438f85bf00b61c741b3845908be11d407990c31346267c2d4899c8053009437e81b900221d3471d809f00961aac38f850f1386017402d836708be03cc01c8029008e1b3402b403980961c7c0dc809f004a143c4e1805d00b616fc37e871d0072015400a89cb132e271c0e589c480bb06e404f804b002e146400a405b9a262792023c50f002e011c4838213132d015e00b85bf12fe0c4c46e810b0e390136355850f0b7e0a9478980070a2601343a0802513d10136289804d0e3900e60258039134d012e3a78011037100e600a85b7005a027c302885113261c5c48b80250e8226ba014c1b9002e26ac00888510152269a00ac057002a3a64012880f009600a44b78a1100722862025ca3912fe294401cc055250d00a601484330b9e009c1b7804a805325cc3d88a0114660c2490585551e1e4a1c677914f063e07bc0f481a5034e10cc208857f0b02009c003807f06d20ab4043401580ae236401c85cf002a245c1b9804a802b17fc01486d10da61d4403b8011002a27ca01cca4106e6130400082c6805306e404f80290f3613044ba4029813e00443cd874f0e9a130438f8e3b00e61ecc8998f2f005233bc208828b0512061c2198039004e1c4467c930f0b0501662df871d0f36456a02bc5770af210bc4b9405586ce0dbc85c8026802b0af41938014809b272c26089d28077189401d4035806a49ca01ecf130d9a079401e4003800640d2024c00322e900ee0018e4c806f000c8bf403580063bc2019c0030b7500c6001926b1f3d00b600c8014803f000c7394019800644a2009c43d01ee007a007c3090219003678c874f0d7e47543f582fc80130dc401340078eb21b4c3a786bf130e3cbc0879320800b00040558ea70de9000e00980030c1e001400385c903fe01247fa800f1e0a023a003c00900060f7c0068007000a000c00785c90c1e171c2e5802d0066309c00c894b11ca46b407b825101320764167814d05c600c4490403381220032016c00907ae000a00ccc41196a16c42d785c7194a154405d400d8006183c2e5802d02d6003c307800d04b2001c2e485c7010500360168f710005001e0018007001200341ef8cb4801b00140018019029a171c0344009800a000c26f8018800f001c00280030032053402684750011001e002800300323de40a680d30afa003c30784c3032a360c1288007164613bc0334007801e183c002800300323de406981951b0609440a685cb000e00cc730800c806720f424089d2800f00cc0018019000e3ad45f54007800a000c00380188067001400180191ef2034c0ca8d830986053401a8033000f13ac1ef8006806b15f40488b228067003c30782510b9602446378c2718ae08dc41e89d301ee25fa018c00f192231bc1948c0a805b000c09d8004803300142e580030c1e01b409d80028013000c2d78ec6800f000c2e385cb02a612ba002c003000a0f7c0038003025e07d2003c0030b9607d40749048800b321c00285c7012a009c001800718fa0f0c0044007800a171c04a80270006001c63d83c9001304f46404007800617242e590ae800b17242e385cb086610bc0138c87073231ec00084e68007001c0028003085a12e42328316800f001c04080050006003c3058597086a09f403d4007800e16c42d780090aa2171c0168bbd176200645e1402d805a02040018005086a01ec12d842d0cc60f6421983bb001e172430785c70b96015c12b80311e8e))) (q (q (ReplayFast.packedGroup 6 0x243444380010955018e2bf803680c3181c221844102ce0ada02fc011005202b202bc011001a002401f4051857a0114028401b8afa01142cb40198032006a028c0570035012e025801a809f01440264013801617fc0ae80ad010e1c743678013065a0ec44c3844f11a500b6016804c802700e401f804f00250086010804c805715e401540198032073202ec0190e0500063f9800080b712a400040598de2000202bc0190c5501563a4800080a300645fe404f80324842026cf950001012e173800080933a3400040478bba0002022c61d0001010e00c878a807f006448b403d80322c0a01dc01910e900e600c88d4806f006448f403580322472019c019117900c600c882c805f006447f402588ea17d4000402380320ba400d40218942000200dd1270001002e01080010036255c25e800b2596257c0498009004a10943f9806e803710cc007895f085e239c00d894d1d32008c04c401b8002006c04c84cd0959006e007895f085e006c4a0402d8932000200dc01b11cd00a68a28000804b15c44b440239282006c010c0111299006e044857700c5005e000800b1289003e0058000801b4b2c000c01100320002003c2a90145000600d8001005a003405680070fa207942648080801b00b40038017000202b4038830300fe0432000c00d0036003c00380210d6600b404680010c0601dc02480370049008602b8017005a001c04680010c06135c3668f1301ee07b401180490041008e15286d30d8a261c7978743264203240c1825d051e468c0d7402180ee0092007c00f002d007e21780ac801f003400d8007003e0c0c01080ad0046003c1b38373000214a43b280390181008e2ad842d0141003e038804b001e011a010c08d000210cc004401f800e007c0108001001210cc0114025885e0192011c007015a021a010c08d00b1007e25e8367003e1f44016401f83ca14a40404007803e01b400f800700f615cc03580c0803f007c0008571000d007e00f8389036e148a00fc08f0046008400f855b01160132011c55b0116013a010c55b0116011200fc38905ee001c294808303ca030a00ec0ad00234bcc0088495004a007401782070bc6008c02190c505e20c740398031005100469798023004a001c00080110086007c22d845901e60d9c010801a805f010c01281ff1d324bcc01182ef005e0094979803b007d00be01192f305e20094039831d013635a2014c0811ad10096053801da5e6008c7dd805109220094306838b17b640bc1298d3902c203cc27c81e5010601b4038803d00390096012802306fd0096979808300a202049798051000213ec2488023232e116c1b380f3000e48f400ec00700b60094017805d010a0072011c0230016008c014838b047900a601191970121008e01184931d45008e01980f30046001c014846306ce00d2014c001006603cc014800709fa008c03c8fbb00323a6404c801b00be01540f69225247a1ac403a80950c8604aa02fca2700ab0154027804523160132014c033004603cc014919706ce001c01ac001010248f400d402980323a6401985e7004602040ff82f3183600a4231807f006a0b646b440298002006c00f802901720162019c07d25da117c1b390450066000446e8907006f07b40524033a5da000403e857908be0d9c97c9045036233cc04c85e700c2407c0a890c5006e02bc0f6928f05761b4401984f90a3a1c9c3598f1300ce06a403f832c806f0d9c00085e700d200bc02e928f00be06a44c386cf00661c7c27c8517040e046c01b406180e200042bc8a4b015200bc03084bf232218fc37984c321fa0fda054c071000207b497484bf008e02961528e33000d01f69768023004a0114152845f06ce0004003807d1c6500f62e2803d1fb102860048000813f17040a7409d91ee001447a409b80860202013c3a5004d025e23f8026812b0f24013409388ee009a048c00b0479023e00385750ae615c401280610ab60002045c575000d02261b78026810f2374483837b0fa100f615282a300790006000895c807f000401f40858002024a041c00112c5020600091ac80ff0004083407d800249f203dc00116dd01e600089e080e700040a3407180022e82036c001253d01ae00087fa80d300043dc406780022ac2032c001139101860008a3680bf000450e405d8002282a02dc00113f10166000895480af00044b540558002276a027c0011365013600089ee809700045b9404780022b32022c001134100f60008a60807300043ee402f8002295a016c001121d00a6000893e804b00044be401f8002233200dc00111c9005e00089208023000447d400d8002252a003c00112cd00162ab802680072b8c2ba899a8003001426b8003001a00044848011015a25144af8479239a03cc0038045118e1dcc00ac0191235001e00080030022257c0068909000a251423c868503ca135c05692cd204e0a9449c81d10ae6001c48d4011800600044af80030002242400285e91d32040444890c51235000621d85e9047a0e3c0f2800509ae0044056800d00022adc23c89050fa228d4089878f194100061c781e500221bf400284d7015a003400085f10e9e1aac78989031222173c35185731219004600a838f03ca00342f4802d00221d3c3558f130f12006a00ac5e90722006a006c5e9001a00543c2801a802b000c46f400d8006) (ReplayFast.packedGroup 4 0x169c2dc851c803f0014485401b800a2562008c011260900660088946802f00444a240158022230a003c045000e00540098017008e013c0248475006e010c01782a5003203cc020905f00650066008803f00ae00a40568454802f001401a4007801a00a40088015007e00240038011008a02b401f8013007a15c402a81490075001e0008011002a15dc01f80ad00121bf402c8011007e004c0a48030800b00040058011000a004c2e285d50036001c0078015118e005c47a8067223a467c1218707015a13042178938802f003c025809901ee005c30b87710d561b344844017801e00541848908800f004400b8005802200140058013000e00049824007802200fc00d85d513062412002c0110026007c04c8019004603dc01280070c0e02b402d8005001244f43928701007216ac22840078026007c04c800b00a2003407b801b0baa13ec0028009012e448437f86f90e461ca471d851b0a6a14dc0f8802708aa001c30b401f801617fc028850f0a56012c006809d0012123c477801f17f623e200fc011003d00e6004845100c21152009c029002200e400788df11ba016404c81a9000222dc2bc801280cf092400a4031806207b404f405380a6168c2d28d4880430084011406580222412031c0111291006e2bf806311c6003c4ad801b050e)) (q (ReplayFast.packedGroup 2 0x39b402e4011805a0012004c00100160024002804d08ea004c008805f0055004602f8005009a11d400580090026008402588bb054a115407b80988017002c00b80070026018c032800100224c5c00a4005800a006402c8099003600240098005012e03dc000801f054a1b3422a86af0d62181c391870108a2) (ReplayFast.packedGroup 1 0x6800f0026001c002800b009a11d400480010022016400e809901ee014c2108003054a0c2459283e925ba))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27853 : (runProg 6 (evenMask 217) (s27853,get4 s27853 0) p27853).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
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
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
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
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3043 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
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
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4137 := (m.poolC true [19, 31] [2] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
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
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [15] [57, 60] 1 0 (by decide))
  have Z5915 := (m.poolC false [27] [57, 60] 1 0 (by decide))
  have Z5923 := (m.poolC false [33] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6239 := (m.poolC false [12, 17] [60] 0 0 (by decide))
  have Z6247 := (m.poolC false [12, 20] [60] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6251 := (m.poolC false [12, 23] [60] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 30] [60] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 43] [60] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6399 := (m.poolC false [17, 54] [60] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6407 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6447 := (m.poolC false [18, 54] [60] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6451 := (m.poolC false [20, 23] [60] 0 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6455 := (m.poolC false [20, 27] [60] 0 0 (by decide))
  have Z6459 := (m.poolC false [20, 30] [60] 0 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6479 := (m.poolC false [20, 43] [60] 0 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6491 := (m.poolC false [20, 54] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6499 := (m.poolC false [23, 30] [60] 0 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6507 := (m.poolC false [23, 34] [60] 0 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6531 := (m.poolC false [23, 54] [60] 0 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6567 := (m.poolC false [27, 54] [60] 0 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6599 := (m.poolC false [30, 54] [60] 0 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h30 h64 h75 h78 h84 h90 h93 h104 h107 h109 h116 h117 h118 h120 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u11 := (R u75 Z493 75)
  have u14 := (R u78 Z652 78)
  have u40 := (R u104 Z2030 104)
  have u43 := (R u107 Z2189 107)
  have u45 := (R u109 Z2295 109)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have u105 := (R u121 (R u109 (R u107 Z2121 107) 109) 121)
  have u110 := (R u126 (R u109 (R u78 Z2384 78) 109) 126)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s27853 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4687,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z913 u84 84),(R (R Z5329 u90 90) u93 93),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u104 Z1963 104),(R Z6310 u28 28),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z7774 u116 116),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4838,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1174 71),(R Z5460 u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2258,(R Z6554 u28 28),Z2258,Z2258⟩,Z3472⟩,⟨⟨(R u78 Z467 78),(R (R (R Z5103 u20 20) u84 84) u93 93),(R u78 Z467 78),(R u78 Z467 78)⟩,⟨(R u126 (R u78 Z1542 78) 126),Z5602,(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨Z2530,Z6920,Z2530,Z2530⟩,Z3713⟩,⟨⟨Z705,(R Z5208 u93 93),Z705,Z705⟩,⟨Z1743,Z5777,Z1743,Z1743⟩,⟨Z2843,(R Z7578 u28 28),Z2843,Z2843⟩,(R Z4047 u127 127)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4763 u20 20) u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1023,(R Z5353 u90 90),Z1023,Z1023⟩,⟨(R u71 Z2021 71),Z6370,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 Z3303 126),Z7829,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u7 Z315 7),Z4866,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1229 u84 84),(R (R Z5505 u117 117) u127 127),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u107 Z2278 107),Z6626,(R u107 Z2278 107),(R u107 Z2278 107)⟩,Z3546⟩,⟨⟨Z546,(R (R Z5125 u20 20) u84 84),Z546,Z546⟩,⟨(R (R Z1603 u93 93) u127 127),Z5645,(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨Z2596,Z7016,Z2596,Z2596⟩,Z3778⟩,⟨⟨(R u71 Z751 71),(R Z5233 u93 93),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1763,(R (R Z5871 u117 117) u127 127),Z1763,Z1763⟩,⟨(R u57 Z2942 57),(R Z7633 u28 28),(R u57 Z2942 57),(R u57 Z2942 57)⟩,(R Z4200 u93 93)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4787 u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1088,(R (R Z5381 u90 90) u127 127),Z1088,Z1088⟩,⟨Z2141,Z6434,Z2141,Z2141⟩,Z3333⟩,⟨⟨(R u7 Z336 7),(R (R Z5062 u20 20) u84 84),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1363 u28 28),(R (R Z5531 u93 93) u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u62 Z2365 62),Z6786,(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3593⟩,⟨⟨Z583,(R (R (R Z5147 u20 20) u84 84) u127 127),Z583,Z583⟩,⟨Z1649,Z5687,Z1649,Z1649⟩,⟨Z2655,Z7346,Z2655,Z2655⟩,Z3830⟩,⟨⟨(R u78 Z797 78),Z5261,(R u78 Z797 78),(R u78 Z797 78)⟩,⟨Z1822,Z6018,Z1822,Z1822⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7676 u116 116),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,Z4319⟩⟩,⟨⟨⟨Z159,(R Z4812 u127 127),Z159,Z159⟩,⟨(R u7 Z1137 7),(R Z5429 u93 93),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u107 Z2220 107),(R Z6494 u28 28),(R u107 Z2220 107),(R u107 Z2220 107)⟩,Z3385⟩,⟨⟨(R u1 Z392 1),(R (R (R Z5083 u20 20) u84 84) u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1389,(R (R Z5571 u93 93) u127 127),Z1389,Z1389⟩,⟨(R (R Z2475 u40 40) u64 64),(R Z6883 u116 116),(R (R Z2475 u40 40) u64 64),(R (R Z2475 u40 40) u64 64)⟩,Z3645⟩,⟨⟨(R u109 (R u78 Z632 78) 109),(R (R (R Z5183 u20 20) u84 84) u117 117),(R u109 (R u78 Z632 78) 109),(R u109 (R u78 Z632 78) 109)⟩,⟨(R u65 Z1701 65),(R Z5734 u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2692 u20 20) u56 56),Z7475,(R (R Z2692 u20 20) u56 56),(R (R Z2692 u20 20) u56 56)⟩,Z3874⟩,⟨⟨(R u65 Z856 65),Z5301,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1868 u116 116),Z6110,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u121 Z3048 121),(R (R Z7739 u28 28) u116 116),(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R (R Z4420 u93 93) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4716 u117 117),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z917,(R (R Z5335 u90 90) u93 93),Z917,Z917⟩,⟨(R u7 Z1992 7),Z6326,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R Z7792 u116 116),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R Z268 u14 14),(R Z4845 u117 117),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1184,(R Z5469 u117 117),Z1184,Z1184⟩,⟨Z2262,(R Z6566 u28 28),Z2262,Z2262⟩,Z3501⟩,⟨⟨Z481,(R (R (R Z5109 u20 20) u84 84) u93 93),Z481,Z481⟩,⟨Z1557,Z5610,Z1557,Z1557⟩,⟨(R u121 Z2547 121),(R Z6972 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3729⟩,⟨⟨(R u7 Z719 7),Z5212,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1750,(R (R Z5785 u117 117) u127 127),Z1750,Z1750⟩,⟨(R u120 Z2857 120),(R Z7588 u28 28),(R u120 Z2857 120),(R u120 Z2857 120)⟩,(R (R (R Z4136 u20 20) u84 84) u93 93)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4768 u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1047,(R Z5361 u90 90),Z1047,Z1047⟩,⟨(R u120 (R u104 Z2062 104) 120),Z6387,(R u120 (R u104 Z2062 104) 120),(R u120 (R u104 Z2062 104) 120)⟩,⟨Z3317,Z7837,Z3317,Z3317⟩⟩,⟨⟨(R u71 Z320 71),(R Z4885 u117 117),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u57 Z1245 57),(R Z5514 u93 93),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2285,(R Z6646 u116 116),Z2285,Z2285⟩,Z3563⟩,⟨⟨Z564,(R (R Z5131 u20 20) u84 84),Z564,Z564⟩,⟨Z1614,(R Z5652 u127 127),Z1614,Z1614⟩,⟨(R (R Z2612 u116 116) u118 118),Z7023,(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩,Z3789⟩,⟨⟨Z777,Z5237,Z777,Z777⟩,⟨Z1788,Z5954,Z1788,Z1788⟩,⟨(R u57 Z2946 57),(R Z7644 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4255 u90 90)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4794 u90 90),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1103,(R (R Z5402 u90 90) u127 127),Z1103,Z1103⟩,⟨Z2149,Z6450,Z2149,Z2149⟩,Z3351⟩,⟨⟨(R u7 Z342 7),(R (R Z5068 u20 20) u84 84),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1368,(R Z5537 u93 93),Z1368,Z1368⟩,⟨(R Z2426 u43 43),(R Z6816 u116 116),(R Z2426 u43 43),(R Z2426 u43 43)⟩,Z3610⟩,⟨⟨Z587,(R (R (R Z5153 u20 20) u84 84) u117 117),Z587,Z587⟩,⟨Z1655,Z5696,Z1655,Z1655⟩,⟨Z2659,(R Z7358 u28 28),Z2659,Z2659⟩,Z3850⟩,⟨⟨Z811,Z5266,Z811,Z811⟩,⟨Z1832,Z6046,Z1832,Z1832⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7693 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,Z4347⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4816 u93 93),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u7 Z1145 7),Z5438,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u107 (R u75 Z2224 75) 107),Z6502,(R u107 (R u75 Z2224 75) 107),(R u107 (R u75 Z2224 75) 107)⟩,Z3412⟩,⟨⟨(R u75 (R u65 Z415 65) 75),(R (R (R Z5088 u20 20) u84 84) u93 93),(R u75 (R u65 Z415 65) 75),(R u75 (R u65 Z415 65) 75)⟩,⟨(R (R Z1441 u84 84) u90 90),(R (R Z5580 u93 93) u127 127),(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨(R u104 Z2485 104),Z6888,(R u104 Z2485 104),(R u104 Z2485 104)⟩,Z3661⟩,⟨⟨(R u78 Z683 78),(R (R (R (R Z5189 u20 20) u84 84) u117 117) u127 127),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1715,Z5741,Z1715,Z1715⟩,⟨Z2741,(R Z7522 u28 28),Z2741,Z2741⟩,Z3878⟩,⟨⟨Z871,(R Z5306 u127 127),Z871,Z871⟩,⟨(R Z1897 u45 45),Z6142,(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨Z3071,(R Z7747 u28 28),Z3071,Z3071⟩,Z4443⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4753 u20 20) u84 84),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z943,(R Z5341 u90 90),Z943,Z943⟩,⟨(R u7 Z1997 7),Z6346,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 (R (R (R Z3210 u110 110) u118 118) u125 125) 126),Z7802,(R u126 (R (R (R Z3210 u110 110) u118 118) u125 125) 126),(R u126 (R (R (R Z3210 u110 110) u118 118) u125 125) 126)⟩⟩,⟨⟨(R u78 Z290 78),Z4852,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R (R Z1207 u20 20) u56 56),Z5489,(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R u107 Z2270 107),Z6586,(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3517⟩,⟨⟨(R u75 Z522 75),(R (R (R (R Z5114 u20 20) u84 84) u93 93) u127 127),(R u75 Z522 75),(R u75 Z522 75)⟩,⟨Z1569,(R Z5616 u127 127),Z1569,Z1569⟩,⟨Z2570,Z6988,Z2570,Z2570⟩,Z3756⟩,⟨⟨(R u75 (R u71 Z736 71) 75),(R Z5221 u127 127),(R u75 (R u71 Z736 71) 75),(R u75 (R u71 Z736 71) 75)⟩,⟨Z1755,(R Z5842 u127 127),Z1755,Z1755⟩,⟨(R u120 Z2913 120),(R Z7593 u28 28),(R u120 Z2913 120),(R u120 Z2913 120)⟩,(R (R Z4163 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4774,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z5367 u90 90),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u120 (R u104 Z2072 104) 120),Z6399,(R u120 (R u104 Z2072 104) 120),(R u120 (R u104 Z2072 104) 120)⟩,⟨Z3322,(R Z7851 u116 116),Z3322,Z3322⟩⟩,⟨⟨(R u71 Z325 71),Z4896,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u121 Z1277 121),(R Z5519 u93 93),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u109 Z2336 109),Z6670,(R u109 Z2336 109),(R u109 Z2336 109)⟩,Z3569⟩,⟨⟨(R u75 Z575 75),(R (R Z5136 u20 20) u84 84),(R u75 Z575 75),(R u75 Z575 75)⟩,⟨Z1633,(R Z5659 u117 117),Z1633,Z1633⟩,⟨Z2623,Z7124,Z2623,Z2623⟩,Z3803⟩,⟨⟨Z783,(R Z5243 u117 117),Z783,Z783⟩,⟨Z1794,Z5978,Z1794,Z1794⟩,⟨(R u121 Z2951 121),Z7656,(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R Z4269 u90 90)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4799 u93 93),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1124 u118 118),(R (R Z5411 u90 90) u127 127),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z2160,Z6459,Z2160,Z2160⟩,Z3357⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R (R (R Z5073 u20 20) u84 84) u90 90),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R u75 Z1373 75),(R Z5545 u93 93),(R u75 Z1373 75),(R u75 Z1373 75)⟩,⟨(R u107 Z2434 107),Z6848,(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3616⟩,⟨⟨Z591,(R (R Z5173 u20 20) u84 84),Z591,Z591⟩,⟨(R u1 Z1663 1),(R Z5703 u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2663 u116 116),Z7384,(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3860⟩,⟨⟨(R u65 Z840 65),Z5275,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u104 Z1845 104),(R Z6062 u28 28),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u57 Z3020 57),Z7712,(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R Z4372 u93 93)⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),(R (R Z4825 u93 93) u127 127),(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨(R u71 Z1158 71),Z5447,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u107 (R u75 Z2235 75) 107),Z6519,(R u107 (R u75 Z2235 75) 107),(R u107 (R u75 Z2235 75) 107)⟩,Z3437⟩,⟨⟨(R u75 (R u65 Z427 65) 75),(R (R Z5092 u20 20) u84 84),(R u75 (R u65 Z427 65) 75),(R u75 (R u65 Z427 65) 75)⟩,⟨(R Z1445 u84 84),Z5588,(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R u104 Z2497 104),Z6892,(R u104 Z2497 104),(R u104 Z2497 104)⟩,Z3674⟩,⟨⟨(R u78 Z690 78),(R Z5196 u90 90),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1726,(R (R Z5749 u117 117) u127 127),Z1726,Z1726⟩,⟨(R u62 Z2777 62),Z7546,(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3882⟩,⟨⟨Z884,(R Z5315 u90 90),Z884,Z884⟩,⟨(R Z1920 u117 117),Z6247,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z7755 u28 28),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩,(R Z4456 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4757 u20 20) u84 84),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z966 u67 67) u84 84),(R Z5347 u90 90),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨(R u104 (R u71 Z2013 71) 104),(R Z6362 u28 28),(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R Z3234 u64 64),Z7820,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u7 Z304 7),Z4861,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1222,(R Z5495 u117 117),Z1222,Z1222⟩,⟨(R u107 Z2274 107),Z6602,(R u107 Z2274 107),(R u107 Z2274 107)⟩,Z3528⟩,⟨⟨(R u107 (R u75 Z529 75) 107),(R (R Z5120 u20 20) u84 84),(R u107 (R u75 Z529 75) 107),(R u107 (R u75 Z529 75) 107)⟩,⟨Z1585,Z5636,Z1585,Z1585⟩,⟨Z2582,(R Z6997 u28 28),Z2582,Z2582⟩,Z3762⟩,⟨⟨(R u71 Z745 71),(R Z5225 u93 93),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1759,(R Z5852 u127 127),Z1759,Z1759⟩,⟨(R u57 Z2938 57),Z7615,(R u57 Z2938 57),(R u57 Z2938 57)⟩,(R (R (R Z4187 u20 20) u84 84) u127 127)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4780 u117 117),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1079,(R (R Z5372 u90 90) u127 127),Z1079,Z1079⟩,⟨(R u104 Z2078 104),(R Z6410 u28 28),(R u104 Z2078 104),(R u104 Z2078 104)⟩,Z3326⟩,⟨⟨(R u71 Z332 71),(R (R Z5058 u20 20) u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1312 u28 28),(R Z5525 u93 93),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R (R (R u109 (R Z2346 u105 105) 109) u110 110) u125 125),(R Z6702 u116 116),(R (R (R u109 (R Z2346 u105 105) 109) u110 110) u125 125),(R (R (R u109 (R Z2346 u105 105) 109) u110 110) u125 125)⟩,Z3575⟩,⟨⟨(R u75 Z579 75),(R (R Z5142 u20 20) u84 84),(R u75 Z579 75),(R u75 Z579 75)⟩,⟨Z1639,Z5666,Z1639,Z1639⟩,⟨Z2636,Z7303,Z2636,Z2636⟩,Z3821⟩,⟨⟨Z790,Z5252,Z790,Z790⟩,⟨(R Z1814 u67 67),Z5994,(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨(R u121 Z2962 121),Z7669,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4308 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4806,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1128 u118 118),(R Z5419 u93 93),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R (R Z2183 u105 105) u110 110),Z6479,(R (R Z2183 u105 105) u110 110),(R (R Z2183 u105 105) u110 110)⟩,Z3375⟩,⟨⟨(R u71 Z368 71),(R (R (R Z5077 u20 20) u84 84) u90 90),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u75 Z1379 75),(R Z5566 u93 93),(R u75 Z1379 75),(R u75 Z1379 75)⟩,⟨Z2455,Z6865,Z2455,Z2455⟩,Z3633⟩,⟨⟨(R Z620 u14 14),(R (R Z5178 u20 20) u84 84),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R u65 Z1689 65),(R Z5713 u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2674,(R (R Z7451 u28 28) u116 116),Z2674,Z2674⟩,Z3864⟩,⟨⟨(R u65 Z849 65),(R Z5294 u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u104 Z1855 104),Z6086,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R u57 Z3033 57),(R Z7728 u116 116),(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R (R Z4407 u93 93) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4831,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1167 71),(R Z5453 u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2254,(R Z6534 u28 28),Z2254,Z2254⟩,Z3446⟩,⟨⟨Z460,(R (R (R Z5098 u20 20) u84 84) u117 117),Z460,Z460⟩,⟨(R Z1470 u30 30),Z5596,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2507,Z6897,Z2507,Z2507⟩,Z3707⟩,⟨⟨(R (R u78 Z701 78) u110 110),(R Z5202 u90 90),(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨Z1736,(R Z5770 u117 117),Z1736,Z1736⟩,⟨(R u62 Z2790 62),(R Z7562 u116 116),(R u62 Z2790 62),(R u62 Z2790 62)⟩,(R (R Z3979 u20 20) u84 84)⟩,⟨⟨Z897,(R Z5325 u90 90),Z897,Z897⟩,⟨(R Z1950 u40 40),Z6294,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨Z3120,(R Z7765 u28 28),Z3120,Z3120⟩,(R Z4511 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4691 u127 127),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z5330 u90 90) u93 93),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R (R Z1975 u110 110) u118 118),Z6314,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7776,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4839,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1175 71),(R Z5463 u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2259,(R Z6555 u28 28),Z2259,Z2259⟩,Z3489⟩,⟨⟨Z470,(R (R (R Z5104 u20 20) u84 84) u93 93),Z470,Z470⟩,⟨(R u126 (R u78 Z1546 78) 126),(R Z5604 u117 117),(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨(R u121 Z2535 121),Z6955,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3715⟩,⟨⟨(R u7 Z707 7),Z5209,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1744,(R Z5778 u127 127),Z1744,Z1744⟩,⟨(R Z2848 u56 56),Z7581,(R Z2848 u56 56),(R Z2848 u56 56)⟩,(R (R (R Z4127 u20 20) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z4764 u20 20) u84 84) u117 117),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1032,(R Z5356 u90 90),Z1032,Z1032⟩,⟨(R u71 Z2022 71),Z6374,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 (R u120 Z3304 120) 126),(R Z7830 u116 116),(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4867 u127 127),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u57 Z1239 57),(R Z5508 u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2279,Z6630,Z2279,Z2279⟩,Z3547⟩,⟨⟨Z557,(R (R (R Z5126 u20 20) u84 84) u127 127),Z557,Z557⟩,⟨(R Z1604 u127 127),(R Z5646 u127 127),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R (R Z2607 u116 116) u118 118),Z7018,(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩,Z3780⟩,⟨⟨Z758,(R (R Z5234 u93 93) u127 127),Z758,Z758⟩,⟨Z1764,Z5895,Z1764,Z1764⟩,⟨(R u57 Z2943 57),Z7636,(R u57 Z2943 57),(R u57 Z2943 57)⟩,(R Z4237 u117 117)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4789 u90 90),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1089,(R Z5397 u90 90),Z1089,Z1089⟩,⟨Z2143,(R Z6442 u116 116),Z2143,Z2143⟩,Z3337⟩,⟨⟨(R u7 Z337 7),(R (R Z5063 u20 20) u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1364 u11 11) u28 28),(R Z5532 u93 93),(R (R Z1364 u11 11) u28 28),(R (R Z1364 u11 11) u28 28)⟩,⟨Z2401,(R Z6791 u116 116),Z2401,Z2401⟩,Z3594⟩,⟨⟨Z584,(R (R Z5150 u20 20) u84 84),Z584,Z584⟩,⟨Z1651,Z5691,Z1651,Z1651⟩,⟨Z2656,Z7349,Z2656,Z2656⟩,Z3833⟩,⟨⟨(R u78 Z798 78),Z5262,(R u78 Z798 78),(R u78 Z798 78)⟩,⟨Z1826,(R Z6022 u116 116),Z1826,Z1826⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7683 u116 116),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,Z4324⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4813 u93 93),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u7 Z1139 7),(R (R Z5430 u93 93) u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u107 Z2221 107),(R Z6495 u28 28),(R u107 Z2221 107),(R u107 Z2221 107)⟩,Z3386⟩,⟨⟨(R u1 Z395 1),(R (R (R (R Z5084 u20 20) u84 84) u90 90) u117 117),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1426,(R (R Z5573 u93 93) u117 117),Z1426,Z1426⟩,⟨(R Z2477 u64 64),Z6885,(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3647⟩,⟨⟨(R u78 Z679 78),(R (R Z5185 u20 20) u84 84),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u65 Z1704 65),Z5736,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2723,(R Z7491 u28 28),Z2723,Z2723⟩,Z3875⟩,⟨⟨Z859,(R Z5302 u127 127),Z859,Z859⟩,⟨Z1871,Z6114,Z1871,Z1871⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z7742 u28 28),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩,Z4424⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4719 u117 117) u127 127),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z938 u20 20),(R (R Z5338 u90 90) u93 93),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u7 Z1993 7),Z6334,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 Z3200 126),Z7797,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R Z269 u14 14),Z4847,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1196,Z5471,Z1196,Z1196⟩,⟨(R Z2264 u43 43),(R Z6567 u28 28),(R Z2264 u43 43),(R Z2264 u43 43)⟩,Z3503⟩,⟨⟨(R u78 Z484 78),(R (R (R Z5110 u20 20) u84 84) u93 93),(R u78 Z484 78),(R u78 Z484 78)⟩,⟨Z1560,Z5611,Z1560,Z1560⟩,⟨(R u121 Z2548 121),Z6973,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3750⟩,⟨⟨(R u7 Z720 7),Z5215,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1752,(R Z5788 u127 127),Z1752,Z1752⟩,⟨(R u120 Z2858 120),(R Z7589 u28 28),(R u120 Z2858 120),(R u120 Z2858 120)⟩,(R (R Z4137 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4770 u93 93),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1049,(R (R Z5362 u90 90) u127 127),Z1049,Z1049⟩,⟨(R u120 (R u104 Z2064 104) 120),Z6390,(R u120 (R u104 Z2064 104) 120),(R u120 (R u104 Z2064 104) 120)⟩,⟨Z3318,(R Z7838 u116 116),Z3318,Z3318⟩⟩,⟨⟨(R u71 Z321 71),Z4887,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u57 Z1248 57),(R Z5515 u93 93),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2286,Z6650,Z2286,Z2286⟩,Z3564⟩,⟨⟨(R (R Z570 u11 11) u28 28),(R (R Z5132 u20 20) u84 84),(R (R Z570 u11 11) u28 28),(R (R Z570 u11 11) u28 28)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5653,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2613,(R Z7032 u116 116),Z2613,Z2613⟩,Z3799⟩,⟨⟨Z778,Z5240,Z778,Z778⟩,⟨(R Z1789 u43 43),Z5958,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R u57 Z2947 57),(R Z7645 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R Z4259 u90 90) u93 93)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4795 u90 90) u117 117),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1105,(R Z5406 u90 90),Z1105,Z1105⟩,⟨Z2151,Z6451,Z2151,Z2151⟩,Z3352⟩,⟨⟨(R u71 Z361 71),(R (R (R Z5069 u20 20) u84 84) u117 117),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1369,(R (R Z5538 u93 93) u117 117),Z1369,Z1369⟩,⟨(R (R Z2427 u43 43) u45 45),Z6817,(R (R Z2427 u43 43) u45 45),(R (R Z2427 u43 43) u45 45)⟩,Z3613⟩,⟨⟨Z588,(R (R Z5155 u20 20) u84 84),Z588,Z588⟩,⟨Z1656,(R Z5697 u127 127),Z1656,Z1656⟩,⟨(R Z2660 u116 116),Z7364,(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3854⟩,⟨⟨(R u1 Z814 1),(R Z5267 u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1833,Z6050,Z1833,Z1833⟩,⟨(R u126 (R u121 Z2997 121) 126),(R (R Z7695 u28 28) u116 116),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,Z4364⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4819 u93 93),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u7 Z1146 7),(R Z5439 u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u107 (R u75 Z2225 75) 107),Z6506,(R u107 (R u75 Z2225 75) 107),(R u107 (R u75 Z2225 75) 107)⟩,Z3413⟩,⟨⟨(R u65 Z418 65),(R (R Z5089 u20 20) u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5582 u93 93) u117 117),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2487,Z6889,Z2487,Z2487⟩,Z3663⟩,⟨⟨(R u78 Z684 78),(R (R (R Z5192 u20 20) u84 84) u127 127),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1717,(R Z5742 u127 127),Z1717,Z1717⟩,⟨Z2743,(R Z7524 u28 28),Z2743,Z2743⟩,Z3879⟩,⟨⟨Z873,(R Z5308 u117 117),Z873,Z873⟩,⟨(R u109 Z1899 109),Z6154,(R u109 Z1899 109),(R u109 Z1899 109)⟩,⟨(R Z3092 u64 64),(R Z7750 u28 28),(R Z3092 u64 64),(R Z3092 u64 64)⟩,Z4444⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z4754 u20 20) u84 84) u93 93),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z958,(R Z5342 u90 90),Z958,Z958⟩,⟨(R u104 (R u71 Z2007 71) 104),Z6350,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨Z3231,(R Z7813 u116 116),Z3231,Z3231⟩⟩,⟨⟨(R u78 Z291 78),Z4853,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1210,(R Z5490 u117 117),Z1210,Z1210⟩,⟨(R u107 Z2271 107),Z6590,(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3519⟩,⟨⟨(R u107 (R u75 Z523 75) 107),(R (R Z5115 u20 20) u84 84),(R u107 (R u75 Z523 75) 107),(R u107 (R u75 Z523 75) 107)⟩,⟨Z1578,Z5632,Z1578,Z1578⟩,⟨Z2572,(R Z6992 u28 28),Z2572,Z2572⟩,Z3757⟩,⟨⟨(R u71 Z739 71),(R Z5222 u93 93),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1756,(R Z5843 u117 117),Z1756,Z1756⟩,⟨(R u120 (R u104 Z2914 104) 120),(R Z7594 u28 28),(R u120 (R u104 Z2914 104) 120),(R u120 (R u104 Z2914 104) 120)⟩,(R (R Z4171 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4777,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z5368 u90 90),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u120 (R u104 Z2073 104) 120),Z6402,(R u120 (R u104 Z2073 104) 120),(R u120 (R u104 Z2073 104) 120)⟩,⟨Z3323,(R Z7852 u116 116),Z3323,Z3323⟩⟩,⟨⟨(R u71 Z326 71),(R Z4897 u127 127),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1296,(R (R Z5520 u93 93) u127 127),Z1296,Z1296⟩,⟨(R (R (R u109 (R Z2342 u105 105) 109) u110 110) u125 125),Z6690,(R (R (R u109 (R Z2342 u105 105) 109) u110 110) u125 125),(R (R (R u109 (R Z2342 u105 105) 109) u110 110) u125 125)⟩,Z3570⟩,⟨⟨(R u75 Z576 75),(R (R (R Z5137 u20 20) u84 84) u127 127),(R u75 Z576 75),(R u75 Z576 75)⟩,⟨Z1635,Z5661,Z1635,Z1635⟩,⟨Z2632,Z7141,Z2632,Z2632⟩,Z3805⟩,⟨⟨(R Z784 u14 14),Z5245,(R Z784 u14 14),(R Z784 u14 14)⟩,⟨(R u107 Z1799 107),Z5982,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R u121 Z2953 121),Z7660,(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R Z4273 u90 90)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4800,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1125 u118 118),(R (R Z5413 u90 90) u117 117),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2161,Z6462,Z2161,Z2161⟩,Z3359⟩,⟨⟨(R u71 Z365 71),(R (R (R (R Z5074 u20 20) u84 84) u90 90) u93 93),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1374,(R (R Z5547 u93 93) u117 117),Z1374,Z1374⟩,⟨(R u109 (R u107 Z2438 107) 109),Z6849,(R u109 (R u107 Z2438 107) 109),(R u109 (R u107 Z2438 107) 109)⟩,Z3619⟩,⟨⟨Z592,(R (R (R Z5174 u20 20) u84 84) u117 117),Z592,Z592⟩,⟨(R u1 Z1666 1),(R (R Z5704 u117 117) u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2664 u116 116),(R Z7413 u28 28),(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3861⟩,⟨⟨(R u65 Z843 65),(R Z5276 u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1848,Z6070,Z1848,Z1848⟩,⟨(R u57 Z3022 57),Z7714,(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R Z4384 u93 93)⟩⟩,⟨⟨⟨(R (R Z191 u67 67) u84 84),Z4826,(R (R Z191 u67 67) u84 84),(R (R Z191 u67 67) u84 84)⟩,⟨(R u71 Z1161 71),Z5448,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u107 (R Z2236 u105 105) 107),Z6522,(R u107 (R Z2236 u105 105) 107),(R u107 (R Z2236 u105 105) 107)⟩,Z3441⟩,⟨⟨Z440,(R (R Z5095 u20 20) u84 84),Z440,Z440⟩,⟨(R (R Z1446 u84 84) u90 90),Z5591,(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R u104 Z2498 104),Z6893,(R u104 Z2498 104),(R u104 Z2498 104)⟩,Z3675⟩,⟨⟨(R u78 Z692 78),(R Z5197 u90 90),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1729,(R Z5752 u127 127),Z1729,Z1729⟩,⟨(R u62 Z2780 62),Z7548,(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z3883⟩,⟨⟨(R Z885 u20 20),(R Z5317 u90 90),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1924,Z6250,Z1924,Z1924⟩,⟨Z3107,(R (R Z7757 u28 28) u116 116),Z3107,Z3107⟩,Z4464⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4758 u20 20) u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z967 u67 67) u84 84),(R (R Z5348 u90 90) u117 117),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R u71 Z2016 71),(R Z6363 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R Z3235 u64 64),(R Z7821 u116 116),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u7 Z305 7),Z4862,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u120 Z1223 120),(R Z5498 u127 127),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u107 Z2275 107),Z6614,(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3530⟩,⟨⟨(R u107 (R u75 Z535 75) 107),(R (R Z5121 u20 20) u84 84),(R u107 (R u75 Z535 75) 107),(R u107 (R u75 Z535 75) 107)⟩,⟨(R Z1600 u93 93),(R Z5637 u127 127),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2584,(R (R Z6999 u28 28) u116 116),Z2584,Z2584⟩,Z3763⟩,⟨⟨(R u71 Z746 71),(R Z5229 u93 93),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1760,(R Z5856 u127 127),Z1760,Z1760⟩,⟨(R u57 Z2939 57),(R Z7628 u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4192 u90 90)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4782,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1082,(R Z5375 u90 90),Z1082,Z1082⟩,⟨(R (R Z2105 u43 43) u45 45),Z6418,(R (R Z2105 u43 43) u45 45),(R (R Z2105 u43 43) u45 45)⟩,Z3327⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R (R (R Z5059 u20 20) u84 84) u93 93),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5526 u93 93),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R (R u109 (R Z2347 u105 105) 109) u125 125),(R Z6710 u116 116),(R (R u109 (R Z2347 u105 105) 109) u125 125),(R (R u109 (R Z2347 u105 105) 109) u125 125)⟩,Z3579⟩,⟨⟨(R u75 Z580 75),(R (R Z5143 u20 20) u84 84),(R u75 Z580 75),(R u75 Z580 75)⟩,⟨Z1640,(R Z5668 u117 117),Z1640,Z1640⟩,⟨Z2638,(R Z7322 u28 28),Z2638,Z2638⟩,Z3823⟩,⟨⟨Z794,Z5256,Z794,Z794⟩,⟨Z1818,Z5998,Z1818,Z1818⟩,⟨(R (R u121 (R Z2964 u105 105) 121) u125 125),(R Z7671 u116 116),(R (R u121 (R Z2964 u105 105) 121) u125 125),(R (R u121 (R Z2964 u105 105) 121) u125 125)⟩,(R (R Z4312 u90 90) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4807,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1129,(R Z5425 u93 93),Z1129,Z1129⟩,⟨(R (R Z2185 u105 105) u110 110),(R Z6486 u116 116),(R (R Z2185 u105 105) u110 110),(R (R Z2185 u105 105) u110 110)⟩,Z3376⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R (R (R Z5078 u20 20) u84 84) u90 90),(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨(R u75 Z1381 75),(R Z5567 u93 93),(R u75 Z1381 75),(R u75 Z1381 75)⟩,⟨Z2458,(R Z6867 u116 116),Z2458,Z2458⟩,Z3635⟩,⟨⟨(R (R Z621 u14 14) u45 45),(R (R (R Z5179 u20 20) u84 84) u117 117),(R (R Z621 u14 14) u45 45),(R (R Z621 u14 14) u45 45)⟩,⟨(R u65 Z1692 65),Z5715,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2680,Z7461,Z2680,Z2680⟩,Z3866⟩,⟨⟨(R u65 Z851 65),Z5296,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u104 Z1857 104),Z6090,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R Z3043 u43 43),Z7729,(R Z3043 u43 43),(R Z3043 u43 43)⟩,(R Z4415 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4832,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1169 71),Z5454,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2255,(R Z6538 u28 28),Z2255,Z2255⟩,Z3469⟩,⟨⟨(R Z461 u14 14),(R (R Z5100 u20 20) u84 84),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R Z1471 u30 30),(R Z5597 u127 127),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u57 Z2509 57),Z6898,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3708⟩,⟨⟨(R (R u78 Z702 78) u110 110),(R (R Z5204 u90 90) u117 117),(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨Z1739,Z5772,Z1739,Z1739⟩,⟨(R u62 Z2792 62),Z7567,(R u62 Z2792 62),(R u62 Z2792 62)⟩,(R (R Z3980 u20 20) u84 84)⟩,⟨⟨Z909,(R (R Z5326 u90 90) u127 127),Z909,Z909⟩,⟨(R u104 Z1951 104),Z6298,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R Z3121 u116 116),(R (R Z7766 u28 28) u116 116),(R Z3121 u116 116),(R Z3121 u116 116)⟩,Z4548⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4708 u127 127),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z915 u90 90),(R (R Z5333 u90 90) u93 93),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1977,Z6318,Z1977,Z1977⟩,⟨(R u62 Z3181 62),(R Z7780 u116 116),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4842,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1177,Z5466,Z1177,Z1177⟩,⟨Z2260,(R Z6558 u28 28),Z2260,Z2260⟩,Z3498⟩,⟨⟨(R u78 Z473 78),(R (R (R Z5105 u20 20) u84 84) u93 93),(R u78 Z473 78),(R u78 Z473 78)⟩,⟨Z1553,Z5606,Z1553,Z1553⟩,⟨(R u121 Z2541 121),(R Z6961 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3725⟩,⟨⟨(R u7 Z713 7),Z5210,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1746,(R Z5782 u127 127),Z1746,Z1746⟩,⟨(R Z2849 u56 56),Z7584,(R Z2849 u56 56),(R Z2849 u56 56)⟩,(R (R (R Z4128 u20 20) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4766 u20 20) u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1044,(R Z5357 u90 90),Z1044,Z1044⟩,⟨(R u71 Z2023 71),Z6378,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 (R u120 Z3305 120) 126),Z7831,(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨(R u7 Z317 7),Z4883,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u57 Z1242 57),(R Z5509 u93 93),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2281,Z6638,Z2281,Z2281⟩,Z3548⟩,⟨⟨Z559,(R (R Z5127 u20 20) u84 84),Z559,Z559⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z5648 u117 117),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R (R Z2608 u116 116) u118 118),(R Z7020 u116 116),(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩,Z3782⟩,⟨⟨Z764,Z5235,Z764,Z764⟩,⟨Z1768,(R Z5915 u28 28),Z1768,Z1768⟩,⟨(R u57 Z2944 57),Z7639,(R u57 Z2944 57),(R u57 Z2944 57)⟩,Z4248⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4792 u90 90),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1098 u30 30),(R Z5398 u90 90),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2145,Z6446,Z2145,Z2145⟩,Z3339⟩,⟨⟨(R u7 Z339 7),(R (R Z5066 u20 20) u84 84),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1365 u11 11) u28 28),(R Z5535 u93 93),(R (R Z1365 u11 11) u28 28),(R (R Z1365 u11 11) u28 28)⟩,⟨Z2409,(R Z6808 u28 28),Z2409,Z2409⟩,Z3596⟩,⟨⟨Z585,(R (R Z5151 u20 20) u84 84),Z585,Z585⟩,⟨Z1652,(R Z5692 u127 127),Z1652,Z1652⟩,⟨Z2657,Z7352,Z2657,Z2657⟩,Z3835⟩,⟨⟨(R u78 Z800 78),Z5263,(R u78 Z800 78),(R u78 Z800 78)⟩,⟨Z1827,Z6030,Z1827,Z1827⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z7688 u28 28),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,Z4332⟩⟩,⟨⟨⟨Z163,(R Z4814 u93 93),Z163,Z163⟩,⟨(R u7 Z1141 7),Z5431,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u107 (R u75 Z2222 75) 107),Z6498,(R u107 (R u75 Z2222 75) 107),(R u107 (R u75 Z2222 75) 107)⟩,Z3388⟩,⟨⟨(R u1 Z396 1),(R (R (R Z5086 u20 20) u84 84) u90 90),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1427,(R (R Z5576 u93 93) u127 127),Z1427,Z1427⟩,⟨(R (R Z2478 u40 40) u64 64),Z6886,(R (R Z2478 u40 40) u64 64),(R (R Z2478 u40 40) u64 64)⟩,Z3649⟩,⟨⟨(R u78 Z680 78),(R (R (R Z5186 u20 20) u84 84) u127 127),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R Z1706 u105 105),(R Z5737 u127 127),(R Z1706 u105 105),(R Z1706 u105 105)⟩,⟨Z2735,Z7508,Z2735,Z2735⟩,Z3876⟩,⟨⟨Z864,(R Z5303 u117 117),Z864,Z864⟩,⟨(R Z1893 u45 45),Z6126,(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨(R u121 Z3059 121),(R Z7744 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩,Z4431⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4751 u20 20) u84 84),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z940 u20 20),(R (R (R Z5339 u90 90) u93 93) u127 127),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u7 Z1995 7),Z6338,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 Z3203 126),Z7799,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z270,(R Z4848 u127 127),Z270,Z270⟩,⟨(R Z1203 u20 20),(R Z5472 u127 127),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R Z2266 u43 43),Z6570,(R Z2266 u43 43),(R Z2266 u43 43)⟩,Z3505⟩,⟨⟨(R Z490 u90 90),(R (R (R (R Z5111 u20 20) u84 84) u93 93) u117 117),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1563,(R Z5613 u117 117),Z1563,Z1563⟩,⟨(R Z2556 u117 117),Z6975,(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3752⟩,⟨⟨(R u7 Z725 7),Z5216,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1753,(R Z5839 u117 117),Z1753,Z1753⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z7590 u28 28),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,(R (R Z4139 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z4771,(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R Z1072 u117 117),(R Z5363 u90 90),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u120 (R u104 Z2068 104) 120),(R Z6394 u116 116),(R u120 (R u104 Z2068 104) 120),(R u120 (R u104 Z2068 104) 120)⟩,⟨Z3319,Z7839,Z3319,Z3319⟩⟩,⟨⟨(R u71 Z322 71),(R Z4888 u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u57 Z1254 57),(R Z5516 u93 93),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2287,Z6658,Z2287,Z2287⟩,Z3566⟩,⟨⟨(R u75 Z573 75),(R (R Z5133 u20 20) u84 84),(R u75 Z573 75),(R u75 Z573 75)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5656,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2619,(R Z7097 u28 28),Z2619,Z2619⟩,Z3800⟩,⟨⟨(R Z779 u14 14),Z5241,(R Z779 u14 14),(R Z779 u14 14)⟩,⟨(R Z1790 u43 43),Z5970,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u57 Z2948 57),(R Z7648 u28 28),(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R (R Z4260 u90 90) u93 93)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4797 u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1108,(R (R Z5407 u90 90) u127 127),Z1108,Z1108⟩,⟨Z2157,(R Z6454 u28 28),Z2157,Z2157⟩,Z3353⟩,⟨⟨(R u71 Z362 71),(R (R Z5071 u20 20) u84 84),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u75 Z1370 75),(R Z5540 u93 93),(R u75 Z1370 75),(R u75 Z1370 75)⟩,⟨(R u109 (R u107 Z2428 107) 109),(R Z6839 u28 28),(R u109 (R u107 Z2428 107) 109),(R u109 (R u107 Z2428 107) 109)⟩,Z3614⟩,⟨⟨Z589,(R (R (R Z5156 u20 20) u84 84) u127 127),Z589,Z589⟩,⟨Z1658,Z5700,Z1658,Z1658⟩,⟨(R Z2661 u116 116),Z7377,(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3858⟩,⟨⟨(R u1 Z817 1),Z5270,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1834,Z6054,Z1834,Z1834⟩,⟨Z3018,(R Z7696 u28 28),Z3018,Z3018⟩,(R Z4367 u127 127)⟩⟩,⟨⟨⟨(R (R Z188 u67 67) u84 84),(R Z4820 u93 93),(R (R Z188 u67 67) u84 84),(R (R Z188 u67 67) u84 84)⟩,⟨(R u7 Z1148 7),Z5441,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u107 (R u75 Z2233 75) 107),Z6507,(R u107 (R u75 Z2233 75) 107),(R u107 (R u75 Z2233 75) 107)⟩,Z3415⟩,⟨⟨(R u65 Z421 65),(R (R Z5090 u20 20) u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1443 u90 90),(R (R (R Z5583 u93 93) u117 117) u127 127),(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨(R u104 Z2488 104),Z6890,(R u104 Z2488 104),(R u104 Z2488 104)⟩,Z3666⟩,⟨⟨(R u78 Z686 78),(R (R Z5194 u90 90) u93 93),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1723,(R Z5746 u127 127),Z1723,Z1723⟩,⟨Z2744,(R (R Z7529 u28 28) u116 116),Z2744,Z2744⟩,Z3880⟩,⟨⟨Z882,(R (R Z5309 u117 117) u127 127),Z882,Z882⟩,⟨(R u109 Z1902 109),(R Z6162 u116 116),(R u109 Z1902 109),(R u109 Z1902 109)⟩,⟨(R (R Z3093 u28 28) u64 64),(R (R Z7752 u28 28) u116 116),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩,Z4447⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4755 u20 20) u84 84),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z961,(R Z5345 u90 90),Z961,Z961⟩,⟨(R u104 (R u71 Z2010 71) 104),Z6354,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R Z3232 u64 64),Z7814,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u78 Z293 78),Z4854,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R u120 Z1212 120),Z5492,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u107 Z2272 107),(R Z6594 u116 116),(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3522⟩,⟨⟨(R u75 Z525 75),(R (R Z5116 u20 20) u84 84),(R u75 Z525 75),(R u75 Z525 75)⟩,⟨Z1579,Z5633,Z1579,Z1579⟩,⟨Z2576,(R Z6994 u28 28),Z2576,Z2576⟩,Z3759⟩,⟨⟨(R u71 Z740 71),(R Z5223 u93 93),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1757,(R Z5846 u127 127),Z1757,Z1757⟩,⟨(R u120 (R u104 Z2924 104) 120),(R (R Z7595 u28 28) u116 116),(R u120 (R u104 Z2924 104) 120),(R u120 (R u104 Z2924 104) 120)⟩,(R (R Z4183 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4778,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1076,(R (R Z5369 u90 90) u117 117),Z1076,Z1076⟩,⟨(R u120 (R u104 Z2075 104) 120),Z6406,(R u120 (R u104 Z2075 104) 120),(R u120 (R u104 Z2075 104) 120)⟩,Z3324⟩,⟨⟨(R u71 Z330 71),(R Z4903 u127 127),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5521 u93 93),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R (R (R u109 (R Z2344 u105 105) 109) u110 110) u125 125),(R Z6694 u116 116),(R (R (R u109 (R Z2344 u105 105) 109) u110 110) u125 125),(R (R (R u109 (R Z2344 u105 105) 109) u110 110) u125 125)⟩,Z3572⟩,⟨⟨(R u75 Z577 75),(R (R Z5138 u20 20) u84 84),(R u75 Z577 75),(R u75 Z577 75)⟩,⟨Z1637,(R Z5662 u127 127),Z1637,Z1637⟩,⟨Z2634,Z7159,Z2634,Z2634⟩,Z3806⟩,⟨⟨(R u78 Z785 78),(R Z5246 u127 127),(R u78 Z785 78),(R u78 Z785 78)⟩,⟨(R u107 Z1805 107),Z5986,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u121 Z2955 121),Z7663,(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4291 u90 90)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4801,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1126 u118 118),(R (R (R Z5414 u90 90) u117 117) u127 127),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z2162,Z6466,Z2162,Z2162⟩,Z3372⟩,⟨⟨(R u71 Z366 71),(R (R (R Z5075 u20 20) u84 84) u90 90),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u75 Z1375 75),(R Z5549 u93 93),(R u75 Z1375 75),(R u75 Z1375 75)⟩,⟨(R u109 (R u107 Z2440 107) 109),(R Z6854 u116 116),(R u109 (R u107 Z2440 107) 109),(R u109 (R u107 Z2440 107) 109)⟩,Z3620⟩,⟨⟨Z598,(R (R Z5176 u20 20) u84 84),Z598,Z598⟩,⟨(R u1 Z1668 1),(R Z5707 u127 127),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2668,Z7430,Z2668,Z2668⟩,Z3862⟩,⟨⟨(R u65 Z845 65),Z5292,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u104 Z1849 104),Z6074,(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u57 Z3029 57),(R Z7716 u116 116),(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R Z4396 u93 93)⟩⟩,⟨⟨⟨(R (R Z192 u67 67) u84 84),Z4827,(R (R Z192 u67 67) u84 84),(R (R Z192 u67 67) u84 84)⟩,⟨(R u71 Z1163 71),(R Z5450 u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2242,(R Z6526 u116 116),Z2242,Z2242⟩,Z3443⟩,⟨⟨Z450,(R (R Z5096 u20 20) u84 84),Z450,Z450⟩,⟨Z1461,Z5592,Z1461,Z1461⟩,⟨(R u104 Z2500 104),Z6894,(R u104 Z2500 104),(R u104 Z2500 104)⟩,Z3677⟩,⟨⟨(R u78 Z695 78),(R Z5198 u90 90),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1734,Z5768,Z1734,Z1734⟩,⟨(R u62 Z2781 62),Z7551,(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3885⟩,⟨⟨(R Z887 u20 20),(R Z5320 u90 90),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1931,Z6251,Z1931,Z1931⟩,⟨(R Z3118 u116 116),(R Z7763 u28 28),(R Z3118 u116 116),(R Z3118 u116 116)⟩,(R Z4467 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4761 u20 20) u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z968 u67 67) u84 84),(R Z5350 u90 90),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨(R u71 Z2018 71),Z6366,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 (R u120 Z3301 120) 126),Z7822,(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨(R u7 Z306 7),Z4863,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u120 Z1224 120),(R Z5499 u117 117),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u107 Z2276 107),Z6618,(R u107 Z2276 107),(R u107 Z2276 107)⟩,Z3531⟩,⟨⟨(R u107 (R u75 Z538 75) 107),(R (R Z5122 u20 20) u84 84),(R u107 (R u75 Z538 75) 107),(R u107 (R u75 Z538 75) 107)⟩,⟨(R (R Z1601 u93 93) u127 127),(R Z5639 u117 117),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨Z2585,Z7003,Z2585,Z2585⟩,Z3765⟩,⟨⟨(R u75 (R u71 Z748 71) 75),(R Z5230 u93 93),(R u75 (R u71 Z748 71) 75),(R u75 (R u71 Z748 71) 75)⟩,⟨Z1761,(R Z5858 u117 117),Z1761,Z1761⟩,⟨(R u57 Z2940 57),(R Z7630 u116 116),(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4195⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4783 u127 127),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1083,(R Z5376 u90 90),Z1083,Z1083⟩,⟨Z2136,Z6422,Z2136,Z2136⟩,Z3328⟩,⟨⟨Z334,(R (R Z5060 u20 20) u84 84),Z334,Z334⟩,⟨Z1341,(R (R Z5528 u93 93) u117 117),Z1341,Z1341⟩,⟨(R u62 Z2360 62),Z6713,(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3589⟩,⟨⟨(R u75 Z581 75),(R (R (R Z5144 u20 20) u84 84) u117 117),(R u75 Z581 75),(R u75 Z581 75)⟩,⟨Z1642,Z5670,Z1642,Z1642⟩,⟨Z2651,Z7332,Z2651,Z2651⟩,Z3824⟩,⟨⟨(R u78 Z795 78),(R Z5257 u127 127),(R u78 Z795 78),(R u78 Z795 78)⟩,⟨Z1820,Z6002,Z1820,Z1820⟩,⟨Z2965,Z7672,Z2965,Z2965⟩,(R Z4315 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4808,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1132 7),(R Z5426 u93 93),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2186 u105 105),Z6491,(R Z2186 u105 105),(R Z2186 u105 105)⟩,Z3382⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R (R (R Z5081 u20 20) u84 84) u90 90),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R u75 Z1384 75),(R (R Z5568 u93 93) u117 117),(R u75 Z1384 75),(R u75 Z1384 75)⟩,⟨Z2461,Z6868,Z2461,Z2461⟩,Z3642⟩,⟨⟨(R Z625 u45 45),(R (R Z5181 u20 20) u84 84),(R Z625 u45 45),(R Z625 u45 45)⟩,⟨(R u65 Z1695 65),(R Z5716 u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2689 u20 20) u56 56),(R Z7466 u116 116),(R (R Z2689 u20 20) u56 56),(R (R Z2689 u20 20) u56 56)⟩,Z3868⟩,⟨⟨(R u65 Z853 65),(R Z5297 u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1859,(R Z6094 u116 116),Z1859,Z1859⟩,⟨(R u121 Z3046 121),(R Z7733 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R Z4416 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4834 u117 117),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1171 71),Z5457,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2256,(R Z6542 u28 28),Z2256,Z2256⟩,Z3470⟩,⟨⟨(R Z462 u14 14),(R (R (R Z5101 u20 20) u84 84) u127 127),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R Z1472 u30 30),Z5598,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u57 Z2512 57),(R Z6899 u116 116),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3710⟩,⟨⟨(R (R u78 Z703 78) u110 110),(R Z5206 u90 90),(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨Z1740,(R Z5773 u127 127),Z1740,Z1740⟩,⟨Z2825,(R Z7568 u28 28),Z2825,Z2825⟩,(R Z3988 u90 90)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z5327 u90 90) u93 93),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u104 Z1954 104),Z6302,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R Z3123 u116 116),(R (R Z7768 u28 28) u116 116),(R Z3123 u116 116),(R Z3123 u116 116)⟩,(R Z4551 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4715 u117 117),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z5334 u90 90) u93 93),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u7 Z1990 7),Z6322,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u62 Z3191 62),Z7783,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z247,Z4843,Z247,Z247⟩,⟨Z1182,Z5467,Z1182,Z1182⟩,⟨Z2261,(R (R Z6562 u28 28) u116 116),Z2261,Z2261⟩,Z3500⟩,⟨⟨(R u78 Z479 78),(R (R (R Z5108 u20 20) u84 84) u93 93),(R u78 Z479 78),(R u78 Z479 78)⟩,⟨Z1554,(R Z5607 u127 127),Z1554,Z1554⟩,⟨(R u121 Z2542 121),Z6964,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3727⟩,⟨⟨(R u7 Z714 7),Z5211,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1749,(R Z5784 u117 117),Z1749,Z1749⟩,⟨(R Z2850 u56 56),Z7587,(R Z2850 u56 56),(R Z2850 u56 56)⟩,(R (R (R Z4135 u20 20) u84 84) u93 93)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z4767 u20 20) u84 84) u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1046,(R (R Z5359 u90 90) u117 117),Z1046,Z1046⟩,⟨(R u120 (R u104 Z2059 104) 120),Z6386,(R u120 (R u104 Z2059 104) 120),(R u120 (R u104 Z2059 104) 120)⟩,⟨(R u126 Z3306 126),(R Z7832 u116 116),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u71 Z318 71),Z4884,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u57 Z1244 57),(R Z5511 u93 93),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2283,Z6642,Z2283,Z2283⟩,Z3550⟩,⟨⟨Z561,(R (R Z5128 u20 20) u84 84),Z561,Z561⟩,⟨Z1606,(R (R Z5649 u117 117) u127 127),Z1606,Z1606⟩,⟨(R Z2611 u118 118),Z7021,(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z3783⟩,⟨⟨Z775,Z5236,Z775,Z775⟩,⟨(R Z1787 u43 43),Z5923,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u57 Z2945 57),(R Z7643 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4251 u127 127)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4793 u90 90),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1101 u30 30),(R Z5401 u90 90),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2147,Z6447,Z2147,Z2147⟩,Z3341⟩,⟨⟨(R u7 Z340 7),(R (R Z5067 u20 20) u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1366 u11 11) u28 28),(R Z5536 u93 93),(R (R Z1366 u11 11) u28 28),(R (R Z1366 u11 11) u28 28)⟩,⟨(R (R Z2423 u43 43) u45 45),Z6811,(R (R Z2423 u43 43) u45 45),(R (R Z2423 u43 43) u45 45)⟩,Z3606⟩,⟨⟨Z586,(R (R Z5152 u20 20) u84 84),Z586,Z586⟩,⟨Z1654,(R Z5694 u117 117),Z1654,Z1654⟩,⟨Z2658,(R Z7356 u28 28),Z2658,Z2658⟩,Z3837⟩,⟨⟨Z809,(R Z5264 u117 117),Z809,Z809⟩,⟨Z1828,Z6042,Z1828,Z1828⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7690 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,Z4344⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4815 u93 93),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u7 Z1143 7),Z5437,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u107 Z2223 107),Z6499,(R u107 Z2223 107),(R u107 Z2223 107)⟩,Z3390⟩,⟨⟨(R u1 Z404 1),(R (R (R (R Z5087 u20 20) u84 84) u90 90) u127 127),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1430,(R Z5579 u93 93),Z1430,Z1430⟩,⟨(R (R Z2480 u40 40) u64 64),Z6887,(R (R Z2480 u40 40) u64 64),(R (R Z2480 u40 40) u64 64)⟩,Z3651⟩,⟨⟨(R u78 Z681 78),(R (R (R Z5188 u20 20) u84 84) u117 117),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1712,(R Z5739 u117 117),Z1712,Z1712⟩,⟨Z2740,Z7518,Z2740,Z2740⟩,Z3877⟩,⟨⟨Z869,Z5305,Z869,Z869⟩,⟨Z1894,(R Z6130 u28 28),Z1894,Z1894⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z7745 u28 28),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩,Z4432⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R (R Z4752 u20 20) u84 84) u90 90),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z942 u20 20),(R Z5340 u90 90),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u7 Z1996 7),(R Z6342 u116 116),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 Z3206 126),(R Z7801 u116 116),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u78 Z287 78),Z4849,(R u78 Z287 78),(R u78 Z287 78)⟩,⟨(R (R Z1205 u20 20) u56 56),Z5488,(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R u107 Z2269 107),Z6574,(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3506⟩,⟨⟨(R u75 Z520 75),(R (R (R Z5113 u20 20) u84 84) u93 93),(R u75 Z520 75),(R u75 Z520 75)⟩,⟨Z1566,Z5615,Z1566,Z1566⟩,⟨Z2560,Z6978,Z2560,Z2560⟩,Z3754⟩,⟨⟨(R u71 Z733 71),(R Z5218 u117 117),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1754,Z5841,Z1754,Z1754⟩,⟨(R u120 (R u104 Z2912 104) 120),(R Z7591 u28 28),(R u120 (R u104 Z2912 104) 120),(R u120 (R u104 Z2912 104) 120)⟩,(R (R Z4152 u20 20) u84 84)⟩⟩,⟨⟨⟨Z35,Z4772,Z35,Z35⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z5366 u90 90),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u120 (R u104 Z2070 104) 120),Z6398,(R u120 (R u104 Z2070 104) 120),(R u120 (R u104 Z2070 104) 120)⟩,⟨Z3320,(R Z7849 u116 116),Z3320,Z3320⟩⟩,⟨⟨(R u71 Z324 71),(R Z4893 u127 127),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u121 Z1276 121),(R (R Z5517 u93 93) u117 117),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2294,(R Z6666 u116 116),Z2294,Z2294⟩,Z3568⟩,⟨⟨(R u75 Z574 75),(R (R (R Z5134 u20 20) u84 84) u117 117),(R u75 Z574 75),(R u75 Z574 75)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5657,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2620,Z7114,Z2620,Z2620⟩,Z3801⟩,⟨⟨(R Z780 u14 14),Z5242,(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R Z1791 u43 43),Z5974,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u121 Z2949 121),(R (R Z7650 u28 28) u116 116),(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R Z4263 u90 90)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4798 u90 90) u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1114,(R Z5410 u90 90),Z1114,Z1114⟩,⟨Z2159,(R Z6455 u28 28),Z2159,Z2159⟩,Z3355⟩,⟨⟨(R u71 Z363 71),(R (R (R Z5072 u20 20) u84 84) u127 127),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1372,(R Z5544 u93 93),Z1372,Z1372⟩,⟨(R u107 Z2432 107),(R (R Z6846 u28 28) u116 116),(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3615⟩,⟨⟨Z590,(R (R Z5172 u20 20) u84 84),Z590,Z590⟩,⟨Z1659,(R Z5701 u127 127),Z1659,Z1659⟩,⟨(R Z2662 u116 116),Z7379,(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3859⟩,⟨⟨(R u1 Z823 1),(R Z5273 u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1838,Z6058,Z1838,Z1838⟩,⟨(R u57 Z3019 57),Z7705,(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R Z4371 u93 93)⟩⟩,⟨⟨⟨(R Z189 u67 67),(R Z4824 u93 93),(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R u7 Z1149 7),Z5444,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u107 (R u75 Z2234 75) 107),Z6518,(R u107 (R u75 Z2234 75) 107),(R u107 (R u75 Z2234 75) 107)⟩,Z3417⟩,⟨⟨(R u75 (R u65 Z424 65) 75),(R (R Z5091 u20 20) u84 84),(R u75 (R u65 Z424 65) 75),(R u75 (R u65 Z424 65) 75)⟩,⟨(R (R Z1444 u84 84) u90 90),(R (R Z5586 u93 93) u127 127),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R u104 Z2489 104),(R Z6891 u28 28),(R u104 Z2489 104),(R u104 Z2489 104)⟩,Z3668⟩,⟨⟨(R u78 Z689 78),(R Z5195 u90 90),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1724,(R Z5748 u117 117),Z1724,Z1724⟩,⟨Z2745,Z7535,Z2745,Z2745⟩,Z3881⟩,⟨⟨Z883,(R Z5312 u127 127),Z883,Z883⟩,⟨(R u109 Z1908 109),Z6239,(R u109 Z1908 109),(R u109 Z1908 109)⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7753 u28 28),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩,(R Z4455 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4756 u20 20) u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z964 u67 67) u84 84),(R Z5346 u90 90),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨(R u104 (R u71 Z2012 71) 104),Z6358,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R Z3233 u64 64),Z7819,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z296,Z4857,Z296,Z296⟩,⟨(R u120 Z1217 120),(R Z5493 u127 127),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u107 Z2273 107),Z6599,(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3525⟩,⟨⟨(R u107 (R u75 Z526 75) 107),(R (R Z5117 u20 20) u84 84),(R u107 (R u75 Z526 75) 107),(R u107 (R u75 Z526 75) 107)⟩,⟨Z1584,(R Z5634 u117 117),Z1584,Z1584⟩,⟨Z2581,(R Z6995 u28 28),Z2581,Z2581⟩,Z3760⟩,⟨⟨(R u75 (R u71 Z742 71) 75),(R Z5224 u93 93),(R u75 (R u71 Z742 71) 75),(R u75 (R u71 Z742 71) 75)⟩,⟨Z1758,(R Z5848 u117 117),Z1758,Z1758⟩,⟨(R u120 (R (R Z2926 u116 116) u118 118) 120),(R Z7596 u28 28),(R u120 (R (R Z2926 u116 116) u118 118) 120),(R u120 (R (R Z2926 u116 116) u118 118) 120)⟩,(R (R Z4184 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4779,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1077,(R Z5371 u90 90),Z1077,Z1077⟩,⟨(R u120 (R u104 Z2076 104) 120),Z6407,(R u120 (R u104 Z2076 104) 120),(R u120 (R u104 Z2076 104) 120)⟩,Z3325⟩,⟨⟨(R u71 Z331 71),(R (R (R Z5057 u20 20) u84 84) u90 90),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5522 u93 93),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R (R (R u109 Z2345 109) u110 110) u125 125),Z6698,(R (R (R u109 Z2345 109) u110 110) u125 125),(R (R (R u109 Z2345 109) u110 110) u125 125)⟩,Z3574⟩,⟨⟨(R u75 Z578 75),(R (R Z5141 u20 20) u84 84),(R u75 Z578 75),(R u75 Z578 75)⟩,⟨Z1638,Z5665,Z1638,Z1638⟩,⟨Z2635,(R Z7172 u116 116),Z2635,Z2635⟩,Z3818⟩,⟨⟨(R u78 Z787 78),Z5248,(R u78 Z787 78),(R u78 Z787 78)⟩,⟨(R u107 Z1808 107),(R Z5990 u28 28),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R u121 Z2957 121),Z7667,(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4307 u90 90)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4803,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1127 u118 118),(R (R Z5417 u90 90) u127 127),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2177,Z6478,Z2177,Z2177⟩,Z3373⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R (R (R Z5076 u20 20) u84 84) u90 90),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨Z1376,(R (R Z5550 u93 93) u127 127),Z1376,Z1376⟩,⟨Z2454,Z6859,Z2454,Z2454⟩,Z3632⟩,⟨⟨Z599,(R (R (R Z5177 u20 20) u84 84) u127 127),Z599,Z599⟩,⟨(R u1 Z1672 1),Z5711,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2669,(R Z7449 u28 28),Z2669,Z2669⟩,Z3863⟩,⟨⟨(R u65 Z847 65),Z5293,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u104 Z1851 104),Z6078,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u57 Z3031 57),Z7719,(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R Z4399 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4828,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1165 71),Z5452,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2253,Z6531,Z2253,Z2253⟩,Z3445⟩,⟨⟨Z456,(R (R Z5097 u20 20) u84 84),Z456,Z456⟩,⟨(R Z1469 u30 30),(R Z5594 u117 117),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R Z2503 u110 110),Z6895,(R Z2503 u110 110),(R Z2503 u110 110)⟩,Z3706⟩,⟨⟨(R (R u78 Z700 78) u110 110),(R Z5201 u90 90),(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨Z1735,Z5769,Z1735,Z1735⟩,⟨(R u62 Z2789 62),Z7553,(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z3886⟩,⟨⟨(R Z888 u20 20),(R Z5321 u90 90),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R Z1945 u40 40),(R Z6254 u28 28),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R Z3119 u116 116),(R (R Z7764 u28 28) u116 116),(R Z3119 u116 116),(R Z3119 u116 116)⟩,Z4473⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4762 u20 20) u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z969 u67 67),(R (R Z5351 u90 90) u127 127),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R u71 Z2019 71),Z6367,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z3302 126),(R Z7828 u116 116),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4864 u117 117),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u120 Z1228 120),(R Z5502 u127 127),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u107 Z2277 107),(R Z6622 u116 116),(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3545⟩,⟨⟨(R u75 (R Z540 u67 67) 75),(R (R (R Z5123 u20 20) u84 84) u117 117),(R u75 (R Z540 u67 67) 75),(R u75 (R Z540 u67 67) 75)⟩,⟨(R (R Z1602 u93 93) u127 127),(R Z5642 u127 127),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨Z2586,Z7009,Z2586,Z2586⟩,Z3776⟩,⟨⟨(R u75 (R u71 Z749 71) 75),(R (R Z5231 u93 93) u117 117),(R u75 (R u71 Z749 71) 75),(R u75 (R u71 Z749 71) 75)⟩,⟨Z1762,(R (R Z5859 u117 117) u127 127),Z1762,Z1762⟩,⟨(R u57 Z2941 57),Z7631,(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4199 u93 93)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4785 u90 90) u93 93),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1086,(R Z5380 u90 90),Z1086,Z1086⟩,⟨Z2140,Z6426,Z2140,Z2140⟩,Z3331⟩,⟨⟨(R u7 Z335 7),(R (R Z5061 u20 20) u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1362 u11 11) u28 28),(R Z5530 u93 93),(R (R Z1362 u11 11) u28 28),(R (R Z1362 u11 11) u28 28)⟩,⟨(R u62 Z2362 62),Z6785,(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3591⟩,⟨⟨(R u75 Z582 75),(R (R Z5146 u20 20) u84 84),(R u75 Z582 75),(R u75 Z582 75)⟩,⟨Z1646,(R Z5671 u127 127),Z1646,Z1646⟩,⟨Z2652,Z7339,Z2652,Z2652⟩,Z3825⟩,⟨⟨(R u78 Z796 78),Z5258,(R u78 Z796 78),(R u78 Z796 78)⟩,⟨Z1821,Z6014,Z1821,Z1821⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7674,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,(R Z4316 u93 93)⟩⟩,⟨⟨⟨Z141,(R Z4809 u117 117),Z141,Z141⟩,⟨(R u7 Z1135 7),(R (R Z5427 u93 93) u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z2187 u105 105) u110 110),(R Z6493 u28 28),(R (R Z2187 u105 105) u110 110),(R (R Z2187 u105 105) u110 110)⟩,Z3384⟩,⟨⟨Z387,(R (R (R Z5082 u20 20) u84 84) u90 90),Z387,Z387⟩,⟨(R u75 Z1386 75),(R Z5570 u93 93),(R u75 Z1386 75),(R u75 Z1386 75)⟩,⟨Z2467,(R Z6879 u116 116),Z2467,Z2467⟩,Z3644⟩,⟨⟨(R u109 (R u78 Z629 78) 109),(R (R (R Z5182 u20 20) u84 84) u127 127),(R u109 (R u78 Z629 78) 109),(R u109 (R u78 Z629 78) 109)⟩,⟨(R u65 Z1698 65),Z5732,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2691 u20 20) u56 56),(R Z7472 u116 116),(R (R Z2691 u20 20) u56 56),(R (R Z2691 u20 20) u56 56)⟩,Z3873⟩,⟨⟨(R u65 Z854 65),(R Z5299 u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u104 Z1862 104),Z6098,(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z7737 u28 28),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩,(R (R Z4419 u93 93) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4837 u127 127),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1172 71),Z5458,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2257,(R Z6546 u28 28),Z2257,Z2257⟩,Z3471⟩,⟨⟨(R Z466 u14 14),(R (R (R Z5102 u20 20) u84 84) u93 93),(R Z466 u14 14),(R Z466 u14 14)⟩,⟨(R u126 Z1541 126),Z5601,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u57 Z2518 57),Z6900,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3712⟩,⟨⟨(R (R u78 Z704 78) u110 110),(R (R Z5207 u90 90) u127 127),(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨Z1741,(R Z5775 u117 117),Z1741,Z1741⟩,⟨Z2836,Z7571,Z2836,Z2836⟩,Z3999⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z5328 u90 90) u93 93),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1957,Z6306,Z1957,Z1957⟩,⟨(R u62 (R u57 Z3125 57) 62),Z7769,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩,(R Z4587 u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27853 ok27853)
