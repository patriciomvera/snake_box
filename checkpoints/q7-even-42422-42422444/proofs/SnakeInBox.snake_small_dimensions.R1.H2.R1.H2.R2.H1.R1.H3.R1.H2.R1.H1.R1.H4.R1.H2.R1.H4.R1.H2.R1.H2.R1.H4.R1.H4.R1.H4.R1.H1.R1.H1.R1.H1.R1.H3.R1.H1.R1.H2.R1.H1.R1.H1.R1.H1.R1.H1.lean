import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s39397 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 85770966892568) (lf 972859988789870600) (lf 90117)) (node (lf 125355869642884) (lf 105563585773596) (lf 972874282441424944) (lf 125355869642884)) (node (lf 182524098199620) (lf 105557411708980) (lf 182524098199620) (lf 182524098199620)) (node (lf 61030076833871) (lf 137998775795720) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 1663115) (lf 105557411659787) (lf 7010429357724455305228) (lf 1663115)) (node (lf 11879702695) (lf 954848890023739420) (lf 11879702695) (lf 11879702695)) (node (lf 121510330671253) (lf 8456585268) (lf 121510330671253) (lf 121510330671253)) (node (lf 206716307161192) (lf 137998642249748) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 46732801155093) (lf 1080987064931844192) (lf 828753600833699860) (lf 46732801155093)) (node (lf 12886417590) (lf 14362001466) (lf 12886417590) (lf 12886417590)) (node (lf 1558297154224275482) (lf 1117019159478976570) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3162395) (lf 1130507971080994852) (lf 3162395) (lf 3162395))) (node (node (lf 86322065875085) (lf 4832313368) (lf 96761721258016) (lf 86322065875085)) (node (lf 1017928978064244931) (lf 16644030584) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 1876069) (lf 8855392030659290234956) (lf 1876069) (lf 1876069)) (node (lf 3473749) (lf 1103489673596534846) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1597573) (lf 117656804573208) (lf 765702099425329160) (lf 1597573)) (node (lf 1400875) (lf 8043555121041219354652) (lf 130854232637544) (lf 1400875)) (node (lf 130305886822541) (lf 963875879145439284) (lf 130305886822541) (lf 130305886822541)) (node (lf 16175194349) (lf 16844898312) (lf 16175194349) (lf 16175194349))) (node (node (lf 253969) (lf 105557411708939) (lf 972854491231813644) (lf 253969)) (node (lf 11216124835161333678096) (lf 1080949679992946716) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 103367511432038939215151126) (lf 981884780365283382) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 69826438225983) (lf 1130514567211335702) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 84023517438318590189256710) (lf 1026906483658555416) (lf 999880487445512212) (lf 84023517438318590189256710)) (node (lf 532533) (lf 12885770304) (lf 532533) (lf 532533)) (node (lf 15101304989) (lf 8265096213702441074752) (lf 15101304989) (lf 15101304989)) (node (lf 3260711) (lf 1130507971215212582) (lf 3260711) (lf 3260711))) (node (node (lf 6375596055) (lf 117653516124184) (lf 828753601907441700) (lf 6375596055)) (node (lf 125908377247941) (lf 7084369473998944649260) (lf 125908377247941) (lf 125908377247941)) (node (lf 61029942616103) (lf 8855446078252865290324) (lf 61029942616103) (lf 61029942616103)) (node (lf 3375457) (lf 1130534361507938372) (lf 3375457) (lf 3375457)))) (node (node (node (lf 4630585349) (lf 981870490002604060) (lf 12348604424) (lf 4630585349)) (node (lf 26941055131685) (lf 85770363109404) (lf 111057654333510) (lf 26941055131685)) (node (lf 16107962512) (lf 136347495497780) (lf 16107962512) (lf 16107962512)) (node (lf 2056439) (lf 1130493675819008012) (lf 2056439) (lf 2056439))) (node (node (lf 1302663) (lf 136348770959418) (lf 101164465848332) (lf 1302663)) (node (lf 3959873587) (lf 131952938975276) (lf 3959873587) (lf 3959873587)) (node (lf 48934106603545) (lf 105560230330426) (lf 48934106603545) (lf 48934106603545)) (node (lf 3449251) (lf 134700509741082) (lf 3449251) (lf 3449251))) (node (node (lf 48929945346057) (lf 16107044888) (lf 747680006213517334) (lf 48929945346057)) (node (lf 96114251527134608856825886) (lf 126457528238156) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 105784551419033653416149022) (lf 105561572851776) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3424567) (lf 1130514568553513002) (lf 3424567) (lf 3424567))) (node (node (lf 87046200935750735069642768) (lf 1035944469373550616) (lf 855785095410728998) (lf 87046200935750735069642768)) (node (lf 98531217821732469624815622) (lf 8043645201829859950636) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 57731273498697) (lf 1008923972731666518) (lf 57731273498697) (lf 57731273498697)) (node (lf 3457387) (lf 138003608305758) (lf 3457387) (lf 3457387)))) (node (node (node (lf 581639) (lf 14362402902) (lf 130849266253832) (lf 581639)) (node (lf 1062946280693907620) (lf 7527136358968959959068) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1744981) (lf 1035945568885194804) (lf 1744981) (lf 1744981)) (node (lf 8121147495) (lf 1130488178797658132) (lf 8121147495) (lf 8121147495))) (node (node (lf 1812111379) (lf 981902375571374166) (lf 7969687075554907602964) (lf 1812111379)) (node (lf 105015777091735) (lf 16643981364) (lf 105015777091735) (lf 105015777091735)) (node (lf 66526426767385) (lf 112158642372666) (lf 66526426767385) (lf 66526426767385)) (node (lf 3162383) (lf 138001863180320) (lf 3162383) (lf 3162383))) (node (node (lf 85232590957989897477251082) (lf 4832264216) (lf 7969903249436533407766) (lf 85232590957989897477251082)) (node (lf 106115624272048) (lf 126458870415456) (lf 106115624272048) (lf 106115624272048)) (node (lf 1585320401457315872) (lf 117656200593480) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3293511) (lf 138000521297968) (lf 3293511) (lf 3293511))) (node (node (lf 12013854883) (lf 119855223881752) (lf 8781559997477323096102) (lf 12013854883)) (node (lf 1663051) (lf 954857687458938924) (lf 1663051) (lf 1663051)) (node (lf 16175177933) (lf 1035953267077333092) (lf 16175177933) (lf 16175177933)) (node (lf 3424633) (lf 81366008102920) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 548871) (lf 196619) (lf 84664543035400) (lf 548871)) (node (lf 10846928735012479320070) (lf 119857237147676) (lf 104465953521726) (lf 10846928735012479320070)) (node (lf 14832738507) (lf 117653516009524) (lf 14832738507) (lf 14832738507)) (node (lf 110620845065368920025317422) (lf 134701180551176) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 81000833945388945089052676) (lf 119852807651339) (lf 7969660049559096819724) (lf 81000833945388945089052676)) (node (lf 12819226795) (lf 8265105201110486532124) (lf 12819226795) (lf 12819226795)) (node (lf 9003002017000365523092) (lf 100060390441014) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 136905708437720) (lf 1103472078725873686) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 117108525670547) (lf 125352782102539) (lf 765693307493105684) (lf 117108525670547)) (node (lf 136352328261814) (lf 15435874362) (lf 136352328261814) (lf 136352328261814)) (node (lf 122610245001371) (lf 136347898544186) (lf 122610245001371) (lf 122610245001371)) (node (lf 3293467) (lf 137999715713060) (lf 3293467) (lf 3293467))) (node (node (lf 120956816408716) (lf 131948912001048) (lf 118759604551712) (lf 120956816408716)) (node (lf 55530236715075) (lf 94562832252972) (lf 55530236715075) (lf 55530236715075)) (node (lf 1603338648727339044) (lf 9150548943038434689100) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3424599) (lf 1130522266477199422) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1597575) (lf 123154631229464) (lf 882796790993436680) (lf 1597575)) (node (lf 58827831894059) (lf 85765799706652) (lf 104460584534078) (lf 58827831894059)) (node (lf 7449731147) (lf 1035933474257109044) (lf 7449731147) (lf 7449731147)) (node (lf 132507124990128) (lf 134705073340424) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 385035) (lf 119855827861562) (lf 738667311682322444) (lf 385035)) (node (lf 106114751766673) (lf 11543150636) (lf 106114751766673) (lf 106114751766673)) (node (lf 135804250415255) (lf 981884782781349942) (lf 135804250415255) (lf 135804250415255)) (node (lf 1720444884026638398) (lf 134700241584150) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 118209782145171) (lf 1116978477548142616) (lf 972858890352525332) (lf 118209782145171)) (node (lf 434205) (lf 13690830920) (lf 434205) (lf 434205)) (node (lf 8265136760400524181660) (lf 981890278997311552) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3195179) (lf 1130514568285077542) (lf 3195179) (lf 3195179))) (node (node (lf 14966579355) (lf 126450682888216) (lf 7231916400593078714404) (lf 14966579355)) (node (lf 1026937276964839618) (lf 963864884029112364) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 108203214782563847118798918) (lf 8855473099850629562452) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3514795) (lf 138003608223814) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4630683653) (lf 11543830572) (lf 104458302767112) (lf 4630683653)) (node (lf 24741897609229) (lf 864776894657544220) (lf 122052770775110) (lf 24741897609229)) (node (lf 5704933395) (lf 1008918473160097844) (lf 5704933395) (lf 5704933395)) (node (lf 2056419) (lf 134702523580428) (lf 2056419) (lf 2056419))) (node (node (lf 1187857) (lf 105562176553024) (lf 909804097522712588) (lf 1187857)) (node (lf 3557187621) (lf 475188) (lf 3557187621) (lf 3557187621)) (node (lf 66526426882121) (lf 112155286896698) (lf 66526426882121) (lf 66526426882121)) (node (lf 3383707) (lf 1130525562596212762) (lf 3383707) (lf 3383707))) (node (node (lf 48930482233353) (lf 94561892663320) (lf 7969759134248457289750) (lf 48930482233353)) (node (lf 106115691372703) (lf 125358553464916) (lf 106115691372703) (lf 106115691372703)) (node (lf 123710025195735) (lf 1117004865827602504) (lf 123710025195735) (lf 123710025195735)) (node (lf 3244351) (lf 138000118644778) (lf 3244351) (lf 3244351))) (node (node (lf 2617548835) (lf 116556688949272) (lf 972878685722574886) (lf 2617548835)) (node (lf 57729259987013) (lf 864785693569187884) (lf 57729259987013) (lf 57729259987013)) (node (lf 66528037642341) (lf 9150593986731289870426) (lf 66528037642341) (lf 66528037642341)) (node (lf 3342703) (lf 666609712007053320) (lf 3342703) (lf 3342703)))) (node (node (node (lf 9739988966106397196292) (lf 16644137080) (lf 118754235842568) (lf 9739988966106397196292)) (node (lf 1433647) (lf 864776897476165660) (lf 1433647) (lf 1433647)) (node (lf 1531272257522516036) (lf 1035947767908483124) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 8523800663) (lf 1130494775867523092) (lf 8523800663) (lf 8523800663))) (node (node (lf 10403094675) (lf 1035945571099918422) (lf 101165002129428) (lf 10403094675)) (node (lf 105015642841255) (lf 12214403126) (lf 105015642841255) (lf 105015642841255)) (node (lf 136903762043093) (lf 1035945568885194810) (lf 136903762043093) (lf 136903762043093)) (node (lf 3293455) (lf 138003205521440) (lf 3293455) (lf 3293455))) (node (node (lf 120407060603027) (lf 119852807651352) (lf 999881587628425238) (lf 120407060603027)) (node (lf 12953518256) (lf 131956697071716) (lf 12953518256) (lf 12953518256)) (node (lf 15101305049) (lf 1026943867054456904) (lf 15101305049) (lf 15101305049)) (node (lf 3162443) (lf 134703329247300) (lf 3162443) (lf 3162443))) (node (node (lf 8338730055520019054755) (lf 1117015860944044056) (lf 792726997603581994) (lf 8338730055520019054755)) (node (lf 58829979607107) (lf 8486484153190006341676) (lf 58829979607107) (lf 58829979607107)) (node (lf 15906480301) (lf 1117019159479009382) (lf 15906480301) (lf 15906480301)) (node (lf 3539321) (lf 882786895388639240) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 286739) (lf 9060171800) (lf 96760244731912) (lf 286739)) (node (lf 88859811120685952352403462) (lf 10469851164) (lf 107764488405060) (lf 88859811120685952352403462)) (node (lf 121509793849485) (lf 126450682773556) (lf 121509793849485) (lf 121509793849485)) (node (lf 131957436235950) (lf 134701985955848) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 112710479093893) (lf 136348502523956) (lf 6051207673089068548108) (lf 112710479093893)) (node (lf 16040583343) (lf 981870489130188828) (lf 16040583343) (lf 16040583343)) (node (lf 52232775720983) (lf 100062672142390) (lf 52232775720983) (lf 52232775720983)) (node (lf 2056411) (lf 1130500273559961622) (lf 2056411) (lf 2056411))) (node (node (lf 116558702747794) (lf 774704900767711256) (lf 972878684514615316) (lf 116558702747794)) (node (lf 3959775259) (lf 1032250) (lf 3959775259) (lf 3959775259)) (node (lf 9224362949183415074970) (lf 1080969471201968192) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3277089) (lf 1130525563267301412) (lf 3277089) (lf 3277089))) (node (node (lf 2214846491) (lf 981890277923356696) (lf 111055641034784) (lf 2214846491)) (node (lf 55530236715013) (lf 1008900880973856812) (lf 55530236715013) (lf 55530236715013)) (node (lf 125909316706469) (lf 9150593979034708475980) (lf 125909316706469) (lf 125909316706469)) (node (lf 3359067) (lf 134703328313412) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1335443) (lf 131950455947288) (lf 91266444738568) (lf 1335443)) (node (lf 90068884532267570048622602) (lf 954848888547082268) (lf 972885277557702724) (lf 90068884532267570048622602)) (node (lf 16175079629) (lf 105561572507700) (lf 16175079629) (lf 16175079629)) (node (lf 811059) (lf 138004682096648) (lf 811059) (lf 811059))) (node (node (lf 647215) (lf 126452897726522) (lf 7969759128750899150860) (lf 647215)) (node (lf 864788446912544912) (lf 112161729380396) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 9076798002144061571222) (lf 100064014712886) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3219847) (lf 1130493676758532122) (lf 3219847) (lf 3219847))) (node (node (lf 963870385950048390) (lf 475160) (lf 882787994900365334) (lf 963870385950048390)) (node (lf 35738356244527) (lf 15435874376) (lf 35738356244527) (lf 35738356244527)) (node (lf 69825498701911) (lf 8486511185782886891584) (lf 69825498701911) (lf 69825498701911)) (node (lf 3178801) (lf 1103512761730449446) (lf 3178801) (lf 3178801))) (node (node (lf 999903581552459926) (lf 8456306712) (lf 101166076461092) (lf 999903581552459926)) (node (lf 8412670172895966150788) (lf 1035922479140782124) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 135255904018658) (lf 1080980467258097748) (lf 135255904018658) (lf 135255904018658)) (node (lf 3457381) (lf 138004682096710) (lf 3457381) (lf 3457381)))) (node (node (node (lf 13221601413) (lf 1138740) (lf 972885277557686280) (lf 13221601413)) (node (lf 97318390292621) (lf 963856087936090140) (lf 999910174930747466) (lf 97318390292621)) (node (lf 14295916739) (lf 981901273039798324) (lf 14295916739) (lf 14295916739)) (node (lf 1859763) (lf 134699570216972) (lf 1859763) (lf 1859763))) (node (node (lf 2214731785) (lf 123154362794056) (lf 6124994653782087483412) (lf 2214731785)) (node (lf 30239992635415) (lf 14227767348) (lf 30239992635415) (lf 30239992635415)) (node (lf 66526963769429) (lf 123151745351738) (lf 66526963769429) (lf 66526963769429)) (node (lf 3260681) (lf 137999715434528) (lf 3260681) (lf 3260681))) (node (node (lf 50029859676187) (lf 981879282806915096) (lf 972878684648833046) (lf 50029859676187)) (node (lf 105565935485086) (lf 125358687682646) (lf 105565935485086) (lf 105565935485086)) (node (lf 123160269373654) (lf 1080980466318344264) (lf 123160269373654) (lf 123160269373654)) (node (lf 3547567) (lf 1103489672657010736) (lf 3547567) (lf 3547567))) (node (node (lf 3422871587) (lf 1035945568885194776) (lf 882796791127900198) (lf 3422871587)) (node (lf 57729259986953) (lf 963864884029227052) (lf 57729259986953) (lf 57729259986953)) (node (lf 61030076801067) (lf 1080983764853407834) (lf 61030076801067) (lf 61030076801067)) (node (lf 3482023) (lf 765688905285599240) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1138699) (lf 94567328596012) (lf 5534689831825006821388) (lf 1138699)) (node (lf 7449485359) (lf 954848888547246108) (lf 7449485359) (lf 7449485359)) (node (lf 1531272257522401300) (lf 1026943867054456884) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 16712130791) (lf 138001058529300) (lf 16712130791) (lf 16712130791))) (node (node (lf 12013723795) (lf 1008926172627337306) (lf 972858889278324756) (lf 12013723795)) (node (lf 135802505322647) (lf 126456051843126) (lf 135802505322647) (lf 135802505322647)) (node (lf 123159866687700) (lf 119853881704506) (lf 123159866687700) (lf 123159866687700)) (node (lf 3227925) (lf 16845176864) (lf 3227925) (lf 3227925))) (node (node (lf 981870491076804746) (lf 7113965592) (lf 828753601236353050) (lf 981870491076804746)) (node (lf 5033746499) (lf 131956831289446) (lf 5033746499) (lf 5033746499)) (node (lf 7181475939) (lf 126450951569480) (lf 7181475939) (lf 7181475939)) (node (lf 3375437) (lf 138002266783818) (lf 3375437) (lf 3375437))) (node (node (lf 10773348923200854310916) (lf 1117019159478976536) (lf 7453340383171314171946) (lf 10773348923200854310916)) (node (lf 120410282221763) (lf 9150593961442522431532) (lf 120410282221763) (lf 120410282221763)) (node (lf 69826572574827) (lf 1117024657037197418) (lf 69826572574827) (lf 69826572574827)) (node (lf 3359103) (lf 999880487445102600) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 1106053) (lf 4832034827) (lf 111055640723464) (lf 1106053)) (node (lf 1035923583015338118) (lf 774704901707366428) (lf 972888582535184458) (lf 1035923583015338118)) (node (lf 13758931085) (lf 8456192052) (lf 13758931085) (lf 13758931085)) (node (lf 62129856913457) (lf 138001460477960) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 7526974222789667537028) (lf 100059450884107) (lf 7969669056758351577100) (lf 7526974222789667537028)) (node (lf 62125695672337) (lf 1008892086894460956) (lf 62125695672337) (lf 62125695672337)) (node (lf 52232641372183) (lf 8043645207327418089526) (lf 52232641372183) (lf 52232641372183)) (node (lf 2007261) (lf 1103489670912180246) (lf 2007261) (lf 2007261))) (node (node (lf 1237015) (lf 85766739034136) (lf 7969876226739257507860) (lf 1237015)) (node (lf 532539) (lf 119859653066816) (lf 532539) (lf 532539)) (node (lf 14832853197) (lf 8265060184905422045248) (lf 14832853197) (lf 14832853197)) (node (lf 3227941) (lf 1130496976098770982) (lf 3227941) (lf 3227941))) (node (node (lf 2080595991) (lf 1116998268757737496) (lf 111057654333472) (lf 2080595991)) (node (lf 97926681115941660810297348) (lf 1080958476085526572) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 9003074083391570215076) (lf 1117004866230616140) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3490139) (lf 1130525565414785092) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1089541) (lf 85765799510027) (lf 93463186325512) (lf 1089541)) (node (lf 95669055742090) (lf 1035913683047710748) (lf 972885278631592004) (lf 95669055742090)) (node (lf 16107962572) (lf 119852807815220) (lf 16107962572) (lf 16107962572)) (node (lf 2056437) (lf 1130488178260787212) (lf 2056437) (lf 2056437))) (node (node (lf 1302673) (lf 9329000506) (lf 792710507210866700) (lf 1302673)) (node (lf 1080969475564880016) (lf 123156845821996) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 1777753) (lf 954868679756480570) (lf 1777753) (lf 1777753)) (node (lf 3285391) (lf 134702523695130) (lf 3285391) (lf 3285391))) (node (node (lf 13745439023113) (lf 15033171992) (lf 6272631657866327261206) (lf 13745439023113)) (node (lf 69823350956079) (lf 1032264) (lf 69823350956079) (lf 69823350956079)) (node (lf 69825364451415) (lf 1008911878103760960) (lf 69825364451415) (lf 69825364451415)) (node (lf 3309873) (lf 138001058709546) (lf 3309873) (lf 3309873))) (node (node (lf 35736342700049) (lf 963886874261880856) (lf 8781623046772594769956) (lf 35736342700049)) (node (lf 56630151028807) (lf 94566456180780) (lf 56630151028807) (lf 56630151028807)) (node (lf 135255904018598) (lf 981902374967394390) (lf 135255904018598) (lf 135255904018598)) (node (lf 3424615) (lf 1130534361910591562) (lf 3424615) (lf 3424615)))) (node (node (node (lf 1105927) (lf 475147) (lf 111055641034760) (lf 1105927)) (node (lf 130304007577765) (lf 1080949679992553500) (lf 130304007577765) (lf 130304007577765)) (node (lf 14430134419) (lf 1080980466318344244) (lf 14430134419) (lf 14430134419)) (node (lf 2007269) (lf 134699570495500) (lf 2007269) (lf 2007269))) (node (node (lf 1187981) (lf 963886877550231636) (lf 675621312663830548) (lf 1187981)) (node (lf 105015777091763) (lf 15301640244) (lf 105015777091763) (lf 105015777091763)) (node (lf 66526426865689) (lf 8456306746) (lf 66526426865689) (lf 66526426865689)) (node (lf 3244301) (lf 16443179040) (lf 3244301) (lf 3244301))) (node (node (lf 50031738740763) (lf 94566456066072) (lf 882787997316579350) (lf 50031738740763)) (node (lf 4362592305) (lf 14630600794) (lf 4362592305) (lf 4362592305)) (node (lf 122610177982622) (lf 1008923970718318664) (lf 122610177982622) (lf 122610177982622)) (node (lf 3162439) (lf 1130514568956166192) (lf 3162439) (lf 3162439))) (node (node (lf 11476967587) (lf 117656200593432) (lf 972868784883286054) (lf 11476967587)) (node (lf 57730333745161) (lf 8265060173910305767468) (lf 57730333745161) (lf 57730333745161)) (node (lf 1630363545428901930) (lf 1080987063388291168) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3506547) (lf 972854491231649800) (lf 3506547) (lf 3506547)))) (node (node (node (lf 614411) (lf 94566456066059) (lf 6124985642184786214924) (lf 614411)) (node (lf 4228243495) (lf 1116978477548503068) (lf 4228243495) (lf 4228243495)) (node (lf 117112149942421) (lf 1080990361923141684) (lf 117112149942421) (lf 117112149942421)) (node (lf 16577781943) (lf 137998641971220) (lf 16577781943) (lf 16577781943))) (node (node (lf 7748434236364146507923) (lf 119855828156506) (lf 6493992585651732906004) (lf 7748434236364146507923)) (node (lf 9076626847213796245654) (lf 12885426234) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1794139) (lf 1117015860944044090) (lf 1794139) (lf 1794139)) (node (lf 3277079) (lf 1130496975964553252) (lf 3277079) (lf 3277079))) (node (node (lf 18143888236557) (lf 100059450884120) (lf 101166210138144) (lf 18143888236557)) (node (lf 14161584323) (lf 16643981418) (lf 14161584323) (lf 14161584323)) (node (lf 15369789603) (lf 8456585288) (lf 15369789603) (lf 15369789603)) (node (lf 3490125) (lf 138003608961118) (lf 3490125) (lf 3490125))) (node (node (lf 125355869642914) (lf 94568469331996) (lf 101166881767472) (lf 125355869642914)) (node (lf 981896882577490058) (lf 100059450884148) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 62129856897103) (lf 137998104625160) (lf 62129856897103) (lf 62129856897103)) (node (lf 3506559) (lf 792716001010696200) (lf 3506559) (lf 3506559)))))) (node (node (node (node (node (lf 155653) (lf 85763786211339) (lf 999881586956746760) (lf 155653)) (node (lf 1368103) (lf 112160655638556) (lf 972874283515314224) (lf 1368103)) (node (lf 182524098199564) (lf 4832313396) (lf 182524098199564) (lf 182524098199564)) (node (lf 69826438324303) (lf 137999044263944) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1155085) (lf 9060286516) (lf 7231790286609372577804) (lf 1155085)) (node (lf 12819243183) (lf 9150539909450900865052) (lf 12819243183) (lf 12819243183)) (node (lf 9003002018649834406084) (lf 1117024657037197364) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 206716307161176) (lf 1130534358286712852) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 46732801187861) (lf 1117015861950873696) (lf 747678906701889556) (lf 46732801187861)) (node (lf 136352328261814) (lf 14630469690) (lf 136352328261814) (lf 136352328261814)) (node (lf 1558297154224209946) (lf 126452293746746) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3195163) (lf 1103489671851704356) (lf 3195163) (lf 3195163))) (node (node (lf 121506572181645) (lf 116553870163992) (lf 104465953177632) (lf 121506572181645)) (node (lf 1613893) (lf 819749693805723692) (lf 1613893) (lf 1613893)) (node (lf 55531981545509) (lf 9150539935839179931724) (lf 55531981545509) (lf 55531981545509)) (node (lf 3490133) (lf 1130511271360757822) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1138823) (lf 117653515730955) (lf 792723697592205320) (lf 1138823)) (node (lf 58827026571307) (lf 8412490002516081475612) (lf 882809985267433534) (lf 58827026571307)) (node (lf 8707854107422429315212) (lf 981890277923356724) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132507192107185) (lf 138002265882632) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 385041) (lf 112155286781963) (lf 76972793528332) (lf 385041)) (node (lf 106114751783085) (lf 1116978477548781596) (lf 106114751783085) (lf 106114751783085)) (node (lf 122610110882003) (lf 1008906378532159542) (lf 122610110882003) (lf 122610110882003)) (node (lf 1720444884563640414) (lf 1130522263792844822) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 84023517546408279848181766) (lf 1035913683047514136) (lf 81370840350740) (lf 84023517546408279848181766)) (node (lf 532525) (lf 131954281152576) (lf 532525) (lf 532525)) (node (lf 14832804045) (lf 9150539929242110165056) (lf 14832804045) (lf 14832804045)) (node (lf 3309863) (lf 1130511269750145062) (lf 3309863) (lf 3309863))) (node (node (lf 6375858207) (lf 119852807815192) (lf 765702101304426532) (lf 6375858207)) (node (lf 117111747289221) (lf 819749695013699628) (lf 117111747289221) (lf 117111747289221)) (node (lf 57731273252903) (lf 9150593983432754987092) (lf 57731273252903) (lf 57731273252903)) (node (lf 3408225) (lf 138002265882694) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1409392645) (lf 1026906486007955484) (lf 118759604551688) (lf 1409392645)) (node (lf 3288703019) (lf 819740897981153308) (lf 1071967769371164742) (lf 3288703019)) (node (lf 1728595) (lf 8456306740) (lf 1728595) (lf 1728595)) (node (lf 2023651) (lf 1130494775330652172) (lf 2023651) (lf 2023651))) (node (node (lf 1433735) (lf 9060728890) (lf 882782497476739084) (lf 1433735)) (node (lf 12282388643) (lf 136350985551916) (lf 12282388643) (lf 12282388643)) (node (lf 53332287348809) (lf 1080969471201902650) (lf 53332287348809) (lf 53332287348809)) (node (lf 3482023) (lf 137999044624410) (lf 3482023) (lf 3482023))) (node (node (lf 18143619751945) (lf 16643981336) (lf 7969741119849947774998) (lf 18143619751945)) (node (lf 96114251527134608588390430) (lf 136353133035596) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 105785658228184424664121374) (lf 1080969472141819968) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3522871) (lf 1130522265135022122) (lf 3522871) (lf 3522871))) (node (node (lf 87046201075363972919820304) (lf 116555346771992) (lf 882806693175001126) (lf 87046201075363972919820304)) (node (lf 98531217821735768226848774) (lf 8265006130714777223212) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 66528037642343) (lf 1035945569153761366) (lf 66528037642343) (lf 66528037642343)) (node (lf 3506539) (lf 1130534363252768862) (lf 3506539) (lf 3506539)))) (node (node (node (lf 1237127) (lf 15033491552) (lf 972888576092618760) (lf 1237127)) (node (lf 1062946280693907596) (lf 7822284264148849655836) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 48933972369429) (lf 1117010363385823284) (lf 48933972369429) (lf 48933972369429)) (node (lf 8121147479) (lf 137998641659924) (lf 8121147479) (lf 8121147479))) (node (node (lf 1812127763) (lf 981902375839809622) (lf 8781343814799604269076) (lf 1812127763)) (node (lf 135802505339063) (lf 1032244) (lf 135802505339063) (lf 135802505339063)) (node (lf 103971162662587912732344344) (lf 1008922871206674490) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3211535) (lf 16442245152) (lf 3211535) (lf 3211535))) (node (node (lf 85232590957989897410068490) (lf 112155286732824) (lf 909809595080851478) (lf 85232590957989897410068490)) (node (lf 106115624272048) (lf 136354475212896) (lf 106115624272048) (lf 106115624272048)) (node (lf 193520556769312) (lf 1008926169741606984) (lf 193520556769312) (lf 193520556769312)) (node (lf 3342663) (lf 1130534360165761072) (lf 3342663) (lf 3342663))) (node (node (lf 15235080355) (lf 1026943867054456856) (lf 972868785957175334) (lf 15235080355)) (node (lf 50032947060803) (lf 9150548925446248644652) (lf 50032947060803) (lf 50032947060803)) (node (lf 16175177901) (lf 1080989262411546724) (lf 16175177901) (lf 16175177901)) (node (lf 3449251) (lf 747678904554258440) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 155659) (lf 3489857543) (lf 84667093172232) (lf 155659)) (node (lf 10847144907794593103878) (lf 123155772080156) (lf 1071961177267748926) (lf 10847144907794593103878)) (node (lf 15906480331) (lf 119852807700532) (lf 15906480331) (lf 15906480331)) (node (lf 110621361578709332299202606) (lf 137999715434504) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 81000834017446539126980612) (lf 125351036878859) (lf 8191020978444014092300) (lf 81000834017446539126980612)) (node (lf 16040452267) (lf 9150548916650155622428) (lf 16040452267) (lf 16040452267)) (node (lf 9003002018649834291348) (lf 981884780365168694) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 136905708437688) (lf 1130493676490096662) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 117108525670533) (lf 126452897923174) (lf 7969786154746709934100) (lf 117108525670533)) (node (lf 16644571321) (lf 868410) (lf 16644571321) (lf 16644571321)) (node (lf 9224371956933029675210) (lf 954868679756546112) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3178785) (lf 1130514568150859812) (lf 3178785) (lf 3178785))) (node (node (lf 990878240020267148) (lf 136347495383064) (lf 12348882976) (lf 990878240020267148)) (node (lf 46734412161093) (lf 954857684640104492) (lf 46734412161093) (lf 46734412161093)) (node (lf 1603336999258325028) (lf 8855419052257054507084) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3178841) (lf 1130525565012131902) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1204363) (lf 125353386082328) (lf 91264163037192) (lf 1204363)) (node (lf 58827831861283) (lf 864776894657495068) (lf 909831585313407038) (lf 58827831861283)) (node (lf 6375989319) (lf 105560230330420) (lf 6375989319) (lf 6375989319)) (node (lf 974947) (lf 138003608223752) (lf 974947) (lf 974947))) (node (node (lf 647179) (lf 119852807700491) (lf 828753600296828940) (lf 647179)) (node (lf 132504104607917) (lf 11543199788) (lf 132504104607917) (lf 132504104607917)) (node (lf 122609976631447) (lf 1008906380545622070) (lf 122609976631447) (lf 122609976631447)) (node (lf 3162371) (lf 137998776467478) (lf 3162371) (lf 3162371))) (node (node (lf 118209782210711) (lf 85770362912792) (lf 999880488116797460) (lf 118209782210711)) (node (lf 368669) (lf 14227767368) (lf 368669) (lf 368669)) (node (lf 1826911) (lf 8855419045659984740416) (lf 1826911) (lf 1826911)) (node (lf 3244331) (lf 1130522264866586662) (lf 3244331) (lf 3244331))) (node (node (lf 12819095703) (lf 7114129432) (lf 792723699068698660) (lf 12819095703)) (node (lf 954875284410613892) (lf 981879282807029804) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 108203214782563847118798886) (lf 1035944470984310868) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3375461) (lf 16442523718) (lf 3375461) (lf 3375461)))) (node (node (node (lf 4630814725) (lf 11543085067) (lf 972881979022753800) (lf 4630814725)) (node (lf 3288703013) (lf 85766739279900) (lf 1071978764487606342) (lf 3288703013)) (node (lf 6107619411) (lf 1080976068271767604) (lf 6107619411) (lf 6107619411)) (node (lf 2056403) (lf 138001058463756) (lf 2056403) (lf 2056403))) (node (node (lf 1140957193) (lf 105561572507659) (lf 8191327223218675843084) (lf 1140957193)) (node (lf 3557072917) (lf 12885426228) (lf 3557072917) (lf 3557072917)) (node (lf 48934106505241) (lf 116553870278714) (lf 48934106505241) (lf 48934106505241)) (node (lf 3178761) (lf 137999044902938) (lf 3178761) (lf 3178761))) (node (node (lf 10330573015638421454868) (lf 94562832187416) (lf 7969786155846221561878) (lf 10330573015638421454868)) (node (lf 864796144030826654) (lf 126458065109076) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 123710025195679) (lf 963886874261880904) (lf 123710025195679) (lf 123710025195679)) (node (lf 3277119) (lf 1130534359763107882) (lf 3277119) (lf 3277119))) (node (node (lf 2885984291) (lf 981902372551442456) (lf 999900283486847014) (lf 2885984291)) (node (lf 40136939708425) (lf 9150449846254446313516) (lf 40136939708425) (lf 40136939708425)) (node (lf 62129454227529) (lf 1035947768177016922) (lf 62129454227529) (lf 62129454227529)) (node (lf 3375473) (lf 693631310173929480) (lf 3375473) (lf 3375473)))) (node (node (node (lf 79791760533807327459983364) (lf 1032203) (lf 1071975465952673800) (lf 79791760533807327459983364)) (node (lf 3288719403) (lf 8855301932278463594524) (lf 3288719403) (lf 3288719403)) (node (lf 1531272257522515988) (lf 119853881704500) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 8523800631) (lf 1130496974890811412) (lf 8523800631) (lf 8523800631))) (node (node (lf 12013707411) (lf 1035945568885194763) (lf 882786895388737556) (lf 12013707411)) (node (lf 105015642841239) (lf 112162400469046) (lf 105015642841239) (lf 105015642841239)) (node (lf 136904298930391) (lf 117654858416186) (lf 136904298930391) (lf 136904298930391)) (node (lf 3326223) (lf 134705073340448) (lf 3326223) (lf 3326223))) (node (node (lf 711654513434574986) (lf 123151745187864) (lf 84667093221402) (lf 711654513434574986)) (node (lf 1597507) (lf 136354743648356) (lf 1597507) (lf 1597507)) (node (lf 123709958095064) (lf 1080987063388209224) (lf 123709958095064) (lf 123709958095064)) (node (lf 3195211) (lf 16443179078) (lf 3195211) (lf 3195211))) (node (node (lf 1351717) (lf 123153758814232) (lf 7969786166841337839658) (lf 1351717)) (node (lf 99739700883462732043010058) (lf 981879283881033772) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1080994217999302828) (lf 126452293779558) (lf 1080994217999302828) (lf 1080994217999302828)) (node (lf 3187075) (lf 81368558239752) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 548883) (lf 3892510731) (lf 12348293128) (lf 548883)) (node (lf 127005875298467) (lf 131951865233436) (lf 118759604551750) (lf 127005875298467)) (node (lf 130305886871693) (lf 7114014772) (lf 130305886871693) (lf 130305886871693)) (node (lf 16108085422) (lf 138000520839176) (lf 16108085422) (lf 16108085422))) (node (node (lf 112711552835717) (lf 136347495333899) (lf 6272568601973985820684) (lf 112711552835717)) (node (lf 8781505959783715651750) (lf 8412724189696705167388) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 48934106488855) (lf 1116992771199549494) (lf 48934106488855) (lf 48934106488855)) (node (lf 2056429) (lf 134702523662358) (lf 2056429) (lf 2056429))) (node (node (lf 116558232961156) (lf 85765396856856) (lf 101165002719252) (lf 116558232961156)) (node (lf 34638576115755) (lf 12885491776) (lf 34638576115755) (lf 34638576115755)) (node (lf 9224371956382669815962) (lf 1116998268757803072) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3293473) (lf 134701181108260) (lf 3293473) (lf 3293473))) (node (node (lf 2214846487) (lf 1026926274868150296) (lf 122052099489824) (lf 2214846487)) (node (lf 55531042086981) (lf 1026915279751774252) (lf 55531042086981) (lf 55531042086981)) (node (lf 1099008066820260036) (lf 9150611993433217990732) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3391835) (lf 138001863196740) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1597587) (lf 136348502523928) (lf 1071947978161569800) (lf 1597587)) (node (lf 90068884532267569981440010) (lf 981870486713958428) (lf 999906875724578884) (lf 90068884532267569981440010)) (node (lf 15101173905) (lf 112155286896692) (lf 15101173905) (lf 15101173905)) (node (lf 679987) (lf 1103463281961631756) (lf 679987) (lf 679987))) (node (node (lf 81605370723245044590002182) (lf 126450682773515) (lf 765688909446594572) (lf 81605370723245044590002182)) (node (lf 1080969475564880044) (lf 116559775957036) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 1108004270019068054) (lf 1116992771602710582) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3227907) (lf 1130494776270176282) (lf 3227907) (lf 3227907))) (node (node (lf 963870386419851398) (lf 12885426200) (lf 82468069965846) (lf 963870386419851398)) (node (lf 69823350956091) (lf 868424) (lf 69823350956091) (lf 69823350956091)) (node (lf 69825498701903) (lf 1008911876761583680) (lf 69825498701903) (lf 69825498701903)) (node (lf 3211569) (lf 1130534359494672422) (lf 3211569) (lf 3211569))) (node (node (lf 35736342732825) (lf 963882476215304216) (lf 7969849213937586257956) (lf 35736342732825)) (node (lf 1026937276964839556) (lf 94565114003500) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 1108016365720846502) (lf 8412697199984778100822) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3506533) (lf 1130522267282505802) (lf 3506533) (lf 3506533)))) (node (node (node (lf 11074183301) (lf 12214255627) (lf 999906875724562440) (lf 11074183301)) (node (lf 95119232770189) (lf 981870486714007580) (lf 1071967769371410506) (lf 95119232770189)) (node (lf 14295916691) (lf 1008922871206674484) (lf 14295916691) (lf 14295916691)) (node (lf 1728691) (lf 137998105100300) (lf 1728691) (lf 1728691))) (node (node (lf 3288473609) (lf 123154631229512) (lf 6493929535256949604372) (lf 3288473609)) (node (lf 34638307581975) (lf 14362001460) (lf 34638307581975) (lf 34638307581975)) (node (lf 53332287332377) (lf 7114129466) (lf 53332287332377) (lf 53332287332377)) (node (lf 3293449) (lf 137999849668640) (lf 3293449) (lf 3293449))) (node (node (lf 32437539397651) (lf 1026915279751708696) (lf 101165136936982) (lf 32437539397651)) (node (lf 864796144030826654) (lf 126458199326806) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1008928926708973726) (lf 1117009263874179144) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3178821) (lf 1130511270421233712) (lf 3178821) (lf 3178821))) (node (node (lf 6644097059) (lf 117654858416152) (lf 8191237165519779430438) (lf 6644097059)) (node (lf 57730333745221) (lf 1008900880974020652) (lf 57730333745221) (lf 57730333745221)) (node (lf 61030076604459) (lf 119855224012890) (lf 61030076604459) (lf 61030076604459)) (node (lf 3359091) (lf 792710503452475400) (lf 3359091) (lf 3359091)))) (node (node (node (lf 106507) (lf 94567060275244) (lf 5682263784414951669772) (lf 106507)) (node (lf 3154468903) (lf 963856087936204828) (lf 3154468903) (lf 3154468903)) (node (lf 119311307530437) (lf 1117015860944044084) (lf 119311307530437) (lf 119311307530437)) (node (lf 16712130775) (lf 1130507970007253012) (lf 16712130775) (lf 16712130775))) (node (node (lf 14161207443) (lf 1035947770123173978) (lf 999880487445200916) (lf 14161207443)) (node (lf 7010591510958326464662) (lf 12214681654) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 136354006221012) (lf 119855223881786) (lf 136354006221012) (lf 136354006221012)) (node (lf 3162391) (lf 138004682096672) (lf 3162391) (lf 3162391))) (node (node (lf 981871590588432522) (lf 131948911951896) (lf 882790194058133530) (lf 981871590588432522)) (node (lf 5570617411) (lf 136354877866086) (lf 5570617411) (lf 5570617411)) (node (lf 7181492323) (lf 1080990361923141704) (lf 7181492323) (lf 7181492323)) (node (lf 3391821) (lf 134704671424600) (lf 3391821) (lf 3391821))) (node (node (lf 125905692565667) (lf 136347495776280) (lf 855777394668585002) (lf 125905692565667)) (node (lf 981896882577490058) (lf 8855473077860397006892) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 62129856929871) (lf 136347898544234) (lf 62129856929871) (lf 62129856929871)) (node (lf 3383707) (lf 81370839941128) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1138821) (lf 9328721944) (lf 118753161641992) (lf 1138821)) (node (lf 1035927981061849222) (lf 7084324429206577840156) (lf 111063023288394) (lf 1035927981061849222)) (node (lf 14832738445) (lf 105557948629044) (lf 14832738445) (lf 14832738445)) (node (lf 202317723713640) (lf 134703328296968) (lf 202317723713640) (lf 202317723713640))) (node (node (lf 7527046280383705464964) (lf 864791188308672523) (lf 693631313126834188) (lf 7527046280383705464964)) (node (lf 11215908654132681342992) (lf 1035913683316555804) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 65427317907479) (lf 8486367065097252634678) (lf 65427317907479) (lf 65427317907479)) (node (lf 1941725) (lf 1130511268676403222) (lf 1941725) (lf 1941725))) (node (node (lf 47832447000599) (lf 963856087935844376) (lf 882786897804951572) (lf 47832447000599)) (node (lf 483381) (lf 123158187999296) (lf 483381) (lf 483381)) (node (lf 14832853149) (lf 8486421113790339317824) (lf 14832853149) (lf 14832853149)) (node (lf 3162407) (lf 1130500274633703462) (lf 3162407) (lf 3162407))) (node (node (lf 4228112411) (lf 105561572507672) (lf 999917870841004064) (lf 4228112411)) (node (lf 117111747289283) (lf 1116987273641361452) (lf 117111747289283) (lf 117111747289283)) (node (lf 1099008066820014244) (lf 8265105231896812109908) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3277151) (lf 134703328591940) (lf 3277151) (lf 3277151)))) (node (node (node (lf 872488965) (lf 954848888546885643) (lf 882802288551657480) (lf 872488965)) (node (lf 94569476931722) (lf 85769020932124) (lf 8781623064364780814404) (lf 94569476931722)) (node (lf 15034056848) (lf 123151745351732) (lf 15034056848) (lf 15034056848)) (node (lf 2007267) (lf 134699569905676) (lf 2007267) (lf 2007267))) (node (node (lf 1433745) (lf 131948912001035) (lf 882806691430170636) (lf 1433745)) (node (lf 1080969475564863632) (lf 125355869110316) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 53332287348821) (lf 981890277923356730) (lf 53332287348821) (lf 53332287348821)) (node (lf 3293443) (lf 138001058578458) (lf 3293443) (lf 3293443))) (node (node (lf 48929945346069) (lf 15301640216) (lf 6493992586751244533782) (lf 48929945346069)) (node (lf 34638576148527) (lf 116561923440716) (lf 34638576148527) (lf 34638576148527)) (node (lf 69825364451407) (lf 1035933474525855808) (lf 69825364451407) (lf 69825364451407)) (node (lf 3391797) (lf 1130507971483648042) (lf 3391797) (lf 3391797))) (node (node (lf 53328528744465) (lf 981901273039798296) (lf 828755801064947750) (lf 53328528744465)) (node (lf 56630687899719) (lf 864785691287486508) (lf 56630687899719) (lf 56630687899719)) (node (lf 1108016365720846502) (lf 1008923971389489238) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3359083) (lf 134704670769240) (lf 3359083) (lf 3359083)))) (node (node (node (lf 73735) (lf 1138746) (lf 118753161953288) (lf 73735)) (node (lf 130304007577741) (lf 1116978477548388380) (lf 130304007577741) (lf 130304007577741)) (node (lf 14698569923) (lf 1117009263874179124) (lf 14698569923) (lf 14698569923)) (node (lf 2007253) (lf 137998105378828) (lf 2007253) (lf 2007253))) (node (node (lf 1450129) (lf 1008922873824018516) (lf 7969669061156398088212) (lf 1450129)) (node (lf 101717107957927) (lf 15435874356) (lf 101717107957927) (lf 101717107957927)) (node (lf 66526963769417) (lf 954875276826345530) (lf 66526963769417) (lf 66526963769417)) (node (lf 3260685) (lf 16845832224) (lf 3260685) (lf 3260685))) (node (node (lf 50031738707987) (lf 100059182432280) (lf 972859988790263830) (lf 50031738707987)) (node (lf 4362592289) (lf 136354072559706) (lf 4362592289) (lf 4362592289)) (node (lf 1843297) (lf 1026938369496236104) (lf 1843297) (lf 1843297)) (node (lf 3211591) (lf 1130522265537675312) (lf 3211591) (lf 3211591))) (node (node (lf 12013838499) (lf 1008926169741606936) (lf 999890383050162214) (lf 12013838499)) (node (lf 12101532535098123534404) (lf 9150503889449974857772) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 1630361895557480490) (lf 1117015860944126048) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3252619) (lf 76972793364488) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1155211) (lf 100059182432267) (lf 6272559594774731063308) (lf 1155211)) (node (lf 7449468967) (lf 9150503880653881835548) (lf 7449468967) (lf 7449468967)) (node (lf 121510599237829) (lf 1117019159478976564) (lf 121510599237829) (lf 121510599237829)) (node (lf 16577650871) (lf 1130514567077117972) (lf 16577650871) (lf 16577650871))) (node (node (lf 1220629) (lf 119856096591962) (lf 7969732111551181389844) (lf 1220629)) (node (lf 9076653869361651826838) (lf 589882) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 52232909905995) (lf 123153758814266) (lf 52232909905995) (lf 52232909905995)) (node (lf 3293463) (lf 1130500274499485732) (lf 3293463) (lf 3293463))) (node (node (lf 2214830107) (lf 864791188308672536) (lf 91264163037216) (lf 2214830107)) (node (lf 15235326147) (lf 1032298) (lf 15235326147) (lf 15235326147)) (node (lf 15504007363) (lf 131949851967560) (lf 15504007363) (lf 15504007363)) (node (lf 3375445) (lf 16443179112) (lf 3375445) (lf 3375445))) (node (node (lf 1026915284114751620) (lf 10469408796) (lf 882802288686039088) (lf 1026915284114751620)) (node (lf 119860392116362) (lf 864791188308672564) (lf 119860392116362) (lf 119860392116362)) (node (lf 69826572574799) (lf 134700106678280) (lf 69826572574799) (lf 69826572574799)) (node (lf 9059893259) (lf 101165136265224) (lf 9059893259) (lf 9059893259)))))) (node (node (node (node (node (lf 286725) (lf 85771235328024) (lf 82470351585288) (lf 286725)) (node (lf 30239724199971) (lf 116558702215196) (lf 104465953243198) (lf 30239724199971)) (node (lf 182524098150412) (lf 112155286782004) (lf 182524098150412) (lf 182524098150412)) (node (lf 69826438324271) (lf 16441933832) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 42334217805837) (lf 116553870114827) (lf 666609715362562060) (lf 42334217805837)) (node (lf 16040468655) (lf 954848891365916700) (lf 16040468655) (lf 16040468655)) (node (lf 9003002018649834406036) (lf 136347898544180) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 206716307046488) (lf 1130488178931875862) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 83417800140907063963435012) (lf 123154363039840) (lf 6494019607249497178132) (lf 83417800140907063963435012)) (node (lf 136352328261814) (lf 15033172026) (lf 136352328261814) (lf 136352328261814)) (node (lf 1558295504352788506) (lf 8456585274) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3244315) (lf 1130511269615927332) (lf 3244315) (lf 3244315))) (node (node (lf 86321998758028) (lf 125351036928024) (lf 107764488110112) (lf 86321998758028)) (node (lf 42336097181763) (lf 94561892728876) (lf 42336097181763) (lf 42336097181763)) (node (lf 57731139018789) (lf 954875279644983372) (lf 57731139018789) (lf 57731139018789)) (node (lf 3539285) (lf 138001460543550) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1204359) (lf 119852807421963) (lf 882795691481792520) (lf 1204359)) (node (lf 58827831877675) (lf 8855211860285916020764) (lf 7969876249829001691198) (lf 58827831877675)) (node (lf 5302214727) (lf 1008911876090232884) (lf 5302214727) (lf 5302214727)) (node (lf 16175194289) (lf 134704670638088) (lf 16175194289) (lf 16175194289))) (node (node (lf 647185) (lf 116553870163979) (lf 738667309400621068) (lf 647185)) (node (lf 132503030849709) (lf 85770363551772) (lf 132503030849709) (lf 132503030849709)) (node (lf 119311441748119) (lf 100064014434358) (lf 119311441748119) (lf 119311441748119)) (node (lf 1720444884563640382) (lf 1103503964563554326) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 84023517546408279781031942) (lf 85769020735512) (lf 7969903248337021779988) (lf 84023517546408279781031942)) (node (lf 532509) (lf 136352327729216) (lf 532509) (lf 532509)) (node (lf 14832803997) (lf 8265105220901695832128) (lf 14832803997) (lf 14832803997)) (node (lf 3326247) (lf 134701315047462) (lf 3326247) (lf 3326247))) (node (node (lf 10671579287) (lf 123151745351704) (lf 7969759141945038684196) (lf 10671579287)) (node (lf 125907840311429) (lf 864785690750566444) (lf 125907840311429) (lf 125907840311429)) (node (lf 61029808136231) (lf 9150611997831264501844) (lf 61029808136231) (lf 61029808136231)) (node (lf 3440993) (lf 134704670638150) (lf 3440993) (lf 3440993)))) (node (node (node (lf 2483134469) (lf 85769020735495) (lf 12348882952) (lf 2483134469)) (node (lf 26941055131661) (lf 8043600157037493141532) (lf 999917870841004102) (lf 26941055131661)) (node (lf 5839167571) (lf 954875276826345524) (lf 5839167571) (lf 5839167571)) (node (lf 2023635) (lf 1130496974353940492) (lf 2023635) (lf 2023635))) (node (node (lf 1433759) (lf 8456192011) (lf 882782499758440460) (lf 1433759)) (node (lf 12282388627) (lf 11543756844) (lf 12282388627) (lf 12282388627)) (node (lf 66526963769431) (lf 1116998268757737530) (lf 66526963769431) (lf 66526963769431)) (node (lf 3514795) (lf 1130514567479771162) (lf 3514795) (lf 3514795))) (node (node (lf 48930482233365) (lf 1032216) (lf 6494019608349008805910) (lf 48930482233365)) (node (lf 96114251522628260181950494) (lf 13691240524) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 105785658228184424395685918) (lf 1116998269160849472) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3391803) (lf 1130525563669954602) (lf 3391803) (lf 3391803))) (node (node (lf 87046201075363972919787536) (lf 1080980466318344216) (lf 101166210400294) (lf 87046201075363972919787536)) (node (lf 98531217821735768159698950) (lf 8412580083304722071596) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 62129454243913) (lf 1035945570495938646) (lf 62129454243913) (lf 62129454243913)) (node (lf 3285391) (lf 134706147213416) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1368199) (lf 15436144742) (lf 111057654333448) (lf 1368199)) (node (lf 1062944631225090188) (lf 8043645193033766928412) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 46734814781461) (lf 117656200593460) (lf 46734814781461) (lf 46734814781461)) (node (lf 8121147447) (lf 1103472078591655956) (lf 8121147447) (lf 8121147447))) (node (node (lf 3422773267) (lf 1008923973335646294) (lf 747678904554356756) (lf 3422773267)) (node (lf 101717107859607) (lf 12214288438) (lf 101717107859607) (lf 101717107859607)) (node (lf 103972048137830297584074776) (lf 116555346772026) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 3244303) (lf 16844898336) (lf 3244303) (lf 3244303))) (node (node (lf 87421711769747) (lf 116553870114840) (lf 8191327228716233981974) (lf 87421711769747)) (node (lf 12953567416) (lf 126459138850916) (lf 12953567416) (lf 12953567416)) (node (lf 15101321437) (lf 1117012562409111624) (lf 15101321437) (lf 15101321437)) (node (lf 3375433) (lf 134702926594110) (lf 3375433) (lf 3375433))) (node (node (lf 12013887651) (lf 123152416636952) (lf 999890383721447462) (lf 12013887651)) (node (lf 58829979623499) (lf 8265123224305089069100) (lf 58829979623499) (lf 58829979623499)) (node (lf 15906676941) (lf 125352782151780) (lf 15906676941) (lf 15906676941)) (node (lf 3473785) (lf 792714901499052040) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 286731) (lf 9060122648) (lf 84669374873608) (lf 286731)) (node (lf 10847144912192639614982) (lf 125354795368476) (lf 972885284000301124) (lf 10847144912192639614982)) (node (lf 13758980237) (lf 123151745237044) (lf 13758980237) (lf 13758980237)) (node (lf 132507192058031) (lf 137999849668616) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 95118293082253) (lf 126452897726516) (lf 666609717644263436) (lf 95118293082253)) (node (lf 12819226791) (lf 981870487788011548) (lf 12819226791) (lf 12819226791)) (node (lf 1761367) (lf 1026920777309962294) (lf 1761367) (lf 1761367)) (node (lf 1121531563521802424) (lf 1130494776001740822) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 85771907383428) (lf 126452293746699) (lf 792714905257377812) (lf 85771907383428)) (node (lf 4228341803) (lf 16107044922) (lf 4228341803) (lf 4228341803)) (node (lf 9224371956933029675162) (lf 963875879145504832) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3211553) (lf 1103500666968145956) (lf 3211553) (lf 3211553))) (node (node (lf 120956816359564) (lf 8456192024) (lf 107756837699616) (lf 120956816359564)) (node (lf 55530505183301) (lf 963864884029063212) (lf 55530505183301) (lf 55530505183301)) (node (lf 1603338648727093284) (lf 9150566957436944203852) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3227993) (lf 138001460822078) (lf 3227993) (lf 3227993)))) (node (node (node (lf 1335435) (lf 126452897726488) (lf 909818389160312840) (lf 1335435)) (node (lf 90067113590792198824411146) (lf 85766739230748) (lf 972881980096708670) (lf 90067113590792198824411146)) (node (lf 7449731143) (lf 1080969471201902644) (lf 7449731143) (lf 7449731143)) (node (lf 974931) (lf 16442523656) (lf 974931) (lf 974931))) (node (node (lf 385055) (lf 119856096297018) (lf 747674508655378444) (lf 385055)) (node (lf 132503030833297) (lf 105564659515436) (lf 132503030833297) (lf 132503030833297)) (node (lf 1108007568621101266) (lf 8855473083357955145782) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 3187075) (lf 1130534358420930582) (lf 3187075) (lf 3187075))) (node (node (lf 819742003734659206) (lf 11543085080) (lf 792716001010778134) (lf 819742003734659206)) (node (lf 1564735) (lf 14630469704) (lf 1564735) (lf 1564735)) (node (lf 53332690034775) (lf 981890280339488832) (lf 53332690034775) (lf 53332690034775)) (node (lf 3260715) (lf 1130525563401519142) (lf 3260715) (lf 3260715))) (node (node (lf 14966579351) (lf 131948912115736) (lf 7969786163542802956324) (lf 14966579351)) (node (lf 1026932878448541828) (lf 1008900880973905964) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 131407143526567) (lf 1080980466318524500) (lf 131407143526567) (lf 131407143526567)) (node (lf 3391845) (lf 16845176902) (lf 3391845) (lf 3391845)))) (node (node (node (lf 10000375941) (lf 11543863340) (lf 104460584468488) (lf 10000375941)) (node (lf 26941055082509) (lf 918820090991296540) (lf 8191327257303536304202) (lf 26941055082509)) (node (lf 14430150867) (lf 1117004865827602484) (lf 14430150867) (lf 14430150867)) (node (lf 2056371) (lf 1130507969470382092) (lf 2056371) (lf 2056371))) (node (node (lf 2214731789) (lf 116557292929096) (lf 972854492306014220) (lf 2214731789)) (node (lf 1387137825643986964) (lf 589876) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 66526426882073) (lf 117653516124218) (lf 66526426882073) (lf 66526426882073)) (node (lf 3211529) (lf 1130534358689366042) (lf 3211529) (lf 3211529))) (node (node (lf 10330573011789929414664) (lf 954857684640038936) (lf 882806692101259286) (lf 10330573011789929414664)) (node (lf 105565935550638) (lf 131955623329876) (lf 105565935550638) (lf 105565935550638)) (node (lf 123710025162911) (lf 1008922871206674504) (lf 123710025162911) (lf 123710025162911)) (node (lf 3309887) (lf 138001058758704) (lf 3309887) (lf 3309887))) (node (node (lf 6644080675) (lf 1008923970718318616) (lf 101166210678822) (lf 6644080675)) (node (lf 57730333745223) (lf 864785694911365164) (lf 57730333745223) (lf 57730333745223)) (node (lf 66527500738633) (lf 8855473103149164445786) (lf 66527500738633) (lf 66527500738633)) (node (lf 3408241) (lf 76967961526280) (lf 3408241) (lf 3408241)))) (node (node (node (lf 9740205138888510980100) (lf 94567328546860) (lf 122052770775048) (lf 9740205138888510980100)) (node (lf 3288719399) (lf 9150449837458353291292) (lf 3288719399) (lf 3288719399)) (node (lf 12544182333624451366932) (lf 1117012562409111604) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 7986798679) (lf 1130500273425743892) (lf 7986798679) (lf 7986798679))) (node (node (lf 14161191059) (lf 1080981567373705302) (lf 81368558338068) (lf 14161191059)) (node (lf 100617327796375) (lf 119858981978166) (lf 100617327796375) (lf 100617327796375)) (node (lf 136904298930389) (lf 117656200593466) (lf 136904298930389) (lf 136904298930389)) (node (lf 3178773) (lf 138003608223776) (lf 3178773) (lf 3178773))) (node (node (lf 8043492070650799079562) (lf 125351036878872) (lf 972862187813208090) (lf 8043492070650799079562)) (node (lf 4765294659) (lf 15301853284) (lf 4765294659) (lf 4765294659)) (node (lf 1859683) (lf 1117015860944044104) (lf 1859683) (lf 1859683)) (node (lf 3260747) (lf 16845832262) (lf 3260747) (lf 3260747))) (node (node (lf 55528894341157) (lf 1117018059967332376) (lf 792726999885283370) (lf 55528894341157)) (node (lf 99740291179273090748661770) (lf 9150566939844758159404) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1957999) (lf 9150666050922397696102) (lf 1957999) (lf 1957999)) (node (lf 3219847) (lf 909808493555515400) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 548899) (lf 105562176487448) (lf 107756703186952) (lf 548899)) (node (lf 127005875364007) (lf 10470015004) (lf 12348883014) (lf 127005875364007)) (node (lf 14832738501) (lf 131948912001076) (lf 14832738501) (lf 14832738501)) (node (lf 16040902830) (lf 16443179016) (lf 16040902830) (lf 16040902830))) (node (node (lf 112711552966797) (lf 136348770959412) (lf 6493929530858903093260) (lf 112711552966797)) (node (lf 1450033) (lf 8855446047466539712540) (lf 1450033) (lf 1450033)) (node (lf 52232641470535) (lf 864791188845625398) (lf 52232641470535) (lf 52232641470535)) (node (lf 2056413) (lf 138001058545686) (lf 2056413) (lf 2056413))) (node (node (lf 954848892909928580) (lf 85765799510040) (lf 855765297758978068) (lf 954848892909928580)) (node (lf 34638576050203) (lf 112163071557696) (lf 34638576050203) (lf 34638576050203)) (node (lf 15101305051) (lf 105561572573248) (lf 15101305051) (lf 15101305051)) (node (lf 3178789) (lf 1103512761596231716) (lf 3178789) (lf 3178789))) (node (node (lf 4228128799) (lf 105560230330392) (lf 6979895328) (lf 4228128799)) (node (lf 97926090784102505085681668) (lf 1035922479140732972) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1099008066820260004) (lf 8855473095452583051340) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3440987) (lf 1103500669115629636) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1597603) (lf 9060728856) (lf 792726996127137800) (lf 1597603)) (node (lf 783720904639398026) (lf 1008892084880834588) (lf 107759119417412) (lf 783720904639398026)) (node (lf 16174915729) (lf 116553870278708) (lf 16174915729) (lf 16174915729)) (node (lf 1666396739890462770) (lf 1130484879725854732) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1187979) (lf 9060565050) (lf 792710504929165324) (lf 1187979)) (node (lf 1080961229026328720) (lf 117659287601196) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 1108007568621101206) (lf 105557948629050) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 3252619) (lf 1130496975293464602) (lf 3252619) (lf 3252619))) (node (node (lf 7896026205551422750854) (lf 589848) (lf 972859988789952534) (lf 7896026205551422750854)) (node (lf 35738356211759) (lf 16107044936) (lf 35738356211759) (lf 35738356211759)) (node (lf 69825498701855) (lf 8855446067257749012544) (lf 69825498701855) (lf 69825498701855)) (node (lf 3244337) (lf 1130500274902138922) (lf 3244337) (lf 3244337))) (node (node (lf 53328528777241) (lf 1035940071326973976) (lf 8191327236412815376420) (lf 53328528777241)) (node (lf 56629748359235) (lf 1080958476085575724) (lf 56629748359235) (lf 56629748359235)) (node (lf 130857387704486) (lf 8486484176279750525014) (lf 130857387704486) (lf 130857387704486)) (node (lf 3359079) (lf 1130525565817438282) (lf 3359079) (lf 3359079)))) (node (node (node (lf 13221666949) (lf 475143) (lf 107759119400968) (lf 13221666949)) (node (lf 130303739125901) (lf 1008892084880883740) (lf 999917871512141912) (lf 130303739125901)) (node (lf 14698602707) (lf 1035944469373550644) (lf 14698602707) (lf 14698602707)) (node (lf 9224480056518695862450) (lf 1130514566540247052) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 3288604689) (lf 9060728904) (lf 828744804740546580) (lf 3288604689)) (node (lf 65424633159703) (lf 14630469684) (lf 65424633159703) (lf 65424633159703)) (node (lf 66526426865737) (lf 131948912115770) (lf 66526426865737) (lf 66526426865737)) (node (lf 3178765) (lf 138000118136864) (lf 3178765) (lf 3178765))) (node (node (lf 50029725442067) (lf 1080958476085461016) (lf 882787995034877974) (lf 50029725442067)) (node (lf 105015575691422) (lf 125358956118106) (lf 105015575691422) (lf 105015575691422)) (node (lf 123160269373598) (lf 116556688949320) (lf 123160269373598) (lf 123160269373598)) (node (lf 3195205) (lf 134701986136112) (lf 3195205) (lf 3195205))) (node (node (lf 3422904355) (lf 1080981565829988376) (lf 882796793409601574) (lf 3422904355)) (node (lf 48933166948361) (lf 1035922479140896812) (lf 48933166948361) (lf 48933166948361)) (node (lf 1630363545429098570) (lf 1080983765792981082) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3391859) (lf 101164465094664) (lf 3391859) (lf 3391859)))) (node (node (node (lf 221195) (lf 981879282806915079) (lf 666609712812425228) (lf 221195)) (node (lf 4228243499) (lf 981870486714122268) (lf 4228243499) (lf 4228243499)) (node (lf 119311307530389) (lf 123153758814260) (lf 119311307530389) (lf 119311307530389)) (node (lf 16712130743) (lf 1103489670777962516) (lf 16712130743) (lf 16712130743))) (node (node (lf 12013756563) (lf 1035947770391609434) (lf 81370840039444) (lf 12013756563)) (node (lf 9076653869361651925158) (lf 131953610063926) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 136354476007638) (lf 1035951066443415610) (lf 136354476007638) (lf 136354476007638)) (node (lf 3211543) (lf 1103473179177041956) (lf 3211543) (lf 3211543))) (node (node (lf 1286173) (lf 136347495333912) (lf 972862188887408666) (lf 1286173)) (node (lf 6644359235) (lf 15436071014) (lf 6644359235) (lf 6644359235)) (node (lf 15504023779) (lf 126452293746760) (lf 15504023779) (lf 15504023779)) (node (lf 3440973) (lf 138003206307928) (lf 3440973) (lf 3440973))) (node (node (lf 125905692565637) (lf 1117024657037197336) (lf 972870984980430890) (lf 125905692565637)) (node (lf 112163810721930) (lf 1035922480751755308) (lf 112163810721930) (lf 112163810721930)) (node (lf 62129856929839) (lf 1117024657439916144) (lf 62129856929839) (lf 62129856929839)) (node (lf 3408255) (lf 82465519747080) (lf 3408255) (lf 3408255))))) (node (node (node (node (lf 1204357) (lf 112159246352408) (lf 122052099178504) (lf 1204357)) (node (lf 1035927981531652230) (lf 774704902646890524) (lf 118759604682840) (lf 1035927981531652230)) (node (lf 15906480269) (lf 918839882200645684) (lf 15906480269) (lf 15906480269)) (node (lf 1657386792662138928) (lf 138001863180296) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 7527046286980976582794) (lf 1026920777309929483) (lf 7969687071156861091852) (lf 7527046286980976582794)) (node (lf 11216124826914795126800) (lf 8855473069064303984668) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 65426780905495) (lf 864791191127326774) (lf 65426780905495) (lf 65426780905495)) (node (lf 137455329968348) (lf 134700241305622) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 47832446984211) (lf 981870486713761816) (lf 909808493555925012) (lf 47832446984211)) (node (lf 483373) (lf 125357211287616) (lf 483373) (lf 483373)) (node (lf 15101305045) (lf 918839884214009920) (lf 15101305045) (lf 15101305045)) (node (lf 3211559) (lf 134702523793446) (lf 3211559) (lf 3211559))) (node (node (lf 6375596059) (lf 112155286896664) (lf 118754235842592) (lf 6375596059)) (node (lf 125907840311491) (lf 94566456131628) (lf 125907840311491) (lf 125907840311491)) (node (lf 1892455) (lf 9150548947436481200212) (lf 1892455) (lf 1892455)) (node (lf 3318163) (lf 138001863475268) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1409359877) (lf 981870489734168604) (lf 96761721257992) (lf 1409359877)) (node (lf 95668988559498) (lf 1080949679992504348) (lf 999906876395864132) (lf 95668988559498)) (node (lf 16107798672) (lf 125351037042740) (lf 16107798672) (lf 16107798672)) (node (lf 2007251) (lf 137998104789004) (lf 2007251) (lf 2007251))) (node (node (lf 1302667) (lf 136348502523962) (lf 101164465569804) (lf 1302667)) (node (lf 3691421747) (lf 126455380754476) (lf 3691421747) (lf 3691421747)) (node (lf 48934106603593) (lf 1008911876090232890) (lf 48934106603593) (lf 48934106603593)) (node (lf 3318163) (lf 1130507970409906202) (lf 3318163) (lf 3318163))) (node (node (lf 18143619768329) (lf 15435874328) (lf 7969732112650693017622) (lf 18143619768329)) (node (lf 69823216705591) (lf 123158993305676) (lf 69823216705591) (lf 69823216705591)) (node (lf 69825364451359) (lf 8855473088855513284672) (lf 69825364451359) (lf 69825364451359)) (node (lf 3522869) (lf 1130511270018580522) (lf 3522869) (lf 3522869))) (node (node (lf 53330676293657) (lf 1008922871206674456) (lf 7453250308979743342630) (lf 53330676293657)) (node (lf 98530627489893313900199942) (lf 7527136367765052981292) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 62129454243941) (lf 8855446079352376918102) (lf 62129454243941) (lf 62129454243941)) (node (lf 3391851) (lf 138003205652568) (lf 3391851) (lf 3391851)))) (node (node (node (lf 188423) (lf 1105992) (lf 122052099489800) (lf 188423)) (node (lf 130303739076749) (lf 85770363158556) (lf 130303739076749) (lf 130303739076749)) (node (lf 14698569875) (lf 116556688949300) (lf 14698569875) (lf 14698569875)) (node (lf 2023543) (lf 1130534357749841932) (lf 2023543) (lf 2023543))) (node (node (lf 1204243) (lf 1035944471588290644) (lf 675621314945531924) (lf 1204243)) (node (lf 101717107957911) (lf 868404) (lf 101717107957911) (lf 101717107957911)) (node (lf 53332287234073) (lf 112157300195386) (lf 53332287234073) (lf 53332287234073)) (node (lf 3293453) (lf 138001460477984) (lf 3293453) (lf 3293453))) (node (node (lf 85231410240267290920763402) (lf 3892740120) (lf 999881586957139990) (lf 85231410240267290920763402)) (node (lf 35738356162593) (lf 14630764634) (lf 35738356162593) (lf 35738356162593)) (node (lf 53332690018337) (lf 1080981565829988424) (lf 53332690018337) (lf 53332690018337)) (node (lf 3227975) (lf 1130525564072607792) (lf 3227975) (lf 3227975))) (node (node (lf 15235063971) (lf 1035947767908483096) (lf 91266445000742) (lf 15235063971)) (node (lf 12101460469257547055112) (lf 8265096202707324796972) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 13355938164155175485482) (lf 1035953265735155812) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 3375481) (lf 675621309442588680) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1269899) (lf 3892740107) (lf 6493920523659648335884) (lf 1269899)) (node (lf 7449600047) (lf 8043735265026314502172) (lf 7449600047) (lf 7449600047)) (node (lf 121510599237781) (lf 126452293746740) (lf 121510599237781) (lf 121510599237781)) (node (lf 2039929) (lf 1130525562193559572) (lf 2039929) (lf 2039929))) (node (node (lf 29139004497941) (lf 1026943869403299936) (lf 738671709728833556) (lf 29139004497941)) (node (lf 9076653868811560468630) (lf 13690830906) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 52232909840411) (lf 125352782102586) (lf 52232909840411) (lf 52232909840411)) (node (lf 3326231) (lf 134702523777060) (lf 3326231) (lf 3326231))) (node (node (lf 15944730714125) (lf 100064014286872) (lf 91266444738592) (lf 15944730714125)) (node (lf 14161633475) (lf 136355548954736) (lf 14161633475) (lf 14161633475)) (node (lf 15504007331) (lf 136347898544200) (lf 15504007331) (lf 15504007331)) (node (lf 3391829) (lf 16845832296) (lf 3391829) (lf 3391829))) (node (node (lf 125355399856260) (lf 100066027552796) (lf 7969876242132420296752) (lf 125355399856260)) (node (lf 1679437) (lf 100060390408244) (lf 1679437) (lf 1679437)) (node (lf 69826572574767) (lf 137998641561608) (lf 69826572574767) (lf 69826572574767)) (node (lf 112159246352395) (lf 882787994900283400) (lf 112159246352395) (lf 112159246352395)))))) (node (node (node (node (node (lf 548869) (lf 1105944) (lf 1071939182068416520) (lf 548869)) (node (lf 56628003266595) (lf 117658213859356) (lf 999903583229689918) (lf 56628003266595)) (node (lf 13758980293) (lf 116553870164020) (lf 13758980293) (lf 13758980293)) (node (lf 69826438291535) (lf 16844587016) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 80999653353768227677749252) (lf 117653515960331) (lf 7453151215494289850380) (lf 80999653353768227677749252)) (node (lf 11745452199) (lf 8043744272225569259548) (lf 11745452199) (lf 11745452199)) (node (lf 9002984002601856041108) (lf 864791188308705334) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 136905775325369) (lf 137998775877654) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 83418980732527781374738436) (lf 123154631475296) (lf 7969759133148945661972) (lf 83418980732527781374738436)) (node (lf 16644513974) (lf 15301640250) (lf 16644513974) (lf 16644513974)) (node (lf 122610245066955) (lf 131949851967546) (lf 122610245066955) (lf 122610245066955)) (node (lf 3277083) (lf 134701180829732) (lf 3277083) (lf 3277083))) (node (node (lf 120956816408724) (lf 7114014744) (lf 12348604448) (lf 120956816408724)) (node (lf 46734143692867) (lf 864785690750517292) (lf 46734143692867) (lf 46734143692867)) (node (lf 1603338648727339076) (lf 8486466156383682871372) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3359063) (lf 1130514569895690302) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1335431) (lf 123154362794008) (lf 101166210138120) (lf 1335431)) (node (lf 32438747488291) (lf 819740897712701468) (lf 882809987549134910) (lf 32438747488291)) (node (lf 6375989323) (lf 1026926274868150324) (lf 6375989323) (lf 6375989323)) (node (lf 16175177905) (lf 138003205521416) (lf 16175177905) (lf 16175177905))) (node (node (lf 253963) (lf 117653516009483) (lf 7969732107153134878732) (lf 253963)) (node (lf 132504104607919) (lf 1116978477951549468) (lf 132504104607919) (lf 132504104607919)) (node (lf 122610110881943) (lf 954863185017077814) (lf 122610110881943) (lf 122610110881943)) (node (lf 1720444884563509310) (lf 1130525562327777302) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 100615985488019) (lf 1080949679992307736) (lf 909808495569223700) (lf 100615985488019)) (node (lf 434221) (lf 12885934144) (lf 434221) (lf 434221)) (node (lf 14832738461) (lf 9150548936441364922432) (lf 14832738461) (lf 14832738461)) (node (lf 3162411) (lf 137999849930790) (lf 3162411) (lf 3162411))) (node (node (lf 12819095707) (lf 125351037042712) (lf 765702103586127908) (lf 12819095707)) (node (lf 125908377182341) (lf 94562832302124) (lf 125908377182341) (lf 125908377182341)) (node (lf 65427854647335) (lf 1035944469642133588) (lf 65427854647335) (lf 65427854647335)) (node (lf 3490145) (lf 138003205521478) (lf 3490145) (lf 3490145)))) (node (node (node (lf 4630618117) (lf 11543085063) (lf 882809985133166600) (lf 4630618117)) (node (lf 3020251173) (lf 819740901202378780) (lf 118754235842630) (lf 3020251173)) (node (lf 6107603027) (lf 963882476215304244) (lf 6107603027) (lf 6107603027)) (node (lf 2023603) (lf 1130500272888872972) (lf 2023603) (lf 2023603))) (node (node (lf 783713206245867654) (lf 9329164346) (lf 76972793839628) (lf 783713206245867654)) (node (lf 100067571941522) (lf 12214255668) (lf 100067571941522) (lf 100067571941522)) (node (lf 53332287348761) (lf 105561572507706) (lf 53332287348761) (lf 53332287348761)) (node (lf 3547567) (lf 1130522264061280282) (lf 3547567) (lf 3547567))) (node (node (lf 48929945329673) (lf 94561490010136) (lf 7453250300183650320406) (lf 48929945329673)) (node (lf 106115691372719) (lf 123159530176596) (lf 106115691372719) (lf 106115691372719)) (node (lf 105785658223678075989245982) (lf 963882476215304264) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3211583) (lf 134701583761450) (lf 3211583) (lf 3211583))) (node (node (lf 1335331) (lf 1117009263874179096) (lf 909828290939273254) (lf 1335331)) (node (lf 48933166964805) (lf 8486367059599694495788) (lf 48933166964805) (lf 48933166964805)) (node (lf 66527500755017) (lf 1080981566769725526) (lf 66527500755017) (lf 66527500755017)) (node (lf 3309935) (lf 138004682096744) (lf 3309935) (lf 3309935)))) (node (node (node (lf 40133852209157) (lf 15435874315) (lf 999917870841004040) (lf 40133852209157)) (node (lf 1062946280693858444) (lf 8412580074508629049372) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 48933972254741) (lf 1026940568519524404) (lf 48933972254741) (lf 48933972254741)) (node (lf 8523800679) (lf 1130493676355878932) (lf 8523800679) (lf 8523800679))) (node (node (lf 10134659219) (lf 1026938371845161046) (lf 792714901499150356) (lf 10134659219)) (node (lf 135802102669479) (lf 105565330604086) (lf 135802102669479) (lf 135802102669479)) (node (lf 123709622509781) (lf 116556688949306) (lf 123709622509781) (lf 123709622509781)) (node (lf 3260687) (lf 138002265882656) (lf 3260687) (lf 3260687))) (node (node (lf 120407194837147) (lf 117653515960344) (lf 972859989864153110) (lf 120407194837147)) (node (lf 12953567408) (lf 15301689444) (lf 12953567408) (lf 12953567408)) (node (lf 15101321433) (lf 119855223881800) (lf 15101321433) (lf 15101321433)) (node (lf 3457353) (lf 138001461477438) (lf 3457353) (lf 3457353))) (node (node (lf 15235113123) (lf 1080987063388209176) (lf 8781650069469870669862) (lf 15235113123)) (node (lf 58829979639883) (lf 8412697176895033917484) (lf 58829979639883) (lf 58829979639883)) (node (lf 15906676909) (lf 1080990361923174502) (lf 15906676909) (lf 15906676909)) (node (lf 3506553) (lf 101165002031112) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 548875) (lf 100064618266648) (lf 91262015504392) (lf 548875)) (node (lf 10847144912193109417990) (lf 126454307012636) (lf 999906881764573252) (lf 10847144912193109417990)) (node (lf 112713566560397) (lf 125351036928052) (lf 112713566560397) (lf 112713566560397)) (node (lf 16108085478) (lf 138000118136840) (lf 16108085478) (lf 16108085478))) (node (node (lf 95118293049477) (lf 126450682724363) (lf 8781316788803793485836) (lf 95118293049477)) (node (lf 16040452263) (lf 9150566931048665137180) (lf 16040452263) (lf 16040452263)) (node (lf 52232775721031) (lf 1035927976698921014) (lf 52232775721031) (lf 52232775721031)) (node (lf 136905573990584) (lf 1130496975025029142) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 954848892909928580) (lf 10469212184) (lf 101165002440724) (lf 954848892909928580)) (node (lf 4228341787) (lf 16643981370) (lf 4228341787) (lf 4228341787)) (node (lf 9224371956933029609626) (lf 1008911876090298432) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3244321) (lf 1103503965503078436) (lf 3244321) (lf 3244321))) (node (node (lf 1302559) (lf 105557948629016) (lf 107759119400992) (lf 1302559)) (node (lf 55531042054213) (lf 981879282806980652) (lf 55531042054213) (lf 55531042054213)) (node (lf 130307497681093) (lf 8412724216084984234060) (lf 130307497681093) (lf 130307497681093)) (node (lf 3277145) (lf 1130534361105285182) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1597579) (lf 9060565016) (lf 972868784883023880) (lf 1597579)) (node (lf 90068884478223274941366282) (lf 918820090991247388) (lf 909834881834991684) (lf 90068884478223274941366282)) (node (lf 7449862223) (lf 1116998268757737524) (lf 7449862223) (lf 7449862223)) (node (lf 811091) (lf 16845176840) (lf 811091) (lf 811091))) (node (node (lf 647199) (lf 125351036928011) (lf 765688907164893196) (lf 647199)) (node (lf 132504104607889) (lf 11543314476) (lf 132504104607889) (lf 132504104607889)) (node (lf 999917878962176150) (lf 1035927978309894198) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 3195139) (lf 137999044313114) (lf 3195139) (lf 3195139))) (node (node (lf 963857191810515078) (lf 426008) (lf 101165136347158) (lf 963857191810515078)) (node (lf 35738356244535) (lf 15301640264) (lf 35738356244535) (lf 35738356244535)) (node (lf 69825498701915) (lf 8412724209487914467392) (lf 69825498701915) (lf 69825498701915)) (node (lf 3309867) (lf 134701315325990) (lf 3309867) (lf 3309867))) (node (node (lf 14966841503) (lf 136347495497752) (lf 792723701350400036) (lf 14966841503)) (node (lf 1026937276495052932) (lf 1026915279751823404) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 135805726941351) (lf 116556689129556) (lf 135805726941351) (lf 135805726941351)) (node (lf 3424613) (lf 134706147213382) (lf 3424613) (lf 3424613)))) (node (node (node (lf 11074117765) (lf 425995) (lf 107756837699592) (lf 11074117765)) (node (lf 97318390292645) (lf 954848888547131420) (lf 972888577166475338) (lf 97318390292645)) (node (lf 14698586323) (lf 112158642372660) (lf 14698586323) (lf 14698586323)) (node (lf 1859795) (lf 1130511268005314572) (lf 1859795) (lf 1859795))) (node (node (lf 3288473613) (lf 117656804573256) (lf 675621310113693716) (lf 3288473613)) (node (lf 1499191) (lf 13690830900) (lf 1499191) (lf 1499191)) (node (lf 53332287332425) (lf 119852807815226) (lf 53332287332425) (lf 53332287332425)) (node (lf 3227913) (lf 134701180551200) (lf 3227913) (lf 3227913))) (node (node (lf 1269787) (lf 963864884028997656) (lf 909828289865531414) (lf 1269787)) (node (lf 105565935550622) (lf 136353669906516) (lf 105565935550622) (lf 105565935550622)) (node (lf 122610245099679) (lf 116555346772040) (lf 122610245099679) (lf 122610245099679)) (node (lf 3350935) (lf 1130507971886301232) (lf 3350935) (lf 3350935))) (node (node (lf 2886000675) (lf 1026938369496236056) (lf 1071957877524906022) (lf 2886000675)) (node (lf 48933166964745) (lf 954857684640268332) (lf 48933166964745) (lf 48933166964745)) (node (lf 66528037642313) (lf 1035947769519194202) (lf 66528037642313) (lf 66528037642313)) (node (lf 3457393) (lf 738667307118723080) (lf 3457393) (lf 3457393)))) (node (node (node (lf 9740205143287027277830) (lf 94561892663307) (lf 130849266532360) (lf 9740205143287027277830)) (node (lf 4228259887) (lf 864776898818342940) (lf 4228259887) (lf 4228259887)) (node (lf 1531270608053633044) (lf 119855223881780) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 7986667575) (lf 134702523645972) (lf 7986667575) (lf 7986667575))) (node (node (lf 10403111059) (lf 1117010364392734806) (lf 909808493555613716) (lf 10403111059)) (node (lf 105015642742935) (lf 125356540198966) (lf 105015642742935) (lf 105015642742935)) (node (lf 1117015867454570708) (lf 1035947767908483130) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3195157) (lf 16442523680) (lf 3195157) (lf 3195157))) (node (node (lf 981871590655615114) (lf 126450682724376) (lf 84669374922778) (lf 981871590655615114)) (node (lf 5033730115) (lf 15435907174) (lf 5033730115) (lf 5033730115)) (node (lf 6913040483) (lf 1117018059967332424) (lf 6913040483) (lf 6913040483)) (node (lf 3342667) (lf 134703731900490) (lf 3342667) (lf 3342667))) (node (node (lf 10773132750418740527108) (lf 126450951569432) (lf 101166479114282) (lf 10773132750418740527108)) (node (lf 99740291233317385788735498) (lf 8412724198492798189612) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 62129856929895) (lf 1117019159881777254) (lf 62129856929895) (lf 62129856929895)) (node (lf 3416479) (lf 972858889278226440) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 77978150488493595035746308) (lf 9060286488) (lf 4697882632) (lf 77978150488493595035746308)) (node (lf 819750800901554310) (lf 774704901304713244) (lf 130854232637510) (lf 819750800901554310)) (node (lf 15906480325) (lf 136347495383092) (lf 15906480325) (lf 15906480325)) (node (lf 1974385) (lf 16845832200) (lf 1974385) (lf 1974385))) (node (node (lf 6346382602072256233604) (lf 8456142859) (lf 675616914617319436) (lf 6346382602072256233604)) (node (lf 62126769446957) (lf 9150593952646429409308) (lf 62126769446957) (lf 62126769446957)) (node (lf 52232641470487) (lf 7822284278442500816950) (lf 52232641470487) (lf 52232641470487)) (node (lf 2007277) (lf 1130507970141470742) (lf 2007277) (lf 2007277))) (node (node (lf 116558702747780) (lf 864776894657298456) (lf 882786895523250196) (lf 116558702747780)) (node (lf 11584834533905444192282) (lf 117660629778496) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 14832853205) (lf 7896125303430559924288) (lf 14832853205) (lf 14832853205)) (node (lf 3195173) (lf 1130534359360454692) (lf 3195173) (lf 3195173))) (node (node (lf 6375612447) (lf 1080969471201902616) (lf 999910174259494944) (lf 6375612447)) (node (lf 97926681079912863791333380) (lf 94565113954348) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1099004218327990436) (lf 1035940072937799756) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3473755) (lf 1130522266879852612) (lf 3473755) (lf 3473755)))) (node (node (node (lf 7158066364012550996100) (lf 85765396856843) (lf 882798990016725000) (lf 7158066364012550996100)) (node (lf 783720904639398026) (lf 1026906483658752028) (lf 8191327254005001420868) (lf 783720904639398026)) (node (lf 16175079569) (lf 117653516124212) (lf 16175079569) (lf 16175079569)) (node (lf 2023669) (lf 1130485979237498892) (lf 2023669) (lf 2023669))) (node (node (lf 1187975) (lf 7114014731) (lf 7969786150348663422988) (lf 1187975)) (node (lf 8855301943827497320592) (lf 119858310889516) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1108007568553951382) (lf 918839882200645690) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3260675) (lf 1130500273828397082) (lf 3260675) (lf 3260675))) (node (node (lf 18143619768341) (lf 14227767320) (lf 82470351667222) (lf 18143619768341)) (node (lf 69823350956087) (lf 16643981384) (lf 69823350956087) (lf 69823350956087)) (node (lf 52232909938767) (lf 9150593972437638709312) (lf 52232909938767) (lf 52232909938767)) (node (lf 3260721) (lf 134702523826218) (lf 3260721) (lf 3260721))) (node (node (lf 53330676293661) (lf 1117004865827602456) (lf 972867686445547556) (lf 53330676293661)) (node (lf 47834058006599) (lf 1116987273641410604) (lf 47834058006599) (lf 47834058006599)) (node (lf 135255434215590) (lf 981902373625217110) (lf 135255434215590) (lf 135255434215590)) (node (lf 3408231) (lf 138002266128458) (lf 3408231) (lf 3408231)))) (node (node (node (lf 13221798021) (lf 1105978) (lf 1071964470836232200) (lf 13221798021)) (node (lf 97318390243469) (lf 85769020981276) (lf 1071978764487688286) (lf 97318390243469)) (node (lf 14430134467) (lf 116555346772020) (lf 14430134467) (lf 14430134467)) (node (lf 2040053) (lf 1130525561656688652) (lf 2040053) (lf 2040053))) (node (node (lf 11879456909) (lf 963882479503720524) (lf 7231799298206673846292) (lf 11879456909)) (node (lf 11437512784544503578646) (lf 15033172020) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 48933972287513) (lf 136347495497786) (lf 48933972287513) (lf 48933972287513)) (node (lf 3195149) (lf 138000520839200) (lf 3195149) (lf 3195149))) (node (node (lf 50031738724379) (lf 1116987273641295896) (lf 7969876227838769135638) (lf 50031738724379)) (node (lf 1581121) (lf 126458467762266) (lf 1581121) (lf 1581121)) (node (lf 123160269340830) (lf 981902372551442504) (lf 123160269340830) (lf 123160269340830)) (node (lf 3342661) (lf 138000521019440) (lf 3342661) (lf 3342661))) (node (node (lf 11208532131) (lf 1117010363385823256) (lf 909818389160575014) (lf 11208532131)) (node (lf 57729259970569) (lf 1116987273641525292) (lf 57729259970569) (lf 57729259970569)) (node (lf 1630363545429098538) (lf 9150621011627589025888) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3424627) (lf 76970511663112) (lf 3424627) (lf 3424627)))) (node (node (node (lf 352267) (lf 94565113888779) (lf 6051198665889813790732) (lf 352267)) (node (lf 7449468971) (lf 1035913683047874588) (lf 7449468971) (lf 7449468971)) (node (lf 121510330785989) (lf 126450951569460) (lf 121510330785989) (lf 121510330785989)) (node (lf 16577781975) (lf 134700107087892) (lf 16577781975) (lf 16577781975))) (node (node (lf 14161240211) (lf 119856096428122) (lf 6272631656766815633428) (lf 14161240211)) (node (lf 9076653869361651925142) (lf 12214845494) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 136354476007636) (lf 123152416636986) (lf 136354476007636) (lf 136354476007636)) (node (lf 3227927) (lf 1130494776941264932) (lf 3227927) (lf 3227927))) (node (node (lf 18143888236565) (lf 8456142872) (lf 90164651393056) (lf 18143888236565)) (node (lf 13624713411) (lf 16107044970) (lf 13624713411) (lf 13624713411)) (node (lf 15369789635) (lf 131948912394312) (lf 15369789635) (lf 15369789635)) (node (lf 3457357) (lf 134705074077790) (lf 3457357) (lf 3457357))) (node (node (lf 94569074278532) (lf 136347898544152) (lf 972878686393663536) (lf 94569074278532)) (node (lf 119860459298954) (lf 1116987274044571692) (lf 119860459298954) (lf 119860459298954)) (node (lf 69826572574823) (lf 134699569741832) (lf 69826572574823) (lf 69826572574823)) (node (lf 3441023) (lf 747680004065902600) (lf 3441023) (lf 3441023))))) (node (node (node (node (lf 1335429) (lf 116557292929048) (lf 6979584008) (lf 1335429)) (node (lf 8486322024707295297670) (lf 7822194192156302082076) (lf 122058139566174) (lf 8486322024707295297670)) (node (lf 121509793800333) (lf 954868679756480564) (lf 121509793800333) (lf 121509793800333)) (node (lf 202317723664432) (lf 16442245128) (lf 202317723664432) (lf 202317723664432))) (node (node (lf 7527046286980775231620) (lf 100064014286859) (lf 76970511826956) (lf 7527046286980775231620)) (node (lf 91882494649641645491191824) (lf 1035913684658733084) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 103367511432038939215151174) (lf 9150449851752004452406) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 69826975096895) (lf 137998776188950) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 84022336846697872777953286) (lf 1008892084880637976) (lf 972858889278636052) (lf 84022336846697872777953286)) (node (lf 483357) (lf 126456722931776) (lf 483357) (lf 483357)) (node (lf 15101305037) (lf 918839885556187200) (lf 15101305037) (lf 15101305037)) (node (lf 3227943) (lf 138001058676774) (lf 3227943) (lf 3227943))) (node (node (lf 4228112407) (lf 116553870278680) (lf 122052770775072) (lf 4228112407)) (node (lf 125908377182403) (lf 819749694074175532) (lf 125908377182403) (lf 125908377182403)) (node (lf 61029942616135) (lf 8412724220483030745172) (lf 61029942616135) (lf 61029942616135)) (node (lf 3342687) (lf 1103512763743715396) (lf 3342687) (lf 3342687)))) (node (node (node (lf 2483101701) (lf 981870486713761803) (lf 107764488110088) (lf 2483101701)) (node (lf 1417261) (lf 1116978477548339228) (lf 1071964470836527172) (lf 1417261)) (node (lf 131956429389968) (lf 131948912115764) (lf 131956429389968) (lf 131956429389968)) (node (lf 2007219) (lf 1103472078054785036) (lf 2007219) (lf 2007219))) (node (node (lf 1433739) (lf 136347495383051) (lf 972878683977744396) (lf 1433739)) (node (lf 3959857203) (lf 11543593004) (lf 3959857203) (lf 3959857203)) (node (lf 66526426882133) (lf 1035933474257109050) (lf 66526426882133) (lf 66526426882133)) (node (lf 3350935) (lf 1130511268944838682) (lf 3350935) (lf 3350935))) (node (node (lf 48930482233367) (lf 868376) (lf 828753600967917590) (lf 48930482233367)) (node (lf 96111964126363120197550110) (lf 125358016593996) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 69825364418639) (lf 1080969471202246720) (lf 69825364418639) (lf 69825364418639)) (node (lf 3359031) (lf 138000118366250) (lf 3359031) (lf 3359031))) (node (node (lf 87045020344130017658339344) (lf 1026937269984591896) (lf 828759099599880230) (lf 87045020344130017658339344)) (node (lf 98531217785703672605851654) (lf 7896071249239915102252) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66527500755045) (lf 9150593984532266614870) (lf 66527500755045) (lf 66527500755045)) (node (lf 3441003) (lf 1130534362850115672) (lf 3441003) (lf 3441003)))) (node (node (node (lf 319495) (lf 13690830859) (lf 6979895304) (lf 319495)) (node (lf 792728653582860428) (lf 864776895194464284) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 8043744303020015894674) (lf 1008923970718318644) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8523817079) (lf 1130485979774369812) (lf 8523817079) (lf 8523817079))) (node (node (lf 1543675923) (lf 1117009264881107028) (lf 693635711173345300) (lf 1543675923)) (node (lf 105015777091751) (lf 16107044916) (lf 105015777091751) (lf 105015777091751)) (node (lf 66526963769369) (lf 1080976068271767610) (lf 66526963769369) (lf 66526963769369)) (node (lf 3326221) (lf 134703328296992) (lf 3326221) (lf 3326221))) (node (node (lf 85232590831888008332066826) (lf 105557411659800) (lf 82470351978518) (lf 85232590831888008332066826)) (node (lf 106115691389105) (lf 125359358771296) (lf 106115691389105) (lf 106115691389105)) (node (lf 193520556818520) (lf 1117010363385823304) (lf 193520556818520) (lf 193520556818520)) (node (lf 3260743) (lf 134701986414640) (lf 3260743) (lf 3260743))) (node (node (lf 11476983971) (lf 1117012562409111576) (lf 909818391173873702) (lf 11476983971)) (node (lf 12101532535098123517960) (lf 9150539918246993887276) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 16175177957) (lf 8855473108646722584676) (lf 16175177957) (lf 16175177957)) (node (lf 3408249) (lf 693635708220506120) (lf 3408249) (lf 3408249)))) (node (node (node (lf 1400971) (lf 9328607284) (lf 828743704692031500) (lf 1400971)) (node (lf 11879702699) (lf 8486457122796149047324) (lf 11879702699) (lf 11879702699)) (node (lf 119311307415701) (lf 136347495776308) (lf 119311307415701) (lf 119311307415701)) (node (lf 1693419988264484952) (lf 134700107366420) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 46731190542357) (lf 1035951068658057312) (lf 6272640663966070390804) (lf 46731190542357)) (node (lf 136902151184567) (lf 14227767354) (lf 136902151184567) (lf 136902151184567)) (node (lf 1558297154224275530) (lf 126450951569466) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3522841) (lf 138001058660388) (lf 3522841) (lf 3522841))) (node (node (lf 18143888187405) (lf 105557411708952) (lf 93463186325536) (lf 18143888187405)) (node (lf 15235375299) (lf 16107159664) (lf 15235375299) (lf 15235375299)) (node (lf 1035953273856082082) (lf 8265096220299510841420) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3424597) (lf 138004682702958) (lf 3424597) (lf 3424597))) (node (node (lf 1026915284114751620) (lf 10469457948) (lf 882802290967740464) (lf 1026915284114751620)) (node (lf 42336231399437) (lf 100064014286900) (lf 42336231399437) (lf 42336231399437)) (node (lf 69826438324327) (lf 134700240912392) (lf 69826438324327) (lf 69826438324327)) (node (lf 117656804573195) (lf 82468069883912) (lf 117656804573195) (lf 117656804573195)))))))
set_option maxRecDepth 524288 in
private def p39397 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c6a95cc065051a075c95c8216a5f7066408f476d9de638c4114822b04a63d2c3b6828d1e66073c06182571ec609ac03b92e3069a0d5c98052e3845208ac12b8f6304a63d2c0e7826b059e4bec971530585364a0c10452e98fd61c6a3b6c2290456095c7b182531e960d441b493051c6108a611480bd263908a672e822b262e3bcc066828300e61a5498c8f4b0eda4c7406081af0356069c7e18ead1d9a06240bc8229027a38c2114c0e300ba4b449749307016609cc7998217059e047c37986f50d5a1ac438587030382057c0ae852f04522a9298ec22b262e0a0c98e476d84564c5c141876d263b21341a8476d9cba08ac779803126063b340bc93191e961a4c13281d71e6609cc02f8035019a4ba40398691035e06ac1fd8fc31d5a3ee496880e309fa1db298dc7ed0e054c6672e822b262e3bcc06692e9050601cc11f8691049e08f478b8031006a01149818ecd02f2021c36a86ad0e024c641a881af03560fec7e18ead1f72038c27e815ea63308ac42693178d264c56131826700fe0a24988531384561a4c05a80b901760d4415480d904c6099c988c1d904794c3e3f587588edb057c05986b98e061fb4371400982be1c0c38386b10d721b8c3b680b300120faa115c22b1efd4c1e071805d260d4c3606a81bf01664b64385530b8d2205be03e816ea5ab4b540bc807b1cb94be61aa828306d14b3e326864100c6019417c92ce8457211c7a5822b0046009405b80c101864af471883511d9a0d7c77992d5260a3d8a115d2f904563d8c1af835125ef02e4158422b908e3d2c11582411e2e091472e804f00f609ac97c86911de64ba4718930502ea025c05c92cd02de0b3c17082df1d9a3ab479980e3039e4bda982c05b01aa4ba41358077260a06bc0d581a71f863ab476692d1027a4c2607180b3260f1b8437186e50d5a1ac435a870b0e061bdc0e0815f0a5a0482982c26b00ee0d541a882e105be0d5c7568f33027a073c97e5303834e4af297cc22b108e3d2c03b80bb017e0314134828d05063ccc7b181cf0482091478b8e5d009e025c0ba92f9069a0d5c7798e3126034bf40a1813d1d063ab497fc0e702594bf606a92e900be06fc385870f0d5a1ad4370871b0d9e02cc105806f07723ec297cc8471e9608ac1418f6304823c5c1228e5d051a3ccc0e78269018a0b3c17092f91d594bee02f82090e361ab436580d325d24bdc09e800300d14be602781f700624af4766819901c63bcc71892f780be04f408f820925d71be43e28720a5af047c03492c78de64ab63f586ca956f1c3455ac7ed0ddd21361af8f7e908f01fc97546a9881a0fda1a7c6bd0e4508ae348864b0c822b1455b834f045606bc7e18539096e2ad2115cabf155621349758f4b045208ac96392ad0ae2211c4258691156e2b14100832d25ae0d341a882cf051a0a0c7998f6304121c7c35a86e50d5202cc97ac0d31c611aa696883e70d521754979c7f525df1fbc3de52d79efe0d5c55f8aab109a4bac7a58229108e212c3488ab704020d7c7798f6301aa4b7c96883e725ae3f0c7dc855508660fda1a7caab109a21243488ab70d2a06ac9708ecd02ae27e40c4818701ce0d3c977836925e30b8409652ef83560a0c06b80c6a5db1c8c05986bd0dd10d3e1a7834ca5c31a4497052eb851208e2100d2e91de507e60fc801f04014ba60c786910322064c7668ead25cf01f497052e5839e0822971c34f1d594b860778172a5bf0a6c96ec0b325b71cc496cc7eb0dc14b5e34880d505361cc439b86ad0d721b8438880b325a23f0c2aa855b038605d496a816f1d994b560ba817702f23a0c72e92d3809a025a968c42b1f614b3e06080c306a94b3605c80bb06a94b2e032828d2593075c10b52c78d26192432086390b2a164c7e3805703ee075c79985b3157a168c7d847cf88fe044a361c6c30f9d4b161b48350a587197c352925da4ba19fa960c021257f00d40fb52bd8d224aee03e8172a4c3197c93052b985be3dfa1a7c2e11efd0d361a780c506991d0e14886148d8f1b1c3a152b78cb613a434641e183c2078c32a46c58d8a1f9a95ad2a50d931b243f852b38cc2171c33f52b18cbe1a9a39dc7ef0e751b2636487dd0d054abe33a865705fe1a32956cbaf06362e4a344c6570d114aae32f8682a553077401b52a78ef611aa952c66b0d4d1cfe3f9873ea547157c950c77d0fde1e8a94fc44708d51f5e28c869c8f23046c16b477f8fae18d23bdc7e30efd1d063bd87f30f211b06360874105ad4a763bd87878fe61e1a94bd2970ca94a6e1b39299855e0a9c0635297806200cc2bf529583ce0a2c11b52938cde131c948c11b09414a3e324863b24dd08d614482348f4b157c3f087e30f494a3625e844508d14a2e00e803307554a26075810ca50f039c0865285853a4a0e38d87eb0e614a063af927f8f8a1be20eec1db03ba195293ec08107f549ee3398550a4f303b422f468f8bd21a7225ac6570d1d0fce04083f2895f12d432284aea4ef159434e527581721552939ce2309fa38aa938c08106ee101c1f9526f8a4e1a72936c28b047149ae0ef8234a4d30f942ec52678d021624932c7df0f5b1fbc3d652638a3e1a72930c68124bf1a9492ec7dd24b71fcc3f8525988a2114c01b45f58be617d40594d258a5a112c27f4d0d9a1a13142648d0e9a1b343426d8d249a4f349c69b84c31a25) (ReplayFast.packedGroup 6 0x1c403a80771d663c640d39352a66b174c79446b180123a3411493a104e21ac478c807f051208f401881d91da64c0c77b81931d6601d49988e0c8d630024746939700ba08a49d0827100ee3b4c06a819301661b84356870b27460b3c1a692cd06ae1ac499a8e43047e090403d8ef7009e025c7068175274b04f40df53a380ba01dc0c993a101661b9435a86f7023e04f470653a1885a3c9a9cfc05d01664d1c092539d81a638329cbc0dd01c64e5a9cdc691091a12642ac8f2ca733034c06786a91bf14e5e9818eb2a72b1a4404083f7081a394a69ec0d501a6381a69dcd3b1a7a17dc6a053938326066475753918e522c8c14e538f848239029c6c03d00d14e2e79485a51f454c96992808aa7131fb436b52dda5ba0a729c3c6a91c854e1616792e4a7073acc9c0c5a51d854dfe92d87aaa6fb03649bdc04f012d4de603b805f039e4d6c11793778e3a4dd63f68728a68b4d1438f537380be4d6a9b8c5f11b9d4a167948e2326b6034c942536f832205e4059808926db1b843f586d4953f17c454f4bf59a0617c467f4bf397ea17c45f9536b885210b47d146bf8ec602cc35f86ea8d7b1c6c39186ad0d7a1b2c3b09336a6d31ad49b3c6e501654d9605986e10dca1ab435a86cb0eba4cde99b806ca6c71f6c3ae53618e461e743b0535f80be0184793535d838e08f29adc1cf04154d662d2837107891aa603d86910d514d5e326864105f20da41a6535586e212641e25353a57a0a249a8c03104794d3e144823ca69b10b47ab52e18ba60dc427e83ee944301f497046b180ee091406793348013002498b884704521ac45108f38a6971bdc08f532d81ba038c9818eb4944308a400486b1051a01dc5108369069a0d4416782ef031e06bc0d3932ca6932ddc1128b0ca67f01a4001811ea67b4cf40595327810e0a6c992c6d716471fb43994a21845200243588f4c90eb020406346b1a62e211c14680650d2a1a4416f834d06aa085c1ab80bd031e06bc0d38035038e075c0c483fb10ea1ac476b8eb71c8e3bec79a8f5d1eb205e427e824914411ac602e8b23264a1ac412082451c814c9602e932496471a540c486911c8a3be475a8ed51e823d14126817909fa288243ac1ab017a211c43a8e8e80130a34032800903ae4c9c1468229267e063c0d781ab034e0da41a682cf16454d0e9a380b2a6834d0405953238fb61bda69ecd431a7e17fc69e4b2380f64c8c9a18f4c96432c8459385f116454d1e37b93458fb61b929a1d333265b3a5470b805d04e2034c76d8ebb265a04f407193418dce49fc08f533f851a4b1403d8065018d4cf6374829f26771af439c5339a6723b240d08e84a67306640ce8ea6a66f001c1df533584e24b7c02e80611d3d4cce03a80771d694cae0eb931d809e07da004c28d00f60194004835505be4b1406353098bfe2e52733c7eb0de500260048693051a01ec9918261045202e40c781af0356069c98e807704ee4cac77d8e8b1d623b4478880d5085e399c984813d1c15399e03d817502ee025c0268e66a65708a4146807b2646002498e827700ee06ac0d7818f26563b5c7488f5d085e4cc4709530980ba4c22998c05d007e034409e932f80d24b6605992d90d954cae114828d00f64c8c004931d0396069c0d581af031e1a4c130806504824c9c995532d9d2a3de402e842f01654cae03d86911d2a017435886a91ee14ca61468065264f0b7c10b531d851a019410b82df1e711c1e3e287068d6309dc03b86910852174c5f5822f0e521ac437180b301aa3abc27e8eec90eb00c498180350d2206bc0d583fb1d223a2c7428ea11d4e09042e984fd17d50026349828d00f64c8c130822900120b7c1098875263a2afc79c52c581724b1298ec875003e01ec34986490c722b7406c809b08322ccc2cc8f0503da2d9a782cf051c160f2c7844abf844a2c442ff8b0890eb2afc56285ff157900260189303006a007c349828d00f64c8c1308691069a4b341aa83570136025c0c781af03560ff40ba83fb00123a447478e871d4e3a2c7428ea104e201dc06a842f09fa090443a92de80131a4c130805d00124c74992c27700ee3d647858ee71f6a090406a842f25bd4c762e9876d957e08ae18e8b0a80133b5479a8eb51e8a3d0406a827100ea038c21784fd001108a6349822b045201ec3b68201051a4c74130932383be08f298ec201260a3dfa989c357037d4c161af884d85be0d32100c20110994bd6167835726092136799822900f64c4c97a8f6305064c74426835126430d7c98fd2cf018d2136115822904a23d2c139807700be06bc7e192d101661b9435a871f25ca0b3c426531d9de60344718484d909a0d3297ac76d1e2e3ccc0e4822900f608ac11f8693052a0984144823d00624c0c7668075263a4bd495c531d851208a403d823d004e4c4c96880c7035e3f0a95cc26d00be02cc96f86e506ae1ad41a6871f059e08223b6c229045608fc12982571e963d8c03b826b0eda063c0d781ab1f863ab477992d100ba035405986e50d6a1c7c95c8f3325be4b9498cc357059e0d323b6c2290456095c3b69301851a0d541a892e385be0da23b6cef3045208ac12b8f631c62034c1298f4b1e66073c02f876d02ea4c2c766804f262601ec04c826b00ee08fc971834d06ae0a6c39886ad0832103435587271f423ee4116804106de054c00b52ada55a)) (q (ReplayFast.packedGroup 6 0x16c348946b01661b843f586d528da38dc01d946f27f6397c074817102ea022404383fd047e0fdc9e78ea11d1e174c9fb546f944251b471b803b03523a9ca3181a71d2e09e474380d1031e016c062946b265d51b651081a91d4e518c0d38e9704f23a1c068818f00b60314a3580b30dc21fac36593cb1cbe00f40a18068a8d701dc0398e8f28d3511c71b546388563a7a054c1a7018a02f402d869105a64f3476e80d1027a01a436586cd0fd61fb437086f30dae518c054826d04e63d3c79d93cf288e08f411f8e4d0062021ca33c17502e1518e0d38edd027a06a47c5818f00b6518c73980df0242519624c8f84a8c7069c76e80d103523e2c0c780bd00b61a449e580e91c9a05c403981750166109c21593b11f0d51867a782d31d214c4e0c780b9018a1a4c1328ed126260ac2a2fc273039e01dc3738721016608442ce86010c2a4b447e1545d85064f42a2dccb119811cbe3ce872e9df73bec79a931180fe4c42a2cc2e127e15156a2a8ecca80f0764a03545780c606b4253812ea8ab0c547a5545387f63d62a28c1fd289f0764131544d84fe3c62a25c0e725e1512637583c30ec71d3c3b1544780f6094411c54458636292a9b6d36d0165510e0278253288307640fb543f8dc602ca35cc31501661ae40ae543d81a23b4aa1dc0e101be3acc5108e8ca8733cd418a8f4ea86f01fc4b8543582ea05e45408e4aa80f01fc127823aa7f704e4a03532983ae4ca2774d3fb1dd150ce33e8306a863039c03181ab025950be18a815ca85b016c065808700d650ae9a986d8a853038c08f5427862a08b2a12cc4306363362632cc65063633b29f9c06527e5508e0d3942185060d42a0fc44708d1507603b822ca8374ff405954198502031aa0bd2bd01d20632a0ac07d0d2a1a4400e8053009e06340b8541386363412a08c27f0479503e18d83211981503637486dd0166109c21593b11dcd1d163f78744a817016c0688193037e047ca04d3230e1d4f2695e80e914424f2472f940782863a1a4cac98706322652a02c72f0f3a1b72a01c0d704ae0ac29bdc31b14ad2a0603d80d704ae4dea4b8c1df050e08f2492c92512e2315c07f8a3a924b249407e8101150124964e1810312491aee39780170f3a1aeaa00ca210352184c75386a11d594ffe1408216a7fb1f1437353fba7f63a1c0a48e00a7f7050409f8e069dd33a8c774813d1c4d4fe614293f4a7ef3ab49fac6250c251b163628782a7e70a0496453f186be0d329f7c65f0d014fb63588f1a8f271fbc3c947e18fc61f829f5c6e901654fa675e8a211d2d4f9e5108eba8efb1fbc3be53e596164f8e18d8adca7c30c6c58553df87f63e1a9ecc23d1e7532c61ab8cb127b234129eeccb119814f6e1af8eba996332c4197833d1a8132c6658833319394f6619b8c90a7af0a8430b860ea7ab19a429886a6a7a74e547c353cf80fa4f3a9e8c1a706a94f3e11d82390062031495e4a21834a28829e5c07d0d224f2a9e6c07d0d2200ec01e8e4d1ce64f2e074818102e14f2609e81391cc54f1e20c809a8fe31fcc3f892b08ddf1bbc3f686cca78b3ad42e98ec4a4e749cc701453d82b214f47644be397da14e45f153c384d609b478c53c180ba383c7a48f3f027a0f4403753bb88563c9a9dbc1ab05c20d529cec0e926054e4e555831b15514b4e05c80bd25a54bc603181ab25e14e3e77381931d414ae618d8b96928b4e4c74281911d0d24fe0c78ed50322064c75a8a211d1d181e14a86068e4f1fac3934809a73a4e3c72246b58ab21554356c5670965181e9db82290d622a3430386ad085a3882356c2290d622a349db860701aa1ab4707807727711ab603f8289047208f411f8031038e4c0c95c80751c05181e06a860700fe0a2411c823d262e009c018803526061ab49da8075101204f474246ad8d2210a421783fb1f6a03640d780c68c0f035402f93bb0d6a10a42168f3f0c0e1ab436593bf1d4204f44a28603127d4efe9ca8e9f00764ef609e8068a77701dc404813d1d1d1ad606a805f04e202cc37086e50d5a1ad4365871f27723a3c09e8069128a24fc00285ff04154ee602f827101661b9435a871f0dc21ab439881cf26b64b9495c859d059e2afc1a68b7b06ae17dc15053b78d62017c1148271001219243208d3d0b763b9421685a510ce2dbc5ba93b50be23b5455f92dca76b01fc1448239047a08fc0e392b8a767174c5ac53b18d220fdc9ca83fd275f00ec04453ad839e169410853ab80be4b9410785a51e7d4ea63ed871ea74f04e408f53a381a6033c6fc539d849a091477c4a8d83560b841a6835506ae02fc1448d3d14424ccc0318695151a3ad476a812d01ce39ac0c38e0f02ee050c487538d8e1e4d4e3ed86ce951b28845468eaf1442018c348812d0066039c1fd8e611c063b140a185d3127d2a3651080630d2a1a4409681330066039c1fd81870c0e1ab4365870b273a2a349c68e7a951b2a349a9539d8d223b9c9c6c5d316162d640ab8a10951b1a440bb8143028a388c71385d3094e49cc5465353908a381c0bb81be8c0f017c13886e10e3602cc9ad86010c0e2dea422c05f27191ac6114827100124e7403886b100c606ac170834d06aa0d5c05f82891e3204b45108eb31da606449d086950d2200cc07383fb1cd2061c79481770ba6211454680b309fa1b8479686ad0aaa1c2c2ad81c280e3) (q (ReplayFast.packedGroup 6 0x69c0c7805b0446000c9e6811f04ea4d0a111d313023a02ac99b81a7031e031406080bd00b61a441118171006200cc06e83fb023e1be43e286e70ebe02cc13a82191f0e16749aa8f84a627034469e80cb26263b5a111c22328e2069c111948702ea0474055933727ca063c02d80b30dc21b9437394830fd61f6c3e2940d0e161bdc3a58245044a048c76b8f4f038214c41a2548784ea09ac7a7422382ea04740d3818f018a016c1119313290602cc13a8277290b4fd47c7548381564cdc0c7805b0d221b8437286e70fd61f6c3e2870b0dee047c09180df28fa51cca3381c10a620c64679547d9c7a4f2c7315313a7ca03140688e3d0d5251f4773422382ea50dc9f2818f00b6020c065940d047e088c12480b30dc21fac38593132903075ca0a81f6a81b032c08e80ab266e069c0c7805b010e1b6436b87db0fda1bdc37181230166126413a8f84823b50dc05593370352069c0c780b9018a02f402d86911f163bb47a280d1027a01dc13a811d01661b8437287eb0fb61b5438586f728ce047c1ab835d01ba000c06f8f5d02e239f41588175279608fc0438e56823b50dc0d48f4500ee4cdc776813d018a02f434883351f6a0fec7d4803306ee10b40b88f991f8605d402083cb0d52184c72b8625285a09147ae40aba66e02a40d481a7031e031406080bd00b61a4416780ab1e5a3e2c776943701a204f47a2807704ea51ac788803f03964cc403486cb0fd61d6435583351f6a0fec7d4803506d60ddc10f80171f32167408e83cb07810cd62128fa881574cdc05481a7031e031405e805b0d2202aca1e8f211da604f49dd93bd28023c649e7823d047e00c401a817107f605d47948079066a1fb436b80871c86511c78d835d04de4b7a19ac6e30e1a02cc19a81bea80302a49de93bb266e3b4c09e81a71e4250f40c7805b00ee09d499753bd807600f472193cb1cd13c1602d804107ae01aa055d337018a02f434894371e0a02ac213842f08564b4479f86131f463eb477283f707f64e5409e84070c4a00cc01d8f931eae05c41eb824502ea50b2782d337034e016c78287590fd61b2ca06803f28024ef476e5401a81a00fc78287590fd61b2ca1b933700b6500476a93bd81a24ef2a3fc27d1e955006a068f050eba1f6c37293e5031e031402d807704ea02cc0688d3d1dae5004a3ec5d328e95036782875d0fb61b9416781a7031e016ca35947f1e023b4403b827501a202ca964d4370c2e3cfc7ab8ee51f0a09d40698f0b86ba0a82782c2cf266e0314060940d28fa4b2405e805b0d223c2c1fd8f0906d60ddc24c8f05077951fea1b946b1df151f6a069401a86e0b3c99b81a7031e031406080bd0d22085c01a83fb1dce3e1c7a0807728015036a1b82cf266e4f940d3818f00f250342e98f3b1daa09f4a3593311df151ae06280c1259150361679337018a030402d940d28d616749aa92c91e1151ae06280c1043e18540eb8f16a81b01e4a1b9337034e063c062940d0c2a01e4a1b805b0b3a4d547c28ee528023cfaa06cf8f1de63d2ca00c27526614cde05493e50352069c510818f00b63a347438e971d4e50dc06894631d1e01dc13a80b30dc21b943f587db0d961d7499b82cf28023a842e98aed1d59500606280c1017a016c34883fb1d3e00d41b58377043e3a6c2ce935d87960efa99bca2103523a9ca3181a71d2e02a474694371d1e09d474380d1031e016c03b80b30dd21e743e386e70f8a1d2c37287db0eba1b843f586cb27ca031406080bd0d222bb475686a10ba60d0c750835d07f63a4401a82031d57167410c4aed818a016c30a859d1d3e3aac1e893368407063c05c80c50d42182c1a1861706ae0ae2054c1a9034e28840c780c500b602a45768e871d2e3a9c068827928c6080ca3580b30dca1f6c38f889b818a02f4972820926ba3a3a101ca21034e2bb474b82791d0e0344054864d0c82080c17e93e500b60d9c748835d11365002576caed281a51c60688d3d1dad503605481a91442063c05e805b0d2251c413c92d727f604f47318eed279603a471e817100e605d4a3d87230f3a5032a3dc0c5017a4b941049479a6ba3b5296bc05b267e1e7439182090022001496b4aed815206a40c780c5017a016ca38827928f22bb4776813d267e1e7439192e504124d747a2533f80b61b4c37d933ea8f351c413c80a9031e031402d80d1019638f49e594471cc63b5409c80df25ca4bac08f4aeda8e209e4054818f018a016c57687c50dce1c84104820f001a1674059861528ef10bc9684aeda8e202a451081a70c9a190410182fd15da51cca3b8af6a68b4d141075477818a1a84a3ad3f51de52bb60548a21034e1934320820305fa1a445765471815228840d3864d0c82080c17e81a9031e02f402d8691279a3b747c580d1027a01a436586cf0da21fac3ed87c50de61c3ca39811f024632a406e853128e1322e3488ca90666322aa39c7110df2063c05e805b0d2204f408f812301ba14b4a38c17102ea0702a37c6e728db1f143a55467831e02f402d8691027a047c0df80dd28cd02a605493e5034e288402d8e871d2e034413c946d06ce51841ae940111420cf4465540194423a1c0d38e9706ba06a47539463031e031405992df0dc208fc3f593cf0e623a3c15082250c2e5004663546d944206a47539463034e3a5c13c8e8701a24f940c780c5017a) (ReplayFast.packedGroup 6 0x519c7a94bbb831e034409e81bf02ea071473e811d035e02a405c80bd00b6398407181791776048439a83310fb6395c78886cf009e0264034804108323e62730ceb11d920cc409080dd01be3984029810c9cfb047409e80d10152063c06280bd00b6392c36586cf0fd61f6c379870f0e6a07140df8bbb1d6e09b414d823f048208e475a4bbb82ea06bc0c780e302ee05e409083311eba395c73e826d053608fc96943318d2214b42988b5c823b047416781af027a0344054818f00b64fc475d8f7901c60cc477f8e4b0d961fac379812109323db2198c0a91d7601d409e80d1031e02f402d9407286a3ce40df930704e61c4405987c5084e10ac36d93b11ee10476054818f27f60cc475b8ebb06be0472198c18f27f604f4068805b00ea038ca14940b0de61be40ba81790fd61f1408e86cb0dce1c84725833106be2eea725c05b28012eee7258a811dfd05ee055813d01a202a40c7805b02f62eec9fd945f1d7a3d3c071942928161bcc0ba81790fd64ebc72686cb00d62a0401f8f00a8bf063c0bd8bbb027a034413c92d6977705ec08c80a9036202ac09e80d1031e031402d8eb31e42038ca14945f28161bdc721817502ee1f6c734874925a651f478c827506770c5419f417b823202a40d880ab17763acc790817b067551f611f805b288e094c78d8ef704de00fc14d806928e74d4c39a433ba8be390c0548eb3015604f4068818f018a02f402d81bf287a1c4419d83150f8a3c6439b8239288e08fc14d8f1aa8bf02a47598075015604f4068818f018a02f402d8179037e50f438883150f8a3c6436d8239047e00ec043543d81c601d4a06815c977702a409e80d1031e031402d869505a63af403a80e3177605d40c38189287a06fc02683670e1e1c44a2387db0f8a3cec36786f70dce09cc09080b328be01ac1db8f84a8bf02e405e803f00823c047c18257278d2eee169945e81570d5c05582cf069a2eec169943d28bf4f649d780a91d7a038c03a8119036204f4068818f017a016c348947300d61b2c3f586ab0de6005c090836b091a0fec2a88f870ab6517aa39c0b9017a00e401d80411c9a519c7c1545f81523af403a80d1031e016c03586cb0d9e1fac3ed86ab0e1e005c0e0836f28e63e0a9ecc0c5017a071c0e793d8a75f4ebc7c183cb1f094ebe0548ebd01c601d408c81b1027a03440c780b900b6517c09086f30fd61b5438594730382156c21d83fd08324ebc7265473817202f40bb81791ce63934026946788320262a2fc69128bd50f605482cf069a0b4c75e80e3023206c409e80d1031e016c3488175287a070438787db0dee0484a2fc48d0aa2159c7c484931f0950f634a80a903120b3c1a682d31d7a038c08c81b1027a063c05c805b0d22156c2a8848d02421bcc3f586cb287a3e141e5843b08323e0aa1ec13d01a250ee02d806ea81b1a4438287030fb61fb437b870d02424e860e0848d0ab615425ddc35701560b3c1a6813d1e420cbc19b898c81570d5c09e80d10152063c02d80ab023a3acc03a94290de61be43f587c50d961b9c5dd80b327423bdca00c03f00d14e8606880b9017a016c03480390076390c54080971e36094c9e1534380764d0a5ddc0c50c9219049d08f33041b16dc30a411d827a0344054818f27f6047475b820d1d62501c75a827325ad083609e80d10152063c062805b03924b5c99f827b0f3a3b34391820c823b063c9fd811d027a034402d94290de61fac3658bbb1c8e00ec03453fb827a034413692d69777016c09e818f28521be43e287210de61fac36580d1018a2eec96b806904f6001401f9337041b08349e6c59d0c294d0e0bc8086a66f3d2ca038f169777016c09e818f28521be43e2872d0e421b9c03a80d1017203140e78273016608442ce82b10c2a08fc117822d28be180418a81af1f1d0cc60c780c51df6073c13980b304224d342ce82238c2a3d8a055c0ab0d2a02a40c4811d80b604f40c7811d28521bcc3f586cb0df21f14390813d01a2063c062805b25ae01a4136827304f6001401f8efb041a511c2ce86151e95047609e80d10152063c06292d704da09cc75b94471d6902ae34a80a9031205d409e80d10232063c02d8eb300ea038ca1486f90dee1f143ed86e70e0a05740af80ab0d523ca2055c075031e193432084fd1e5a06bc17e8f2119620cc41f380b28153063c06280bd0d2219343208a21034e06a405493370156047417e943d1e423cb476993bd28023c649e7823d047e00c401a817107f605d4794807904460d746458f1b28e6511c3e28e430db6021a111c13d277a50f40df940b0e2250ec3e28e690db64f2c0438e42823b069c06280bd0d221a4ca1b811d2686088c213842f08564b4479f86131f5a3b947c28fa30c4a0fdc9ca86a9080e0d9c1318f571f260d7412283d717754d0e03b807300f23914731c6a91e81088ea1b80ab266e069c0c7805b04463cec76a80d1027a4d0c05986e51cc61f6c001934aa68750dc062827d04de3d2c989d3f51e69398e99b94371daa04f406881a71e760474055818f0172031405e805b0d221b8437287eb0fb61b5438586f7023e519c06e835706ba05c479a81750562520c11f808684474cdc0d38a21031e02f402d86912626088c9fd813d1dba51f47318275007603a405981710dc205d43f586d5010e08fc12494811da1088e98980ab266e)))) (q (q (ReplayFast.packedGroup 6 0x1b7603881ab1c820d9c21780a9031e01dc36e8eb31d7a3abc75b81cf06ba3262720c42f0bf202a40c780bd00b61a4472093e51d664bf499993c501660fec37293831d860dac1bb87db1d7e1d749ae52fd8152063c06280bd00b608f4a2381c71c7201cc9c092ec9c8310bc2fc80710356063c06280c1017a016c03a80b30dca1b9c3ed87c50eba1c7c3cd86dd113639047698edd1dce3b5435084fd047a151c018947b091a0b3c0984e41885e17e40c7805b00ea02cc37287db0eba1b7444d86e70f8a1e6c37087eb0d961b5403881ab018a02f497e93af0d42390427e8f410472511c11f93431ca94ebe03a80c5017a3cec11c9447047e4d0c7264e418bf2063c2a18f3f0152031434a8691288e501c0c48a91036a05e47258e40a5fb10bc2fc818f00b601d405986e50fb61d7436e889b00e206ac34886490c8216ec97e8f211e524e5e35084fd26af0c3c67952fd885e063c02d807501661b943ed871f018a02f42d292fd260f08f40e3820aa5fb1a4479d8f410d4213f46e7489b818a02f402d869107f600d41b58377047a3cf478c87091e7d1b7621785f9031e016c03a80b30dce1f143a586e50fb61c7c3ae86e10fd61b5403881ab017a1a4436e83f707f60ff41b583770d52226c98392fd1ca605e49d8530780ea3c8c721804102f2022297ec05b196316949ad489b80b63b4c7728ee10e1316949ae46dd831e1a442fa86dd0e123e1a36ec6a1062a0d6c1a045f58d2217d476e45f980e206ac0bd80a9018a1a4406880d301963abc76e8eed1de63b5c71e94470d523b542facee7062a174c27e8cf080e305ec03880a9031e031402d8e851d1a3a9c03a85f528c61b74747889b1d5a09ec2fc92ed01a6032ca348e90913701c40548e8502f63a9c0628e8d28c617d403a818f00b61854309859d19624bb4136889aa5db4bb410546dd80e205ec75394631d1a17d40548e8500ea063c062805b04e61b7475686150c26167410587230f3a1ba40598cb181a6226e3128e908dbb01c4746827302f63a9ca3180a91d0a1a4436e8ea10e1313f42e9831119e11b760548e8500ea063c05e805b0d220fec74f836b06ee169474d83cb077e1d743ed86e501660344743417b80e206b474681af1d2e3a1c326864105fa03140bd835d1962047474893f70bea02a4742807504f203440c7805b0dba1c8c3ce86e90da602cc1f3842d277e3a8236ec27904120cbc19b8b1082f701c40d68e8d0bea06bc74b8279018a016c0bd820b0b3a185475685f98b4a3a7a2fac0c5017a071c0e7823d1d1d05ee02d8071035a06bc74b80a91d0a3a3474380d102f601d413c864d0c820bf40c780c50e461c6c3ce87eb0dd21cc42fc946106ce0a849ee86170bea184c75645f9835a01c474380d101523a1403a8e8d035e3a5c13c818f00b61c8c3ce86e901661c7c3ed87490e561b7406285f91d1e073c18a83410466180c9fb45f9815206b474280751d0e034406280bd0472511c11f93431c6d05ee03a8279031e031405e869111361c8c38d871f0f3a1fac3ed86e90e621d24059833f062a3a3c11e8239006a08fc1fd829b1d423a4421493f680e301c40bd87090bf20cb408c80a903613dc62168ee48bf317e47b85283a8de02ca7b8c0a91d5d3bfe06293f48e131c240388edc9cfb185432486410b6d34ee2e98f3a993309ec02d80d301661b8437287eb0fb61cc438f82a10416185c2f7859d1a75322e13680c50c2a184c2ce861704164a0c1504709818a01c47308eed0e1205ec0548eaf1932322c136827304f63b5c76a8ef3108e0aac3094c8b81523abc03a818f018a02f402d8edb06be3b5c0698c8b1de61854309859d0c2e0a8439a87db0e3e082c9ad947899173b5c21793b527723b52384c0710152322c73087091d5d39860d78edc8e13031408c807119163bb41ab817b19323984384826d04f65214a304709a7b2038c02d8e7d04161c8c3ce87611dfe3e1c27e87089dff02f434883fb1f0a0dac24c842b078939f6062859d0c2a3e3c2d08f8c8e1301d40c78709064a057a3eac7ef0faa18d2730d3d901c6063c02d8e6104121c8c3ce86fb28ca0492730c0c504da09eca428f4e993305ec03880c5069a0b3c64c826d04f651d476b4c9980b6038c0c7947b0e461e7437d812509323b92645c17b02321934320832d05a60bf45ddcaf70d630ccc57245f985a609e408c818f00b61ac477485f928511ac6071818f00b61a442b38551091a04942fcc6f90f8a1c84a3d417b80e23b4a08ec69119160cbc19b8cf281571a4464c8d2d067a32ea038c0ab02f604742fc8071059e4fc478f40718bf202ac0bd811d035e3cb49dd939700e202a4759813d01a2063c062805b2852502c37c81790f8a390c373944701663c6413b93f51e6517e60bd80ab023a046406286490c823c6c9ab820d0d610cc636586cf0fd61f6c379870f02420cc40e2411d835e04f4068805b023a2eec38787110fb61f1436786f70e3e1b9c39b8069027a063c02d8003024204f42fc8f5d09323d5a2fcc03b000a000401c80d1031e031402d826d1cfa0a84059820b02ea185c2fc861325f92eee08e813d01a2063c02d81bf02ea2eec37986f90fd61f1436587310dce1c8403480390002001401d80411cc239f60c780b9018a02f4136829b054202cc105823f0c2e17e404b86131cb9398605c80bd1c8e) (q (ReplayFast.packedGroup 6 0x3adc1118f4f035606bc0048ed71d223d7430a813d01c616747b08f5707a210ac24c812125020f0a111c071286e0cc479a80a91d6e1a5418a82231ec23d5c1e884251eb21aa476b81891c8e35060bc8a4a84470cc41118f569a7f174c119823100220cac0ae43e984ea0c54009801502c60fa41194223815201c4a1b933306623cd413a818f00b602cc37287db0eba02f43488f6107a2088c1df836b06e2514a111c0c50b3a167c1114b2187a234aa576d3951f450cc6590826f018a2bb434980710c2a167419880a9286e4ccc0c78eaf1daa3bc4772831507a234ac2128ee70d52098c71e8245174d34ae02d936496432bb403880c50c2a167419880a9286e4ccc0c7805b1cc23b5476e8ef11dca3bb413581ab07a210ac74380b309325122576c33100e2002476e8b2100e250dc004884d066202a4999818f00b63bcc7b880b30dca3abc76a83670fb60c546638cc10eba174c5764b2180e20cc400483591db92bb67b880bd00b61a442ff8ee707f63b941b58377077e0f2c7704a2580e250dc79d80a9266602f402d8691007e072c00b822f06d617ee2e993de866301c406283310c26002451285fb06ba3e3c30c8f8c8bf70cc403880c50c2600241b38a2515da50dc42680a90d262c842fd8ecd1e961b7413081d700e250dc05494551d9a063c06280c100b6085c7bf82cf05ca0cfc7568749027a038c3ed934a8bf702a403894372666063c02d85fa964302a403894372666063c02d8f8f0bf74b7c2f985fb1a812bb60628613052e2bb45908f8e95db0a5c57c8297018a184c0548071286e2c84a2a4a2580e20314198861300120d9ca1b80a90d2228945768d431a56330c69f82251e963ad479d86a102b6055c19e8f45035a3a3c788c13d28152bb6a1b835d26923cea512c071286e03141988613001221341b380a9031e016c34a86931e220d745768ebd010605e40c4826314493c46999933d1a86330c69f860328aa3e3a576c35d1f1e2bb4214842d27a52bb60548071286e4ccc0c7805b25b9232e09e94288d9f4dac7d884251f710cd67c581ad1d2d0cc619880a900e250dc999818f00b6232c11f8f6704d609041228aed0d9e06bc7e08e571efa1aa43658fb50fd60cd4720c6e101652bb60388fc7035a3c445768f788d9f232c7b38245047e01c430b80a9286e4ccc0c7805b0d9e3df47d68e411cb610943548fb68d9f232c7b3824504d601c430b80a9286e4ccc0c7805b0d961b3c3f587db0dc21cd405992c91e16109472692d18d523e1a7e3c13d1c6e4cac7454f7d817202f402d806f1e0a01a41e88f9300724f1c7294f6780e20cc430b94371e8a06bc0d6884d1e763a3c78594732781232e34980710662185c05494372666063c02d939304c61aa44658f451e7e3d040d78425109a4b72465c69300e250dc9c982630d520cc430b80a92666063c02d826b1efa06bc4658f6706ba3b0c762842526793df603880a9286e4ccc0c7805b1f523ed421292dc9ecf09ac3498071286e4e4c13186a90662185c0549333031e016c348836711960d7418a933d053e32ec66087350e660f9c3ed87ed1f6e3e8c367872907a208b4002806c9197016c7c58f8d1f0a06b41e88e97053a04f439c806f0f3a1b4a36ec35d062a2e92198c071286e02a434a86910d260cc4213842b11963cfc7d18fad0d5249c49ca818904c63e4c0bc824507ae2872198c6170d2618a429580a900e250dc999818f00b60cc40d8884d01661b7437087eb0e623c2c7b38aed85ca51aa426d48704de3cea36ec0b325ba1b843f587311e163cec1208f00866301c405494372666063c02d8aed109a0d5c198826b0dba02ca198c071109a0d5c0d59437031e016c747932d027a0cc49e04aed80e206aca1b8369069a0b3c576826b1e712bb60548071286e4ccc0c7805b01661b8437287eb0fb61b2c3ae86f715da04f4a148eba9c8350dc7a4826b01661b843f587311e160a847c68357109a3df264cd3331d6a073c97648cb88563b0a38ac0d30c4a3b5a038c0c51cfa01c236ed2db054105ee2158f8480e301c40d5817b0bf317e413d827d1e4117e679982791f1d05ee2fc8071035605ec054818f018a02f402d86dd1e663b347798f8f1f864b4403a80b30dc21fac365871511963d2c11e8239038e076411f8f17007e4bb403681f10b823f1a465c0a91d9a01d40c7805b25a202cc37187ed0e521c0c05c80bd0d220c540e7822d047e4b540ae8161000613f47dc83f707fa4dbc44dc6a91cb91b762fc8071035605ec05486dd1e5a3e2c764889b1e8a0c54465842d1f51232e44d8f45039e02a47648075031e02f402d869101661b8c37287ed0fb61ca43ae82330ba63ed41fd8fa906d60ddc2d2935d1f31226e0548ec900ea063c06280bd00b61a4411e8035038e0fec7da842925da16947d446dd8bf201c40d5818f00b61a442178e4106ce1b74465807501661b943ed875d113632647698f211e523c6c77dc6a125f9326664c81ab06ce031405e8691038e07249ec823d1df61a8476a8f4125fb0d7427e8d2c993310bc0c7805b00ea02cc37287db0e3e06ac1b392ed041216941678f850d424bf464c8ee709fa047297ec6a119320d7497e811c993301d421786911a5a326497ec4fd1eb1232e03881ab06ce10bc054818f018a02f47598ebd1d5e3adc75a86a106ba08f446581c71931) (ReplayFast.packedGroup 6 0x5c11380b29ee31924320829106aa185417785b69ecf018c038869102a63d0479d808107ee0a443098f01886a031a74dc0710d260c5474d8f3f1dff01fc1458239047a076430980c70c4a3b8606c82669da301fc145823d006a1a441fd4e9b862a10ac27e807500b61a440a98f411daa17d404083f701a200ec1fe936f04d209bc98941538c92190403f897105160832054c6e526a601b2038c0c50152054c06980cb00e23adc71c86a927ea4d0a74bc6130c4a3d5a74acfc309323ab2731c64b0c8212dc3488f3b1d1e3d147a584990d4236e238ac6a91cad1aee7c58e4d09fa4b422facf451c8a13f473141b18c4a3cd2038c15301a603440388ed703624c1476d41b182a603440658e3d0d523b9c03894371daa06c477985d30d223b742fa831506de33c477083e3083233722fac15301a2032c71e86a91dce01c4a1b8ed503623bcc2e980d31dae028c05493331dba17d418a8eed035a3a1c07186bb1da2075c12b931c8d77016c01f81cb0d7608ca0d8c15301a2031438a861282a702a40a981b11d8539867568f8f01c6393e18a8162866b0cd47724aed8ab610ea375c6eb0165289618a85d3065608c2111cea709fa3a820d8c1b1044606b40d78153015201c4a1b9333031e016c7728e9f144a038c09e940c944b3a7c79f8f8501c650ba111c2231dfe28947b88ef2944b054c19ac1791f6210a45764223836206b40d7822286633f1c9b2422382ea054c11180a900e250dc999818f1dca3a7c79f8f8502f209d47298a8126623c220d8c331044601c405481b1260a054c7b6433180e2088c0a98335286e3cfc0549333031e016c0d58f85062a09d405983310dc61fb438187291dfe0574008822d047e3ea40548071286e4ccc0c7805b01661b9c3e2874b02a6088c05c80c51f621a849a48340866b03149fa94771f510cc6038943702a63cfc0d58f8504ea02a4999818f00b602cc37387c50e963bfc7d48f8504ea0c547d886a106823b940d9898c82a702a403894372666063c02d8eff1efa054c7668eb5269609dc05941539c9e3bfc03894370d22054c1988cf1066a06bc79d8f8f25a6174c7c343358d22054c1988cf119e64b8477f80a90c9219040d882290bfe16c4677433182a64b84727818f00b60cc419a81af1cc23d9c74b4335a5c23df477f80a900e250dc999818f00b606c41148335016609dc98c80e31d1d0cd674d8331a5c23df477f8155144a06bc98c8e9482a7054c9708e4f1efa3bfc0548071286e4ccc0c7805b066a0cc4059936b0d22190432584b703623c041144331a5c2393c11180a900e250dc999818f0dc61fb4381815f01c60cc474b433582a64b847278f7d1dfe02a403894372666063c02d815b066a02cc98c936b835e4d9679d82771f1d4c6603894370152063c05e805b0d2206c411482771daa3a3c7a2849909fa3be47a086f907f61f141b583770ebe0ef41e58f3c866b393c0c786910dc21b943f587db0e161bdc74d852b035e398419a813d27423be274dc6e50fb61bdc37087eb0e164b8411180710152063c02d81b1260a3b6c74d813d037e4c64a144e9ba5c23df403880c5018202f43488ea709fa3a841fd8eab06ee3a6a970ce4f1efa3bfc0548071286e4ccc0c7805b023206ac19a8f3b1f1e09dc05986e30fda1dac96992e11f0d4b4e0548071286e4ccc7be818f00b6393c77f8f8f1e7609dc05980c5018202f434883fb1d560ddc7c1415382ae054c51281af1dfe289411481ab00e250dc34886410c9612dc74a8f0184ee3a3c7a284991b6e18146dc4e95944a06ac1118071260a3df405494372666063c02d80b30dca1f6c37b8edb1d2a3be424c8f78944b05d47278f7d1dfe088c0548071286e4ccc0c7805b1e763e3c76e827702ee05e40598e731c9a1b8c54092d30fda3c0411f86af0e5228929a5cf7d1dfe01c405480c5018202f4348934307f63aac1bb8ebea5fb11fc27b52db87fa0fda96ac13902413be602d813d0241393e0548071286e4ccc7be818f00b63bfc7e380b30dca1f6c37b86e10fd61c2c3488e4f26864d2c7a58f411daa4b6c77c92d5272e3d1277cc6e10fd61b2c1118071286e016c0ba8177150239ac77c804d007e4bf479e935d879601b29a5ceff1c9e4d0c0548071286e4ccc7be818f00b63f1c05986e30fda1ca418a935d045a08fc9a5535d9dfe01c406280c1038e192432085b104314d2e77f8e4f26860c540548071286e4ccc7be818f00b63f1c05986e70f8a1d2c11180b9018a030432486410b62087415882cf06ae0cfa9a4c35705614d0e038943701524cb69f293c51d994cae2e983eea5fb02e405e9466a5ab02a403894371d6a063c02d92d4a5b701c4a1b8ed501523ad40c7805b0d2a39140c4817915223d1496ac1ad1d1e04f4a14943d065e06fa548c6910d4213f45484fc784ea51fa727cf7d1dfe02a403894372666063c06280c1017a016c34883f707f6101c35483fd1c9e3d2c79e827d1d5602ca727cf7d015201c4a1b9333031e0314060805b04ea02cc7558ebf1c9e00ec9b78ee09d571b943ed875d06d600d402d83cb1d560efa7bfc2cf042d3df677f8071286e02a40c7805b085a10ac3678ecd1e9608a47e186a91f1e06b472e83151de63ab40bc8f67827a50f277fceff04453bc61fd8f409a874c147bc4331a60a3a52111c0710152063c062805b0662))) (q (ReplayFast.packedGroup 6 0x1d402d80b30dca1f6c4638a9b19d60e5c68285a50622340a682cf2119db4fb478f4ceb84ee020403886910a5e49c477083f707f600a41b580c71f6e10cc2ff85f71bb12a6e1cb8f851e4e4ee47ab48c7901214ea461c2cf06a907ee040869103f50fe601186410a7619242dd80a9033a01d4038831507f21a846818d050bde3b8468343f987f2032c44d43f99e66073c13a8691010251dc02d80b30dc21b8c3f587ed0d961ca411688091ec63aac12283771cba103c1fc48098d22020403881fb81b63d9c1fd40a98a76008ca3b819d00ea01c4320864b03f60e5c05494371e7e3cec146835506a23f0416782ef06ae3a3c25b8ed501c61264788939f02ae33ac3028cec8153008c0fd83970a760204a3b819d00ea1a44054880904d20a2413f83fb1f0a3c847a783770b4a034c77f8f82901302a429d86910ea702047d645f58be217dc5fa815715350e5e1148f8e8153008c7a58f1904f614ec040869107f60ddc05441fb8a7602040119477033a01d402d86910d26230c13483f707f60ff401a802106d60ddc463943705023cfc79e8f3500820f2c06985f50166020c37082630fd61b543a9808b072e20242c081fa918f14ec46182690186231c13f92e125a31aa496852e180461904348853b0c9216ec04083fb06ee00cc1fb9477033a01d4038805b0c9602cc37086e70fd61f14365874b1d561a841878d05068a340c16785ef1a0e10c467d852d19da04b425b4eab80b63ec47d0804126b9231e01188c71e95230e29d8081004651dc0ce807500b61a447e088c300ca50dc79f8fc7016649c479e8eab07f53f0604080710192032c2fa823d004e031a461c023065a17e4348853b010251dc0ce807500b602cc37087eb0daa230c4638fad847a00d41fd4e9b8076022a463c6a10046190432485bb1e7e3c642d2830f1a05230e04080750d223d2c11c823d047e00d40ec83f91e2e0ff4206803f0116397229dc4fd004651dc0ce80751f7214ec4618f411d363e1c1468283118e3f0274dc4fd11863d0429d826900463ee4a3b819d00ea016c18a86a11d360a047ac80d301661b9c3e2874b1f3b0d641a04e9b804613f47dc86a111863d0418a8fac9197123409948c38a7609a401184fd1f7251dc0ce807500b60a2413f8f871eb21a8406980b30dce1f143a588c306820d7477348c38a7613f4144830f1f0d14ee01184fd1f7251dc0ce807500e2016c7ce8f4104ee230c7c38355059e231c05986e30dca1b9c3f687db0f8a1ca437b871f0e96232c29d48c781a23b9a461cf41062a1a8446388c3018e036c74d4fad9f7219243208fac9f3b008c27e8fb928ee067403a8f9d01a6032c7ac94471ca93f0679493b91eb13eb62dd938b1a05232e177822311963b9a29dc27700e23ca47d68f8706aa0b3c29d4fad9e52073c13b819d00ea0c54350822d06460d027cec05b00fe25c411e8f29038e09ec7bcd38b25d914ee02d92e4804701d4038805b0d22008c29d8f7901023b441fd8fa91e8a0ddc7cc804107961aa472b80cb0dae09a4142828f1eba3cb412281cf045a01b49a9872a8daf020434883fb00521b5c3094f798a7601d402d8fb51ef209a4142828f05220a2c7ae8f2d1f163d1406981cf03363ea421292ed0b463f027bcc53b1f6a01d403886130c4a3d741138fc11e8a3de47bec1911dd93de613586150b3a3ea4780c0d3084a2c8239cc35f1ef114ee03a819d0e7209a4142828f052214ec7c28f4f1e421d247c6453b8e720a2c147828504d202fc27e819d004601d43488f7d07ee1aa420383fb06d602a4968853b08623c047ce8f9307ae3eb27cec3d107963e7229dc05b0c1e16749698f270a763d5a969c05b08564da47db52d181a6032c7234fb780b61d7438f83bf07964d6c79140a9833a01d402d85f51e7e3cf4065803b085602a27bec28f050a09a47ac8f291f6e3e8c3a4c0d30856168c590453b839e183c2ce820b25da1c7c29d87db1a0e1cac3a4822d052e0d02054c3cb015202ca77fc3cb1a551ce627e819d00ea01c402d8eff0c26185c31282271dc23e1c7a08f5906a2034c135835705421ce43ce86e9016610ac7d14ee18d223b82780ccd90a5e334277fc4fd004601c434886130c2a18942ce82271dfe215c770c08107f600a436b485780e2184c31282271d363b8442b80c69dc33d643498ee09dff067403a8f3f0bea06c47a4842b019609bc590422780fe08f401382269dc301ec72a8263048a21c274dcf591e820cb434980d91dce0d9c72a82630dbb091436e46d78d22020478083f6844f1a4c03f8239047a031c0ec8ee082f70ef40adc48d025d008e0ab815b044e05ec01180c305221b5c7c540239d4e01c40118f8b06aa0d4416783571e223bb2011c3150dae3d140138023047905ee0ab815900ea016c74d8eff04d20a14148828b0d763cec0bd8f4f019600ec122936d010d3bfe03886910c263bfc04083f707f610d47b3c029018d3bfe74d84fd044e056c0ab807104463e1c1aa8351059e0d5c7888ee69de309049c94e9b89fa1a4418a8e9b004e008c01480c3047a3bc2113c063044e1b5c7c58291276e3de236bc0710d260c5477f8f44844f018c0388e9b044e3dc47c2422780c63a6c27e815b02ae056403a807100b61a442158f671ee21aec7c380cb007602041fb83fb07fa0dac04486d90dae1f6c3f686b30dc6) (q (ReplayFast.packedGroup 6 0x16c05986e50fb61d7437187ed0e521c0c01180710d220fa42ac8555091a0ef41e883cf0ace3ef2683c1b104ea01d40cd805b01661b943ed875d0dc61fb4394870300460fa41a04cff850a08324b8c48d077a159c458c3cf1f7d0d06038805b0d2215642aa848d077a0f141e7859d0c2a159c7df41b18336008c03a8691036202041fb83fb07fa00d41bb834107c63b4411e823b04fe08fc4588fb11eae3e4c0209395264a3762458c42d1f42226c75580412856022a1f1c0810d220fec1bb8071065a053c34a8f3f1e7a10b41e58f4b0d521b5c7228189050a3b541b381791e6a0d7452f43418d2201c42ac848d01020fec1bb836b005200d4196805b068225c4768823d0bf209fc05986e10dca1fac3ed86cb0eba3aac1f18ee11e4d0f8e02d83bd078a0f2c2d28f2286831a44038808107f60dac02d8f3f06821d743ed86e5016609a436b8fc68363008c0d886cf116209f40cd802300ea016c05986e50fb61d741f194371e823cfc465d43706e20d06038805b0d2215642aa848d077a0f3c1a043e39162008c67f8d071196066c03a8f2704fa016c05983e301863b8603f86e50fb61c7c37087eb0e6209f4038805b1eae376411f823b0062071c10482cf05a604b474f4dd984fa0a6c1ae8ee4919701fc13e80750336016c05986e50fb61c7c3ae80711bb23ca49c5820b041e071c00a82cf05a608f41e28ea10186232a6ecc07500b602cc37287db0eba01c4348837119da15642aa848d077a0f3c6a1c5671e5533b61b8805b01661b943ed875d00e21a446764d0780fe01c4682c27f047a009c681c0db018d33fe13e80750336016c05986e50fb61d747a08f191e7e01c402d869106e233b62d28ceb8e2a0f12458c02303623ee43678f4b00fe25c419685f9033601d402d80b30dca1f6c3ae88b11f612a6e246939e916301c4348837111620f3c7df8a258ace1552458c07100b61a441de8715891a1562374c6e50fb61c7c7a5807f12e23ccc19685f900e2016c99b827f039208f4104802700620b3c169812d1d5906c60cd807500b61c54a1b828f0c263cfc45886e90eba1f6c37280b304de06c238ad3f9101222c438a48c785a64b5a458c31102a63cfa188c4250621202613782791e351c560cd807500b602cc37287db0eba1c7c3748f3f0e2a0a2c9e647398516089a38ac05b1e4e3cfc03f828b260d1ba634880710ab212342aa805b06220dc41e283bd0b3a0f3c30a828b0683159c7a1431182a63d02054c2d3273d008e01180a906223ea41a086e90d763e2c7be853b9f8614ec13b842d00ea016c0e785a525d91aee374807503360c5435d46e981961c5235dcfc304ee1a447d4842d0102016c05986e10fd61b5435d8f5d0d520fe472b46bb8d763f0c7d4842d04ee016c05986e50fb61d7438f88091f8609dc7d4842d00e2016c32486411e5a16ec0e785a5042222c41e182cf05a612340998ea68683008c0548fc306223ea4216808100ea3d144b88f2d04f6169439c83411f16066c374473981523d1418880d31f8209fc7ae46e98d7634ac7d446bb8d223ea41e592711f310c46054831101a23bb229ec5a519fd0fb613f94468623008c0548fc31f6a10a41888f8b06823d142e983ed0a773cb46a1800887db008c0548fc306823d1403a814f07da3d745bd93b90a7a2c2a1f6c07105061ce41a8434180ea01c402d807f12e20a24796823d06aa09ec0e382cf04121c8c3ce86e91efa02ca188c02301523f0c214807500b6066c13e80b30dc61fb43818729062250dc7a285d3062a2894119801102b90c4601180a91f8610a403a819b00b609f405986e30fda1ca479683111e8a174c18a81cf04650c460548f2d00463f0c21480750336016c13e80b30dce1f143a583111eba0d0430b83e3017610f41fe830f1f3a10a405986e30fda1dac2f885f707da005497643e380e2089a1a0c27d01661b843f5873106b20a82188c07f0dc61fb435786e10fd61b54054807500b609fca238239047a395c11f81c700763a6c04383e302aa005a054c02300e214ec05483110682231c06586bb051a07ec00448c78152008c29d831106820e5c13b808128ee067403a805b0d2202cc37087eb0daa231c0048f4f07f21aea463c53b062220260388709850207ea1a0c19d00ea0c54404828125a20204348880907f60ddc1b58035050209d4110947700b61a4c05987090dca1b9c37486a10fb61f143ce875d0e961f1c1a283410d52098c5dc8a9b0c16231c14b8f5695370b3c032859d0435231e02d860b077e0a5c1e58f529013202406588c71135202613a82210d2251dc038805b0d2602cc37387c50e96202438486a106821aa49388ee104c6341c5dc82971ea633641e58f568e1351dc13a805b01661b843f586d51ec60204348889b07f3091496d8e9a862302a429d802306220fe438480cb0d760a0c9684709804614ec054831107f20e5c040869107f60ddc1b5826928ee067403a805b01661b943ed875d0e120a0c54d92d30b4a33b2384c023072e016c7c28f210e123e0a1fcc0810d220fec1bb836b04d2190432485bb28ee067403a805b062a0fe405980cb272a226c3508d030b4a4e1a1fcc3f9118f1a8458843f98dca1f6c3ae947700b63ec47d08b11079614e41de43118a7601c418881fb25a10c46054802307f20e5c13b86410a7619242dd9477033a) (ReplayFast.packedGroup 6 0x192432085bb1c7a3df42d288f31b9633bc6e783150d4217c47a28a571b993df637187ed0e521c0c0cd802300ea3df20aac6a102aa373c1dd8d669efb1ba418a87f5839e1fd40b04f718eb63d9e3f6876a9ea701fc13f80c687ef02041fb4e3d8d2219243208fa91f6216ec3508dcf19e6374c47c85ef062a375479f8a5784fe295a546c05b01661b843f586cb00da00149764a5780fe08e4402c2ad018d151e350935682ab1a842a34151877a0f0c1b583711dc24e2c7dc402380e2055401180c901a2034c0658edd1dae38f4141835100f64c82011c071004620149808a5680470544348802300e215542ac8f5314ae20142b386410c963c9c7728f57096606445468f6c900b295c0a88691004601c42aa814f0d2a0a0c2b380db06a20d7c96780c700f63b947d38e53031205240bc88049ea7055452b8f43872e350e1488e7c94af05440aa8f8482b302cc9a3812082a3008c34880710ab212342aa815500ea016c0a8815914ae0e5c004842d1e9e350c76e8271079e06440a48f2b81661b8437287eb0fb61b2c3ae806b000e0ef252bc691004601c42aa855902aa01d4320864b051e1854776859d0dae159c79e84b31ee23d3ca438f8d1e023e1a0acc15102aa008c03a805b0c92190452b83970b7610b45bf88b90eba1f6c37280b30322056476985a51611295e348802300e215540aa820d14ae109479583cf1a0e350c14886d69e5705441068a57084a05540a786950d2639f4148828b1e9e3e1c79d86a91c9a098c0c48edd02f2091450e420d8c921904134820c94af008c34880710aaa0554324864114ae0f3c6a182910419350e2b38f8894af008c34880710ab2123403a805b14ae02cc37086e50fd61f6c365875d077a001c0364a5782aa064473e82911db90546348802300e215542ac815500ea016c320864b02a21c241408a57072e1b3c77682771e7a02cc7958d431f0d3cf60a78191128a3b7417783549e570dc41408065091a01c402d86e50fb61d741e2859d043200b4791c0db11353bfe27383aa9ddb50dc34885550ab219043258f3b1a87159c1aa82ef0965295e14093f482a30554011807500e2016c0d88397085a350c5bf875d0fb61b94059819102a23b9c76e85f5850607ea0a8c15503620e5c216807500e2350c02d802316fe1d743ed86e5016605440ac81910eb21fac36a814f0d2a0f842fa83e9010600ec04483e50312295a5bfc42d0d2201c42ac848d0aaa016c5bf836b06e23b849c58d0707853b86348927c9a8709a413b827b0bf20d4478c835f00fe036c98f4b7f885a1a440388559091a155402d83bd078a0f3c2d28d4296ef2dc45bb85ff16fd391e5b78b710be22dd245cc27104f63c6a0aac15501a222e47724cff85a628662e98c909173055406880cb1c7a01ec0698ed707d20c54064807111361aa42fa489b80ca50622fac6490c8206c42dd8ee71de63b4c2e9853c87d33b541f68e3c836319243208cfe82ab008c03886910d2606c4110831507d202041fb855502aa226c2fa87091eae4e5445c8ee1010609147d8860304c62ee22fac0810d22008c1fd80710aaa00a4110814f0d2a1a4c2fa89711eae4e54041824504c63b940c48179143117d6040869107ee053c34a86490c823ec42dd9395010610c419a818914b217d452e489b82aa008c1f481b1062a10b445a889a9bb30a3c36b48b581021a441fd8377005201c42aa83f7062a0884196869312e21aa42b3843104c60d9c45a8d4119aa2e9c14b8cb49a830f3c1e58f96916b1a540a781891ea6391c76b83cb1a81226e040869107f60ddc1fb814f0d2a3e84206889b07963bcc0c48d4082ab1a44011807107d215542ac848d01020fec1bb836b07ee0ff40d88275033601d402d80b30dc21b943f587db0daa1d7445a8f930082055479387091eae4e54122808a82ab0fa4040869100460fec1bb80710aaa0dac2ac848d036209d403a819b00b602cc37087eb0dca1f6c3ae88b51f26010437187ed0d5e1b540e7801702aa4ec245ac05b077a0f3c1e585671f2d0fa60d8802307d21ef47d1802303620fa43de831507ce22d245cc28f1bb122d645c88b500e23b844b886ce9dc30cb47ab8ee506ce0d746604dd98862184a4b8c2851a051ef634880710aaa156c18a819b00b610943678d070ace215c7738fb3050a05247ac835d00de4e340e243e9836209d40cd807500b602cc37187ed0e061ca41f489710f7a3e8a4b8c3e9036209d403a819b00b602cc37087eb0e620cb47d88dd912e23e8a6ecc28f0c264b2414082951d2d25c6348802300e215540d8827500ea066c02d80b30dca1f6c38f86e30fda1ca418a832d1e4e073c11983e51f6225c469f860f08620d9c6708cb7066e4b9269fc05b0b3a4bb24b8c28527ea3ec21f4c1b104ea01d40cd805b01661b943ed875d0dc61fb43948703062a008c038869107d21ef42ac8555091a341c4b883bc9a0f0f3c2b38fb292e31ca43818075002600540ae87f5865608b23dec31504ea066c03a8d3e87d306c418a87bd07d23ee4147885687d306c413a80750336016c05986e50fb61d7437187ed0e521c0c01180710d220fa4683828f0ab225c42aa47bd836209d403a819b00b602cc37287db0e3e1b8c3f68729062a008c2958dd91e52073c119935b0ae617542d387bd0fde1fd43518b109bb306c413a80750336))))) (q (q (q (ReplayFast.packedGroup 6 0x1fb43ed87310e061ca438f81550a763e1401185f90dd201d4348831519e2058c008822d048a4e542a393351e65151e374807500460c540b180dd0d2222a4679807100b64b949ad82cf0fea04b4730453b82aa3e140aa8f2702aa1ba403a805b041a17e405986e10fd61cc40ad80230d22151c29d8fb116ba1fd634885ff0bee33c419982a08a8f055479f453b80fe02cc37087eb0e6223e497682cf038e047411d823f05350556374807500b608342fc80b30dca1f6c38f86e30fda1ca438186e10fd61b2c0ad81550a760c547908cb1072d14ee32086490b76008c03a869119e233cc456816302c233bc00880e102ea17fc1168e831d5608fc12280551cba089e06c809682ab190410686490b7617e4374815b004601d402d869102aa3c8479d839700fe16946e592ed1b9e071c2f8823b047e4b720aac023041a190432485bb0dd201d402d85f901661b9c3e2879b0dca1f6c3ae8691044e3ccc5bf81551e59089e0118151041a190432485bb0dd201d402d85f901661b943ed871f0dc21fac398815b00e21fd403f8227017614ec30b92dd054208fc08e823b059e071c104453b8c8219242dd80230d2214ec2d288410a8d14ee011807500b602cc37187ed0ed61b843f586cb0d223aac9388fb906e214ea3fac6911e964eac2d28cef067a373a106c6e902a2083445c94871f0a01d402d80b30dc61fb4394870302b6008c348831519e622b40b18161002205d4116823f048a09043fa805b01661b943ed871f0dc21fac39892e51a7e0cdc9eb48b98dd208340a888b91e7d1ba60cd81911db908361068151290e056c011807500b61a4405986e30fda1c0c39486e91e420c54456816302c200440ba822d047e091412087f59c864df477b46e98dca1f6c38f86e10fd61cc402d92e526b60b3c2ce85a30c1e185c150811d1f1908360ad8153041a3cec0cd86e907a23d2229dc3eb07fa10f20adc1510046056c29d8f5700123c6c7b186910c9219042d287098b762d5a29dc15b02a201c4148861506aa192432085b705be3d320adc1511eae05447a7819b00ea016c3fa8f6304fa02cc37287db0eba1b8c3f6876b004601c43488709286e3cd40ad853b079e1aec5128f5a8e133d8c5bf87088feb05447a7819b0fea50dc1478e971e6a056c1e88f608feb05447a7819b004601d4038805b10123c6c05986e30fda1c0c39487391e6a50e43fa47b78faa1eda45cc0710e7121069b88dca8e13190432485bb0d223d3c78d8f631eba1a842d28dce82b701d402d8151290e02cc37287db0eba1b8c3f687030442008c0388691287222a40b180dd0026038c1de815b1d211ba603a805b01661b943ed871f0dc61fb438186e10fd61cc436580231e323cec546806d0b3a000c002860f02c6082430b832f054118167ae84991d21151e3488dd51ba217fc6e6453b9e9e0d047b142018bf222e41004331a78609cc78d415180e20544198828103f64fe4367433182a20a04038833103363cf2198c151050250dc03282950046053c03886950d220cc429d835106aa0d5c16782ef1d2e08a42a380db03f6031c03d88f70312174c4208ee702f239522a3c0711daa3a3c06d813d01c6031ca05807b02f2391229dc33102a20a040328295004601c474b8e4f072e036c0fd88f3018d0d0634883150d4233ca198c151050250dc011807500e21a44198832d06aa0b3c17793f90452151c07183410a761564776848d04ee4e7a1a0c6410c9614ac25b83408a8f0cc40a8807105020d541779437004601d402d8e8f03f609dc75080b311ea3d9c371434180ea1a4407184991b6e36e4302939e866305441409437004601d4038805b0d224fe419880b30dc61b943f687db0ed61d7437485471a761aec2aa87091196341c1b888f50681151e03a805b02a250dc14093f9066202cc032802300e21a4471e85468dd33cec1cb81fb11ea3e1a2a3c0230d22151c37448f391e63e1a727c281286e019401180710d223cfc71ec315115a340a69dc6e50fb61d7437187ed0ed61c0c0a89437004601d4038805b0d221aec2ac848d0e120ef446580131c9d1aee01180751f863d1435d88f51f692a06a0481c491eb0dc4995453b8a763d12465c6e50fb61d74a1b88cb1e8105460a8828300e20d441af92cf00461a4447a80db03f64fe40638f29045201fc47b85d31e3123d60a8828300e20d441af8f6d02a20a0c038835106be4b3c01186910c9219040d882290b76169447a8d0294af01c4141835106be3b6a47cd345016522c613992e482a3054406d802300e24fe44588f8491e71a4403f8d3b11ed22c61cb8f210d22192432085a50b7623cc47a8dcb19de373c06385f104fe373479d82a5044a2fa20a8c02300e2054445893f911f20cd634880710aaa008c0a786950d9e1aa4938856703123e4c19a8fa707aa29d247cc69100e21554011814f085a1b3c0fd92710ace09fc6a09455199d22c69fc94771f8610b471e415191f2066c03a805b00e24fe42fc80b30dca1f6c3ae815116fe1b843f5870b0d961a442aa855b0ace3b947d381490382392c0ba81791e122a0472941518d2201c42ac848d0aaa016c7d885671162054247cc02300e21a449fc8a571e5a3ccc35080db19e623e447d80c7062a513252bc19b00ea016c9fc85f914ae02ca7bec0db1ea52a460bc8a9094af17e401180710d22) (ReplayFast.packedGroup 6 0x3ca403b813902421be43e286e70166193432082fd02aa4f941f385469217055403786ad00fa2884038930b28e21a440b9802501d223cc145880900b623dc78c93bd1d1a39a4796807702724eec99748f782aa01bc356807d144201c4a38869102e603a4404884d9d3e213473c48f380e2232e06388b98d2a232a037c0710d2a1a44037807d261605cc01280e911720a3c06388cb81b2063245cc06f14421b8c0aa94710d2201f4038817301d2202473e828b0d7622d67948ea11cf62136169813925ad1b8e0cf81951d0d1aee1b8842500f22024348807d00e205cc07480dd1442016c05986e10dc61b943f587ed0fb61b2c35786f70e3e07ec35d87599d1a39a49cd92d48d771a4403e807102e603a406e8a2100b6073c00b803d1cbe0b4c97241fb8d2201f4038817301d228847358e8f03f63c62037c15500463adc762826f00f201bc14786150b3a3b2c78085fb832a3aba037c371084a05540118eb701a601c434885fb0aaa01bc2b38ec680df1a440388559091a008c02d83cf077a1d643f586cb00de052475745fb80463acc03c826f02a23b243a48eca87f3521c4268f3483f704e4422415580464f94038869127f207ec75e839700fa05cc01985fb03f6055413f8f3a83f74fe403883f9286e0a0418881fa87f3008c038869107f21aec04088a987f63b0c01981728d770fe49fc85f927ca01c4356831104fe3ec435d8a211e823a3c0cf88578d2201f4038817301d2037451093e500b601e421485d31e3239ac747813905a6047c37c87c50dce02cc0688ed48e47008c0a8869100fa01c40b980e901ba288402d8f4b1f861dac03b94770df21f1437388a901651ab60118ec287f34fe42fc802300e2016c34883f90ab21234356808107f600d4019836b257a3b347599383085a0f143b0879d0e465044011805b26b63ad2356c69100e20fe42ac848d0aaa4fe42fc86410c96215c51086ac90af1b3c011805b1d9a3acc76288410b4a0dc4a0383c51d621d840e4879d0e46082a1fcc64127f219242dd85f9004601c402d869102a20fe404083fb00660dac1bb92bd1d7e3b347649383079610b435083bf121a1d743ed86e50166032c3548e3887f319049fc86490b7617e49f280710c9a192c367885714420c4417e84b704fe0fa403b88ad0ba64e2c7da8ea10d420fe2456c69100fa01c40b980dd1442008c0a88ead1d2a3ccc169939f1153034477948578c8219242dd802300e23b347598ec91082036c35085a500fe09fc48580c686231a5434883109083008c99647f580ee4e7a3dece8f1e223b520fdc02327ca01c476681fb27890fe624c8dc487d3190432485bb1e8a0fe41f4476b80b63ab474186d71e651c260cf8ead1d421c0e2e98e8e8daf0b4c9d343f99e96169478c43e99e963c6474786a105a632ba19ac49925a90c4603e930b02e6009407480c701ae0632116c3bd02b74c3c3654155804601c43488ebd1e7601f49a8817282a3067c0d18ea714423b22011c15101a2034c76b802302a2034452b402382b6008c0a880cb02aa1a441168e4d072e1aa49d98f86845b1a44011870302b7054406980d11dae054406580d107d105569fc815101a601c4348802302b61c0c7a74151804605440aa822d045200241fc422d82aa054403885ed05220d441aa92e3045905560aa815100461a4418886d707c60cd418a8cf119e6180c1b38ef30dd30d7465d433582aa1b5ca3b83971f1610b419a46d78dae1ba47c24703862a2c0a374c311062a008c3488b028daf1b5c18881550046053c03886950d22109421586e91f163e1c2aa8edd0d5249c42b381891c9a35040bc8a748dd30554215842502a2008c18a86e9116a1ef2374c2210d221a4c7da86a904c6395c1228baa8daf05447a783110dae3d5a055c11d01551b5e0aa8151084a10ac7ac88b51eb90c460aa815100460c44a3b83e30a7610b419a8fa88a771a441cb83671de60d7458c43e3a69a3d8a188c15502a201c439c8f3b1e7e0f8c188415b8e723cd20aac15102aa056c004822900460fe634886490c822d745ac85ff0e11056e0aa815100e20a441a8835525c6056a116c32d1e85089e1488355059e0d441ab805b25ca1c6c3f58731041b0a8430b861282b7350c0aac15b02a2008c03a805b0dd20554a1b884d01661b8c3f687030e52083429d83f91f0a213437480750d220c5467888ad02c6058400880e102ea08b411f824504824e5411386bb8ba63e8a1fcc53b041a1ba403a805b02b605440aa9437109a02cc37187ed0ed61b843f586d500461a4435d839711ea3e1c04086a907f2393235dc53b041a1ba403a805b02b605440aa9437109a02cc37287db0eba1b8c3f6876b0e521c0c01180710d220c546788cf3115a058c0b08013002203840ba822d047e09141208227068217fc67586ba844f3a0c72e8f1700a6089a29dc155286e3ce479f8155286e3cec10686e902b60544426802300e214ec2a3c11d06ce02aa29dd43700ea1a4416782e51cc63a3c2ac80e315350836374807500b6056c0a88155286e213405986e30fda1ca4381828f041a14ec30a859d1f0a2c847c6453b851e0194011807500e21a4418a88ad02c6004411682450dae185406388570b3a036472d8f011ca5083614794370c2a167479f8b211e910556374815b00ea016c10685f901661b8437186e50fd6)) (q (ReplayFast.packedGroup 6 0x3ad41448fac815b05540118eb71d6605cc03793e50c92190405682290b764e0c55f8abd0d524c5a056c11d014202b40378071044d05ce03780710d2205ec03e817300624d3c0bd8a2100de07ec114811d27ca24fc2e9938e83f7350c037417b82aa047405080ad00de008c038805b1d663adc0bd807f108e0a2411e823f06a20d540e392f482f7008c08e80a1015a01bc0388841044e3ad208ec06f00e205ec1cb811d03f6376400441fb82f60e5c08e83e900e205ec037839703f604721cbc06f00e217d4a38411d82f602040388691066a05ec0aa806f0046016c32486411d663b0c75b826d023a08a42dd842d0b4a326443393b482f701bc0bd8071051a0d5416f8351072e0da41f4c07100de0c461468310872f01bc0bd833180e207ee146835505be008c75d417b80de1934320817b03f62884a38820fa84651741af82f883f703440118eae82f701bc03886910c9a19040bd826906a20d541ab82cf03f601f4510930b02e60be40ba803101ba0d7c11e83310f7907ee037807104d20d440118eb304da4f6c75b417b80de01c4348817b00fa05cc018934f03f6055403793e500b6083c1148547085a10a430085f30c063cfc58882252509083e348817b00fa01c40b98025261601bc9ce8291119507ee0bd806f041e0a240fd807700f23d020fdd3e502aa01bc0bd820f05120a442a3822900b602cc37087eb0d9607ec2e993b91e51083e348807d00e205cc06e8031261605d4510806f00b60d441aa823d06ae0b3c9e487bd00ee02cc37086e50fd61f6c38586f7037e047c743417b82aa01bc19680231d6e3b14759817b08523d0a0bdc0231d8a01e4037807100b602cc9da86e510823ad43ed82910e3e4e141aa415580de008c038864d0c820a0c1a8835506be4f9c17c406f804601c4348806f1d7a01f40b9803327be008c03793e91d7a1a4403e807102e603a4739813901ba0094018815528e24f9403c817b1e4250dc79d83f90ba60e5c14783e9041e08b602d822d01650fa62128f84845b016c37287db0dee3dfc08f417b804601bc9f4817b041f064c76e417b82aa01bc7a7802327d23af4348807d00e205cc0748e73027251c442286cb0fd61bcc370826d00f2037402d80b30242109c24685591f1501be0aa802300e201bc1078065286e0fe46ec817b032a1b8c5108eae82f71a44040802300e222a4348808100e205ec19a802300e2016c3488eb71d0a4ccc76680d3085a02cc37287db0eba3b841b583771d7e0f2c1de848d09321564764417b804601c402d8a211d6e4ccc76680d3085a02cc37287db0eba3b84019836b06ee3afc1e5817a841f1a44037802300e2016c10780a1015e05442ac8ee10dc612341b583771442129c75f8ec31a820104116806c841f0554404869100de02040118071041e3d5c7618f2701a628840b980e91099083e0aa806f0d220204038820f066b05cc01983fa841f202408e802300b63b3475b8eb3270610b40698ee106ee3afc1e58a8d0d7a0034105411d804601c402d8ed11dc200cc1bb92bd1d7e3adc7618eb31d6a01041e580d300da1b2c3f5871b26b6168c765406fa7ca01bc08e94371082288438483351f4601bc08e943710821a4403e807102e603a40aa947114424f942a38fc7066a016c03c8605041e02cc21483e71d0604e41b38ef306ba2642107d3e5286e181410785d31e7d083e37087eb0d96016c741803d041d047619a86ad14421b8c0aa806f066a17e4356869100fa01c40b980e928e2288445a806f0bf2055419a86ad1442193432082fd27ca0fa408e83e308520f9c29d411da79e01e4348807d00e205cc07480dd28e2288402d80b30dc21b943f587db0d961bdc3b586b5023a4ef47468e69041f04e4034411d80f2016c05986e50fb61c7c37087eb0e621b5411f93e5053a4b7c2f7811d25da083c1f2800503920b4c0458e8b04a638da35ac05b1d2239b436b8f1a87d3215c7d8433580de05549f283e9286e210451094710e122104348807d00e205cc0748a211f8e1b3c02d83350d6a3d047508e7b00ee00f409c80b30dc21fac365806b1a0e155235ac69100fa01c40b980dd14423f1c9f2805b00f2181405986e50fb61bdc2ac848d279204822fdc35d037d0cd6420869100fa01c40b980e901ba288436793e500b617ec03c80b30dca1f6c37b8605066a174c74a92d51d050cd602d8e6b066a3d12302c7031d5917ee02d8f411d4239ec7da8077027212640ac45479eb23cd42e98f6287d301bc0aa85f90a8e2884371815500de17e42a3869100e21904510864b0d6a01bc2fc81550a8e01f451094710d2201c40b980dd01d21b3c02d86bb01661b943ed86f70eb201bc0aa85f90a8e288435d869100fa01c40b980dd0c9a190417e94710d9e0fa42fd93cf047e181235dc64b0c8212dc32485bb00f23ee47508fb52716126447546058c8219242dd805b115a4b7c96e85a517ea0cbc47c45fb9eb25184748860500f24e7a1f4c547144251c4367805b0d760fa43918077039e3de22a3c6410c9216ec36780231d9a3b1475985fb0b4a01e40118eb701a633b476486a116e901be01180710d2201bc2a38065051e3b0c03e930b02e6031c07488b88a8f01bc3568a210dc6055403786ad00fa2884038930b28e21a440b9802501d223cc14580dd1012016c4858559091a23dc78c8e8d1cd2) (q (ReplayFast.packedGroup 6 0x1ada38dc7f30f751c5e3f987b48e231d3c3e447098e9e1e7a381c74f0ead1c063ce87c68df31f143c746f78f8a1c42357c7ed0d5d1bce3f687548dd31fb438b46358fb218d235bc7d30c69005e35b80168d671acc00b46af8d5e005a355c6ab002d1b9e18a819b04ea0cfa372c28904791b8e02f88b08dc3038c02e92fa82bb06440ae46dd80ca4ffa36bc673256d1b3e03f9294846b01fc11a46bb80a64a2204fc07b013d026e03d809a8b2b19642ca421780ca085a1fac08107e9087e032821e8437019410d421980ca086210ec065043908f603f823c846f01fc11b423980fe08e235ac07f24d508ee03f823a890b196c242450d8d221432287c6910a1d144634885108a171a44285412d80c604b2099c063026504d60318134813301ec04c409780f6025a04ec07b013904c60318130825f018c09745938cb2164a2cdc6590b35165e32c85968b3319642cc448b8cb6122a243c65b090d120e32d84828913196c244468b8cae1a2a346c6570d1905b603e816c82d701f40b5417180fa05c2289c6910a2502ae1f080aa8d5b01fca0841518336054234fc6710d1118160118e2a8c07008c7134601804638822fcc0231c3917d60118e0c8be7008c7054547804638022a1c0231bf914f60118df88a77008c71745378522031a1fdc14903810fb603192fe82bb01d4070817702b90fa6069884487cf179434e43e384de03541ae829a866b2c8c39443118336017c1699428861b14e429b92830689089e34f868284474cfc107c79d0e9902ae038864d0c8202ac510820e81671d3c3b740ab86764f94055807105060d7c1a881af28b2251403c80b3280e0fb4423823f0046380c70392731c1637e4071804502f20334043815f0daa1fac38040b380460c42055c07105060d7c1a881af28b21a447428223016602ac694831919e102ce038945905060d7c1a881af1d0a088c74386950d220fb40c48e3702f2299418c8a5281574fe430240718676008c70c80231c46089c19a943707f20d9c03880791442008c7098d3d1c02381c02e819f06ba0c346fe80df026e0f8c0d48e2b084e02cc37086e50fd61f6c38586f7038a047c09082cf0a5a02aa1f1c0231442380402e80790d224c2c0ba81bf0e1e1c443ed87c50dee1b9c09080b3091a109c2ac8e2a861b008c7078e130d264f2c6fc8263048a0c345d2433580e22884326864105fa089c1b38300844f4f94113943706690d0603e81a91a050cee0118e16866b008c71183119c1e174c9fc8e30844f05540388a210c9a190417e8226861f017402f8e8c844f4f94510807d00461a447068e231c0e380402f827900f2065416993f91c6210a42e98e0f279e501c1f6827f047a08fc7058df900620334022808b257a0f940d48ca90d4238aa038c07102e506e6a1b806e80e3008c70c80231c4601c40dc8367286e008c3488e0f1c26381c188831506ba330465d8e2107ca32dc7178419196a0f2470e41b9804638640118e2300e24fe40118e31004650dc70783150ba62c2a0bdc07f24d901c60b9807102a90476145861480e302b419a80c5017a01c41b3817b0c9a19040dc81ad05fa047411c82271da63a1c1698bbb0681089e11f864d0c820bf40558809033601d4113835d01aa4f741f383e306763a3402e933d0be20c3c66343e39e660cee02f92de844f193432082fd1e3651841ad8340823b193432082fd06ce2024113833b1da63b547798e8705a6047219dc0ab033601d41ae80d527ba0f9c302805d01661b9c3e2874b0676174c78c82d306810cee0cd8f331e960b4c19d42278a8e50e4a2d41b980e20d9c0bd82271e363b5c1f18f631eba017c0dc43358046388c038817b0452089c19a83978046381a1a0c30f190d0cd640480231c1a0cc40cd807501aa017c21480b30dca1f6c3ae80230d22156424693591c410cc60118e30844f01c41b3817b00461a447188e0724e638ac1ae86a11a5906e6404819b00ea1a4427e86a11a5a27840de81b90a8602cc9fe879a82f701c40bd807f051608f40e387390452008c7068e071a7a017c1ae8c8a82f7089c038864d0c820d9c0bd81ad05fa01bc18a80231c1a384c7038e0106ba0b4c64343118d26098c0118e0f0622384a113c0231c46008c706807106ce2024348817b0aaa156c113806f062a0cc42b380230d22381c713835d198232ec1f28cb70832387465a83c71c410cc60388228844f017c34a869304c6062411382290623008c70386dd1bf108a60118e12844f066c03a86911e6a391476a8179019e0d740e18a6914ca1c441f3941a83f71b9c059417b80e20d9c01186911c1e384c7039273062a1ba2038c07102e7008c70140718046386403880ad8046388a038d3f90bf21a54326864100e20bf4056940707da062403a80230d2238347008e311c0e382c6fc805f05a610a40228179019a291c9b783e5148902b6326864100e20bf49fc80ac80e34fe403881ad00461a5471892731c56381c1a08e0f07da06245488df882ab008c70c411d862a2862056c0231c1e0c54056407180e201fc682408ba6da022a056c0231c1a380467f8e3080e301bc9fc932d004619243208e0d1c32388c71883150ba616ec29e8e2080df383c011c02300de02b40389300815b02b4037802300e20c42056c06f0662008e038869102e6020419a8173010201bc0118691015a) (ReplayFast.packedGroup 6 0x1e42460c445098211aa44ac89511811286337811b098203fc250929d08d53d0611283e523e2451c16991bc8fa701ec015801b00fa1f4c0c24f3f889e144279ec69b03113cee00d802d03ed3ce601d80689e6b34ec1324f338bc6098a6dbc4251b6d1fa600d802d03f91b0636087f68d8f0b5c36387e89e5b020403e8f2988aa144244ac31b11291a36339868c9e4f05f485046bf8d7e0ef2790c28703be086278dc3d70b0a2cba780c2811e013c66028809a9e2f2d2459d838d16553c2e0f281e70ca93c2603b826b27d53c060eb821887df10941b883c51ee20fba77cc0db087d1aae02f81c90d553bde21483710b4a0f12779c5191cf53bb603c84270ead3b9e02680d704a2026a772c1a702d53b7633386a48fe31fc43ee4ed7a4ca1a0276ac063095d162e2b8858a9da71874765c6c30fc9341e68383bc9d9313f41f54ebf848a3afa763c05302253afe043940528393af614182b0916301244584ebb80fe0a240634eb7851a085a377c3d508ce1bbc0354eb181be038c83946ef8dde041a0acc05d02b13abe02b80369d5b15ec755c6790ca90cd6135829b066a5072753c42d0b3e0efa09ac1a501de04d21a5c1a705120d2a3a7c74f0ff21e5c39885f10baa18ac35142bb81ae026a159c2bb01760aca750c33d25693a7e293809503193a6e14183549d2f26441b44e95a4b61a8a748cc0d064e2eb2747ca4f064a32e2746c56f0b113a2e22284bb08d53a1e2b087550ff13a1628e869c9d0714742414e7d8cea1a2a73dc4550a19045e074816a8223045c00e81109cf317c43524e738c821a723b3c44f09050ece3b387be87530ea401083b29cdb192434e4e6b81b2026a734c051081e398e1bb83aa9cc3145c22784849cbf1df43d685870c5e11a272ec6590d39396e22784889caf0e842444e558cf612da729c44d090d393e3bd846886f3193c2ca859300ae0de41d54e4d889a1212722c3a10b31390e2f885d88ee31c6c3b84e418f46157a71ec0b902d538e62bc80369c6f14bc2814e3180ea01e470084471c5f4a9c3ca4e2b85120d42713c7df0d05388e0de85629c43042c2444e1d8af215dc01b4e19889e142a402c2a5100922ce1558366911f223c18d88b29c2f1ca43cb4e1380f201cc2014e0f80f201dc7034e0d8fc21efa705c437018d381e2b885da9c070b0419e83169c03111c2824dfd85124f423b0c05f0ec24d8c1a78df9a6ce00341054dd9803a07da6eac5190a211ede3db85aa921706fc48580869b9f014404c4345862a0d126e6c05303f936e69c4875a9b6f0dc41e88d43877e35060ad806c8f37017424c879b2502049269fc17f010d34ee32c81fc9a5b010406983d700d90cfe137835d27d6083c19f4d278a420632686c04107960efc683c15b00d53416682920107aa47ea682c3cb079e47f267fc1a501de05aa678c5e9084533be05d861299db021c48581c099d706940964cc7833e0b4c08f4cb188aa14542a4850a908309040e58840995f15a434e4ca98afe195264cc5231917196c34e4bf58a4a1a7235cc07704ea1ae25ddd2ad04150c46169831125d608225bfc7eb07552d662268482908b096c4224b23888e13fa55fc1c91c964ab41044a9b80c606ac0634a9180d629a6a15808894cb014c9434a57835a04b2529c35f0695291e14282b0948b189c34e4a2584ee4d9a50cc5e304c9264614181af1a0514de0d78536927f0db41de490d891a04ba485d3890e190bc617882eb0ca923e637886d891ef4e340e047eda6a61bc499187ed00d523d6291848491e707740fe48eb824249fc00b48cb806a0eb245cc6570d391bb60908e670dd922d624c81249163119c08348ad894e04ca454c02703ed219e167939e90af097434e484d8a461a72422c41d013521061359391045d0d4e14883529013106c34e46e19cce1b823f9c0e303221b6436d93230dee047c0df82cf06ae0d2a3f7c0d90832026a3f6c107097a04823f5c37b06f219523f1c069258e1b823edc7550abd1f6613680448fa7044c2928188808b033c022824d0f811f4617d812e8f93111c1c584688f8f04f437041058636041217dc67b05e90bce179864705f51f169b083be8e5b1cb4a36833e845b01941164203885e080a3e0c073264d022e039808a8f7b017c97647bb80be322a3dcc05f11f11ed6066936e8e9309b43a446bd80c21af23d8c19326611ebe03b94268f5309bc78547a780f24caa3cfc07911e91e7603093ac8f37109c9aa479980e650b23c7cd0d1a4d1e360c98ef88f13064c9fd478380e63a6a3bfc27326f11de601192728eef014c0fb477381764b12036c05b00d901a602d806880d7016c035420980be0822117c077045d057e03a815e82c701d40b143c180c20f021dfc061077d021e0398086877b01841de43c580c20f121e1c0610785058603a81608423017c108420b80be082a092c05d0249048602e812082470174091411f80ba047a1f5c07907d502260398088846701dc11943ef80f20fba118c07704611dbe3f1877e8ed71f8c3dc47698fc61e223b3c7e30f5d1d763f787728d671f6c35947598fb61e3238cc7db0e311bc63ed86f08eaf1fac72046ab8fd61aaa3a8c7eb0ed11cf63a8873c8dff1d4437f47558f521e9a3a7c7a90f311d363d487828e971ea43bc47318fa21f02394c7d10eed1c8e3e887668e3f1f443d846b78fe6)))) (q (q (ReplayFast.packedGroup 6 0x419c1e6906c905f0dd40e9882f0ace417483683c911f93f7e0238245011523f647e90529de33bc40374e95804a006432d8112920b019401489039dc222f605580ac9123224418d88bc905f0dd441783d70796159c924482f86ea074c2b3882e91ff00a400c83af0bca0eaa47ec47f23b520be0128019105e1f3c919482f87a2476c23f923c8b4f0f441e785a7105e23fa2d3c06523c61f6c48185a70b4a19fc3ee8e951209218e82883c920d121361eb92468b7302dc21d43758b72218a16ad1f10fbd074e0e985b91fd64484060912307b2447c2b387db1206171c2e688ff11fa4ad42ab41d38a8602dc0e983cb07a20f3c73a9129223644ac2b392c883a7074c16a87db06e719cc275868885ab3fc416a83cd1fe50b567f785671fde150c42641d39fe2074c3ed881709ea3fba0e9c0631fba3f847ef85671fdd07460e981d10d6d0b462d2827b26ce4d8c1e2801306ea0dcc9cf82d505a219fc35b87dc9fbf04fc24988208b73156c2dc87db1fbe4a9c94a8fef109b02dc21d880f1bf6213294ad2a70ab63f7c3ed85b9259e387c407929520b54a9e2ad87db254d21962f680650b3e16d44325057a0de0f2482b50a190661a0c95986850cba20b42e690a0a59f16e496752d18aea1652967c80f016e10ec7ef87db259e13dc32d8814a59f4b1434e8e2d079a3892962c0250032148c2938114a50b193c32184b29cef142495d47b580ea1ed2463c279118d234633b88d0905f02dc1e583cf2472495421d83fd080e39dc92745b98b723f7c05b9285258a0f641eb882f1f4a48c4964c43b101e46f2417cfdf0fb64bf47c8882f09ed4b163ed92a7101e3eac7ef87db248e4a5640a84f6a50b3f7c3ed80b707960f441e7928524723e6c21d880f109b213427b5285879e1f6c2dc92fd07a202dc21d8415101e3eec94a45b9816e16e41e583d11cea446c21d880f082a4a5273bc371084a03042ce85570aaa123427c9285078916e67ef80b71cee448c21d880f07ae46f488b45b58b72190c2da4e758052006432d8659075e39d28a6d14d027a461247cc17f11f1426e84d916b02fa427a84dc17f02ee426a95bc063226604e48764e57889a148c72b52b58cee3ef2956c65f0d454a9e26d84dd10654a567ef869ca51300a400c85e10bbe0eb2942cf7107d54a0e014924aa4e70dc41f5526d81820094937816ca4af145c34e4fdf81821a442aa86049f9b3f2c7f08fc902f23f7a7e5cfcb1f9a05f48044fcb82fe05dc7e548f9811223e4083524b8bc20fd26a1c015000a350a903c5df0b25479e1558368a2cb018c8f34db99b720222801c67505fe1a2a686c36d1a191f6e80191650fb61a22466c8cd11a2205e40b924b11ca13744674817904e205c261882091a3018c22684b2919b2334413881f099e205a466c8cd09ae134c46848cd91b613744665165818219cc2ab50038fb6495c0319165240e400c8cd926b827a201a92bd207100e492e2638862a007018c833900309264172903c7db2403018c2578860a2d305044104ffba08604fc7fd47dba2d21f6a8f3d0d523ce3f9c03191fd826e3fea8f3c063202643568f3813d028643528f3d0e9027244ba8f2c21125d604928edc0250032044a8b4c0c10aaa195c879c691016e10ec40787d69f87203c34e482f901e205623e869c8fb71f6c3028657102302dc21d884d101f02dc22085e108751f6e3ed80250032044c4078811027204f4879480f80c6400c407901c9023018c8b4915d07a22172407c1371fe11fe63fc91e523b6167c8f347f98ff249242d0924a8ff3168c2d292568fb712e40608827106a1fe473e880f0d1619cc2ab8811065a1f6a408d207067a20423edc7db25491fe641a88270d0e12e47e1881505fe203c335882f0d461f6e3ed87f8905f01942f685b9105a17fc41741ff8032009c2f285e903fd47ee7de83aea3e31df423851bd882a1a728a3c82d21433ef4415480d901a0c6c4084fc78a361a727e1c32110193f064168817077620827dfc5e70b353ef60328fb98aea16da7dbc5e110993a2e2228e8b253a4a4a745c1011d153ed613687bc8d7b1af41054fb38a3606327d8c36d078e0ef27d6c27b04153ea6089810d1f4f14942414ebf83c2085a3bfc26b1d7d1c460cc80e3024918261398210822f060408b429980f2174c0e787bd04161dfc39282990e2218227d1c321182910ce21980c69f43062469380e925753e761bf83f49f331cc43cb4f9780c604bc01580c69f2711347c7c67b0ca918c631882cc9f1b0e3c7c5c5710b0d3e2622a84b68e9f0e342e685868c5b14bc3a7862f0c5a175497986a28e9f14bc3a78f829f0f197c33f4e638b2a164c02b8e629f0b19ec2564f838a5e13fa7bfc5730ba93de62f4809504c53db6028809e9777409c8e1887f8796471242dd1bb238e174c8e7485190b60c6c4284871977601b2436c86d10fe21c2483d1ef218209148fc450f810201f428d850e91f719c434548f1920e23c429888fa920f14b429c89069ec7155c289486d863a21b27b0c74d08d13d7603d802b003601f4089818a9eb7177c34e486d863621b2799c07b00fe0aac7994f4b80f601f47a5487f864e21fa7acc0fb03153d5e28e84e71c993d3e19e92609e9b15c42c44f4b8a4206227a4c5e703f93d161f284fe9e87134c94f45d9844a176279fc08100fa145c79f47918cde) (q (ReplayFast.packedGroup 6 0x5b21eec17d08c200a400c8467209e0eac29388ff1c3e21320bec0631ffe04ec07d83dd02fa3f5c70f8601016e006424d8099012e17a440446ed80c63ffc09d901702ee200224dc0631ffe04ec25c80fb103e20842928e4c82fb018c7ff80df0936402c0cc86ed02f9126e060802525750f7625c80631cc22364257852b0a921f6c46d84db11bd05f6021817d020d089e01480190a3a4ad20e9c1d300c63ffc04580fb202e04dc3e7856720ba126c2b3905d0972417c820822710661a1c27683dd086220c42e285cb228d0f7640f8029003220741d5838b209d089e82f80651d2a171c1c1882d07ba16d43b287230bda20d492d87e5044e1a923e7c0631ffe416c24884c9097a4174419881f0aca1a2432284848893164c0ffc64f0911074e246881720b613c470f86011021022e0e981ff0f9e1124045880f11ae21947f586012339219605b844100ca018c2158fe920523ff482a81a1093240547da903b0c4a219482b4fb58b4609b406a8761078a003c00a8fb49fd3238446b880f079246747f948ef89ee13d4476c523089a1222045c4490f9e022c80b82d1a02a0f2480f408ba4d611243e781ff03a6235c2b482d1209e417c300808b11d33f5c14cd2a70d39022e3008197019a011c34e80c3004e022c31385e30c424a0c81e823720c241641369039085e168414c408b818602dc02c8027087a0ff42f4840b046e416481c842704e6022c12282b520790b460ff87cf089215a40e9926b0ab601949008fe909da139c16892cf0b46126447488ef0b6a173c31088ec85a307fc22488d70ad2074c4709201254e065c03190051fb6033416852a7816e10748edd2a708793fa63e7844923b63fa41e48ff2a5c3019496ec6770b6d4b5613692d4a403074c470844911ae1a72470c52b0182018c01480250c96190434885471dc24af425b84990ef2238246bc0250032196c0898dfa85a301cc0ff87cf0892074c24c88d7085649ac2ad84b900b238b47f9853b24021a748ed84e711de0b44837862111da1a14473cecb0c35235e01280190cae13ac2768ff320aa14ec46c810f071e0e2c29088e707ce235a96ac27320694b3e03192c59ffa0f24802526b88921f3c032902b20520f24818523585a61e2247bc13d11ee01a2900c025003211f4087852109ed46760128019102a044a8b4c677096d11268b483d70892018c8af926b232945a63e7844900c64554935918c9d2b171c2e785cd105a20c441589018bbe23f62ba859290c31f94342444988920f441e587cf00c6463c3ffc13d22b111260e987cf07960f443ff8499034210ac22487fb00ca01648ea8e7523fe18942da88fd247d11260e981ff0f9e0f2c1e887ff093210ac05b84411042068425c855b09d6139c419881f0d0a1f7c3be846d0892111c09085410e121bf23ffc06322b11f3e0ff81d3016e018c01480190ffe1f3c1d5847f10c20f4486e849908763bfc410813d21e921860148019075611fc05b80631fba126421d8eff10c11f3e0ff802500321f3c2a18e9491db240427388eca233018c88bc64f0c8612da3ffc1ff222e15a430087fea22f180405b843b1d2b10543ff490586761a723ffd2890a8b446c34e43d38dfa1c242a241ff83fe00a4012801907a6147c290851d0756241408a87fe8d8b1b142344905804a006408a89051fd60f5488b4905879e0f1c7f443d383fe074c2958ed5016e10ec20a83d3102e1ffe7f7911f079644621e9c1ff016e4b1421d41ff80c60f4c48283d1079e459c0e981ff07a624141e883cf1d2a14ac76a92030ffe04f48ce4e9580ca478a482c3d300c624148ad83d922bd24161e981d30a563b54482802325c91ffe2158059034212643ff8e7581a609b43ab81590d96000c0344905892221821e9c1d307a6416c0319001093214ac90043d387a6446c9448905079a14ec34e490587a6446c426c6010d390f4e96783cd07a6413a417cecb27dd07fe48281ff105e3fac6fd8fef078e4b747f4482f83fe241441783cb079e39d496e9118905f074c2958ed500c6436488f849122d107fe0ff81d28903120491883d9246912061ea884c83ff3a540ff437587960f441e7923883ff2414295869d0ad6203a0e9c1d306ea20bc0ff92d507960f3c97084810aca48da970c1ff25aa20bc97052f3839e1ef2970c3cb079e4b84976d11b1f294b861e783d10796008c34e928924714b561ba882f03fe4b54011856525c24b967d2924707ae4b7491852e384e64dca970c1ff07b20f541ba882f25aa159401192351f564b7634e9289816e105c944843ca5ab49141ec9248a5a71fc49f744818052006424092b58a3e0eaa47ec5a5105907fe1ba882f11fa4a5405b81ff087a4ad496a83cd07a6387c969904ea5ab4ad496a92cea5b71ba439952d5a52a446c05b843d25a74a2493b52cfa0be0f1c82a52b5816e10f494a856525694b2633c8302a56b389482d869d20d24a241e49050a54f006473591f18bc61a720ffc375105e23f495381ff10c7389470f83c71c3507fe0ff884990c6416a0ffc1ff08624a549599277018602dc01385e9083a0ad411b8fd7207a47c442452b3878e0f3482a41ffa52a006401381ff1a7649da953c375105e23f494a8417223649da94ac0c100c6192c320869109661562919c905045147c6122824d2041446e01480190cb619641d748fda0ba) (ReplayFast.packedGroup 6 0x5f40148019104e0e1434384eb09da47ec7e04385811604dc41381930706081425c80df02fa00a400c883310ca0ebc279881f091a048437e870911ae2344341842b070a150246bc65d0cc23ef441648d1840a022c09b883310ca13cc24687fb03260e0c25c80df02fa019434187e50fba1c8c92d88350d4e1a8c2f6842d04fa16d40ac882d01a2167c1ef486590ca081425c817d011603ec0328f570fe60e847e08499093a20ac2da85cd0bda19fc3ee925b11531a8c41a4865840a12e40be808b01f60194014801907563bfc27687f31f8220cc24c849d0b6a17b441a86c98d921a8a426c56709f2154a421c50902d920f60c980d502b120c60fb859886970b3c1a54811819a242a3e7c5691cb91b160c980df0d8a4c8c38781c102fe43121f4c55b0326034401180c3016e00641f486c5264649fc38786d103820714725817506ae026404b843105723d4442b91a88d8b1aac91e43e9a2361f3a1dbc19301a2037c1f4826d0d964d4c73392e90f1a0eec1db8df88b4f1a141c2c4470d890816408817d07a20f2c1e7923902fa0814045881102720e142d383cf07964bb4011928924ed1bb60bf81772139169e0be83cf07964bb4011923725121bb2102c08b102204e40be8205070b14ac24c8ed5104108161028811011604e43ed8832840b05f410283850b4e20421c2c52b09323b544724205816e10ec1fe817d10220f3c1e592ed011604e41e8802301f6019402c86850fce1d541ba91e3070a1f3c92790cd084a0dc41028562902f1d542b14811811620440be813b092603ec0318821095e14ac94a88311eae152495980290032446c3e79289102e49b41d54831904e1f6c26d8832902f03ec7e581851001204604580df02fa03ec408901b0326205c1dc83b7084a20b4410812120c6234437a8385103e4e24828838b0092207424d840d1fb1205e408808b01f6406c7128065205e180c0be80b700b241a41e49051070a1f3c8318fd906e208140bf83fd1002349c21d4811811604dc80d47fd811603ec8b288068fe73d5c4104205808601cc06f81930936033436c86d526461acc3ab8205023d1f3e94480b7083210ec376c2270d391b6e24c88208d5706841c3c49902410e160148019080e49c473083aa83a70f5c7c8417d82fa022c0e9838723020e14355825b0db602dc00c80991dc6180434e852108751b6e355825b1dc6180440446ab816e006404d86ab23290e16031913301be01948bd80fb256e00f402c80290032427c03980cb0db61bb436c8087011208fc1fe881122ee392c0e486cd0d5e2ad41c28107231a11841d546eda13e032c07d92b7102d1b6e060802502ea1bb21c3c08b03a605f40608025070e05d436d86ed82d6426a36dc08b02fa074c1c3817501f64adc032917b07d21b4c99d826d01a602dc00c8097047e0c9414d46ab87ae10648c6438780c644cc06f80fb256e01948bd83e90d961b3455a938901a600f402c810708c21b6c8c6838b070e02243b2909f22fe510c8bb86ab00f21ff420691908db700a400c83ab07fa1064044909e85330ccc96941d383a6064c031819722ba3a740be808b0286180407d829924ee159437692a7031a200214cc0630286034401e80b708760ff48af83d722aa01a420c86cd212e4e2424d41d382fa022c0a180d1007a030405b802503a610ec40783fd05321b6c3e7884d0a4e146420a816d21361fcc1eb88310db2126c86348318286034440bc03d26a601a23f9c0c30182018c861915522e6126c06f87f30db2488c9918cc68f9f03ec03186590d32446c74e8f911ca2063406f817f11f20e3c42146db816e203c21d8419083621347c883d71f550a6605b843b02fa022c0328299215a10648e883d723b90a6603180652282037c79280b708760ff4407814301a200f4300817f093623e436c86db08c24c8c3f686f70f1a47640e0848d09de1f6c296869d21e6149c41e41d382fa022c3e7870f102e074c9a9814301a200f4300806500c620c48a08f2501be1fb414c91d89063074c0a180d10c0203ec05b83e91c9620c414c880110ca14848ed4865818602dc74f843108320ad468242998ad20a62418c019004e34ec783481782fa022c0a180fb1a4e1bb44004811803222a23e7c55b02fa022c0a180d103821bb60608175004a022c0be81d3213605b428a817f0dda4a2486183d7218d1bb6728884c83a705dc0ba8601018202dc01280190132147c20c81d302da1bb47c882988ddb02dc00c8099081a147c30083d50dda18f47d285670a151bb605b80190132147c14c41d38c023b0414c417d8c02022c0318e1f1ffe037c0e9817d20b6405c09b819302424c8c38786ed0ad21f3c06688e88f9f15a42ad80631ffe064c09b8e1f0c0207040bf88e88ddb018c7ff808b03a6405c0c980df026e048437d933b0dea405c05b843b0882185c37687cf008601247eb8419209d1f3e1fe938900c63ffc06f80652056016424d8fd70832413c20687cf20b240e41b787648f9f02dc00c8097047e01948158251207a09b406a829c893705fc24d46ed87fa4e240318fff202e037c032902b01f6030c02c802702ea3a7c3768fd708321034827905900920dbc3b2823720711d9603b81cf0d5d1bb6021849b819a02221eec67b05f905f60be84cf07ba018c7ff813b0972030401286ed1042209c80584af0a92))) (q (ReplayFast.packedGroup 6 0x303a747c027018608f2746c2a904cd393e727831b064232e2727cc070632307a3b7c76f0bb936ae2f78daa8fe31fc434145a9877616a22eec5730bfe17726bbc1d90b31298e1c7928c91ff298c47f46fd8dfa35da706c0c3006d37e62f892c29aeb07d42cc47e18fc24fba3b7c76f0f7d35c62fb8edc9107006444143b3876616226a1c65f24cd23e652488f8932706d44c94d3f9c1a390a683c1bd122528f660a831f1479341607481148977133c26884bb1abd33d626784bb134133b618d891499d7111472787be998f33d42ff8cfa94ab331c194831b14a9331e606831f14692ffe5ff8c1386360ca45274bff94620c7c6034b29865a0d9a531c32926f529261908a3b86520c6c5244a298cbe19945ff48f991f2242e1928319145123fe609831f147523e6515831f180123de60d8319180523a626884d312e92396516831f18052386014869c91bf034447b48dd8a423e82335c66b1d41236e0668cec8d73066c35c47c1819e1f02466c6971e691dfe067877e87f703441fd479b83421e6a1a2c27506890c4613c83108ecb12e4466448180be1d921bac375090118b62f8862c91b3196c7c944a1888a12823d7c0431a7d1ea613a87ae8f4f03543d4442988521e9a3cfc4250f3d1e7613b879c8f3300ec3cc43e983520fa2421c1a91085126e021849a91af16f47464353835e0d4a468c0ef19d5211606c88448f07032c3c1477381ae1dca425c07500f23b1476180771d6a50dc7598ed11d9a1924320884a90cf1a440b8803302de49f40d380708053009c061823d004a030495e933300c6151c0b980e30c0200a4348927d015a109491980650bea09b447086050ab212340cc80711a7a219c1aa48c78b4a1af2437c28b018d212e2d285bb111d1f0e190831b1141100e4278403063622da201c31b064e100c2f3886e8e971f8434044038636212c03c807300ee231c2ed87c30e96100a463c571115d217e0eb821690970c9c42585e910bd230608088c091531914344488d85020872432c031003a07f241acf2b0002003c683483383ae086a416c6510b6d20ae0c98827827a231a410c0d30d79207e32982f8903b036404e481784820f8a35ecd430d79203e0d785548c13073c304480186360c644af47fd80a604523fdce8f06320c7c53147f38726162a376c6ed1e4e45b23edc51d09091e8e33686630cd237ba2d3c5cb0b4d1c2637e8d750bde35e237ec5f70be235c236dc6790aea16c2362cb370b862cc22dccb2f0b4f173c5b5454587260e3c5944541889e143227dc6550fd612762be803688cb197c92e86a287d314242aa43df81de4bc21dbc9f9141a07b44fd43858a4247c2113c0e705ba04b2102c281043105f626084c7099a368a045c5a51f590066031817d0032022c10283cf07a2459a102c06320020f34802408b840a00640be808b07960f4411385b9070a018c2a38fc2870b018c20a91588117081405b843b0032018c102817d101e022c20a92c48117018c6ff808a85a3149c0c64205803205f410283cb07a2089c2b480630a8e1a749449158844f018c88d8e98840b018c00c854702fa37fc6579289259d022e2a3869c80b3195c27b40198116006409c87fb02fa0f441e58227040a037c07d80b700ca01641688385088210ec24688ed09ee1f6c8c791d5034210ac06883b702b247fc13d8625247d0ed6291848885a3022c00c813902fa0f441e58227040a037c03280590ab6159c2b4918f0326034416891d3076e0fa436242d18ab6022c00c813902fa0f441e582050972037c07d842b09321aac41087f30dfa13ac40f87091066169c2a04019844e022c0be8019026e0b420e8c63d0c6e12da00cc227040a05f404581d1070a006427b87db076a14ac88c401981f6030405b80250032113424485250a46145c400816d01323f2a1dac4e925c2207c407882d0b2620ac1c785c120a90e1627d84f483a3089c102817d03a220cc27588210ace126482983c920d907461138205097205f404580fb00ca19f474a81d110423f042798499093a1474244867f0c8a193c3ee85bb24b617b445441d1840a12e41138e950d0a1f9439187dd011603ec7ab881f0ff6037c0be806500b20f7c1b68049071611941c7881d105619642f288350cbe07442fa8cae83a3496c0e8801724fe1aac66386a6844f08143fe817d01160e14113928902720ed423d83970a890ed60148019075e0ed42ba8fbd25c21a1c27943b580ca407c1da85a3201d0ed646e81011119089e102817d044e0ed427684e909f71b6c3ed43b58ffa08141138687070a0e0c25c817d00c600a400c83af103e3ef47e084eb104e1f6c29584b7088611a43be87a30ac5089e3fd83850706081425c808b01be05f401480191066205c1d783ab09e613dc46b86830fca1f743918835044e3ef441683b50772171c1ef803d09f606840cf92d289f7156c246806500b2048437a86fd0e121abc203856722fa467c8cc81d109f61502113c817040a446c27b88ff044e39ca40bc833070a081425c8865104e428440b87e6870b0e0c10284b90116037c07d813703260e142ad88d109ea13dc41990a1091a1f94090872324fe1b4446c8e57105617341ef803d01a201a246cc3850ab616e2468c3850ab6022c09b911b040a05f401480190fb6238424c882109d20eac47f91bc870b022c09b82050ffa) (q (ReplayFast.packedGroup 6 0x320a99ac5710ba94cce2e685c916694a4629c9290a66319e42d9532d8be23b4c7c3529188964a42993c393264d4cae180868a8b5317bc2d44ac1864e2b02993c38f1a914c962928484a6434a641b44f9989be2582281c5d51f32140a98fc5cb18814c7633b8655093b15ec24e51d18706474298cc4cd13d54c4e1cd8488a3b317243f091d8a61719dc27d42438be2090a3f8c65f0fe1091e123858890c3115c2bd87be8487172412146d58ea21b52123c71f10c1090e12187cd0f5a4bbc7a6824718f93a1e74386849c4f199471352658cfe3a1e9328f4c97df2fbc1938c7098cf13a47264be797ce319a353ce870d4d4c26562832715c50ece2939176849714948ce42438ae21874121824b076631f2983c52f0a62272a5e3c5ff178d31f62b885d698f331e42f78c7ca60b3e642ea505787ca1002613c4e90d3d2f165e28c26972f415c5cb4bbd977a0c9c60e53018aaa12c297fc18703124bee0268112a5eb0a3c75f52ed8b26015c0fb52bfa57e352c263899ea58b4b146ac84c11349497e92f8682a5cb13746a9517d81e604c2692d17d1a494b3e22b865498af17c48d447f7988a314462b83e50fed4b1625e84d713994afe26184dd137139062678e40a56f1a2c25a867309e14ad61c584cf2546507a949c44b0a5a4a4a3e5c057257e0eaa38bc7170f954ace0808f428e570a3c10b46b383961acc395941ca54f177c9684ec18bbe166a720c44707163b04a0f83e50efa31ac7205295888e0f942678ec187163b02946c19710213b0623484010e521e023d2c7a50d0532166268c85188231b463f83e507163b04944ce1708014a0e2f8861aa4db007c01a83aa9d5719642ba8eaa96972d2c2e38b2aa4d714bc5e044d389a612ea618c4d109aa13644d24bcb979630c2690c0530315024629385e5004202441d28ab689a7134c26b8d6c9a17342c690525d9b92111c6d148e991d2310463984cf18b523a692e88e909b630d292ecc3b09aa314a685c4db1a1512ee4f489af099e271a0bed25d097648044e3817d1b394976936926b24b93a2e2988e8aa4db366c6d184c91a9949ae25f84d51ab149766b684bd1b7d2f361f28bcc9903136c4b04c6b990214bc6354c6398be31cc63184c712e948fe91f8961098e30da91fc4dd0986259a91ec4f50905317e91e896b099a317a91ec4df098a259a91cc27f01ae0ad2919cadf0b9e2b328b0c11b22c1480626f84c509b626828ffd1ff099a13846ac51ff934a13244e651fb93a60f944d94ab7a4fa108a083c107156e07027adc6591eb5478e1d091db86ee0fd28ecc5f1255918b61f2862c9fd314b47f48d2491cf239c7c351d58bbe22e28e9c64508e61a228e8c443090546a676993eea33b11342748482a3031794937517f86ee0fca7c9c44d1f2545f63b48794a2f7013404b50578642415a8bbc5e1117145ce2f686289b6714bc6d94ab983da2ae27c9c4e91f2545b630685b522cb0a043144c31986230ba8aec6790afa19528acc5cd16254556932867e8e97171c3a5905c8f7f19dc32a476b8cf213ea2d5c7bf0ed616aa84bc05700a612221bfc5df06fd35de6bb82369ec307b45a44ed79dae3e2a5cbd097172d286e7c58f610f6520c650d8830a0c707b455648319062418a50dc3210652286a511c329144530a66148323172935de2bc8d7697970c845e5514780ae0eba8a0c5ff0cce1a8a713c2bd0faa389a72fc3931cbd2f9e1938be697970c9c5e54c3186462e6a5e6cc2306462e3a5cecb9d06420c9c5e64b9d973a0c8c61851338ce6195288dc0ff12ed28c65c5832b1461446609684b6a1e714c43514a37865628da71cc59b0b2a0e9471c50c38eaa42b6298855ea14319e417c509f89e21a2284ec6730d1124660808918978b0c9c5e25097864630aa827d04f18613e362e68f8ca0d34c245ce4a1b864e286a831ca17064628aa1bfc03500420dfa82ec5730bfe175282dc0db056120c61928830a0b30c9c50f4a23864e288a82bc327179120c61958b8686ff0dfc1bb8830a0a70eac2cc5051809e0262827c5ff1851410606c8098a07b0dfc2bf503b945e0c9460e50398cee16c241bc83706520c6c41c4837906e0c7c43e483b865220ea817c1031c6140a62e38b6493c706dc0d989e291cb23941949444a0170c7c5164f278b92173461f4eff9e4e3bfa4c9c99314cd35a68058d6909c2278a805c4db09be269a6d9c5311b6523de80588f69c43148c1d18e20a0170c8418d8cb4919300644644cc38636330a7ffc03324f91d4e06287529ffb4aec7ac4fe98f2639027eccc0d063230927e5c31b19893f0e76392bb03153f060a781889f7b0af41664fb586163bf27d6c0330042044a7d0c51f11713e4e33984ac8edf15cc333876e9f070a2c3a945059f3214127a8d27d1e6b0dfc1bb859298b3079c0ec85948fef314462c8c568fc31f843fb4d6b89a213546b54f2b834a03bc0b646338c6611aa793c329064229b277fca3f064a30ba771c7df0d01316662c8c5c8e97197c3a587be9dab1f7c3424ec58aea3b12766d2ef0f9a186a62ccc590c5a314a6d3cda71b593b1633885b09b4f17dc6d34d738be217fc6b94da98be217fc6d44ec3820604044954cf589a633d263cc5f10bfe31e2760c4471f053ad622c86549d6713dc2564741888e38043a084689d4311640948e549d3b00840fe4e958632) (ReplayFast.packedGroup 6 0x331c00486590bbe149434e86490c820d7c99485df0b6e39063a18628998f013c8f3836903ee075c35488bc840319642ef85250d3a1aa403841838012177c0c182010a4e3b04605c05109a5301e155826117db1b941b34bdb91d20c9c9b948c9998e0c6c18e8b908e672f6c5f68bdf26e22322389cc071816300c7208c0489030c6c193829fa7062eac29787e08403177c968835700f6185c0ba86590d3a1924014833b0be61664734807106be08a41cb8d3d0902061c0b9944b0322151c07187330ab6070c386871326364cec0af87791de208fc0468261053e14dc79082009de3211c77847338c82192c97e922b0c051206734807126064804945809504763bc20c1c0090bbe196402781830a423674399839706762404240818102e606441838ec7006207dc155822906ce181c1a38614992f174c1174183809e060c3998527075600d464b81f68e6747cc3f741838bbe196439981830d3a192c32084f71d8e180c073922b896605f2399c0090902149c64b8f7e8903510c02783570bbe185c32c869d0d2217e419d806f0a86012491581f7047e025415583f7045201c4056826b26520dbc2fa81871a7a4c0c14f80dd09021cca915c187240300d401893031f8f3b840384f7f809e39aa7a7c35506cd3ace17c82f5035604ba5ebc64b0d39232695a8bd690e721cc19188c89a530e2c2024d09817215625f5cbeb0bfe2fa2660c4311cd532fe146821899731a447ad4883910621ca659c6591b452ea65d685311751327665f85c7196900267e3804f001234a42ef81f7193715e42c94c91a5724e0a5e3cd09065e32ca5d0d26b17851f46321864f1d65176664d852b26920f842ec8bc7063a32422ecd3ef0fbe4bbc2ec8cbf1efe33022ecd3ef0fbe4bbc7a78c9d0bb22e82179c7d105e5002669489010bbe196411f809519724da42908d9d0c921a442cc83f304a6095c9be80ad00e201bc1148331069a002413585d3059e17d430081cf0f3a4ddc1174fc79a523b0265ec51b1979368e3488fc6997b11740b48cbb87ea144265cc5df1a5215dc2c94c6b82ce1432634cc6b0a5e17fc6344c25984a0c6c65c8cb5197a32ec6609295196d217600c885c9a674e2c55746c78cbe1b1c9554d2980a201ec2ef86591b464b4469485210fde02340f9825710ae47cc3148029073e183401b80c7021234ca8f9ce690cb2025442b928b1a6301c498192fe9a534da43f74c9f8cf24dbc32a4c939926327a64bc08d08752be61998c888d4b1a0c35287df1a621df464b8af91695325e64d86a10a5e48ac8f985d31a511a9632f86830d921f7c3ee852b0efa496c9bc86a5192e2be6a0f8b1895cf0c6c56546b195f21ac45734c9b991e326a8ffd20123fd4e8622793489997136c665539b85f24e5e0798654a72b02ec05c835098ff305c1128c7e99ef0d6c67b538ba7162b0a9c8c5271eb54e3e33d8eb49b47368c3f7538b8b8e2af29c3c31b170d0a6614c86c8a6df0b0c9b747ef80a21fba9c2c2dd0ca90a665e3829927072ec42ff8bb2a70312a4252865497930c6c5d64bc7978e2f229bed25f0d394dee05d8614a6f311549a45373929612ea9b8cbf10a5e2fb26d1cda323c639a29b0c551089e4d829b7c2c5006d4dae802849920bd2be619b833d15f14d9614782189b4719642ef8da304ae4d949b4c08d012a10ea9b2cd9d0c52497e3a18070934b26944cf84df1a99269626c84d1134948b632f925ea2eb47d4916831522e94d862a8851b0a22059c2ab46c98cbe1b2273ac05f1ce94b966ce914186160cea6d1cda3209f14942ef8659198b0c2c4824c9f998a0cf464f4da380a202542ef84d3875615dc2ca44bb89a612ec9728da29a6705940c34d319a6617fc698456183560d421add3ef08ca4b4c3f383330eaa331c1ad8560993711949698c9b067a324264dcc9d0bfe326a617cc2f19ef1194615831b192333042ff8cbe9857413c6154c8fa7de4b4c3ee8333066e496c6489141191d331e6638cf686b70d6c969535d8636310a9adc4b523ef19d418050bfa17e47dc90c91c92426410c06785a3007636da9acc67b08b20b1432a53518a4a496401b810909094c7e691930786320c8456452bf86362c42691d31f1595343e9a88b2699af335c18d8c4085ab1a0c16a8b4a87bb203c2aa8551035a0f72267c4cf064223a2685c65305e9133e6858d131a46133c69b4d0b9a1613542688d0e93b70cbc4c649cda60e276c29c89cc99eb33d495f535793c214b44ec5355858e1faa41ac06110694d4618c8b10a69f01540894fcb985e0c8418c8c16985f3f2c6174c9799720cf464b4c93866e0ccc6494e55825639529a6c521117103ae07580ed0ca933c62938cf0a6970c2c17a53498a36142a9a3c3b31172146c1f9534581d2062276ec3331db930966128c1b1846307460f852f25694d0e0468188a66f11742864dc58cc23712587c31b161d4c7e18d8af88fc31f849564d9d8a421a726a7c08d0552098a5e7c53923b112f66ce84bd09ae13046af494b979e135426c894a979f2f3c270894c9387270c26a84d91355270e6a784e113852f4626a84e11371253e98f8bd109c2253a98fc4c9099a252a441c327110536766ce89c70996354a25ec9af097a275a52bc4b314ae12b23a7c5710e9d371e32f86631b8d21ce00c88728bb708841f085da8eff072c3bf4c83a63e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x133c79f839f074e478c9d0852b0bb212e423645d9a3fe1a442ef86590b2a31a474885d91106323a2eccb1b09b6137c4c7437f82a2024425c8c2506fe133c241844d0f1e0c84631437f82a202446128009099e2f2c1bf818888db190c2bc876526a10dfe1d3839f00fa12e4439935100624aec0d281a9095e47fa1add0d5202647f47f3429f889a4c2a14cc22918e614f2048c6590bbe02440a892e485272b44566838b159d0246149809102a2177c32c829912024b441c183a1074e1f2463481f7004e00b48f1829f0d22113c9d0930b26c10a7e5e5846d06464aac3ee925b23e60ccc18d92b1172214bc5c742998122309400485df05320e84211808106fe2adc22784891c42042442e85df193600da14cc15117960a64191809102a20a7c6ed8f8527410a66612835b0122054414f844f0906122427a810b02123cfc43986591a660a6429593a106fe00dc2bc8edd0bb22f74648429f853e0c8c47b8b97064e30a4389874a853f34cc14f8ba105310d6e0a88bcb01220e0c0a886a50ed64e8429587d106b6220e1918d328fa31b246158cf68ed711b4191829f9a660a6414f8333245a2fac29788c888db4aac3ef8aad08da1c4e5cb8bbd064e2f32352c15125560e0c1f08fc30fbe11b63ae846d0eba0c6c2008c1c88db100465b42d58cee3ad2048c09102a22f2a0c1c5df1d8105a680d922482cf0204389409182a22e7464e81510012177c32c809112024b442ba8dc9074a1f2463481f7004e00b40eb81670b6a17b4916832d00e205a496e84ef0b6e4b2485f416999721daa0b3cdc9080e2402048c0911a6605441918ae681230544048852b06b630ba048c09102a24aac3f38c9d0012059c9bc84ef24aa2eac5d48bbe82cf309404881690a1e05444418c9d0012177c1bf81831c721ddc0b38bab09de11546eb8303120d059e612809102d2177c0a888830a1e0dfc0c18e390eee327414c9237080e164c32784351752059c6eb85ed17ba4b0a0c1c5df20a5024632f8c9d02a2309400485df190a060c04882d50d4a11b42aa81a903111a9669984ef0d4a07dc0eb830b217d1a965f4859488db177c6128009190a197c0c184230706054416a8d3301221f442ca87c918d21ddc0fb81d716964aac3ef877d0d4a375c33d8443269611b45f28f588d4b197c1a683230d490b5632f8183193a32142ef8c250012108c1c1815105aa13dc5d5d203219a093412291b70eee47d216ad2ab0fbe1df414c8bab175a2f020c1c151184a00242ef818317a60b542cd85930f9215e495d8d2103ed0b561c1928b1ffa0b5276ec69120d12fa62bc823b10672fa48f590b7049246b2149c1511739059e28784551cf6375c0b3834d10660a4c0634be997d2090412690b097d3429c12291a497530c645d44bdd866e0ccc5cf4bab8d0a1f7492d87df0efa0a645d68bab17d22fac76e4bada83e14bc5ee429f853e2eb25e1c6a123692efe5e190c3177d41a69b78e909de308a40388ef10be5324691683232706324418d9068a46f4e1c5d251f386422e12158c0b5017e0ac2829c3f50aee398a80dd2370d4248ea7e1c32106320c8c5c24cb98c8a16da3b5c76b26160c0c277921c993b3f0c6128cb895cf2b9c64e4fc382a208e46128659190a01c45224f8f8b8e2dd27c2c52b0d9230bc615cc2b063632720b4c169266d3a4622a8f8e9cd31a74a0b81889bb70dfc1fa4dd789ee3e126e4c5df1bad309629285210a4e37242ef8c251baf24043e592d09b9314842938cc6984b10ec232d37b0c51060e5ce8c2503062f2c1ad86a108c936469bd843a99f30cb49304ce3834a04ba665c0570b25120606292f684734e5475e41518012177c32c81510a4236740c4818d09024e74459415186ae00242ef86170cb208e4292869d0d22332c11f82ab0ee64c5c13181f300e250dc11e8ed11ffe1d4c9af826906624aec11481550c021554216884b2746054499e4ccb8bbe14942404c8586fe49f2639c847272609140374bd99de208a2240c6590d3a192401484810b3108e600485df0cb208e45ec869d0d221204155931704c601c43a98fff1f851dde0ec823a890306240c692010eed1196232848098d319440ed92ec97b308e400485df17b20aac0f98bed04c52fc605d843a97cb069c95d4bd984721f2476382390f92149c28d8009030a4aec5e9c0b908751f260188dd8847300242ef86590ee6321434e84f70c0614f42f99373049a0924114806f054e08e2014c0290312063403e920101d24e7402a80710e270ddc01b44818f923a42232c4650a5e1204389831d171d13462688cd109aa338a268c4d119951f267c387df0efa0c745ee8bd917a61f245f2473387e615dc1bb859883071ccc6348ddb19f22fc40c18c7298d3232496147338e663e1c96187dd24b64ac42978c69064e2faa0c1d25d1b22375c6e48225057e060a5e4c3271791321680d8e688e671ccc1938c8518b5406e2ef92d126f6149c21d4ec1803e00d48294e698a4e177c3148cc781b610ea3b7c76f21e23fbc09e90da928b037c09047738556099a3b7c2012002050c89a4201826e04e480d418387ca1dba0a9c30723cd002600485df0cb2060c292869d0c921a4410085991c8a01441fb80710ee617cc1af82291de20984603828924024edc4a281530c0d1dce8f387730135080600486590bbe060c292869d0402) (ReplayFast.packedGroup 6 0x93481a4e398bca38e2935c5e50b253d4e2f188b89d1f3a3c7a95155a2aa3e2a8f0c5cd23c139762f38e5c9aeb179c1d38d74a4d3099406bc0d701313d861c98f8a9e6750ac3c14e059e6621b255cc4fd18d92ace44d85b2937f2ae45af49b99372196c55949b98cb2196c7b04983a61e1e2a165c2cb028e0514702494386163852165c2cb0cae250a165c65b0596118e4b284d512c10b2e32d82cb0636260a165c4d508c6119c4df89b9059626c24dfc6590cb626fc26a89a68597197c1658ee282b7056c690525d881a036421e5257864226625a7c6cb00d12a0e20c8dce93d72a0c0808a3e937326e44f584d509b224d24f5c9b90cae2b840808942939b183431449b98cb2195c32d8b49169e1734595462f92ce246c08189b88a0b27349ab89ea8a07140c1f292690c5e1412281c3e50a052236746888d0c513cd679a83f4a4ab17bc30d525381d2210a921c08d04cd2fd614a871e8a0f196c5fa437d86fa141c93e48cb803e232a91dc5e704cd48de2f38594a44b148c1d0848297532ea401b45a98b8a16a2902c69304c23bc263bcb951822089463b41ef81a609ac0e5803f04820a6c96d81eea407016c069826b03f53afe2528ebea3fb075c6e64fc39f86392a8fac65b0d22495a083c0df0326041a8f9cfc706ee01c28f5c44d1c9a120c02a9286a3c7197c76b51e19f1a13548aa51df9eae147427391d780aa120a7a2c44b1e8946e62f885d6a36f17942cd51b581d203b428651b38a4a12228d6d2050b464702189c31313ed342e3228d0a918f10b446351a9819601b28d2c28b04794506291848aa2570e342c350ff89da1a22870c1ad0ab1437e86f91df2482169492950dfa1be475c2cf91e0a1bf168c2d09242a1a7434c84250d5a11243840bc90f0a1a743b40bc90de8b87170c5b58b7d0b7a2dca561cb6b15c207b45614c919922187a2e1d0d316d2170c5b250d38b7e17245b850bf807e01aa85bc2910c25070e0e186f70e6d3fee7fd8149027a4542858c7c902190b9e10e821905ce0782853c03b010d41a6071812099171474645504fa6a601b280dc13d21b93fe67fc90dc91bf064c46f4ffd879e0f448944ff9a25612648914fe789f205b27f2c3d9079e457a7e1d47305353ec613c827521fd3e7606d843c9f0b124c2714f83807601aa7b9c0b908793d660428956950300745404cb9835a04ca414ccb910523f9219ac1cb04820cd2540c03307591c0e01a803326a9047e0c98a81023d1b7e38186de9da3179c2c94ecd92d6259c29889769a73077c143821699c703bc6714a998ec20efc537c00f002a1ef2495c92b1a72266c0da8a6e925724ac54c81b313d524ae0de81b712553b2e217855e9d83178c1304eb581ce04c2746c28f043939160d581329c1b19cc27486889bb715d4953890100ae16dc6ebc21303ed372607f84709ae315ec2db46a38cc217fc3514c858c9e3e7428848d78d22146c45c453f8a7e07ea396c45909650c4e6b8937f11ad075618981d50e5a507238fc5710e3e1cc4642858899f317c467c8367052a46a26e2cecd0ba9351602b8166904316942d0921488df09b441042cb8f5a1df42c682cb08dd005e1b7804b002d1f5e7688f830fae18f434c850c8faf188c1458f83047a00d43eb83f4955b00f4070817701a2057c556806a9a6710ac7d84d21884a0dc41de4a9187aa0ffc54843fb8aba065c1fd4cf781de210a377c03d0ddd22d60d088b499e30364206809900420fca65cc143027a434a2a0c5170a813276069806c8d8319a436093d4993717b43644c919d961a02647c139026e407a642cc7d03d608841304c738bc60aac31441ff8bce07fc2cc4c6385163166785823c868b066c1a24945826e2512617c09519e130ae2f28e4492170c8448547af819a1eba439c5e710e51d9e28b87668fdb04ec3f6420384fa080a614c05d26810cfe0ca833e928b064c4a24c2585520a8c0634beb80aa4a2c0874be98f5a16325eec56b0a3a148408845018896055c2804bcd9ee61a725e5c05507552f1e1338265054608f25e1c52f25492f060468e8c977f014402a8184977b03143094bad80fa01ec0c4484980f60204211437586ea21225d5c12909652ea69b7938e97430b8c32a4b9d851e18a25cbc6450c8e03e25c7c577073e164a573c12701f1134e269859a91a702fc7064829828604dc7fc481b9052136c26f881a905320a427088d2955b4c6c36647cb8a361f2a4c7c5af0ca925e61998978920f06bc1a849058cf216da474d1b3178646e2464c31b15c905462278453257500260a8904f0011220e1f9807090e715e40f985948ecb316411e474b8c1a08f2004c1510616002419d93908013054418585df0cb200244824027831a06240748ec68013009c00485210eca07cc2ef874b0fa30ab421d47658bbe1d923e5cf2d197a00da3d1cbc71a891e3e18d8c388ed70fdc03847658122060e2bc81828703115c1c0474b84c61c4e5f8823c8d4b1344474437f8cf64b3a14fc7a31b8902461328267054a08f2013c37f12021a942ef92d100ae02440a886590f9207dc6348027005a4b945e59141053e47fa352c37f1202177c968809102a21f2c21884ce89a30c6c268437f86fe05442ef865925c9176656a83e5159d11b618c8b8486ff05445ce8151012212e4612837f08da1d9c267446d82a22f2c1bf81510122)) (q (ReplayFast.packedGroup 6 0x48410b8d39038e075c83d9077102e3c943d4907d085e08fc15a8625211d048676180a28183028c06280c1017a38d4719803f008241dc84181d70432085c33c82ed024e3aba051d07520e23f24068813d0146075c83b803f00d21b2c733820d031e069c81f8eb10241048e83e940720f5028e0628219211a421410b82cf0b3a063c7e483d10146422c2158ec320e2126411192810245028e0d681af20e2028c83a4701885642121e1d089029241d20f1d08d20fe1ad42f680c5078641e41be907105ca085c10e8f0903c640e235ac42d21090f0e13d818f20ea03443c183d121090df609e9074844712641e1420da11a028e10680a3211e3f240689081031e031402d8e351c66088c16793f320ee00fc74682171a7201a42ce85af20f64d4c0f090851e4a36dc215908706fa422a111cfc901a2063c1119077007e1f8c03490730d9606a4733908b054a126484242239f920344840908507a24244a1d908b0d9606a473387c720e50836051908f1f920344840818f018a41f4137835d04060b3c99f933b0419080e7e4908106ba09bc068885f20ee3f0c11f82410d6a41ea051cfc901a242040c780c501462c8483981a921161a84101907d0c32088c3d382cf0e6a217c9a98e4b20ed080e7e480d1164241cc0d480a3211610bc10182cf27e641dc3d883439a7201dc83d4203a102422c350842f01a2063c99f820f0e02080c2ce8f0110d61ec483b422381a20d741118342a12303440c780b9018a0f4424c842b106a09f41378275211e41f483d8625049e0ad2590c0a3031e3f2403a90850b3e10b459040a3818a3f24051827704fa09c483d908120fa077c0d581a720ea41c4839813d280e41dc01f87e3209f0b3c10b503f891a421424c8493211642240d78f06a06b09ac7dac0db20f93ebe69c907a9e13085c018813088bf019417686550fd603cc92c845e8c171674143907b00ee0a0483e828f211e01741348f090eae1c043858faf0c1618648464faf818a1a8484585570ab6159c83a908906ba04fc0e24211833e0174169800d26ce4e7c9d4801104210036005800d23c93df61348281050641e484081cf05a63dde10892eb0e213dbe7e481cb03d64214846859d019200fc1e8806d1b6e1b3484380db0dd241f412081f110e240d27b5c0f1272d0d4e1af83529ed304f409690709ecb41fc99490769e730f3c2b390889e6f05d40b54f31832a09bc3ab4f2580ee09d49b34f1584da09cc83e8f7d20f53c1e2b385569d5f1fac7574ef5835a04ba76cc28b07ea00d411e4ec385ca41fa75cc2df20fd3a4e03b92f29cdf1694216936327520efc00a808a90e3101c8ed47838b421e0c000800d10e139260d58133094e42241e78fc8992741d40c888d120e50f8e2d2836d085a0f120e1c3e306ba06540e14c3184ae1fba600c08d031912ee25d89a513b730c427084db1379266e22684b68647250c18e8323180124e649c89db133524e649c897c828346248098141225d1e8e64987a29c7f05040a38149219d385606893a497172e2c124824121292e2e84882452275287e49989c8942f04ac33d84b0929b25345c58a1f0202285a5c5c0fd01fe2e2a4a6c94d1222040c4a34c6b8a3631aa5d2c44b21f1250e190832706362e92400c80112fe0c844ae48cda29a40fa152c13d0245005e4a1865b002e0a9497d8f24854b3854152803f0cb60aac11f88cd019646a43669389010e05d40888e6e9c772c7458dc32115b12a3658e83251419233632b830b1c910c460268114854b0a94155831101a2032c76794031c751f1632b8fb48623189431d86370b62385431283111e023c4c78a8f070b3e2cc2188c3111c2a189415588cd049e2a347cd8b1b1f8a3cbc7a38fab059e0db4216879d0b4a1f12546cec3166123367898f151dea168459843118cb2196c18883a88f0709ec54643119c2a178c11f83fd083223341278e3f00761e0c82786d8802f195c155830b004a00ac40289431e62039c7498017027a3b6200bcf3101ce3a4c0748eb9033219644328efd1286016c06e8033003a00c434c865b0c7a0a9418881af1eee14340888eb900ea1a6432c865b02ea062412880951e6e0ec41f981cb1ed23dbc00b84fd0e0e057a188ce930c6e18fc17b8f65042e3c740e483109e63250c792c2ab1cdf39bc15586570616385449a81431db139be32b830b1cdd3b0e76185a10b463eba761cf310b3e3c92717c3d11c353856155865706163852466c6590cb6099446691469c2b3dac7bd83d11c29250e155865712852c6e32b83031ef5233601a8021119929fe0658f3894730ea4500c43109ed25e600983bc9247248c53f8101147124e64bc897a92673b0c88d8a40921f24cc48744ff888e38bc27f4933926606f40da8a0092672c6c0d98a0a921f24e449981b7121d03d607a816aa56b086417e4af9866e2be2831cacb20c62c72958c3250632292a952ce6307514a1e00d802d250d23c622687be91c723c447150d58bca4a92235c44701fe11aa376c6ed21a94a9629183a11091286603d807f14314a1e0fb92a6a4df19f400450f987ca4c1427f50d38492091487c509b8bd249ba830c6470ca216c23e0c03b0f81408e2d190609fa7189436d4fd1a136434a7e7cfd120463f3c1208fd2a04709141249022905b191c4165035a0ee1614841502182f207027e8cfd12042) (q (ReplayFast.packedGroup 6 0x41c42d780dd0062028c83a81931f9204f4104848d092642242b385530a12421c03c822c84130034845808b20e6421407790710b5e03740ac883500f20f2c84390830a1249c2006c031001a41e4104828d209e003483c8209051a03bc83881a1210a12642d780dd16424e7c10dc077286e41ea104c00d20f208240f1907d05022c82104d081210a03740779071041222d4991800d20f2068424c805d0b5e4e7c792907b050e0d3a104c00d20f2082483e81e3059e03bc83881a10a56022c83980f70062086c10b91690c1500360779071001a0b4c1c39080801b087c83e9085067e423c2d2823301de41c40d084990b5e0374590800d273d0e1e10f907d210a0cfc84785a50466028c1678a5320fd08ce84280ef20e2037413f828320f64204169823311690cfe10f907d050a0d3c19f9074869f00c403b886a867f087c83e8285164203bc83881a1210a12642d780dd02b204f47e440f38b4a03ca10fc1e301de41c40d09085093216bc102c19d01e71d8453783c4811703cc045908f004a00ac0fdc0a312e103ce077907103f641e410282d321020b3c83e80f301460d52102d07d03f641e407790711f921e2483a4163a1163c1c84440f383c6022c84781fb20f203bc8388199210a16bc06e803305220a2c840907b05a60c540798c93067d022e0fd907901de41c40cc90850b5e1694216808b02c641f40f1820505a618248404163811642140fd90790b4a03bc838819901ba028c13f828320f642040e78f7d062a0b4c1c3848d09261e7484590890e3a4c6c426816281172c84842842d03f641e42d280ef20e2066403a805d0b5e4fac375834f0ec608140458fc9002a00141e2811b265d0816842842d01de41c40cc85af00ea07ec83c85a50f7107ee018861103f6078c102907c83f7053c308821f00621ad4143828d050241ec840907d03f60cfa35ac6110f61087e84280ef004a00ac01880a3085a10ac847908b051e087c06382c501f2117422c8d088c2300c4308828d1d72085a308c61121190cfe077907100ea017418a833f20e918460a7908501de41c4012802b014618441478b21018e205c06d90750d9641f47e48e670f8e04f416782028c232e5c83085b10c9e03e2304c283051241f483d81e31d250a860779071004a00ac051899101b6420444d82d320f108ce975860884130a04018904e83f70b3c10d40f38e0a4ea40e782d3041103be84281fb01e6423c147907901de0a2c83d81cf0b5e082c0cec5a3211903be0fd80f3211e0a3c83c805f01de41cc1489081051641ec18a828520fa078c0ce80750b5e0374019871d27524c6c649936681e708cc38e81fb01e641f4140907904fe41ec0e7808b210908ce077907303f603cc83e8283210209fc83d8315050241e40e7819d0b5e03740199375263608cc0b185d30c2103ce84282a120f2078c7e4907f01de41cc07880f30b5e00c4172882704350a860f182a1211610bc0ce805f01de41cc03a85af26ce4d8c9f5834f014642142d2808b0f72005416783c5091a04ca150c6b503c63f240ce805f01de41cc03a85af26ce028c84285a51cde1ee41e782cf115a42220cec1fb017603bc83980f30b5e009401580a1033a066c84590810a6e0a348478fc920f2421446383cf07963ce484490830876129c2038dd521c107ee84282a1210e1c84847802b004a028c06380c903f642043d3907901de41cc07985af0066169421690750322230c39b42a1a10a1c8484787a720f2169415047218056009405180c703f6420401987430c26167484282a10e42421a150c02b004a028c06380c903f642043d3907901de41cc2d784250542422c461819120e9230e03a87b915320b3c72442a180ea067446187b883f70a843838b2101de41cc3d39079006207ec2ce908510d6066c2d780dd00660c547498c9382c61094308c4f924fa421a0fdc03303f62c84077907300ea16bc0cd87a720f2017c01580250146031c30893eb0e5e0374018823d20f6073c35c832b0f511cde93e83f50a321432308d0850c22109484346118c221c8621a83f4854307ec2d787a720f22c84015802501461cdc39080311a0641d483e835d0542185c308859d25c621aa590c0250056028c59041fb804a00ac05181fb16430324063486b847a41ea0fdd08f01de41cc0cd87a720f2017c03a85af01ba00cc018823d20f6073c18a886b0466174c84386b503f61c1c0b1898f89f249f2435c0750b5e4dd435a943e8f4f3b0c3d348279c6638d4380908f085a167403a908d07a2324c6954817a0ea3f2409e83d128751ec601882188f4f00c410b4783824a4a0469045af8b5e09a4012802b0062028c063823d20f609d484082191ede3d92380c5ad131d16be012907901463c521e1c0a3025d0e1e13d84990b4a3dda111c0d1029201aa10ec277192d08361a7860881473f2484680a30243034483a40a3841a028c83c818f210a168c1e88a9904f2420410e8121258e50ea10ec1ab20ea04f4838412384e6048a106c0a5041a1c04845420d814641e40c781ad035e41c4840882720e9078e0698fc88243063c0d581a7035e41c47588387211503060698e4a81473f2405180c51c6a38cc06081e30786423c83f82e5043a3c242d78ebe81830304051907501a2016c0d6908b034a41cc0d59081031e02e406280690d961b4c9a987272676) (ReplayFast.packedGroup 6 0x3f2483a813d0002001c064800d014602a483e826b04de41ec8409085211a077c1e8943b000a1b2c3709072800b3b9411a92bb0a363002001d07f001e41c47e49075027a001c064800320ee00fc0008279210209b483e835f001a028c18082cf0fc641cc7728fb32575000e000826d024500060009085001e41c4216842b004a423a000c00f20e23f241be80ef000241e410d800f20e2001c0648fc900b64cbc001803f185241dc167811e8003003c8388fc906fa003c838800701923f24054907d00160d5c00086d10da61bdc99d90750536064c1958e148003001c0648fc900d203bc00080048017002c0079071014e02dc00240ef801e41c405bc19320e90016054907d001e41c400380c91f92016c3ab9367265e39d436593a9000a50ec10583bb2109029e0079071000e03247e4807700ea029c83d907306964b5a005c00701923f2402d800f20e242040cf80ef26ce4c8c3ab870b001641e416980b68017002c7e480f3007e41dc08fc1d7000e02ec10b40f38016003c8389081033e3f2402d8007019203bc00680a304224cba077c00b001e41c484080ef20f20b4c42940ef8686002e84080071f6a03bc03a907300160b3c00790711f920034051907506ba3cdc78840ef859e003c838819f000e03247e4805b0eae4d9c3859323016f003c838819f000e3f2400680a301b641d483e87c706ba047a00ac1d71d5d003e00380db210a41f4090907904da080c24680b70d964c3c974800f033a082c00a83c0801f02dc365907d024241e41368203091a3f241e79089033a129c007908a816f0034051812d1f9241f409090790406123400380c9016e02d40068e351c6619ec092908b0956129c84483cf01de01b483b804101e607747579082824b09b42158125000e03241024121801a028c761812c801f10ac987800701923f2402d83c5001e04943ab40f3801a028c09682dd20fd001e842800d014603cc057800681e7083483c819d1f92048413681e3041e4232003c0f3121a03cc031821f084a10ac84380072115087e090820d20f209b40f18204800f3f240518875000e0f2c79c821e800f0484106907904da3f240f188c7211e423414585a320f64b8c39292e90ec61b2c1e08007193903ce090820d20f209b47e481e320e208b42ce80f3211e4234107842b0049058e94292e081e73f24090820d20f241c413681e30146231c21680f3079e123424c8162845b41c4090820d20f209b47e481e300b608b484785a5085a03cc44787bd0f721d5c002811b169d08b68388121041a41e47e4908d0b460f44447846f0e920096012908a843f420c203843a841b087c143907b051e423c09081e31f92423430c822d20ee210410685d30e6a421c9a988711a5a420a116c121043e0a3c847908d0c323f24143907b04d201940f1800d03ae08b46a2908307ae34b4369823326760a741128afa84673f24438908307ae2cca116cfc9043e0a1c83d828f211e421c2e9908507a22cca10fc06501462144063420d84d60832090d07d015302a484640b1887a02c434740a990a2048405485a3210902a6054806320e23f241be880684233da483a40a990a202a4090c12120f107ee0f08218815307ec8478fc904f602a4842842d041f0f4435e41fb90a207ea106c241053908261389366840700341e14125832e41d2090c0a31e45047e70a8f3720e503be01f80c3819201b2059c12f025a12942549384816310f428f8440815304847e440a187a23a9a045c1971dd9009683a8fc9027a029405780b101160194012907920fa189483f80a121020d4c16792d6814342142129087014a02c40329079018602dc71a8e3305a62afc83b82b504b2238493b8409087d022e42880a312e20282012c025014601940459078814341d47e4907d027a029405780a120f202a4840835d01de0b3c059855b0ace047c0e2908900061c3c9a990851ffa088a059c2cf20ea0d747e48025015e028c71a8e330aae1554059848d0cf6115483982a503c21bec10786e710d503be7e48025027a080a054d0751f920284054907881670fa48438425210902a605180251d720d52050c0250146022e3c49235059e0d548404025851e0a4483c9235210100360199085011641cc006842b084a0824845400d811641cc07790710b5e0374012800d211608b4050834f068241d483e8fc9027a20f2050c22d016641e484280ef20e216bc05480a1043e423c2d2821121020a2483d92e30e4a1d8c77b83e3210e49c484140a1845a02cc83c800d21164214077907101ba02840f1907d05420a1413f8125211e41ec37d85a50419087e11680b320f203bc83885af01ba0a44145908120f6067c16987f4815308b40599079001a422c045907301de41c42d780dd0a12421c03c821f0466423c1489081033e02a2119c21f011641cc006908b0a12421c27c822d016641e484280ef20e216bc2d2821107de42042e9828920f5087e116800d211603bc83880dd0142078c83e82a1050a09fc092908f20f61bd47b3821e845b4214077907109264224246800d2116028c7834209a10e142493e40b3a0ea0824006908b050e41ec147908f00ee16bc140907d03c603bc838805d051a42040cf86eb0166087c9b3932301ba028c38a878d1f91087e0459073210a13e4284879f210d0826006908b1642022c839908501de)))) (q (q (ReplayFast.packedGroup 6 0x1b1e36389bc981b23447c44c07873618425e8c21326612ede073812e97533dac09745a98ae616a25d0c36d07292e5e28a8f5a972714ac36f4b8b852a32425bec35506c52dce28b8e5a8fb743fc27686450fb52dae04d8184969f179c2834b3f8a923e22105c095041528de23f934e9447288c51b8b92966f2cdc5b585c116e52c8632886470c9a194c2db92f520c111262f283a10a461122245c52509152afe32d80eb08f21d5a556c57903ae16524dfc9bf15ad2a9e32d817d1f7516e6860817f2315169e2d393330b722da22d3cb7d0b4e2cda54cc3af075617949684a8b863630da541caa7151e14e45454a7d8cf612cc942864b0ca60dfa3c1c4990f0529be92c848886ff0dfc5d447478bde2dea1a2c19b068a0c543a3931b02c11176348865508b7117422d80368dcf45fc03845d78d021f7c97786e70482175a20fc41f1b9d298602781fc916b40ec19088b494af0c7c18d8a3e94a7138426489d484e711fc088422f839e09cc1174a47a6d641b2437c07f10dd20869108821239928f6869800094674dbc5d04a1f83560d9424049eb80ee09ac9b346c7891a47fc6b684c7135d1af636386bc9383207c7b88d20937b47fc4eb8d5f09ba36fa4ddc5c10ade44aa4cbd2250c9e30aa07bc1711e5603dc25b4983835205ba499caf919b124ae3d88266924f153450b4923827e3f72486c933143e2a1407e8c5c920f194432788f1825203e2470d15916391c96470870e851b067c146872491c34c8c0cc4205840a26ec081896891ab113474148cf919e27ac07f80fd18b5233e4e38929020625d215cc2b904bd231e7938c82918743d4647913681eb03d494b816a916b0ca453048ad84f209d48dd489b93ce265c0db89269123129c67f8e7a90d7191c31f864d0ca6316242fca3d06360ca452c43438686144224fc44b0a72127a429c33d27a9213632d8fb6908314b4032474983221d22116c5c504590e1e0c8838685430104150483d8cd243ca41ac65b11e1209e03b9202903f1094939481784a248e2106c67704190c8e11f8322901b036c52348078a464c4a14cd31705311fd60658f828fdb0aac76047e38cee35c23e3c48f1a650a7e33e829e8ee7178c3b947bf8a2e38623dec44d23bd1ee632086490b6e183a3d8c0d915051e9e2f18c068e270764389479f81be1fb23cec2c5273502462f180908f1b492c9a342018cd24a4209dc13b04011e263488e90853f197c14f44bd8c6212f23b1c2c322b91d862e690288eb3355c6b385311ac51d5e02992a88e9303348104199833241a239bc245214d103e0288377081e0eb239ac1a71d751c96322881e8e43042c084849c8daf13a411386d68e3b178c28346ef865e1bba38ac2191e0215e42ca46c182361b021e1c5e305560f0c3b9470b8ce23b147dc92d1051e217a37dc0b908811b0619e82c10d811bbe16087908dd73a5c1b246e79da61a02370c20907591b7e290856a8da712d48fb868888e3040c23846c78d8e37b42ff8df08d8f17c42fb8de88d7b37bc6fa85ef1be51ad633b84b28d1f153c6354631897e13245e844bf897e133426c8d4a897f267c25f89a08c4733d49628d4d137a132c6cd46118a46120a305c47f06a50d3e1a78b8b212518262ba87be8ba712cc0738a568b7b015423f928b022516be2ef85948b5745e489f813d204d15168dd831523810dee27684b4844f1134726848300aa0eb4019837b06ee12b425981ad25e204b4113807111b111be18d8bb6878b011c1ca86df01110f0e0fc81fd0bc6513a00cc291035e0f140c4807d003242dc70583c50312063400c83c308de42dc21a86590cae196c074934f09ee12ec1a08f9488df00641e183c5031206349ce846f0d3912ae18d8b0c82c70c6c583406399aa0c6c61f4019895606bc148801920060d5200cc743065a14ac00c80631122235440687f1097213340b188ce89570a44483446f8c4233ba1f1c19303810f1628d8521101d0f0e0d7853700fa06247a5851b0aa90f06311869c870f050c556437d894e32e21a1c16b02e206a4285434186820d0c59f435380aa3eb41d7434f81062e2c89c824d22890d2e61e8c33072630d21a1cf1706820e2c59743418a8a3c5a19fc923067e03fc081896e867f270407e8c54814b138c3c58759261e1c3c1de80af014a0702169c42b0aba123c1de898309c50a96197833d1a290a861ea83fb271a088a14ec0e10ddd0a6e2138ec88517178c8fa416d81d205b2143d0a307fe463a13dc04d208109660268098846b24ac8c44233846616f42e28b2e84672cc42e58b64845b17045b4421f9c3a165a10dc7ad0e7618c42c442118a4645da107c3a3076908362bd85b0841717a41334209806600840864205840a29f407e8c50840b03fc0808a32840710341fb4007800e42e485482412165078e0d492ba833f191432982f6833b41742b985aa82830694973412585560d8a091d06720d61a8482541218bc617a421e406587ca4a247a2401580ca005208fc0db088103ce7fd814081df113491240c98bce166205bc33d0582046c26686c68153149491e40a78c6e39ca051c31d1819009601b9259073646ca007c6510c860bd2006c40f22fd002e06a8208800f001c8f68249235d001e1268245234d00162068e6b000700841fa4001800a0b3c00190790002001c81a8fae800b000c83c800f20e2) (q (ReplayFast.packedGroup 6 0x349c0c38cc1000a00746588be502820d9c0388625148a2fbc1a08f810d423e7a5f7cea51c523c3c46f8eea97cf2144639860d018e23a61a488b28f7f19f442884f311d226fc51185210dbe061c29581a90f7d26fe63985ed245a0cb445946b5934e1e240bd885102d226945e986b50fe314ac3dfcb890fe11ad63c489a702d211dc3d289a50d6a288a3d2c9a50f4a2e9c2e687be8d6b3ecc00286b48f4b197c95587a50fbe2f244df87ad15ba314c63887f318912e261968d5696531d6450fc31b11df0c9c55547bf97ce14bc5f746b5a5561f7c3be8ba714461ad422193488eb32b2418e8aa8876f0b9450f417b934e19f40bd83b7228210c447743b782f6269c3c48679076e1474244864b0c9e16dc2d882130c42303c2838a22876f1e244d383b708ef303c00f83c301b210ea1dbc17b076e122c51143b782f619f427a844d2366288a0bdc789134e19f442883b70a4610c41d1839b083235141e181f902f633d4168848509ea11dc3ac417b8afa05ea3accd45006e04a46f7447790ce21321dbc789134e05a446583b708ee14ac4288bd30aaa342473084b916521fc21dbc8cb134e1e241db8477981e1fbc6938a22876f232c1c18789134e19e42ce885117a61efc64a8c0f0fde1d642928477076e47fc9808d091a660b841b34759a4e2214472684850eb247fc67a9245219649348338039171132564d388cb07061e2425c847b181e1fbc0c683b7876e05a2607c2ab18e61d2c60747bf90e21efa511cba70b9a288a2c5c18d030e3c6405c92ba876f4aac51188ff0fbe1eb42c583b719270c7c1958aaa82f7084c5e8817b03d13226588831f1429320e32d86550d2a1212628c65b0d22113c32a4c3d917a0a6261dd1f50aa130e65fe80369867196c67a8c9e981f178c5304c03a4f21dbc2824bf5a81e2b725e1c557035214425c4c0cb1b6d2d2607e81b321d11e263c488e093032f0c18d89808eb305a43ac85cd1b662d7a530c26114c2098a474cbf5097d1e2618c878882d305a459c478986422e2235ac5cd068211a45a441698b9a2db2091c16902463c6c47445ad8b5a1ad409582ed0f1215525fed1d7090926964d28bf58b9a13545a44bc392c217344b64ba38cbe0b5a5c9c69b0c5126064c085cd130923563de84e7075a23525c5c75709112e2660185cd181d2a2e2708d6094fb29f46e084df13b129f6262931893cf06bc06349d593aa36f426689e693ab137c26289d4934f19f42d349a1825229f23c3c5390cc6496c3c392ad0b3e127a463c31b19f9214e10989048f57039c376479d8f3a3aca3c8c349018d1e3e64a832117f91a9622b8d5e8cd7197c197832d17160d9a083c137020d0d2e05b8cd685831474160431789ce2352160c4e70ad502de05b87ab063e320c05bc8c7016e0b0418b834b09be260426f8d9a869732e46684317a84a4aac3ee925b062e2bec19e8cb917861e3c1458ba6862f322418b828b063a2e8a18bcca30cbe328416bc52f0f490b0605b86a5118e23dc05b8c93284a4aac3ee925b15f60cf465c8bc30f1e146c95587dd24b60cf465c8bc30f1e19ac29582c10fbe1d1416b8e7b029e0c7418d8317171208842f182ab1ef2353c21d42d79972214c54540b791ee0d2c649942505ae02dc25c8497860e1baa16bc33d15f502de95587dd0e7e19943f8852b0dbe139c3c882c105ae269c05b89ab134225842b884971c4d02de05b8a8a934f269c05b8d5a8f2326046668791057a300a1a5c8f7118e3814649942515f60d2c25c84bd0dbe153421b8d570a6e31cc18e894a869719ac29586df086213cc62892ab0fbe1df43ae831b069630cca0f8c3908020f8465847598eb214bc29c8d5895f302542938188918f335c4728c9315f60c6c6218c3d187e0cf44638af909720cbc7cc8c3a95f30cf46fc8adc926717c45fa46eb9e961bac36f432f97264b4a152c32f054a325246fc03f11bd0a9619782a519690cbe499832f15f2329211dcf0b047529be5408a6e99272ff418d8c888f57324c525471b8f561c6c63e4def81f2083c01b4ded86362bea6f4c9811b370c6c4b04d7197ca0d9a6b7c30706d135b66b789a7099a356a6a3c4cd1a8d359e38183ac993b327457d478399c6061a0d0c1a101be1e0a6b1c1a71ee6107479e49198206246250eca1d06520cac5c44a1d945a0c9c50e4abf89e63eea42ec85d157d29be42e8a6e90df21744374a7d90ba29f222ec85d08b9116e42e845a86ff21741bf475790ba1d5a519c85d14651c8642e87208e6b217439a46eb90ba1baa10fc85d043d127642e849c9abf217498e4d5790ba4a6a43ac85d10e925c642e8970804b21740124c9f90ba327a6a9c85d1c39309642e8c248f9721743e5416790ba059a6a6c85d1db9352e42e9350886721742194d4590ba4dba699c85d264134b642e8e3889f7217427d4d2b90ba3aea402c85d100914de42e8536932321744c84d0390ba340a684c85d2531031e42e80c6806f217401b4cf590ba496260dca7906523102081c10301fe258252fd2b114be0ca460d4cb9863630ea64bc5e911711f563ef82c90fa9315626c8c54974f325c5d34c9d86362b3264bc31d06362e225d3cba7064e300a649c31b2015320e5258329180531762f4809504c92fd63618bf50c39316e42e8e0a8b7f16fc5984c559cbe3b52628c31b186926f66a993271add) (ReplayFast.packedGroup 6 0x6845a585ad0bbe21cc17783790cb221444029053117a49dc6578a17090e13bc5f582f30616117a243c487097d16b609185df23ce0bcc26c86b511650a6609185df10e6240436d874b05323f4c09144878b8e13245a94477987a01c2234cce30f550bbe10c936522c90b9e610831918110a663d88262846b0a0413041258cf62eaa007c125001e19f414c812281df4144131400f824a0684007867d024600242ef80ef05de08d417382e1116611dc3278cff08d229942c8848688d3197c091859b05d20e0c7b6812901ce47fc73086830dda11a43ee8a7314ee1e1c53a42e78246177c17986591dd216b432786510c8615e494291ff0d6a0b9a2d6c1230bbe3ba44288b8f240e16541d38d4511b247fc35a876f116642c223bc5df240e16541d38c690f92043423b8bd3025d11de33d844d19050bbe07781230bbe049417981a1001e19f40048851097608d435a81110ede22cc1778bd3025e00743e484d285df04ac6ab4235824619f400481250b5903be09185df024a0684007867d0012196425c84f709ea2e3c33d85ad0b7e1ad40778a65025604a411a847b0b22224437380b2846b048c2ef88510b262dcc6a981f5174e171c23b823481df2144077920700ae351417782fc81df177c32880ee8d6b0cb41af9173245916fe2ef86590b36165423d8e6c8b5b479c17cc2f9174d11a62e3823516de2d4c5ab884116810be62e38b09063e283a174c8510b3616541d38d5282f719442d6401590a20ba2007c00f23fe0be433e8123001200540bd445fa08644440a1918885e724d42e3893c802b048c2ef82f9001e47fc32c801505e6177c8ff91b70b2615e41ba845f116607da22fc1f5174d0bce30191bc85df177c556936518e607da173c2fd05ce4d94153862881df15e417e93651e0218a2007c2f90cfa048c004800f01dd0ba601b8d53073a481a077c67d024603bc25d817b8616243c8c4400f8cfa0be409180ef097619ec09280090bbe196442881a10222003c95587df0efa00540bd812b02520b742df860305d20e0c1ce83a50b22353432a8f2b088611a450284190dd90ba62ef85930c9e214468484ad0c5214ac64d417b8cf6177c32c8851250a481c1ce83a51a8a0bbc174401590a20d1c1a48434801f048c07785df0cfa12ec33d865910a2479c0bd812b025216fc6348603001e005435a82f2801f177c2df88510b2615e422f800f0d6b0d1c21a45bf90a2166c1ce8d2c82f719ec942817b0b5b31a42ca42f98cfa048c2ef84f70742164c32485df193105ee17c817b05ed13be1ba8a5e88bf32fc780836285df2ab417e42e99a8a00dc1bf845910ce03e214cc00914be171c2df8a0e846b171c5b041a19f1e2ce20bdcaad197d049633e81230bbe214433c8901254e15d402b817b09ea47fc0928b8f0b6e084c3018c32824b05ec33e81230bbe002448092a7053247fc27a812500ae15d433c82cf254a0de4945810f0c063ee436d8eab0bda0b6c176823524264864821911122a21b241e881a0853305ec33e8123024a240495380570aea19e4004865910a20e841ce84ef02fa16dc6a2821308ba180c2a88eab08be300c487919a82f719f4091812512024a9c02b85750bbe1964428817b0b5a2e3c2268c9f23e64e5421d412592024a9c02b85750cf216742ef82cf10a20a6435a8125171e16dc6a2821318a230cc01b855122fe47cc05680dd0c0a0bbc300879b0a8d049635a92a70cf2177c1bc84ef02fa3ee43018eab05d20b6c0928c688d6b24041d084ef02fa180c347c4151eb50a6648092a700ae15d42ef865910a205ec2d68b8f089a327c8f983491a121efc06c82988b5b19e432c83ab06f213dc3f1820d0b5a12b20bdc901074213dc25d860310a224049538057073a351432c85751a9a19e49ac837f002a2f441ee860d02f610d621a80c68c4f145434e45bf864a2c7a091c12306a511de5d18b56876f115434743538ec216fc3b08b2e82470d4c2ad8123134e1e2433c86b5086210dc23b83a917ce0d24088836702ea14847d681f90c4a189c7e3869d068218ec7818e1b1dbe16cc46f83b71d311ad64d386790f120d4c0918851086e2f9c23b83490f4a288a23bc43710a22fbc06343538246269c3c4867d08ee178421a87bf0d6a269427b860311d204440fc83530a4e1a747ca8e251e363c3235ac789134e11dc2f084350f7e0d2433c812310a21ad43d2c72106ce18942d846b588ee269c3c485e1086a1efc1a4812304123f1c426447797a611da350c44f0a2e0d0c074851088ef269c3c4812310a205a423b86a10d6a04447d689a50f4a0fd422a851b0fe2142a35ac6a1134e1e2423b812310a2196c22686b50e42042c7358d0906ce0da416c82991d5a28ca35ac9a70f1211dc51146a1934e1e2423b867d09ea47fc35083a906ea2e9a350c9a70f1219e40b4812310a2288c39085b10bda2e24916417b825612ba091c9a70f121a842f084350f7e10c40bd89a50cfa13dc09181ad0ede2602091c789134e1a842f084350f7e0d2435a81f9086205ec4d281690cfa13dc33c81230c4a0d9a091c6030bc218a409184150b6218ec52247bf90a234244e680c68d6b269c350843102f626943c489bf02d11a860bd8789134e214435a843702d21efc5f386a10a9a316c5f7cd09068e0d9a350c6a10dbe288a350c1f90752156c2b48a2302ea))) (q (ReplayFast.packedGroup 6 0x1ace50c88052486031a13bce0f266a381c13b86b28b0f15c42c391d10d6d11ae19e8df8860b113c65d42e785ce1bbc4ca42e785ce0c1423542e785ce0c14270878e8ff70e0c07d848a860b0c1419144ef938a26b2231c91f098a246a19bc9b309922672182c337060a245219bc2e709c2297c182c2e70cfa0c1427786ef066e118c19084ee866f199405b86810fba496c33e87fb064221ac4b6800912e60cdc4bb486b816e1a043ef92ef0f2612e42b88ed724ce0e0c0f5848b062e3a0c3b385db1d6a259c228896907e6258c7a283e50922453a3fdc321190225aa377c2e709c223da277c80105ce138433e8665016e13bc00486810cca1f7492d8d11054a39e468a44ef85ce138449542e785ce2fd2235c97b0642256a173c2e708d60c8418c8bf888d70b9c5fd831b190d0c960d9892085cf4c1c1738a0d016e199433f87e50d864a0c59342e78dde0b9c05b83250cfa0c2448586650cfe1f7c3be8a491456257c2778111183e03fc2358e71172e308a277c5df09dd0c96332867f0fce1d544d28321064a244c1928e2314691cfe08581091aa51bbe33e800905cd0ab62f180bb055a21ac13042e785ce2a5474a832115290b9e54a80b70cfa0c2417386ef0e7e199433f87df0f5a0c8419287fb1f1a28b239fc0b70cca19fc3ef87ad1f160e0c18b8321122e3b6c42688b48ddf02dc332867f0fbe1eb454a92ef06420c8c5358acf0e9e2b32173ca95016e199433f87dd0e7e0c84173897f0dde2b2254ac9a5016e2a52560c33b0e392a5671d86650cfe1f7c3d68a9525de15c47a68f8b03d60e0c2ed8b150e9e2c4a54acbc520c63d3245ac7ad25621d3c45a4a938796411248cc103123228b2535d2650ae245544f1c1eb0706176a09ac1351d6a061a4c9c133026a3ad405c8b6a924329ac0de8a948f3f24844f189931a5d19a6065879e86a70d4c59b449f8cd2127a39bc0cb0e6d2a463b08d2c80531a5401447618aee1d82403c451100d299e13386ad04c91b5e33986d6833b17fc0ce479f808e2a4238ac03d0f3d0a761408714828f051c14e427581aa3cc20e1c0d50385075613a81d48f1b3b843c645a98cda16a24bfc31912b9176e62e85db185d24865338921037a2a4a48bc3251a0e28d248ac917064a0c6448a4917922e0c7c4bf4aa989c213244e94a9d8042024c02a8ab694ef48a482683cb244d1a861fa86a094eb46942da4a7380aa0ec251dd3ef12661f92519c6550fd611e45e549c989aa13844e44a23871e0e3466d49c589aa13844e24a178d223cb422a8d5e941f14849a28d26941b28346618c2c941b0c647d1483d8be220f215dc257057527e61949058934f03642e34943836a158a4a0c5f11bc103be2f180ef0fd924f631f8b209273324c472c9f9064e27ea316c62d13f51c4e389831d06362e0a389cb9f064e2fe2236c0bb01720d546ab432392860c8c2368b868c5b0cac18f8b84890f27e41948aa8823b0e8424340b7816e24f408e42e98bce0ba22e3c0ef04c10ba61058267011e134a078c6830d8902de07888f70b8e2ca4078800f0cfa02dc17485e712710ba62e388e50a4a2ca4078800f0cfa214405b857510ba179c43982e9246e2e3c3898037246632f418d8cd119a633546648cd90c5a333a472c0f111c924e632d867d0a3a1a74487c30706751c4e15587130ddb1bb421d48e98bd23262470cac10d6121762ba86c881e303c4255c5cf095648ca358cb99063a3052078c5c7001e19f44d385e301e205a618384ee81e3269c0b4867d001e238418188730b8e15d46ba88510bc62e3c01b8cf5001203c448784f523fe4622078c34d171e4a9c48085750cb6214433b91f310ba1954078890f23060d6c358893891c323844d342d781b241420b4c9a70b8e0a2c2e688e916be05a45aa866509b60b5a3dfcb4516ba3d0456245c78f7e15d449e8b292466250459587bf0aea24f45949233128248dc0f5800f15d219942e389349283173c5a6923703d6003c57a86650b8e25024e6cbbd06a90cde19b8e78937f014469349a7927a173c5609232899f19f4267493d927a1efc33e800911f1269651d8aca93030024418493d91c22ca2495c67d016d23868f3800f28651efe3df867d11be169c007867d060e479c58d88e091d3003c57748df8cfa003c2e680b690830c6c1938bae8fe312742d947bf974e17343d5cabb064e2b623d2cad90f370ca4506478981ce3bd23c3c39f1a95154e0d685528ec30e7493541239e42048a075c0eb021d1d2e027805303191bb606c82628dcf0a3c17e46db86522a7210fc1090216087a364c3a124d5121e29285e5089246dc08484868b8f040426c85c68d8b2e5418e8c108d070c9c18d8bb08c6735ac6d084df1389171e34187df0efa1cec31982cc8b7f0c6c57f400f801e48cc17c85cf1bd916b606284bf81720ad217cc4ab15bd08d605d8dce824708d410c411d823a19f43628b34823b173c2e38b70801f048c007811d05f210c42ef851d05d219f40048437013219645c784bf061613be19d8c8a897f0aac34e93171f8d0ba600e83a7090e0ba217cc67d0246002414c82f8890f2e3c32c88510b26193c32486431715117e092810c853319e46ed41a185ba2dfa08ec00f165219f4091800908620a642ef8437034218a41799051023a098a179c92b0b3506860078b290cfa048c00484310532) (q (ReplayFast.packedGroup 6 0x132415c81ff01a6343c0038a0d016e0a7c34087e50d86001c9418bf481a70e9c2268f5709ce049406944c9800e0c8a069c39f0cf61964069416f8306001c19185e70b36179c290928b269e05bc0c64463a4de060a154c31918390a8e62f832908c5087e02689c483d307a426684c9136107a654589d88307001c47c40c98bee2a92003c007019219f40048f9c81a735146a98a328193001c06482a2813f0e9c1cf891a800f19f40c1809f0012087c292800709722bfc33e81e9103647fc261867b1c9a0e9c1cf81091a8a354c48d8c510d26034a04fc09f054727e400341838546001c05b89c31392060c67c84ee8307060c3d342a3800e02dc33e82a3097612e41b386df065a14ac96989c885472444003400d8a4a042c0c64007800e0a8c00685250cb20aa42f3869d0dde1ccc2cbc07106be0cea2c7c31b064e2522006c67d054600240038295016e196415485e70b360e0c936928b001a2f1c0418da30b1e165c319831b19ce33cc67d8ce1252a3362319c7f7189e31d463792951885165ea098adc8b1f3e1c3ef875d0efa18cc99686c4801b179c32c85211b3a189c014800d1a610aa633e82a30012001c14a80b711c24c24996876c8547001c49c80c98bce0aa4151859b1b9e1d941324007800e4a9c0648b29043f179c58a40c995fe001c95385751272179c13082670192373ca1b867919de16ea069c7331de1001e00380d3043e0ba62f385250d05087e069867d001202dc174868483d314941b48f4b06ce0b6417182df108e1a0c0f485970c9e087c8d941e98d2619641d3858f03d11a0e32c8e6d0b29117e3998070866b3d5c3de844d09ce117a174c7e50d861a0c4704007800e034c33e8235801210e20b7cc0b0b35034e49c809f8bce09842cd88730469001e00382e91651001e33e8335105e04442f38693016e19642cb864f0c8608ec00384f322522074419894c800f2bfc19a882f0222027c2cb86430cb21a4c2f3864f047605bc4368d530072207408880b7000e2534884800121fa4434316831b06521dfa04fc3350b2e190c32c882f02221a4c2f3864f04761a6c6428cff013e2cfc069416f8c86241c0b7854d01ed20be2cd833595fe196494583350a420da41b392ff05b20b8c9a79303137e2dfa19ad26d1272179c11a826081a70d5c33e84f3106625348858fef21f6441c06981ef83de0c6c19a4337866e13846a34787905e4a0a362cadd080a0c6c66e46338c66101453a46838d8a0c6c193868324aa2eca362cadd24aa1b1239fcd750f0d07fe29280c90e7e07fa58dcbb325062ee258acbc1087929d653a8d8a962719646ce4aff95fe0b9c33e8f9d1add12fe18384be95ff49bc57f40a381462e4257fca1d14a70ca44ff4a4392ba0c7c4894a3186520c6c5214a1d93f60c7c56449ff863627fa4fcca531439244648884d913f228c2529c4e11223294c19483271221294e4a3832b122526b65298d5d099a26b253fcf3314fd2bd633d865509662a5e1708070938b27b412c80bb047908d65e38235047913be27789c509b23542519c53b146527264e48d5509b226c2371c4d5283d11766a9845c83d307a432a42b980fe01ec05a80bf057107a60f48cf4813f027c04e801d1c7908be3719377045d2a4e4ef83e5136d07760ee8ca88d6734e48a142bb809e0aea281c5e30d65055e0ab850295133914459446388c6137c2668a8893cb36ec26689e493d348545499210937b27a44de4a779fa20f447e648cb91961fac2bf4a75a83e3602414c82921ce404409c912c94db28f487b49998cfa245c6b641b3836626640de8a96933326640d98a6c939b50dc53a434f869e04e47e741b7836e24a2352c6a5139a3fca287ca770a1e411c1e892228a1f0f5c1e49048898712e45ac84c288b7143c22d850c827f48748c5813f22a52b168098ac52309115e22b913293eb27d46d48da6856f0a1415b4acd804200d4040845d07ed27d66d88dab1b5d27b6934826093d327a44f68da493e329746708085177127b61c5838f1b2527a61c6838f1b050c4e4fa89f1062627b20d9c1b5036634da0dbc9e9036e2662313c6910c4d2b161e59186928317bc4a04a9fa862203c25b4a95a22e0b52535c3b7018d297e822918b027a454a524cc5904bd28862d38a20946b367c1c58d8e94570e341c78d7e944313dc25d921c94331af491049e381720d524adc397139e0d9c114895b0c0d273e0c8819302e628842a349578b4e14ea4a5c47f17d5230e2a68d088d4b230c0a1901a85ab0b54352803689af252c5ef84d712ad1ffe8c787ff20a9273664790048dfb36246cc85391b191b1e5f18bf68987130c36344dd89ba1bf2261d1ff098526ce4d985a10b46485a4d9d1c50b3e473a4bdc97b2056167c81949a5a34a31ca4cac6dd1d6e0d9a4bfc41516fd1026204843a92f71684811496da34242ac12491ba92cf02dc90e495b8522273226ec70912b5071606881c48987259c26e84c313ad259e4f484cb1b7d258e1d0843892bf2d0c1f28b5a92b735cc6bd491f8bde2a7a37ec6fd1af112fe1b483651d360a0c25f491b9aa6351446c491789c213244e74915862e21c46584305889e0c141bb851092173ab424e8c9e84ff082c62e827f18b123de30d85630abe187c7658271032e4c3245ac07f00f60992435c5711dae278c7a6478f863632da377c5e71965) (ReplayFast.packedGroup 6 0xc2c3358213042a352c05a80bd1f2e067a054c7f302a6160433e823d05ee0c2c054802f017e1582054c58108ea054c11e867d0fe60bdc185810b0676042432d890b0ec600dc2c081fd23621fc410682ed01520e1452f81ec85ef042c14487e903fa1c8410985ba847b196c0a9810b021211d43f985810cfa1834419830b0c1a11d4292865b0b02158401a857b103608f41f780b9272a140c17b8bb707022b3417687e285ef0bdc32683c123de46c48fc920909924c24120833315550fbe306810b0cb60cec42f80a90af600d41f783f70701217e3108d9c8ac311d42928bad0212042c32d87211a8a00dc64f82131f8e1584850483385121fa40fc81ff10360f0c7e3808d0f211fce29d85e10a0d1fb641983c907ae405a202c3930fe607ac63987ed0ee617b4110808318fa1dc420245e58cb2179242bc6050932151a426c0b70d011dbe7bf825d24ed10ae0d68ba8819f033c4f541459cce4c3c24c842b12f21aaa09dc76f1c7e213409d81451fe9213671f89231fc1211e26084c7168d20ce8c683d1202908b6116823316e105ae5e9816b1ec517962f29262905f42f47ea83cb217520766898a79135e2d2462047fb874246da335c6450cd51f2e8e2842b23951e7605e86910ab2020403e86050ef2238a3bfce2b2842098a14bcabb052e2da21bfcd45006e0dfc433846a8b33179c2bc81f30b310a3629792a3253d067e146819e812f025c00e804f152111ae162846a82af31b451f8b9b189a305c56e8c7f02ad1a9e94e929e8ccf199c35345a98b8a16a2124c24923d11db62c9859500ae0dfa3abd20125fd1c8e5ec85f2873b0e741d28d448e2f17dc6f246e382120632358c001147a093488241ed83da24b2178c4a505e119ae32786530f3918ae1c78c448baf295c60b832914b511be2378b9b063a305a237c32708dd16a692a87170b51140678589ec83db07b449744df8a721402268c1a90aad13262c0906288d7116447843ef8efe1f2a1a8c07d00fe01ec79e826485d3031430a419f86a2067a0a9c2e7001b0fbc0064027a5f20d92006c3a70cfa160401381530cb60ba42f4800d08d61322006c09505561dcc7bc81d9001a07f2264c3a7004e0ba408f84411ef2082c05d931088d7255c6ce42e982a6009c33e86e309921db20ffc81b0ead054e1d3802705d219f40a981ff012a149c0c482ab116637f47bc42e982a61db417484d1261223842eb86b108d61c4a268c15305d2009c2f083a702a6149c33e830709ee3dd45e644c9a61233e447044978e463e920a9c153074e009c33e8581092e255c84d84bf860e3dea24bc1530cfa12fa0a9c431004f0a240f583a7004e12e440e8153092e132431586810fbe086c3fd8be88993499c32f866509be32aa24bc67d092d054e40e802709a2009c14481eb02a6160425c84c909aa24aa264c3a70992499c2b88daf0cd636b2264c65f0991207614481eb1452207240dc0351d3907fe2c081fe804f054c21c881b0b020a241d385210e9607f40f586c50d0a1f7c10d80fb1a4e061c12e92010a0e19f41d382890b021b142908307004e095c1b4481b851207ac514926515b91fde42b802687bf512c1ef818682a719f42c081530d8b07e414443a791f20e9c1f7c5cd0b0224aa1d3c3ef074e1b121f7c463074f23fc49c93ef0fca0fbc2f4893310be0e9c49c46e3921e2132358d3ef0fca1b0c9418bb48baf4fbc3ef87ad064e2b742b88f4d0d62197c2f885d687df16041f744dfa4ce091c33284df12f918ce1c786e287df0fbc3fb863287df0fbc3fbc0b70fee0ca43fb831f0dc207ac40d881da4ce15c456e481b8cca2fe23fbc0b70dc207ac40d8a310cca1fda40dc0b7144e199437081eb0fef1a043ef87ad0b1a0e34495421f843e299a3cdc53917491b8614488f88a6314c45214485890a2ff4370848281472f24051477f805e29aa22bc65708ad116e28d845a860b145c182476588a2301a07ac86701e91d3e4038dee85e7179c17940ef855603ba399c657154d08160ba8204833b199c0ce472387963e5236fc189031a03a45f243498f5a3d3447f42bf863e27ea15ec2bd057e2b92144c0b705124afc1a446c586521a0e18d8a5c89df4fbc3f286c325064f921b1c31b16090a26144834906362c2c67c8b0c85130d8c1448b2886c713bc1a480d30f364fbc3f387550fca1c8c3ef875d0f5a0ca418d8a55149a0d8c52544ef869213bc9f787e50d860ca45099283142118ce18d8329149913be1a484ef06362bf2277c4ef16520d242f1863319160a2c1fb88ff015a0ca41f28a088c67304c62a8531865233b2277c34901a61e6a267cdfd1e7913263328ca686930d24571446394820c7c60c440193ca131426f89d287b702ec4f18366869302dc1ed93ef0fca1b0c1a48add08c64fbc3ef87ad0fca1b0c2004463a506312a1a4cb29143a0a263f682ab074e0d9c14483490a0510063a79283187d0fbe517831f18090f6e0698ad8874f19f40a943639376136c2af838d0e9e14bc298840107de0f6a174c67d17b50ae6183836283ff0c1c5104183945628d20b7c1ed1579034e0698575246e1322069c0070306034c1748322824b179c34140d3800e19f40698183001202dc19186ef099e1a143ef87e50efa1b0c5068d0f024a186c4fa85f70be2507c6e5412587063efa069caff0306118c0b78007016e))))) (q (q (q (ReplayFast.packedGroup 6 0x16c23a849502c2070c1b680410356470403a819701a2016c0f283bf01ca1b3403640e583b246840e3803506da470403a86f30d5e2e841cc80e507fa160c2c283f31dce1edc8e391bf06c23bea0f2c75b26c61bcc9b38ba104de0ff477391be80272eec8e191c122e21f2c8e2805b1e3a3c7c24684a5095207948558c590025053e0a491c90e961f2c8e28143220216ac07380d1025e123451b91c3177601046a0893e80e705248e4874b0f96472c0cb8143220216ac07380d1034a045c8558f3719c612348e280e7007601cc8e38a370eae470c69083ff1b7101ce0398ce3091a0694073805b018628dc3ab91c3127e4d8c9b3826910e903ae0a491c90e96472c0cb8143220216ac07380d100b6030c78e8f1f0c8e194407590ab00e60bec16782eb058628dc8e18757238a1f2c11b814f22e2050467f81a519c621d49bc414fa396065c0688179029d08de062826917524d9c2469363127d053e0a791c10076472c02d82b5046e05868dd88ad02c108de0398237234a08fc8e7808704fa4db217dc0eb215605248e4874b2396065c0a191010b56039c06883ed2862234475a80c522e212348e287cb02f21d4c15ac7a103cb45c48e0803b00e6472c02d80c3053624fc8e3875b26c64e247929367010e46ec137827d047e46fc8e787d7056903ae3288647029247243a591cb032e050c88085ab01ce034402d80c31e3a3c7c02682fb035606948b8830d1d6a079404c86bb01d630ac23f8f9317760d2a0f2c7cb238a123403a91c1018a013403d81750026079401b836b062a0ef49b1936704de46fc1288236862b030c78e8f1f17761fbc20c833c8027471403a91bb115a1ae479293eb002600449b1872f0f520ef411f87ef17750c360d2917100ea06ac8e080c5009a01ec8e5819701ce0b3c1618d4502560434089836b02ea116c23f81c3237622b40b091c50f962eec35f4161862a01d4186831500ea05841a287070a7d070e8e08237047e09448df836106ba070c58c852d162d0bee026807b0ca2191c3a585ab01ce3c7478f83ed17520bac16182fb091a470408b811306d647143e5917108fe01d45dd83bd26c63c949b391bb04fa46948e747f799fe44fa3f9cf1d1e3e1a723f8c17909f205b48b8474ba2f21d2c81347b9a2e213e40a0913e8f4328dc8e140c381860bc681391c504eb0f448e641e787b24732061c0c31269033e42191708187409c02d80d9215600ec039917901b646fc05c80b51e3a3c7c0a485ab02860fb48e49101176e039c24684a7238a1f2c8e581970f42030c3659353261e09d4067893f077a47048dd91c306d60bc40f38055006d1e868139179029247242d5814322021d5e0738753946e2eea3a5c5ab0286129c3c491008e5714240a043eda2f2409c2d5814307da4402384caad0e551b767408e7f0d391b5632c918088bb07cc0fa845c8d6306b42ab46ad8cea427a33cca0515a203f449b42ed85da226a17dcd4505f517962f2866b8c92179c91b85930832101c30cc071187a4ca419d45b3939e0e5a2d6c5e70cb2025484d86490052164a2c5c753257915ee3b5869c8a7b14f468045618a421dcc3a583c28a7b0c6c63d44c796be2d442638b6916be2d4429e87a124b620f45b3453d96be42b45a844c7898e24ea1fcc8650e960fe43ab81fc87f31fdc0fc410387f228b40818c3487f3246453880fd133d0d3e28483f285370dbc1ff829b0daa022219ec43b070a3dca198c2cf0236457c75a91952246050c82f42f7981a3bca152c34f0d6229b2112c0771449006629b807b0031066e27c855082cf1d2c0fb41558b5a0d9a031c0b724c1017e019802f006a1a44011806302aa185c2b085f500be059c03880ad117a0d3496686e517ca01e4114835725aa4814960823f03360a4429b8a9b0c0a4ce469e84272679066e349862882cf0084019803502cd05560aa87b902aa018c0108033006a066c45e816782ce18042fc83c90a75066e0aa8229066217d432486410b760bdc29d415580421a440198035286e1b7475b821700de08a41fc815500e20314147939902ce4af41fb83310c0217e40b983fd00c210b492e819b1fbe14f2031c035044a018c32486410a760a943dc83310b661c22152c6dd042e08a414786190661089619d8afb006a14ec2b085f50c92190419e93f10d5a05540378601054a16dc2d182ab27ca08945ea433d8d221a4c019802f006a18a48d2806f15d22ccc59c8b2d044a0cf4557815504c64b345f285370d521de22b0c6930dba2e7410b45038a7211d2264c1eb0511122e33c85750ec2217493583a50b6e375c54c4479816e350a23acc3706363332229c0b718ad0a5e14b8b1c88a3002449c440183ea07cc01b43ef860219d418543c1950a2f840428d84866724c4192c31b125d0c8e5878ae085ef18642d08b7085db24840da83251a6902a62c088df02a619e4054423d80ae0144533420d8a4a3984992848b08a6162a054c20d0bc602a43f985250cb608f434287df0f5a0bb41c18bd709110bb62c68f8b03d62b74144940e847b178c292865b09724c942458e4d0c960e0c6ce8a7d23c61002106c7f30b0207e41448322833f06ac5db40a98b02054c3f980a908f24c7c084810b0cb60bdc306883281531fcc0a985250b0219f405484830c96067c144871d03f1067e292848308a21134325810b0cb6) (q (ReplayFast.packedGroup 6 0x10e8e480472202010c8bc80cd02fe032c8e580eb22e2142493891c308ce1cac89f81070ab60fa2075c0eb22f1002e387800a81970f8481380cb00d3471c8e480472202409c01e801300d21b2c987887123861f1c8e240a1a04e214400980c301961fd43cc86cb0da208fc98786f7029e46fc05089710c4a0adc0c78357037e45e2050d1cf10e2471c8e283710141053e11f8057048a51048dd4115880e45e4087d027021e471402391010026034408a86cb0da21bdc0a7817502fe42ac67887b10a122eec8e581450fed053e061843b0026156c2b381c1032e472a08ac0d1008e440401e91c5002609d4035410f808e4404009917101c205dc0c89027007a0344087870f0e1a4d4c98d806b02be02bc5dd410fa04e0344023910122e206440bb801301862bb40e040eb808e44040bb91c901d6409a076c49b2155002e0618875008e4404382815d001646fc74782830a89002e0c880c310ea03b48e791c5032201d4030842d001503b60098285052246fc04491c081d7011c88080d1028e470c93891c509f20f3c1c340cf8322011c88080e1227e409c0688715028e1c148e1815f015f13e4938408981aa17ea041c0df09320f4c3554047808e4712020c0410445011e04491c30106472402380eb0ab6004c1e380af08c2147424180ed021e44fc2498f850f164c3c73381451a4206648e580cf238d043e07580af0a3a0224041848301da0c5c23091c306da47241e3801322f20b4c0a740af808e02bc855810f046e44fa087c083239202248e183c7092611d40418119021e030c02380af215645ec2f480eb1e3a3c7c93b84ae815f020c8e4808923860f1c02380eb0ab6004c057913f092611d425785490a9a05b48bc811522e102be08780eb011210c404191c923860f1c00980af204e471c06584251a1a16740ff410f8106472404491c3078e011c00980c304b242ac08791c707fe056c89f90270cd21fd40ec86cb091e1d448e5881f22f206b43f8415b821e471c061804704b242ac04491c3010647241e380130926056c813410f8186011c12c90ab01064724075855b002602bc89f8493021e1f2c8bc811524a645c208ac7250e9102be04191c90112470c1e380470026409c3fa86cb261e1f1c8e58cf7015d043e0238083239202248e183c701d6156c0098493127e1d7c93f86f9033213948b886e101d21ff2044c0832392011c00991c50f6242ac04491c7204e07940ec4089a38a020c8e49027079e020c81380470f6242ac8e280552392004c3fa86cb0da2399c37b86f90112118408a80e701d244fc8b884930331022604191c9008e03ac2ad80131f0a138c89f848f01ce472c421808922e1030627381108107020c8e180470f6242ac23f805501d6159c8e591790ad2004c4a58d05021e101c8b891b5238e05e427e891c810703ac8bc85672396065c81380d10f964714030855b00260f2c020806b0d961b449a9930f028a1bdc49f913f038a12340cf881923824d9c19c89b0808f020c8e18047215645e40c09171032203ac0ba855b0026409c068829b0381020e02390ab22f206048b88191009a05d40759027238a156c0098f1d1e3e03440e0870f0dee4d4c04191a1217e03041e791bf2392211465740838fde106478e8f1f1862094c3b791bf23761f2c4134047810645c48bc9027008e470c075852101863c7478f82a1239211fc657841707523d6c21e42a180fa032c0ba855b0026030c8e283cf0fea1b3436893890dee07041fd81952396470439a899123761cdc8df4083810603ac2908fc0808f011c0659026808f03ac023913f02ea156c009902722f20f8c14dc29b0e1d011e02391c901d605d42ad801301ce515c8e5902722f2065c0e0870f26a61d5c3fa4047808e409c057d17101d6156c00983d50fea1b4437b80898e9245e2023c089227e039c0ba81a522f247141e3804707fe471c81382a11cee472a023c04700260ad481340898112124c8e2408981d612e43758175015e1d7c04491c4815f05d4075855b00261bdc1f1917881130db41e380470ab6004c1de8d21015e10b48e391cf22f20f8c46d870d047e4e244068089237e0ff41228ed923750ad63fa80cb14d1079624681e4846f039c18840eb81d64adc11b429ba6a63c148e64237846e03ac27b4237a39203ac25d868d239203ac31141ff89ba183c8e741e5891e124c8e58789227d071e8fd89ca829f3bd48e540eb81d6053c8e24161849a29fa0a7c14f2392071c8e186110ece11340b041c7a2f2053c8e484610026106420390ab238e0dc40e39027079e0764169848d0d62472a0ecc3cf02b5071e20391c722f2053c8e483fd08c244fc0e383cf204d071e249837100260b4c69089c123961d7c27c855524fe06a40cc91708387105c64c415b82b61fd20a7c3fd08c211fc8e1902722f221fc0a74161a38a0f1c23a8493091e44fc2a991ca829f0344020801300d61b343798ba12389004e009917881d7030c21d40e58fd207fa039c0e7146d004e81380eb029247243a591cb028644042d580e701a247140399171029e004c088846108fe15048e18bbb00820db40868209009a42ac0bc829b078a471c1fe83f2802706ac0ba80c52396065c07380d1146e470c5dd801302620b3c68582f518d6197433a84f322e21f2c8e5847d031211840ba81ab238203148e2819701a2) (ReplayFast.packedGroup 6 0x177c32c85930c92190c65786888037281c50a8a090f36280a009c0090076004c218895f16f1004e2ef84311e6a00ec003801b00260b0408888cf1fd9004e2ef84311e6a00ec00988cf097a0272009c5df08623cd405680128037006c2ef84311e6a00ec003806b232e0214160919107a235942818d7c810b044446790ee80d710c4003803b0036177c79a806b0286052466b83d707a2021404e851d0ad648bc4a5911c813b04442799124810b0b04088911c80d726bc4f989b713be24a44ba89f707ae0f441ec90570eea1dec3b48471093e271c16089d6803702142ef84311e6a02fc8cc906500d6001c92884370076006c43988b30dca03ba00dc09d00364322042c30b0109006e070801b0286052489380c1249d02fe29d85df0cb236740758431007602fc29d85df0cb2031c07e8ff31d0a044207ed01f01f605dc3528f2b201903ae218803b017e001c07580fb02861a948cf806b1e56031c8b780fd157103ae03580eb21ea00ec0038431022209ec28e856b04e60a1c8c78d4907964652075c431007602fc29d814900d63d6c28e8569022244a2063caa3151e0f9453d406b8a7601aa042c5df08623cd401d8007208a462c90d80bf0286444c0048084817f2a4c4f94085822209ec28e90c10ad616f490889e907fe352201dc0070862177c32c855b01a602dc29d8085047e0e1405f830b208a462c90f819705ae00ec8898c8b022100ee860803b231616e40a188da817f22cc15582d72629021632c85df016e14ec6ce893880ff014c858406b8bbe2c4a016cccb0b29006e54186c7010a1bf2003c0070ab2196421883f7035e01c405f40138cb23a12003c007003610c403f852b00d602dc01688c307ee004c08a87430fc2034c2a68437018e0a3c2b2877706e600244c1809d0ace043c8ba8b7b26ba135407583c1066a47ac3df8af6821f27c466c80eb219901fe1b98007001210c400d806b0a562c3c0ab402d800e006c1b98980802715342ef85750cee316c30680130c51006e21b83730a9a201400484310bbe19642b2810e800f10c41fb85df0cb201fc03d800704ca186493b4007886205141b980070bbe0ac494380ed0c51001e00480b500fe03bc00d802d03ee001c4344145817a156205fc5df24ed01ae0a285ed08620fdc2ef862900f6196405f806b028d02fe05f802f005a177c32c8219120649da0a2c1450cb2177c93b843107ee264403841478aca29120a2c5ed022b177c314410f8af634ac2e341078cd63972082ca471fca0f3c248924881db02fc30a40eb81d6431c1e78fda81d70f341ec8fd681c326dc7ac892881bb19ec9a540cf93662082066c6590c11032e5618efc818707b449d40bb8eca30e2052d0dd0b464342008c0d90021028605b8ed6811717c4473404d87220e241c1852312ee25ac2b8880b011623b48ce804d12ea130c05b93ef08f21f7c97780a1014a0f8482e896f0152244c086832b063e037413b40a59e522e8c4b440a1809a03a40c0810c8117148c766840d0116192c00586048117148c4b5923f22ee13d41ba4089928e0c744ae406b8c324a9a020c04116ed01a6335868e808f14f43d18046809300ac01889a0808f46b490440438f46460a020c5f70be22dba009c0bb050a2aca001c00322f1004620e81211cd5000e178804122e201f402181a5204e000c8e38011008e440400980c300b600f4068806b0d96022c13480c6808700440239101002644fc813803d01a201ac3658145238901060088003238e011c88084fd070e409a008c003238e004421291c48023010c8e480690092473c00891c1032a010c8e491cb0006471c03c80472202030c813803d01a2088c02086cd0da209bc45693890dee46fc4378089035242ac8b8825102ee051c3f791c2811306540239101002605fc3d78089037e08fc8df83571019010602d80408093010c8e4804900d3079c81340498022470413e81950086472400191c700f2011c880902700b600f40688041a5b2088a008c0432392472c00191c7008e440406181af1a5646ec00891c30092119c1b7902700b60f5406880410d961b349a987510de60e541ff90ab00f614dc8e78225085206440c987b88023409c02191c903ce03440239101007a472c0d780c31a56010c8e482230d9a4e2400890ab02fe021c4b680a1239900463668ab50d961c9c0239101007a06bc0618d2b2376000c8e3801300f61fbc3d8853713ce08fc0ba91cf10b609a410e823100220412021c2f12396011c88080130186010c813803d01a201ac36693890ace10ec1fe841901d9010e02180d1204d010e0218013008e44048e180490006471c8e2842506e2159c03486cd00d6409a034cf670006471c061843b07fa066c1f54043a38a000c8e38047220212342538d21014a44fa005cbc30aa1000e00590ab22f2011c880817f0086470c02480030026043c1fe902717760ad2005c00b00d10296940894480d345e4087800280870454001c00323960f84813806901a245e2001c003008642ac005c41308221fca001c00323b6470c02190ab018602640ba9179008e44048e480a522e2038400988b10de2002c0d680ce814b010c85580c3081a02940ba80030131029602190ab0196472c20691c922f20fd42ae80472202004c1b583772386471423383c7091e0292065c40d0a1206a41a780332575))) (q (ReplayFast.packedGroup 6 0x1acc12f404582f212d40c7835f229605d4957835703f244f40c880d9213201143ec826b228634e48a4419181a610fc0bc8ea301a6195c2f58d9c831f0d9c0698f9c82db0ccc09d81791d46034c2838fad14e605b20bfc01d132505e60af8333023605de95788c9158d05c63e0909882db0d048ab415fa13a2b4c18d8b0081a7180c32b80d282bb3d5c21c40d78262006c00e80d682b70c6c674415984ce133c12f415782360eec265915b1d6a447a0a7c4170871051e2638b6c81a7426c59440a187de43fa031c5d915b9018602f8fc6807747fc0ab803b016e07a43c381468077055c069823f0c6247fc28e80a10ae2054c1678061097202dc01d865f27de17c462b91d90fbe1f7403187ad25de161c0d1835903aa46e201dcc65099a198c01d89e10d02499c22587d481a70284069824303d1034e03080a101a62e342668951179e2562069c327129d02862b88631097202dc05089d501a614940548a7d053e4fbc23c87df0fba1eb42c382c918bd034e15180a18ae218c425c80b70a3a02846e3868124ce1f7c3ee87ad0b0e0b2456f40a181a6028432f81e881a710c40a7838d066d0186318815702b212e479f8e610ece0e0c18280e9029e13840f4865f0142245c069839f080201844a7415982ae02dc31884b9089e1d9c9128383029e07a48f1891682af2aa40a7cde9099a11d20a3c9ad000e266209cd131202a04e4875404d95ba02dc7a6403d930e262c4c6814725de1eb432f80b7007a3d340f5804d0a6221ac1448800807b053c298867d001200f20a7c92f0636261201ec92f007a0c6c4c441478cbe02dc771414585fe0cea069c99701a503fe33c80ff020227ea08ac5211cb9043e331867f21861f9a03fcacb15b22b6c17f85c107760cc4563406b8fda01aa034d0030ff61124034807e8093007402441078d22162a082c57d10a5040e31c88670d261a54900816704ae39a40d38691282a07f4083876a81fb256c1b440f7930603da077c0b508d903ae348805f110503866c88b92819f003c9f740c786c62b5a060c8730bce0304034cc7323ce0aac2f386590cd601a418388b9240e106c327864318c6098a060c9a5013902fe38f85ed18e5029691080cf1c8d01065bb80410e8d027615586ec811331e430e40859c5a020e7d583cb1f3501ae8ca918f0796407a032cd2525250186193892e809b163c497403b90022b742b880b7007625cc4bb865f011211e476b85e3055607ac1338289086225848f0804d12c900f605b87868077258401e87e50d8600ea01ec5cf27de25da01dc5cf15ba4a0c4bb401b9c8a0d9a009c44f06f1001e32c85df0c4e001c21885df002600ec8bf80bf0b5e00b401e801b0a3a13b42b5403d91f619c40608fb9265201c200dc5df002602fc01d843124da0bbc035865922fe00b4030803d00360e0c1b98007018e020c032808507a22cc2042cff109323f72032c5a3077602948728fe3027a0192041c47507a23fb47f185a3013901ae32c8431002600ec8bf85df017e00b4030926d25160dcc003808301c2030417780130076177c05f802d000e0dcc218917f25161964030808301c2030401e801b08ea0f4403581c713a2168c816406b802600ec2ef80bf005a001c1b9843122fe4a2c32c806101060384060803d003611d41e8926d00d6168c2cf8085026e403a070c0fb0d2a01c49818779030e08145434061a5160dcc0978061035601c2041c01b000e215c00d8083077601ae009803b0bbe02fc01680c1086249b42d7806b067d020e009803b0bbe02fc016843124da16bc081806b8a423d4c0fb406580d626a44d1899f135626742b9859f174a17542478cea807b006c2ef80bf005a10c401d917f0706004c1b980070cb2156c29d80c1018e1f6c1d5836b01c203ac03086a5007a0194035808324a101961dd89ef13ba26d403283e5010712648b1403d807a11d2030d28b06e604c473e8675034100f603086a5038e27444e9882324a2466483291630772065c01e80d101be0564041819d040e23aa075d28b0a7645fc89391130d0e2dfc07786a501d503be16e813081c300ec21880130a76177c05f802d0182031c3ed928b003645fc1b980070ad61a242908675026204ec070912701d73fe40e340e182060cfc1dd862e803710c401d917f00260dcc003801b018e49048ca905f22461f6c0a1928b00d6071c0708689248e19d4098810481c310c401d917f0036004c2ef80bf005a14ec9209195018e448c82f81430fb60eac06880072492065c2138079242a19643438b7f0e060b3c16e82d905b6457c91491dd01be09e461440c18862177c32c88fb0d3e19c42768fb916fe0b6c385401b8bbe02fc01680130b5e10c401d917f0cb2214400d88fb0d3e19c42768fb906f21c2c945932905b601c4485401b802600ec1b980070862031c3ed80c1251603842b584370a42107c081801b02e229da00dc925067e15cc00d40e18bbe18043e740c78076001c21885bd17b9030600983730bbe180405f8431007645fc00386590fb644747f5912121da443c1bc928b24da030409890d9027a071c2488caf223d030687680d10bbe196433a82ef0caa440c16e82d921b220ac88a401b867e249448685ff003502fe00986590c92190c34485df195d02766e18db507ca361a042d00726ca3fda035c9a313560f944ce403b8026) (q (ReplayFast.packedGroup 6 0x1b84043830b231220748c583d92025017604c865b1989015602a88e900c6026403f40558122012c7ab80630cf6113432d80550bc601748d984890d2a236407a802117e231644f6405d80c60264048805d00ff0d4c29d405d8cf6196c46588d880ab0574025c063012219ec226865b00961a4c2f485e311b201540f0805d0afe1fac049405d8122012c34985e30bd2018c226865b00b9015602585e30bd21a4c0318091089a196c02a805d9d5a235421c405580c6012c33d80990bd2178c2e1869b00aa089c273843880ab183c052404b80aa19ec025844d0cb62054259404b80aa01fc18b82cf091a17cc2fc85470096017404f803506d6299c9e5884b02e61c4407186f50d5e07240e581b90be9027e348809f0cf6266a04fd27d101e01c203fc67b089a11fc2594055916a018c048867b089a196c094809f00aa02ec3f583ad006e3c2c62e807e81771a44938813a813f018c04c809f0c920cec29d82e5120a0d4a04fc0df025219ec226865b0176148c3088891013e043205dc0bb043d037e094844d1f4e129c06f81170a0e04ee19d92f100e1045e10185250282062206fc10b0a4a04ac0948063012219ec226865b0d22314450b850b0a8240f408b8f0b04c902ae3708efe813f148c54e40638156018c2f388b501be04a404f859a81bf024405588d9250a037c23d8e5c81bf3efc031c091015623642c883170aee2d3c06f8e5716e604ec0318400827719ec07b846a81bf024405588d914ca4a1423e8e5c81570cec05580df00e20b7c45e82290b661d0c30340df8cd61a441fb40ab8276139c335869101320244246859d07ee0cec1678071015a0b8416f80ab0a8e17d4114826d01be4bf49ce859902e61b947bb81cf00dd037e19d807105be17d405680ab045209b4170854700f21a44167854301be16cc69e939f084e0f74302413b8d2a192433586910122113432d848322fe04c657a833a80ff01fc08640f58afe077405dc01f0a010266274867b0d11024e18b84388123024c04886511da1024e04c809301220b14161844d09d204c47d48e528133024c04c80910c9a0c5c06b4099858602ec0f581fd026212e40a6844d01760b0c0fe909701220c5c04c40bb81220c5c161844d0176122410f85e3087102ee04883170dc2026660d80990176034c18540bb958a021c8f3843881331a6c04883170586193433d844d0cb629845f88c588127024416282c30ca2113429185e91092024c4768037021a0e0457c83f101e9024609d82c3058a024403d80370c9a027c40d80bb073610e4156871d0131035e38e8438817704ec16182c5012201ec01b839b0c9a027c226865b09ce14742428385011a10f2048c13b058a113404884e7124e3d5c48a88dd0219024606b82c3058a024405d84388123055c1618091027607f205dc44d0a4617a405d90d50fd2299a06bc65b0c9a11ec09d84e908fe063416180d702961a720abc2c50c9a214404f414d801e1e9474388fe82970b0c7a440d794ce17a406b413b8586024c02a805700a208f4098869b09d2063406b4093889a17a4049820f00a6299a098c44d17fa1a6c292823d1ca61aec10f40f5858a078c72a92ba81af1b842eb40d3855610e2068c07f08d604a433d82c505fa3834433865b08b203441d080cd17e207ea068c1a900562a0407a8215086a169c352803d864a00f205cc8cf21d102d603f8033003a00ac01886590b220dfa043c1b3036d01fe094867b04e61cb2036c3631fb1018e05a843a808b495c497403f82223b1c3e488650cd6426a00dc15f066600fc022801b0666057c24692af00da02e403f8eb50412034404383f306522b1c031916081a3180c474407f80da011400d815f091a4abc068917d11ea01fa068c13b066502e600d8938810f006c10486a1008901b600d89ff13f5011600d833302be4abc022806d13fa27ec5058a051d162852036c04502be0ccc423801b01fe0444194833315ae06d487840458666006c07f811102be1234957804517fe021c56389fb0236128486d852b026201b409940878036294a03fc15f091a4abc09880d708d101b6234856b003a02e428f8098808b0ccc00d815f09822ffa00dc33302be006c01fc4cb1939006e199815f091a4abc069801b0d3e00fc2928135193a180c5a78f5b05f2083407d804502362bc42d48af2808b40048ad83d100d900fe34f80d30666057c9578045007e2b1c56d8ad10236123464e838b077648c48ad928b026100fe01f85be80db459c75a9128807f057c1998045255e006c34f806d057a00fa036c66d0cde2bc201fc10111821e1439e82cd0e9a0c6c222858102ea18d40e6803f02362b9201fc327020223043c2873d059a1bfc3c0872902960534068803f03e21c6437486d90d9a021c694806c808b1a7c069833302be12349578acf15d62d0459d810102ae327200dc01b01a605b41d48179255e12d40af848d01a60114751869f02ee0ccc1ab871d03f2083489e80fb193a12340ab807f02de2d920b6c01b02f24abc0af848d01a601148ab834111523e9a022c131151205fa00dc0d302be12349578045026a006c2908ef8808b05e40ba84b5255e0d5c89a818f06be452c06a804502e244f40c8900102da09540f7914882e30d5c95784b502f20d7c8a5823f02ea4b2c8a1900102da09b412e8170832342648a581eb0fb2) (ReplayFast.packedGroup 6 0x10c43980530bce07d40368049005600bc03d889501a61dfc06e82e68093014c02185e710e601b4004804880db19cc84e868b05de129c18082fd28423902024c8730bce0bbc003806f0cf6014c021852b0cb20374196880f08ba012425c809f00761f9c3aa855f00d901be0298090801721c400540438bce19440168ed10ca621cc003804300fa00ac0178081017a04fc1638555009637541d540438bce19440168053000e1964021806f010e0c041858d45171e1ab2043c6470d16001c27a80d080df1944323864d0855010e0a080530616001c004806f05ce021c021406f8616012c06b806f0976259a0a0c5e70ca200b476886470c9a014c00391d50d160c046a2839d05b61f8c3e880e0827f02f42ab409f8a7a2d8c5c080870ccd027647c8053813e21cc80182ab0012027402982f2813b179c1558263000e196404e866b101104c6278801a8253056c63041218b26045e321932a821b0c0495b410ba0b618a2083c2a5090d03d61548c04807703d4007803a81eb03d4025800f27de4c2207ac00f27de272434240f39b3a061c900816681d34a2c93682c680cb019447b40e380ca4cf206fc06525bd035e27a804b09ed034e469821881a303cc01e40cf8fd20d42063c455019903062f3866b08bd02ee1c6862a8173195c2ef868b23ce368c32286430b5e481c01692c10f920eac28c8871068502ae276801a814b091412691a2812740c482f85a520dd01fe28c83e680f33dcc46e4075812a349a037c30b0222021c05c406788423cf40c680e9146d019605d809300c900ee01d868480cb019c0328075019e01ba03ac06500ea199432f889e80eb019c426806480cf019c03a87df014a01fa03bc31b15bd01d632c87df0f2601d403c80770636213a04fc007018101de45d88c50bbe001c5828e371156368c41b406780ce027c3ef8065001a1d14055889d121222bc03a80771c0502ae06387df0e8a02ac03a807710f6225c701887c815702ac3ef40c78fbe031c977807700f2390c43c8327112d031e1158876814b4bbc70780a4813f02ec04f8adc81770c6c42c40ab86361d740558329107102ae2d68e131145027e037806500f201dc69f80ce80cb019404f40a5a7c622da04fc7c31102024e18c887c80ff22bc18d888a80df024c462406791420c6c440406580ca01fc04f807900ee019c348884b00de02b47ff8106813f019403f809f109e006c25c86570806189c0528803205e2092052c1011c620ca441f409f80ca01fc00d84ed10762212033c40326990196063806700fe027c05580bb014a02ac05d840306520c6c00d8065114e13a44524065803601e4246806509e2226441c81450a0d02ee00d84b900f222142748fe9110d02ae201801b097201d403c80771c021d043cb83830e6202ac56e8e0f112e222c2ee88fd111d02ae03c80751c021e543bd92b3014b0c6c409409f91120c6c455406780ce01fa04cc0ff0665019e033883681270c6c44b407f91260c6c45f40678cae100c6d140638b9a327202ec3470f2101160338c9c8067383402583070a4a0114019818b012a3d5c19d80d6808b01742928033008a196c9a180b080bb1c74022c0330096113402284e70d22190454f807115f20fda022c6410ba500ce292803303020114125802900b9011601981810212042c03e804b089a196c031807f0cee127419d8835058e076c785827f04ca179c6b3804481230b9c7e5407f80fe011618b80450066042437d8439257a23a203fc0450066060402588d10cb611fc014807f095e047c06d812124ed01fe019847f00c601140c0804b11a201f403f9285247607cc39f407f8c1e23442e1813f00fe0d841738a1880ff0cb40ac81eb06d20b9c189406380960c1a022c0330212012c0488301158100ce0228063006601fc048c28b055635c203fcf5700c6201c21c4063889a46cc2928c671eae018c03f8235075901fe025804500c601fc226852518ce023c84b825f1bfa0ae203fcf5701a5018e022852518ce196c2f485ad00c60aac04f4063889a388404a85ad0bd2514410540458096149463382e7061223441ad804480bb23a472e86d680ab513c1334043869a010a029c24f17d9013e61283688097196c226867b0122018c025804f013201fc40d81dc809f012c0f5806301320244226805511b201743de805700a6425c0278e53041e46cc34d809308720aac98a88b2812712e42b68eff001e091c546405d889a196c02a80630cf623cc02540558096113434a8063067601548fe82df23e6122202ac04b089a1a54048806300ba00cc01a86910c921a4c33d85bb036246946e682631eae122420783dd00a9017622686490cb63b8402e84e702610176348867b1f8e3b844078ea100ab04ec4cd404b889a196c0258f5700aa017404988ed09121a543b187a70871024e02e805500963d5c03180990122113432d809304260294055870118e610e2055c7a712ad029602a809304260174048804b1eae018c04c844d0cb6148c2f4820f100e22d401b81290156029416f840f012a01c40688a9481570cec474409380aa0174031809900963d5c226865b0fc6024c291820f0bd21064052c3c3013f255c34e4093875a01443b9843880bb012c7ab844d00ba1a6c2f1814f0911017604c804b089a01748d988ed015501760258f5701320174291852508f6)))) (q (q (ReplayFast.packedGroup 6 0x16e32c865703f2032a023c0470cb2195c2d384be8093196432b85a6808f196400b81f90cae011c7bd8efd016e2b0a023c657060d010602386590cae170c02080470cae183c35e8fc48083011c05b860f1f8a012402080b70c1e3f1432c805b00da377202dc0b70442196c3078fc513ea0a5434c869702a600ec3ef87ad25de2dbc7c58f611c0e0e0c03483e1102e108a024c0470cb602dc3078fc513ea214414a8f470092016c6f58de70cbe324202dc65900b601b64a08dde80b7196c4fa80b702a600ec3ef87e50f5a1b0c7b0806900da016c0448ade80db02dc2e8815300761f7c3d6858903d63e2c1c192ef0bb62fcc1938c7680d3365c2298d9480b71b6c194891e809301242f782f88093196403480491a06054c05b8add064e0b3c7a38281045e3cba024cadd0652016c1db804880b7032455040498cb201a4024844700b501a638b8de280b72b7433080b702a615bc01d87dd0d6e0b2493340499ba617dc6e84047808e012432b80170cb207e43e2830b1586036c31b863f1d7a0bd417340498cae196400b81f9054e011c34c86370c7e196c024805b007a2b0c7048efd06be3b3c17e8143029204ac7328f0d022201cc7ae8f03086a26f202dc017009219640fc800f1e26005c024865b00b626e4568405b801e005c32c80c309b21b1432b865b14023eea024c6570cb207e41838efd158600343d540478502086400f80350cb2195c32d8c9d06a60ebc042404581de10ea021c01b0cae32ba01fc0a106f500ae262810e80471794377811506ce0aec060402181ea0c843c7401584ae0a22009c00d0f49000e0678c248003000c2ef80012006004c00a80c5021601bc174401580261964023869100fd004e00080030bbe05ec0038bd3008e1a440098eab0085000600080070bbe005401080230c8a190c33985930016155c28c8bd2804700549954021a4f64caa00ac0010bbe000c00a817b0cb2006c01086870e16008c0228047035e3f1c021803f0d3a0e9401540478002001c2aa403f8006001c000804524ea177c00d8021004613c41be86870cb2166c2c98f3b007e4a3c04b80f700da3272022c5df0e161964348807f0087001c2ef843b198e1192011c01b0002001c2ef84e91875008600080070bbe1a2c32286430ce649ec2c980b90a2e002a000cc9d0666010c0008021000e0124157843a8003177c02190030e16010c00d8007256e1a1c27880030bbe05ec80180210cb22234023862500f6008c000837917a6195425b80690af204b46ec859a8003010c80185df111a000c02380210c4a1fe400382af256e196403d80230d3a102486f8427008a016c153801b0d0e0d7c27883fd05ee0ecc20d8415022203fc6bb850f00d600047d887b501ee322447f85ff21c501a61bc928b2231011e00180f08087000c01080070562010c0238ea100d2354c66383a500f901ee4bd809280d3008400185df008619d43448047002a0ac473e817b00f6240c32c938100d101ee32c82e5155a0b7c88b8fc70ed9011e02180210006177c02382990539011e02186750006177c0bd80210902011c3e4812f00d308e417e40478086008400386ad0ff6331a021c5df0242010c08b85ae80870084003859106024adc3648cc68043008400d86d28043177c3148007008e0084021841517e21c2c30a4043808e008400185df0c52001c2cd89010b261f24327864305d2038409685230085008600190030042149c41840478bbe000c0bd8629000e011c343806920060084037807b00fb0ccc64e806b1a4606f4051407b81da19641d08407074a13c492f8ea10e860ba430a8d5301661b9a037c003091500860018299004101a62ef80690e160082034c0470bbe18a438486871f72177c3148003002a01a449c406d86661a9453b88e480d30ecc3c6925e8093047403440478bbe029c345402b8d2a25fa010c5df0c52001c6c8401580424b045c7876109a5000e00a86430d12027400180530d160c0400387d300563a8427880150c922d3c04e4043896e13c2016c9a704c50056003865900920054348807f005a19d4344804309e100b600a86910cb201fc02480470bce3b44348802d000e004c731928b075603a422b816a802b01240238ed1000e005420a8528802b179c029801511720d3433580ea802b012400386ad008e01242f385951da200b443980b5002a010a024c0470bce16547688053000e2e3c70686c923a647d402480a711721a24345864d0f3a219c1f9847f0602100454b80f880933b4423d868900a64d6a023c5e711ae16b40168ed110e6001c3e98047171e38346a58b4f0a4a16f42a886050a861e0c2828547026e0e5a023c00700a604342d68043000e1ab2021c5e71da2014c00386590ce642741bc8e6325164adc1808003096e395409d80b2805715dc43985e7080200dc11e859a800721cc02985e70cb2010c01580bd018a06b40d780470a9e3d44038804900da0b9c3d18303042e000c904806f0aea00b416a406f85d214f42d0920a80db19643b680dd0aea0862024c0071c1a19cc84e92b709460c0406692b4808f014c00385e70aa200bc46b88f88057001c0158556805f002404e402b8086001c01585550d22031a015c04310e6014c2f3806d005621cc02985e7005e0b9c1a681230606011a017c04b0bce21cc015859b047a299c20c84d28057) (q (ReplayFast.packedGroup 6 0x13202ac04d02a600ec3ef92ef0f5a003c594806700aa01ac2b88f8b1e9a0e0c0f585db0d0501ae9f0804c80ab019c0a9803b0fbe1df464e8a630cc6015402687e50d864bbc3d6800f16520c6c585886b250629641458c1280cf0ca40264055809a0c6c0a98b2900aa012c5808b0b00ce03ec0a9804d001e00ec3ef8571043601b43ee8663089601d2033c153001e00ec3ef87ad00ce01ac02a83b5161615c40a98b2900962c04221804d02a600ec3ee866300eb0b2435b406b9652054c007803b0fbe013402a83490a4602540c680950a461eb42f480fb043607ac5338035156e019e1c18f8b161501560a9803b0fbe1df464e806d0c66013497787ad001e2ca46728ce70cbe21ac609404d82a600ec3f2800f165217a456e8055009a0aac05f404d82a62b74594800f0bd22b7c51d803b15ba2ca400787df0f5a3e2c1c1804d03d64bbc2b885db08c501560a9803b0fbe1eb402681eb25de2b745948571001e3e2c1c185db11f1013e285806c807b150403640398bc23d2c1b283691ac60a0c21940238716327200cc0190d26008c130943706ae08a419d85f30bea07242d983671a7a181c3dd87388047006401180950071008e34a869314ce48040c4401986761a44011801900e2080c01e86950d2601546e6818c807b1a5412b81030311006634a8691047e0d5c36f835f26520f7c2d9808d012a094c114830f2786181c69e80190c0a42dc30b83f701c6109c056402380a616b421c80038a42000c0298e5d0b5a1bbc03c8023072e273c01e825706d208a407e8607068e184a01ec521024a000a01cc69107ee165a001c039015601d41d48003068217e2001c5210006023404e80888073000c01c808d1e960c1c01e805d06cd00f600182ab04b6255c04240398a420da419d825b00cd000e03a8a0f0ac23dcc0018033025e00e405585a7060e297c01e40398a42283c0c492bd1a4e3d2c0a8804f184a0d9c1718347012e024a001c07506823d2c03a85610a423dcc5078003003613ac0978d27193a0ea42b381130072007c04f823f02ea0d5c05882ff132a01ac0ac836680d701ac1ab897106be143c2da8195045a43143ff881081634614417920f119a4a32001c0750a42027c14483a90ac23dcc01e85a7137a1ffc90883df00060d9a018c03114dd029e20b8066814740941209036802b157c30d861f085e09c400a4017802e03ca050c0171acd027e00b83f8813b005c8f84097802e0392049c0171491024600b890a811f005c430408b802e08ea044c0170161021e00b909a810b005c6ce4083802e1d8a040c01709f501fe00b81e080fb005c522407b802e1faa024c0170ca9010616d882c805f010449c867d00f600bc024801080f7004433e8c9d074202dc18389e880cf005c34e4041808200bc008867d00ce0126024843880cf327405b806700f62b7449784e101162b8a03dc067016e1c4c332831b0d020c9c3f286c31635019e01788e080830474008402f802200bc33e8450805f004433e802e80230b9c0068011108201ea009c01700ce3672008c013001a2db4008800d0cfa01041838d69067601f4019871d028d01f633e8c9d075213dc906818300fa10e2020c0170cfa0c1c19d909a802b157c2b18041032e037a008c013016e01fc03a8521010203ec6938c01002a023c1b48367065a0cbc25c80110d6a10f2040c013016e01fc9f787df0e7601d403d800d063632342648fbc80eb005c29085e900ea426c04a8af90c4e2a7490081fd14cd01fe03d800d118d01f600b85e31746368c036407b801a2b62039c001087101b60368ad480df171464e406d86362c0a034c0d501bd016e1c78c9c80b3173c64e40498bce05a2020c1bb0ac5005e0248017008210c402d401780b201a400b8dfe80d3016425c8c9d023201a4431404980920162034c0590972010432c86370cae196c31e83a9086248aa02cc05900d2389202cc05900b7327432c865b0752016c03640698cb6016e02d865700d1016602d86570cb601647d280698ace13da02cc0410862196c64e83d100b23eea02dc0410cb218dc32b865b0c7a016c64e8069095a01b41d4843102fa3e941e8873280db125c1ea83cf1f2101a632d865900d2195c51c804080d3016c0378c9c80b718dc31e806900da3894258805a80db195c32d84f303a201a632b865b002e389427b80410cb2196c2188c9d075201a47164017802e384432b865b0d2e0b2c6fd80e725f63b1c6fb82671c12093426b8c9c80b7195c32d84bc8093195c32d84ba808f0f4464e4041809201040238e2d1e26016c7dd4047993a010425c8e2d1e2601bc00b8f5f0cb2196c1d48419008e0ff40b08e5880b7327400b86590cae196c34b83d5079e3e447aa83a90832099c728824d09ad0106020806d1939010602b80170cb2196c34b81f9103634ec1d8841900a9005e02086590cae38b42d380b7002e07e45618e088083327402086570cb6016c7d583cf157d016e32d8c9d0082195c1ec83d100b501be034808280db0214034c06903a6387a034c3c91c5d016e2798fa4808f1a6434b8e2d1dde3eec0a1813d0dba01cc7544041808e010431d86370b6d011e023865700b60b940348eef1d5200f409e8e2c80d3011c02d82e50cb2195c007803d0092005c0fc8ac31d9e3a2409e8e0880b7011c32c86571ef6003c02d80170b4d) (ReplayFast.packedGroup 6 0x2445c80178a76005c00c8601012a17e43f78028802f002c088800d801602642a1400b8012400c00585230049002e0048017001602ac801800d001202ac01291770882047c1ed4025801202ac5f88bd3198e3d3a006c05910ce017c0cd898f0ef1002e00480ab0a4a400c012800b0df62f4c000807722ee07e403093f10e45002e005800d0a7617e404a8600801b002428390030a4a02ac006843917e201f47a7400d8012005c05585570a4a102c20e800d03121b8c03c40258012149419d9003015600948bb807d17e22f4c5be40258012400c05586fb004d002e0048525004a22e4005853a804b0024055814f0012400c3498525015645dc0224015801201cc1d4400d801a0052010c4c10d4e080200fc39307ca415c3b89334803b018c034806c80230f9400840179c1a00847068033005500460118b231c2e415a003c5e30085001600280110131001607d85211a4e3d2c0018187000a036402a80070d264f3c35492bd00e2007404d84330506005c902400781f6001469380d9010a107421e40058a4203ec0c380031a4e3304002801d000e01f49818070800f148407d8d27000610c43f78f7f086e001c0c38f4b00220d9c02e8dfd11a20d041998829272604e40a180a2802302ac004400b8022002433890ff001600044b1400b8012004433890ff10a2007c005803d006a00c447d868908fe041402081fd139a00dc3f7803b004a00bc0b28ae680770eb4014807a806f3b0474f8cc68063004400480350016007c33890ff0a4a2144025803b020a00dc0848e9f006100ee008801f007a00d442880090ce243fc02588711a8a400c00587ef03f20acc778804901161c84706803b030a011c6718829052e022417c40358016007c292801110a200d424e872100621064168404792aa02244a94035801200f400886710b6216dc1478035042d00ee7e780470075012e1cd8438806b00d403f81df03ae3b849fc9204807b474c004400b8012004433890ff007a012c239847b09d2002a025c0090d3e004201ec051007a012c43887788097014c004801f002219c402581c320060eb449e807a80970024008867121fe012c02740518012007c008867110a2219c02840538012007c008867110a20e5c029805180a2006c801847308f624f404080a71501014e01e80af00a6015c023919109fa45aa02bd00909fa4062029d01d008e464a028c8670012004433890ff009610e40a78c98809f1e7c04482ec80970024008867121fe1a2461391d308f621c4025807509a20052025c009002219c487f88510096219c027821117a5013e7f3802f1501012e0048011184e19c487f819b0d1221c447d847f23a6007c3bc804b17a60c04428804101060244093874e809700240088c270ce243fc0cd88710ef223ec00f8851005e0eb4050804100f500be20b916d0869007e00480110ce243fc1d18bd31c1a155c8e98871002a007c80188f9003a00ba00fc009002219c487f83a317a6007470684390d1204bc43888fb17e2014402b801f042e0c0423b85b50b6e1dcc31286210d9e141c025402f80f22efa00ac065009d0046037802f002a0d4c4b1809700a6004204bc45106a500560378321002901be04b806f005e383404f800f02522dd45b083330d822c2204fce0d00022d7c5a88b6d06661b045834097812e0be2037c06f007e027a037c09f000201bc801800f1c75027e04b809f195a01be000806e813f400c58f83191611025e30b802f08720e84119406f95e2003c577403f80de0be2017c02f015600fa017c02f06a601bc00382f8812b0f2464e409387ae3272046c3bb193902262e58c9c80f313e495d406d8a1a01b203ac51100d901ae289806c80d3152c03640678a3601b2032c51700d9018e28a806c80b31a4403640438086002202ac1a702a901364a192a11b91005618c8014807700ec02690af048242d2026c0a50491012e0fc83330fde182c083403ba346429412291aa80130024191402f801214f2015c00908dd008600485d6802b002460b401180122c92007c5c119390036227806c8013003401081630042294c00780110ab619f464e800913b60be4255801100421a143f287e70d861d5418d885516220c9c30d861f0ac6157c29985350bfa0c84034400f82ea0084008867d193a00bc26d800f00761f943f386c30eaa0c6c42a800905f20c9c190801500c90086010867d143a002417c805909de2b8a010c00d15b1004698f801115ae2ca45648003057d004698f831b1652294c0018b04801b1604008931f009a0a24006800f00761f7c3d681eb0b1a0e3464e400d80ea003401d87df0f5a00842e4804d051207ac7a680668043008402a804d1652012c019806b0bc602a403b80631a3e345c68d93ef0fba496c03c8c8b0056346203cc6911a3a01b429c86a280ef006438e406b809a01aa025c04d009601ae03b8cde80970e9c007804d0dc207ac01d87df0f5a3d3402a8b290516337403683a700761f7c3c980551652012c026831b189e311c26f8a2e804301341ab802080ab054c007806b00aa3154199405580aa01d6026802080d701547274067a7c6337202acc9d00761f7c007804d051207ac5f480bb0636288a026c04d27c20134194815300761f7c97785711652003c3d68f4d03d63e2c1c185db193a3e3402a8067149e012c52840678636))) (q (ReplayFast.packedGroup 4 0x2c0098111001e006c278800511f62b6c569808d221d004e004800f0016006c27880030eb10036004800f0016006c0068527002a24bc278801905fe005c09a86d5002600a401187fe8033002419d80391f41005600b8009001a0ecc17c40118032021a006c9390022147c00640118012003c0058130801b00240058111001a325a007c0170012400c004801b002a12940128ad9001e004456d400f80122b7400d84eb15ae009456c800105f20054468800b15a2003c25384a5125e12e42f7857324aa37143e683e10efa01ac7a1941f00460262012c01511a22b74004800b15a2016c007801b002a129c252892f0972286c7c584470f6601b43a680671b9227ea008c93d0199003e0049003002e006c00a84a5001e009c17c893d019a00a2007c00900162b4400a900311a2005c00d84a7094a13ac56b892f097200045718ad900b6003c0268adb13f624f404783b315ba0fd4567806b0a5e004200ac0150012400c01280db07b50096004801b09d600941b384410012400c00b801b09d60ecc5e98bf106a900960048017003613ac08f83b30875008e0058ad100b6008c56c86d5159d0056004892f003613ac56b800b02221a9400a89fb036a02647f0809302710056004801b09d6002c00a8417082a0092014c08915b1009e01f8ada804b) (q (ReplayFast.packedGroup 3 0xc17c83fd001e4f94009893918e6178c155802d0bda0884000871b08090006004801300060be400087a48027002400393e5000a0ccc007810100060be4000801b002e12e45948c73013a17b403383e5003e13fc5af852f16d9001e002800305f20c6c4778017000d00461468066801f002c2df80048007003c00686170006004421c400f943e0012006ca53000b0024005800d00320ea400d8015002e0bfc009800f09e200144978ad315a22b8c563802100c6397431640198012005417f800b00260444007801b09e200144978ad315a22b8c00c8ac70042046c86b8ce3026645f400e4019801a002c14940158012) (ReplayFast.packedGroup 1 0x98f80090006006c00b80050972002c19982f9000200341d98b3b168a04040038b3d064e2ac4008809c8003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39397 : (runProg 6 (evenMask 217) (s39397,get4 s39397 0) p39397).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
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
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4133 := (m.poolC true [19, 28] [2] 0 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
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
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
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
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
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
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h30 h64 h68 h76 h80 h84 h90 h93 h99 h100 h103 h104 h116 h117 h127 h128
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
  have u40 := (R u104 Z2030 104)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have good : Claims4 f s39397 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z3974 u76 76),(R Z6760 u68 68),(R u1 Z4 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z4908 u20 20) u84 84),(R Z7714 u99 99),(R (R Z916 u84 84) u90 90)⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R Z5327 u90 90) u93 93),(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,⟨Z2837,(R Z5964 u68 68),Z2837,Z2837⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4263 u90 90),Z6892,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1161 71),(R Z5017 u117 117),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2180,(R (R (R Z5414 u90 90) u117 117) u127 127),Z2180,Z2180⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z6164 u116 116),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z456,Z4662,(R Z7097 u28 28),Z456⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z5106 u20 20) u84 84) u93 93),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z5579 u93 93),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3441,Z6368,Z3441,Z3441⟩⟩,⟨⟨Z683,(R (R (R Z4814 u76 76) u93 93) u100 100),(R (R Z7437 u80 80) u99 99),Z683⟩,⟨(R Z1706 u99 99),(R (R (R Z5192 u20 20) u84 84) u127 127),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨Z2560,Z5714,Z2560,Z2560⟩,⟨Z3712,Z6570,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4014 u76 76),(R Z6794 u68 68),(R u65 Z23 65)⟩,⟨Z1023,Z4929,(R (R Z7768 u28 28) u116 116),Z1023⟩,⟨Z1969,(R Z5343 u90 90),Z1969,Z1969⟩,⟨(R u104 Z2907 104),(R (R Z6004 u68 68) u99 99),(R u104 Z2907 104),(R u104 Z2907 104)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4371 u93 93),(R Z6942 u80 80),(R u7 Z304 7)⟩,⟨(R Z1207 u20 20),(R Z5051 u117 117),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2212,(R Z5446 u100 100),Z2212,Z2212⟩,⟨Z3231,Z6212,Z3231,Z3231⟩⟩,⟨⟨Z515,(R Z4745 u76 76),(R Z7155 u99 99),Z515⟩,⟨(R u62 (R u30 Z1513 30) 62),(R (R (R Z5123 u20 20) u84 84) u117 117),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨(R u126 Z2390 126),Z5610,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3503,Z6416,Z3503,Z3503⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4840 u76 76) u100 100),(R Z7491 u28 28),(R u7 Z723 7)⟩,⟨Z1755,Z5209,Z1755,Z1755⟩,⟨Z2620,Z5771,Z2620,Z2620⟩,⟨Z3758,Z6628,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4092,(R (R (R Z6841 u28 28) u68 68) u99 99),(R u1 Z39 1)⟩,⟨Z1077,(R (R Z4951 u90 90) u127 127),(R (R Z7821 u99 99) u116 116),Z1077⟩,⟨(R u104 (R (R Z2081 u100 100) u103 103) 104),(R (R Z5361 u90 90) u100 100),(R u104 (R (R Z2081 u100 100) u103 103) 104),(R u104 (R (R Z2081 u100 100) u103 103) 104)⟩,⟨(R u121 Z2954 121),Z6048,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4416 u93 93),(R (R Z6999 u28 28) u116 116),(R u71 Z327 71)⟩,⟨(R u57 Z1248 57),(R (R Z5070 u20 20) u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2246,(R (R Z5517 u93 93) u117 117),Z2246,Z2246⟩,⟨Z3333,(R Z6266 u99 99),Z3333,Z3333⟩⟩,⟨⟨Z555,(R (R (R Z4765 u20 20) u76 76) u84 84),(R Z7220 u99 99),Z555⟩,⟨Z1577,(R (R Z5143 u20 20) u84 84),Z1577,Z1577⟩,⟨Z2423,(R (R Z5649 u117 117) u127 127),Z2423,Z2423⟩,⟨Z3575,Z6472,Z3575,Z3575⟩⟩,⟨⟨Z780,(R Z4863 u76 76),(R Z7588 u28 28),Z780⟩,⟨Z1789,Z5239,Z1789,Z1789⟩,⟨Z2669,(R Z5801 u127 127),Z2669,Z2669⟩,⟨Z3806,(R Z6704 u116 116),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4154 u20 20) u84 84),(R (R Z6868 u68 68) u99 99),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1124 u94 94),Z4980,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2136,(R Z5385 u90 90),Z2136,Z2136⟩,⟨(R u57 Z3020 57),Z6108,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u1 Z392 1),Z4590,Z7064,(R u1 Z392 1)⟩,⟨Z1373,(R (R (R Z5086 u20 20) u84 84) u90 90),Z1373,Z1373⟩,⟨Z2262,(R (R Z5541 u93 93) u127 127),Z2262,Z2262⟩,⟨Z3382,(R Z6320 u80 80),Z3382,Z3382⟩⟩,⟨⟨Z623,(R (R (R Z4787 u76 76) u90 90) u100 100),Z7279,Z623⟩,⟨(R (R Z1653 u80 80) u94 94),(R (R Z5173 u20 20) u84 84),(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨(R (R Z2477 u46 46) u64 64),(R (R Z5679 u100 100) u127 127),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3649,(R Z6528 u116 116),Z3649,Z3649⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4882 u76 76) u127 127),Z7622,(R u65 Z851 65)⟩,⟨Z1871,(R Z5276 u127 127),Z1871,Z1871⟩,⟨(R u126 Z2812 126),(R Z5856 u127 127),(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨Z3860,(R (R Z6733 u68 68) u80 80),Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R (R Z3979 u20 20) u76 76) u84 84),(R (R Z6764 u68 68) u80 80),(R u1 Z11 1)⟩,⟨(R Z938 u20 20),(R (R Z4913 u20 20) u84 84),(R (R Z7739 u28 28) u116 116),(R Z938 u20 20)⟩,⟨(R u104 Z1952 104),(R (R Z5331 u90 90) u93 93),(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨Z2848,(R Z5974 u68 68),Z2848,Z2848⟩⟩,⟨⟨Z269,(R Z4283 u90 90),Z6897,Z269⟩,⟨(R u71 Z1169 71),Z5022,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2187,(R (R Z5419 u93 93) u100 100),Z2187,Z2187⟩,⟨(R (R Z3118 u116 116) u128 128),Z6178,(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨Z473,(R Z4691 u127 127),(R Z7116 u116 116),Z473⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R (R Z5110 u20 20) u84 84) u93 93),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2336,(R (R Z5586 u93 93) u127 127),Z2336,Z2336⟩,⟨Z3447,(R Z6376 u99 99),Z3447,Z3447⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R (R Z4823 u76 76) u93 93),(R (R Z7449 u28 28) u80 80),(R (R Z702 u80 80) u94 94)⟩,⟨Z1715,(R (R Z5196 u90 90) u100 100),Z1715,Z1715⟩,⟨(R (R Z2582 u54 54) u58 58),Z5723,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3719,Z6588,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4024 u76 76),(R Z6810 u68 68),(R u65 Z27 65)⟩,⟨Z1038,(R (R Z4938 u90 90) u93 93),(R (R Z7780 u99 99) u116 116),Z1038⟩,⟨(R u7 Z1993 7),(R Z5347 u90 90),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R Z2926 u116 116) u128 128),(R Z6018 u68 68),(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4390 u93 93),(R Z6957 u116 116),(R u7 Z309 7)⟩,⟨Z1222,(R (R (R Z5057 u20 20) u84 84) u90 90),Z1222,Z1222⟩,⟨Z2225,(R Z5487 u127 127),Z2225,Z2225⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z6226 u116 116),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z535,(R Z4749 u76 76),(R Z7168 u116 116),Z535⟩,⟨(R u62 (R u30 Z1519 30) 62),(R (R (R Z5127 u20 20) u84 84) u100 100),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨Z2396,(R Z5628 u117 117),Z2396,Z2396⟩,⟨Z3519,Z6428,Z3519,Z3519⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4844 u76 76) u100 100),Z7514,(R u71 Z746 71)⟩,⟨(R Z1759 u100 100),(R Z5226 u93 93),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2634,Z5780,Z2634,Z2634⟩,⟨Z3763,(R Z6644 u99 99),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4122 u20 20) u84 84),(R (R Z6849 u68 68) u99 99),(R u1 Z44 1)⟩,⟨Z1082,(R Z4966 u93 93),(R (R Z7830 u99 99) u116 116),Z1082⟩,⟨(R u57 Z2093 57),(R Z5366 u90 90),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z2958 121),(R Z6062 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z334,(R Z4422 u100 100),(R Z7025 u116 116),Z334⟩,⟨(R u30 Z1293 30),(R (R (R (R Z5074 u20 20) u84 84) u90 90) u93 93),(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨Z2250,(R (R Z5521 u93 93) u100 100),Z2250,Z2250⟩,⟨Z3341,Z6284,Z3341,Z3341⟩⟩,⟨⟨Z564,(R (R Z4770 u76 76) u93 93),Z7234,Z564⟩,⟨Z1585,(R (R Z5151 u20 20) u84 84),Z1585,Z1585⟩,⟨Z2428,(R Z5661 u100 100),Z2428,Z2428⟩,⟨Z3609,(R Z6488 u116 116),Z3609,Z3609⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4867 u76 76) u127 127),(R Z7593 u28 28),(R u1 Z814 1)⟩,⟨Z1821,(R Z5243 u117 117),Z1821,Z1821⟩,⟨Z2677,Z5821,Z2677,Z2677⟩,⟨Z3825,(R Z6713 u68 68),Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4184 u20 20) u84 84),(R (R Z6879 u68 68) u116 116),(R Z162 u20 20)⟩,⟨Z1129,(R Z4987 u117 117),Z1129,Z1129⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z5392 u90 90),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u57 Z3030 57),Z6120,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u65 Z418 65),Z4602,(R (R Z7072 u28 28) u80 80),(R u65 Z418 65)⟩,⟨Z1378,(R (R (R Z5090 u20 20) u84 84) u100 100),Z1378,Z1378⟩,⟨Z2271,(R Z5554 u93 93),Z2271,Z2271⟩,⟨Z3388,(R Z6336 u80 80),Z3388,Z3388⟩⟩,⟨⟨Z632,(R (R Z4791 u76 76) u90 90),(R Z7290 u116 116),Z632⟩,⟨(R (R (R Z1658 u80 80) u94 94) u128 128),(R (R Z5180 u20 20) u84 84),(R (R (R Z1658 u80 80) u94 94) u128 128),(R (R (R Z1658 u80 80) u94 94) u128 128)⟩,⟨(R u104 Z2491 104),(R Z5687 u100 100),(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨Z3661,(R Z6538 u28 28),Z3661,Z3661⟩⟩,⟨⟨Z859,(R Z4887 u76 76),(R Z7636 u99 99),Z859⟩,⟨Z1888,Z5287,Z1888,Z1888⟩,⟨(R u126 Z2818 126),(R Z5864 u117 117),(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3864,(R Z6740 u68 68),Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z3994 u76 76) u93 93),(R (R Z6782 u68 68) u80 80),(R u1 Z15 1)⟩,⟨Z943,(R (R (R Z4917 u20 20) u84 84) u117 117),(R (R Z7746 u28 28) u116 116),Z943⟩,⟨Z1959,(R (R Z5335 u90 90) u93 93),Z1959,Z1959⟩,⟨(R (R Z2874 u103 103) u117 117),(R Z5986 u68 68),(R (R Z2874 u103 103) u117 117),(R (R Z2874 u103 103) u117 117)⟩⟩,⟨⟨Z291,(R Z4306 u90 90),Z6903,Z291⟩,⟨(R u71 Z1175 71),(R Z5035 u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2196,(R (R Z5427 u93 93) u117 117),Z2196,Z2196⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6192,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z4734 u76 76),(R Z7133 u28 28),(R (R Z489 u76 76) u90 90)⟩,⟨(R u30 Z1455 30),(R (R (R (R Z5114 u20 20) u84 84) u93 93) u127 127),(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨Z2346,(R Z5595 u100 100),Z2346,Z2346⟩,⟨Z3472,Z6392,Z3472,Z3472⟩⟩,⟨⟨(R u7 Z707 7),(R Z4830 u76 76),(R (R Z7468 u80 80) u99 99),(R u7 Z707 7)⟩,⟨Z1728,(R Z5201 u90 90),Z1728,Z1728⟩,⟨Z2596,Z5736,Z2596,Z2596⟩,⟨Z3733,(R Z6602 u99 99),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4038 u76 76),(R (R Z6816 u68 68) u116 116),(R u65 Z31 65)⟩,⟨Z1047,(R Z4942 u90 90),(R Z7799 u99 99),Z1047⟩,⟨(R u104 Z2070 104),(R (R Z5351 u90 90) u127 127),(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨(R u57 Z2946 57),(R Z6028 u68 68),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4402 u93 93),Z6978,(R u7 Z316 7)⟩,⟨(R Z1229 u84 84),(R (R Z5062 u20 20) u84 84),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2238,(R (R Z5505 u117 117) u127 127),Z2238,Z2238⟩,⟨Z3320,Z6240,Z3320,Z3320⟩⟩,⟨⟨(R Z543 u76 76),(R (R (R (R Z4754 u20 20) u76 76) u84 84) u93 93),(R Z7194 u80 80),(R Z543 u76 76)⟩,⟨Z1555,(R (R (R Z5133 u20 20) u84 84) u100 100),Z1555,Z1555⟩,⟨Z2407,Z5633,Z2407,Z2407⟩,⟨Z3545,Z6446,Z3545,Z3545⟩⟩,⟨⟨(R Z754 u80 80),(R (R (R Z4848 u76 76) u100 100) u127 127),(R (R Z7529 u28 28) u116 116),(R Z754 u80 80)⟩,⟨Z1763,(R Z5230 u93 93),Z1763,Z1763⟩,⟨(R (R Z2660 u99 99) u116 116),(R Z5787 u127 127),(R (R Z2660 u99 99) u116 116),(R (R Z2660 u99 99) u116 116)⟩,⟨Z3780,(R Z6652 u99 99),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z4128 u20 20) u84 84) u90 90),(R Z6859 u68 68),(R u65 Z68 65)⟩,⟨Z1105,(R Z4970 u93 93),(R Z7840 u116 116),Z1105⟩,⟨(R u121 Z2117 121),(R Z5374 u90 90),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2962 121),(R Z6074 u99 99),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4486 u100 100),Z7040,(R u7 Z339 7)⟩,⟨Z1355,(R (R (R Z5078 u20 20) u84 84) u90 90),Z1355,Z1355⟩,⟨Z2254,(R (R Z5525 u93 93) u100 100),Z2254,Z2254⟩,⟨Z3355,(R Z6296 u80 80),Z3355,Z3355⟩⟩,⟨⟨Z603,(R Z4776 u76 76),(R Z7253 u28 28),Z603⟩,⟨(R (R Z1603 u93 93) u127 127),(R (R Z5159 u20 20) u84 84),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R (R Z2448 u103 103) u127 127),(R Z5669 u100 100),(R (R Z2448 u103 103) u127 127),(R (R Z2448 u103 103) u127 127)⟩,⟨Z3620,Z6502,Z3620,Z3620⟩⟩,⟨⟨(R u1 Z825 1),(R Z4871 u76 76),(R Z7605 u99 99),(R u1 Z825 1)⟩,⟨Z1828,(R Z5249 u100 100),Z1828,Z1828⟩,⟨Z2732,(R Z5832 u117 117),Z2732,Z2732⟩,⟨Z3830,(R Z6719 u68 68),Z3830,Z3830⟩⟩⟩,⟨⟨⟨Z194,(R Z4200 u93 93),Z6884,Z194⟩,⟨(R u7 Z1139 7),(R Z4992 u100 100),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z5397 u90 90),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u121 Z3046 121),(R Z6132 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4624,(R Z7078 u80 80),(R u65 Z427 65)⟩,⟨Z1386,(R (R Z5097 u20 20) u84 84),Z1386,Z1386⟩,⟨(R (R Z2290 u76 76) u100 100),(R (R Z5562 u93 93) u117 117),(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨Z3415,(R (R Z6344 u80 80) u116 116),Z3415,Z3415⟩⟩,⟨⟨(R Z650 u93 93),(R (R (R Z4795 u76 76) u90 90) u117 117),(R Z7322 u28 28),(R Z650 u93 93)⟩,⟨(R u1 Z1672 1),(R (R Z5184 u20 20) u84 84),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2512 57),(R (R Z5698 u100 100) u117 117),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3671,(R Z6548 u28 28),Z3671,Z3671⟩⟩,⟨⟨(R Z887 u20 20),(R Z4896 u76 76),Z7654,(R Z887 u20 20)⟩,⟨Z1902,Z5296,Z1902,Z1902⟩,⟨Z2827,(R Z5869 u117 117),Z2827,Z2827⟩,⟨Z3880,(R Z6745 u68 68),Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4003 u76 76) u100 100),(R (R Z6787 u68 68) u80 80),(R u65 Z19 65)⟩,⟨(R Z966 u84 84),(R Z4923 u93 93),(R Z7755 u28 28),(R Z966 u84 84)⟩,⟨(R u104 Z1963 104),(R (R (R Z5339 u90 90) u93 93) u127 127),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨Z2885,(R Z5996 u68 68),Z2885,Z2885⟩⟩,⟨⟨Z295,(R Z4315 u93 93),Z6913,Z295⟩,⟨Z1198,(R Z5041 u127 127),Z1198,Z1198⟩,⟨Z2207,Z5435,Z2207,Z2207⟩,⟨(R u126 Z3205 126),Z6202,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z493,(R (R Z4739 u76 76) u100 100),Z7148,Z493⟩,⟨(R u62 (R u30 Z1504 30) 62),(R (R Z5119 u20 20) u84 84),(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨(R u126 Z2382 126),Z5601,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3491,Z6404,Z3491,Z3491⟩⟩,⟨⟨(R u7 Z716 7),(R Z4836 u76 76),(R (R Z7477 u80 80) u116 116),(R u7 Z716 7)⟩,⟨Z1736,(R Z5205 u90 90),Z1736,Z1736⟩,⟨Z2611,(R Z5752 u127 127),Z2611,Z2611⟩,⟨Z3739,Z6620,Z3739,Z3739⟩⟩⟩,⟨⟨⟨Z35,(R Z4067 u93 93),(R (R Z6822 u68 68) u99 99),Z35⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z4947 u90 90),(R Z7813 u116 116),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u104 (R (R Z2077 u100 100) u103 103) 104),(R (R Z5355 u90 90) u100 100),(R u104 (R (R Z2077 u100 100) u103 103) 104),(R u104 (R (R Z2077 u100 100) u103 103) 104)⟩,⟨(R u121 Z2950 121),Z6040,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4408 u93 93) u117 117),(R Z6990 u116 116),(R u71 Z320 71)⟩,⟨(R Z1233 u84 84),(R (R Z5066 u20 20) u84 84),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2242,(R Z5511 u93 93),Z2242,Z2242⟩,⟨Z3324,(R Z6254 u28 28),Z3324,Z3324⟩⟩,⟨⟨Z548,(R (R (R Z4761 u20 20) u76 76) u84 84),Z7203,Z548⟩,⟨Z1562,(R (R (R (R Z5137 u20 20) u84 84) u100 100) u127 127),Z1562,Z1562⟩,⟨Z2413,(R Z5637 u127 127),Z2413,Z2413⟩,⟨Z3550,(R Z6456 u28 28),Z3550,Z3550⟩⟩,⟨⟨Z775,(R Z4859 u76 76),Z7563,Z775⟩,⟨Z1771,(R (R Z5234 u93 93) u127 127),Z1771,Z1771⟩,⟨(R (R Z2664 u99 99) u116 116),(R Z5795 u127 127),(R (R Z2664 u99 99) u116 116),(R (R Z2664 u99 99) u116 116)⟩,⟨Z3787,Z6672,Z3787,Z3787⟩⟩⟩,⟨⟨⟨Z88,(R (R (R Z4135 u20 20) u84 84) u93 93),(R (R Z6863 u68 68) u99 99),Z88⟩,⟨Z1115,(R Z4976 u93 93),Z1115,Z1115⟩,⟨(R u121 Z2125 121),(R Z5379 u90 90),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6094 u116 116),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z4554,(R Z7046 u99 99),(R u104 (R u71 Z364 71) 104)⟩,⟨Z1368,(R (R (R Z5082 u20 20) u84 84) u90 90),Z1368,Z1368⟩,⟨Z2258,(R (R (R Z5531 u93 93) u100 100) u127 127),Z2258,Z2258⟩,⟨Z3375,(R (R Z6310 u28 28) u80 80),Z3375,Z3375⟩⟩,⟨⟨Z615,(R (R Z4783 u76 76) u127 127),(R Z7270 u116 116),Z615⟩,⟨(R u30 Z1608 30),(R (R (R Z5168 u20 20) u84 84) u117 117),(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨(R (R Z2453 u103 103) u127 127),(R Z5673 u100 100),(R (R Z2453 u103 103) u127 127),(R (R Z2453 u103 103) u127 127)⟩,⟨Z3642,Z6512,Z3642,Z3642⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4875 u76 76) u127 127),(R Z7614 u99 99),(R u65 Z843 65)⟩,⟨Z1838,Z5261,Z1838,Z1838⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z5847 u117 117),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3840,(R Z6727 u68 68),Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4251 u127 127),Z6888,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1146 7),(R Z5000 u100 100),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2171,(R Z5409 u90 90),Z2171,Z2171⟩,⟨(R u121 Z3059 121),(R Z6144 u99 99),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z436,(R Z4646 u127 127),Z7084,Z436⟩,⟨Z1391,(R (R (R Z5102 u20 20) u84 84) u93 93),Z1391,Z1391⟩,⟨Z2295,(R Z5570 u93 93),Z2295,Z2295⟩,⟨Z3427,Z6356,Z3427,Z3427⟩⟩,⟨⟨Z654,(R (R Z4799 u76 76) u93 93),(R (R Z7413 u28 28) u80 80),Z654⟩,⟨(R u65 Z1694 65),(R (R (R Z5188 u20 20) u84 84) u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2542 121),(R (R (R Z5704 u100 100) u117 117) u127 127),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3677,(R Z6560 u28 28),Z3677,Z3677⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z4904 u20 20) u84 84),(R (R Z7695 u28 28) u116 116),(R (R Z912 u84 84) u90 90)⟩,⟨(R Z1922 u117 117),(R (R Z5313 u90 90) u93 93),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨Z2831,(R Z5956 u68 68),Z2831,Z2831⟩,⟨Z3885,(R Z6753 u68 68),Z3885,Z3885⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3975 u76 76),(R Z6761 u68 68),(R u1 Z5 1)⟩,⟨Z917,(R (R Z4910 u20 20) u84 84),(R Z7728 u116 116),Z917⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z5328 u90 90) u93 93) u100 100),(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,⟨Z2839,(R Z5968 u68 68),Z2839,Z2839⟩⟩,⟨⟨Z247,(R (R Z4266 u90 90) u100 100),Z6893,Z247⟩,⟨(R u71 Z1163 71),Z5019,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2183,(R Z5415 u90 90),Z2183,Z2183⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6168,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z459,Z4666,(R Z7100 u99 99),Z459⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R (R Z5107 u20 20) u84 84) u93 93),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R (R Z2319 u46 46) u61 61),(R (R Z5580 u93 93) u127 127),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3443,Z6370,Z3443,Z3443⟩⟩,⟨⟨Z696,(R (R Z4816 u76 76) u93 93),(R (R Z7444 u28 28) u80 80),Z696⟩,⟨Z1712,(R Z5193 u90 90),Z1712,Z1712⟩,⟨Z2570,Z5715,Z2570,Z2570⟩,⟨Z3713,Z6572,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4015 u76 76),(R Z6795 u68 68),(R u65 Z24 65)⟩,⟨Z1027,Z4931,(R Z7769 u99 99),Z1027⟩,⟨Z1975,(R Z5344 u90 90),Z1975,Z1975⟩,⟨Z2908,(R Z6008 u68 68),Z2908,Z2908⟩⟩,⟨⟨(R u7 Z305 7),(R Z4379 u93 93),(R (R Z6944 u80 80) u116 116),(R u7 Z305 7)⟩,⟨Z1210,(R Z5052 u117 117),Z1210,Z1210⟩,⟨Z2216,(R Z5447 u100 100),Z2216,Z2216⟩,⟨(R (R Z3232 u61 61) u64 64),Z6220,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z518,(R Z4746 u76 76),(R (R Z7156 u99 99) u116 116),Z518⟩,⟨(R u62 (R u30 Z1515 30) 62),(R (R Z5124 u20 20) u84 84),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨(R u126 Z2391 126),Z5615,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3505,Z6420,Z3505,Z3505⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4841 u76 76) u100 100),(R Z7505 u99 99),(R u7 Z725 7)⟩,⟨Z1756,(R Z5210 u100 100),Z1756,Z1756⟩,⟨Z2623,Z5772,Z2623,Z2623⟩,⟨Z3759,(R Z6632 u99 99),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4098,(R (R Z6844 u28 28) u68 68),(R u1 Z40 1)⟩,⟨(R u30 Z1078 30),(R Z4952 u93 93),(R Z7822 u99 99),(R u30 Z1078 30)⟩,⟨Z2083,(R (R (R Z5362 u90 90) u100 100) u127 127),Z2083,Z2083⟩,⟨(R u121 Z2955 121),Z6052,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4418 u93 93) u127 127),(R Z7009 u99 99),(R u71 Z328 71)⟩,⟨(R u121 Z1276 121),(R (R Z5071 u20 20) u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2247,(R Z5518 u93 93),Z2247,Z2247⟩,⟨Z3335,(R Z6268 u99 99),Z3335,Z3335⟩⟩,⟨⟨Z557,(R (R (R Z4766 u20 20) u76 76) u84 84),Z7223,Z557⟩,⟨Z1578,(R (R Z5146 u20 20) u84 84),Z1578,Z1578⟩,⟨Z2425,(R Z5651 u127 127),Z2425,Z2425⟩,⟨Z3579,Z6480,Z3579,Z3579⟩⟩,⟨⟨Z782,(R (R Z4864 u76 76) u117 117),(R Z7589 u28 28),Z782⟩,⟨Z1790,Z5240,Z1790,Z1790⟩,⟨Z2671,(R Z5807 u117 117),Z2671,Z2671⟩,⟨Z3808,Z6708,Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4162 u20 20) u84 84),(R Z6870 u68 68),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1126 u94 94),Z4981,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2140,(R Z5388 u90 90),Z2140,Z2140⟩,⟨(R u57 Z3021 57),(R Z6112 u80 80),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4592,Z7067,(R u1 Z398 1)⟩,⟨Z1374,(R (R (R (R Z5087 u20 20) u84 84) u90 90) u127 127),Z1374,Z1374⟩,⟨Z2264,(R Z5544 u93 93),Z2264,Z2264⟩,⟨Z3384,(R (R Z6322 u80 80) u99 99),Z3384,Z3384⟩⟩,⟨⟨Z625,(R (R Z4788 u76 76) u90 90),(R Z7281 u116 116),Z625⟩,⟨(R (R Z1654 u94 94) u128 128),(R (R Z5176 u20 20) u84 84),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R (R (R Z2480 u40 40) u46 46) u64 64),(R Z5680 u100 100),(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R Z2480 u40 40) u46 46) u64 64)⟩,⟨Z3651,Z6532,Z3651,Z3651⟩⟩,⟨⟨(R u65 Z853 65),(R Z4883 u76 76),(R Z7628 u116 116),(R u65 Z853 65)⟩,⟨Z1876,Z5283,Z1876,Z1876⟩,⟨(R u126 Z2813 126),(R Z5857 u117 117),(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z3861,(R Z6735 u68 68),Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z3985 u76 76) u90 90),(R (R Z6772 u68 68) u99 99),(R u1 Z12 1)⟩,⟨(R Z940 u20 20),(R (R Z4914 u20 20) u84 84),(R Z7740 u28 28),(R Z940 u20 20)⟩,⟨(R u104 Z1953 104),(R (R Z5332 u90 90) u93 93),(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨Z2850,(R Z5976 u68 68),Z2850,Z2850⟩⟩,⟨⟨Z270,(R Z4291 u90 90),Z6898,Z270⟩,⟨(R u71 Z1171 71),Z5027,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2188,(R Z5423 u93 93),Z2188,Z2188⟩,⟨(R (R Z3119 u116 116) u128 128),Z6180,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨Z484,(R Z4706 u127 127),Z7124,Z484⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R (R Z5111 u20 20) u84 84) u93 93) u117 117),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2342,(R Z5588 u100 100),Z2342,Z2342⟩,⟨Z3469,Z6380,Z3469,Z3469⟩⟩,⟨⟨(R Z703 u94 94),(R (R Z4824 u76 76) u93 93),(R (R (R Z7451 u28 28) u80 80) u116 116),(R Z703 u94 94)⟩,⟨Z1723,(R Z5198 u90 90),Z1723,Z1723⟩,⟨(R (R Z2585 u54 54) u58 58),Z5729,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3725,Z6592,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4026 u76 76),(R (R Z6811 u68 68) u99 99),(R u65 Z28 65)⟩,⟨Z1041,(R Z4939 u90 90),(R Z7785 u116 116),Z1041⟩,⟨(R u7 Z1995 7),(R (R Z5348 u90 90) u117 117),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2939 57),(R Z6020 u68 68),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z310 7),(R Z4391 u93 93),(R Z6961 u28 28),(R u7 Z310 7)⟩,⟨Z1223,(R (R (R Z5059 u20 20) u84 84) u93 93),Z1223,Z1223⟩,⟨Z2228,(R Z5493 u127 127),Z2228,Z2228⟩,⟨Z3317,(R Z6228 u116 116),Z3317,Z3317⟩⟩,⟨⟨Z538,(R (R Z4750 u76 76) u127 127),(R Z7170 u116 116),Z538⟩,⟨(R u62 (R u30 Z1520 30) 62),(R (R (R Z5128 u20 20) u84 84) u100 100),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨Z2401,Z5629,Z2401,Z2401⟩,⟨Z3521,Z6436,Z3521,Z3521⟩⟩,⟨⟨(R u71 Z748 71),(R (R (R Z4845 u76 76) u100 100) u117 117),(R Z7515 u99 99),(R u71 Z748 71)⟩,⟨(R Z1760 u100 100),(R Z5227 u93 93),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2635,(R Z5782 u127 127),Z2635,Z2635⟩,⟨Z3775,(R (R Z6646 u99 99) u116 116),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4123 u20 20) u84 84),(R Z6852 u68 68),(R u1 Z45 1)⟩,⟨(R u30 Z1087 30),(R (R Z4967 u93 93) u100 100),(R Z7831 u99 99),(R u30 Z1087 30)⟩,⟨(R u57 Z2095 57),(R Z5370 u90 90),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2959 121),(R Z6064 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4467 u127 127),Z7031,(R u7 Z335 7)⟩,⟨(R u30 Z1305 30),(R (R (R Z5075 u20 20) u84 84) u90 90),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2251,(R (R Z5522 u93 93) u100 100),Z2251,Z2251⟩,⟨Z3351,(R Z6288 u116 116),Z3351,Z3351⟩⟩,⟨⟨(R Z569 u28 28),(R (R Z4772 u76 76) u100 100),Z7244,(R Z569 u28 28)⟩,⟨(R Z1600 u93 93),(R (R Z5152 u20 20) u84 84),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2431,(R Z5663 u100 100),Z2431,Z2431⟩,⟨Z3610,Z6492,Z3610,Z3610⟩⟩,⟨⟨(R u1 Z817 1),(R Z4868 u76 76),(R Z7594 u28 28),(R u1 Z817 1)⟩,⟨Z1822,Z5245,Z1822,Z1822⟩,⟨Z2678,(R Z5828 u117 117),Z2678,Z2678⟩,⟨Z3826,(R Z6715 u68 68),Z3826,Z3826⟩⟩⟩,⟨⟨⟨Z163,(R (R (R Z4187 u20 20) u84 84) u127 127),(R Z6880 u68 68),Z163⟩,⟨(R u7 Z1132 7),Z4988,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z2159 u46 46) u58 58),(R (R Z5393 u90 90) u117 117),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u57 Z3031 57),Z6124,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u65 Z421 65),Z4603,(R Z7074 u80 80),(R u65 Z421 65)⟩,⟨Z1379,(R (R Z5091 u20 20) u84 84),Z1379,Z1379⟩,⟨Z2274,(R (R Z5555 u93 93) u117 117),Z2274,Z2274⟩,⟨Z3390,(R Z6338 u80 80),Z3390,Z3390⟩⟩,⟨⟨(R Z646 u93 93),(R (R Z4792 u76 76) u90 90),(R (R Z7300 u80 80) u99 99),(R Z646 u93 93)⟩,⟨Z1659,(R (R Z5181 u20 20) u84 84),Z1659,Z1659⟩,⟨(R (R Z2503 u80 80) u128 128),(R Z5690 u100 100),(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,⟨Z3663,(R (R Z6542 u28 28) u99 99),Z3663,Z3663⟩⟩,⟨⟨Z864,(R (R Z4888 u76 76) u127 127),Z7639,Z864⟩,⟨Z1893,(R Z5288 u117 117),Z1893,Z1893⟩,⟨(R Z2821 u117 117),(R (R Z5865 u117 117) u127 127),(R Z2821 u117 117),(R Z2821 u117 117)⟩,⟨Z3866,(R (R Z6741 u68 68) u99 99),Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z3995 u76 76) u93 93),(R (R (R Z6783 u28 28) u68 68) u80 80),(R u1 Z16 1)⟩,⟨Z958,(R (R Z4918 u20 20) u84 84),(R (R Z7750 u28 28) u99 99),Z958⟩,⟨Z1960,(R (R (R Z5336 u90 90) u93 93) u117 117),Z1960,Z1960⟩,⟨(R (R (R Z2875 u103 103) u117 117) u127 127),(R Z5988 u68 68),(R (R (R Z2875 u103 103) u117 117) u127 127),(R (R (R Z2875 u103 103) u117 117) u127 127)⟩⟩,⟨⟨Z292,(R Z4307 u90 90),Z6905,Z292⟩,⟨Z1177,Z5036,Z1177,Z1177⟩,⟨Z2198,(R Z5429 u93 93),Z2198,Z2198⟩,⟨(R u126 Z3197 126),(R Z6194 u28 28),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R Z4735 u76 76) u90 90),(R (R Z7135 u28 28) u116 116),(R (R Z490 u76 76) u90 90)⟩,⟨Z1458,(R (R (R Z5115 u20 20) u84 84) u100 100),Z1458,Z1458⟩,⟨Z2347,(R Z5596 u100 100),Z2347,Z2347⟩,⟨Z3473,(R Z6394 u116 116),Z3473,Z3473⟩⟩,⟨⟨(R u7 Z710 7),(R Z4832 u76 76),(R (R Z7471 u80 80) u99 99),(R u7 Z710 7)⟩,⟨Z1729,(R Z5202 u90 90),Z1729,Z1729⟩,⟨(R Z2607 u116 116),Z5741,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3735,(R Z6604 u99 99),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4042 u76 76),(R Z6817 u68 68),(R u65 Z32 65)⟩,⟨Z1049,(R Z4944 u90 90),(R Z7800 u99 99),Z1049⟩,⟨(R u104 Z2071 104),(R (R Z5352 u90 90) u100 100),(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R u57 Z2947 57),Z6030,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4403 u93 93),(R Z6980 u116 116),(R u7 Z317 7)⟩,⟨(R Z1230 u84 84),(R (R Z5063 u20 20) u84 84),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨(R Z2239 u99 99),(R Z5508 u127 127),(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨Z3321,Z6244,Z3321,Z3321⟩⟩,⟨⟨(R Z544 u76 76),(R (R (R Z4755 u20 20) u76 76) u84 84),(R (R Z7195 u80 80) u99 99),(R Z544 u76 76)⟩,⟨Z1557,(R (R (R (R Z5134 u20 20) u84 84) u100 100) u117 117),Z1557,Z1557⟩,⟨Z2409,(R Z5634 u117 117),Z2409,Z2409⟩,⟨Z3546,Z6448,Z3546,Z3546⟩⟩,⟨⟨Z770,(R Z4850 u76 76),Z7535,Z770⟩,⟨(R Z1764 u100 100),(R (R Z5231 u93 93) u117 117),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R Z2661 u116 116),Z5790,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3782,Z6660,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4131 u20 20) u84 84),(R Z6860 u68 68),(R u65 Z69 65)⟩,⟨Z1108,(R Z4971 u93 93),(R Z7842 u116 116),Z1108⟩,⟨(R u121 Z2119 121),(R Z5375 u90 90),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2963 121),(R Z6076 u99 99),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4488 u100 100),Z7042,(R u7 Z340 7)⟩,⟨Z1358,(R (R (R Z5079 u20 20) u84 84) u90 90),Z1358,Z1358⟩,⟨Z2255,(R (R (R Z5528 u93 93) u100 100) u117 117),Z2255,Z2255⟩,⟨Z3357,(R Z6300 u80 80),Z3357,Z3357⟩⟩,⟨⟨Z605,(R Z4778 u76 76),(R (R Z7255 u28 28) u116 116),Z605⟩,⟨(R Z1604 u127 127),(R (R Z5160 u20 20) u84 84),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R Z2449 u103 103),(R Z5670 u100 100),(R Z2449 u103 103),(R Z2449 u103 103)⟩,⟨Z3632,Z6504,Z3632,Z3632⟩⟩,⟨⟨(R u1 Z827 1),(R (R Z4872 u76 76) u117 117),Z7609,(R u1 Z827 1)⟩,⟨Z1832,(R Z5251 u100 100),Z1832,Z1832⟩,⟨Z2735,(R (R Z5834 u117 117) u127 127),Z2735,Z2735⟩,⟨Z3833,(R Z6720 u68 68),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4206 u100 100),Z6885,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1141 7),(R Z4993 u100 100),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2164,(R Z5401 u90 90),Z2164,Z2164⟩,⟨(R u121 Z3047 121),Z6136,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4630,(R Z7079 u80 80),(R u65 Z428 65)⟩,⟨Z1388,(R (R (R Z5098 u20 20) u84 84) u117 117),Z1388,Z1388⟩,⟨(R (R Z2292 u76 76) u100 100),(R (R Z5565 u93 93) u127 127),(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨Z3422,(R Z6348 u80 80),Z3422,Z3422⟩⟩,⟨⟨(R Z651 u93 93),(R (R Z4796 u76 76) u90 90),(R Z7370 u99 99),(R Z651 u93 93)⟩,⟨(R u1 Z1674 1),(R (R Z5185 u20 20) u84 84),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u57 Z2518 57),(R Z5699 u100 100),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3672,(R Z6554 u28 28),Z3672,Z3672⟩⟩,⟨⟨Z897,(R (R Z4899 u76 76) u117 117),(R Z7658 u116 116),Z897⟩,⟨(R Z1919 u103 103),Z5304,(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨Z2828,(R (R Z5871 u117 117) u127 127),Z2828,Z2828⟩,⟨Z3881,(R (R Z6746 u68 68) u116 116),Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4004 u76 76) u100 100),(R (R Z6789 u68 68) u80 80),(R u65 Z20 65)⟩,⟨(R Z967 u84 84),Z4924,(R (R Z7757 u28 28) u116 116),(R Z967 u84 84)⟩,⟨(R u104 Z1965 104),(R (R Z5340 u90 90) u100 100),(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R (R (R Z2899 u40 40) u54 54) u64 64),(R Z5998 u68 68),(R (R (R Z2899 u40 40) u54 54) u64 64),(R (R (R Z2899 u40 40) u54 54) u64 64)⟩⟩,⟨⟨Z296,Z4319,(R Z6925 u99 99),Z296⟩,⟨(R Z1203 u20 20),(R Z5047 u117 117),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2208,Z5438,Z2208,Z2208⟩,⟨(R u126 Z3207 126),Z6204,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z503,(R Z4742 u76 76),(R Z7150 u116 116),Z503⟩,⟨(R u62 (R u30 Z1507 30) 62),(R (R Z5120 u20 20) u84 84),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨(R u126 Z2384 126),Z5603,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3498,Z6408,Z3498,Z3498⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4837 u76 76) u127 127),(R Z7483 u80 80),(R u7 Z719 7)⟩,⟨Z1743,(R Z5206 u90 90),Z1743,Z1743⟩,⟨(R Z2612 u116 116),Z5754,(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3754,(R Z6622 u116 116),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4083,(R Z6831 u68 68),(R u1 Z36 1)⟩,⟨(R (R Z1074 u93 93) u117 117),(R (R Z4948 u90 90) u117 117),Z7814,(R (R Z1074 u93 93) u117 117)⟩,⟨(R u104 (R (R Z2078 u100 100) u103 103) 104),(R (R Z5356 u90 90) u100 100),(R u104 (R (R Z2078 u100 100) u103 103) 104),(R u104 (R (R Z2078 u100 100) u103 103) 104)⟩,⟨(R u121 Z2951 121),(R Z6042 u80 80),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4411 u93 93),(R Z6993 u28 28),(R u71 Z321 71)⟩,⟨(R Z1234 u84 84),(R (R Z5067 u20 20) u84 84),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2243,(R Z5513 u93 93),Z2243,Z2243⟩,⟨Z3325,(R Z6256 u28 28),Z3325,Z3325⟩⟩,⟨⟨Z550,(R (R (R Z4762 u20 20) u76 76) u84 84),Z7204,Z550⟩,⟨Z1564,(R (R Z5138 u20 20) u84 84),Z1564,Z1564⟩,⟨Z2415,(R Z5643 u117 117),Z2415,Z2415⟩,⟨Z3564,Z6460,Z3564,Z3564⟩⟩,⟨⟨Z776,(R Z4860 u76 76),(R Z7568 u28 28),Z776⟩,⟨Z1773,(R Z5235 u100 100),Z1773,Z1773⟩,⟨(R Z2665 u99 99),(R Z5798 u117 117),(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3801,(R Z6694 u116 116),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z4136 u20 20) u84 84) u93 93),(R (R Z6865 u68 68) u99 99),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1118,(R Z4977 u93 93),Z1118,Z1118⟩,⟨(R u121 Z2126 121),(R Z5380 u90 90),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6096 u116 116),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),Z4562,Z7049,(R u104 (R u71 Z370 71) 104)⟩,⟨Z1369,(R (R (R Z5083 u20 20) u84 84) u90 90),Z1369,Z1369⟩,⟨Z2259,(R Z5532 u93 93),Z2259,Z2259⟩,⟨Z3376,(R (R Z6312 u28 28) u80 80),Z3376,Z3376⟩⟩,⟨⟨Z618,(R (R Z4784 u76 76) u90 90),(R Z7274 u99 99),Z618⟩,⟨(R u30 Z1609 30),(R (R Z5170 u20 20) u84 84),(R u30 Z1609 30),(R u30 Z1609 30)⟩,⟨Z2454,(R Z5674 u100 100),Z2454,Z2454⟩,⟨Z3644,Z6520,Z3644,Z3644⟩⟩,⟨⟨(R u65 Z845 65),(R Z4876 u76 76),(R Z7615 u99 99),(R u65 Z845 65)⟩,⟨(R Z1839 u40 40),Z5266,(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z5848 u117 117),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3854,(R (R Z6729 u68 68) u116 116),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4255 u90 90),Z6889,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1148 7),Z5010,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2173,(R Z5410 u90 90),Z2173,Z2173⟩,⟨(R u121 Z3060 121),Z6148,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z440,(R Z4648 u127 127),Z7091,Z440⟩,⟨Z1392,(R (R (R (R Z5103 u20 20) u84 84) u93 93) u100 100),Z1392,Z1392⟩,⟨Z2306,(R (R Z5571 u93 93) u127 127),Z2306,Z2306⟩,⟨Z3428,Z6360,Z3428,Z3428⟩⟩,⟨⟨(R u30 Z655 30),(R Z4800 u76 76),(R (R Z7416 u80 80) u99 99),(R u30 Z655 30)⟩,⟨(R u65 Z1695 65),(R (R (R (R Z5189 u20 20) u84 84) u117 117) u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2547 121),(R (R Z5706 u100 100) u127 127),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3707,(R (R Z6562 u28 28) u116 116),Z3707,Z3707⟩⟩,⟨⟨(R Z913 u84 84),(R (R (R Z4905 u20 20) u84 84) u90 90),(R Z7705 u99 99),(R Z913 u84 84)⟩,⟨(R (R Z1923 u103 103) u117 117),(R Z5314 u90 90),(R (R Z1923 u103 103) u117 117),(R (R Z1923 u103 103) u117 117)⟩,⟨Z2833,(R Z5958 u68 68),Z2833,Z2833⟩,⟨(R Z3895 u76 76),(R (R Z6754 u28 28) u68 68),(R Z3895 u76 76),(R Z3895 u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z3976 u76 76),(R (R Z6762 u68 68) u116 116),(R u1 Z6 1)⟩,⟨Z928,(R (R Z4911 u20 20) u84 84),(R (R Z7734 u28 28) u99 99),Z928⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R Z5329 u90 90) u93 93),(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,⟨Z2840,(R (R Z5970 u68 68) u80 80),Z2840,Z2840⟩⟩,⟨⟨Z267,(R Z4275 u90 90),(R Z6894 u99 99),Z267⟩,⟨(R u71 Z1165 71),(R Z5020 u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2185,(R (R Z5417 u90 90) u127 127),Z2185,Z2185⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),Z6172,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z461,(R Z4670 u127 127),Z7107,Z461⟩,⟨(R (R Z1443 u76 76) u90 90),(R (R (R Z5108 u20 20) u84 84) u93 93),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R (R Z2320 u46 46) u61 61),(R (R (R Z5583 u93 93) u117 117) u127 127),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3445,Z6372,Z3445,Z3445⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R (R Z4820 u76 76) u93 93),(R (R Z7445 u28 28) u80 80),(R (R Z699 u80 80) u94 94)⟩,⟨Z1713,(R (R Z5194 u90 90) u93 93),Z1713,Z1713⟩,⟨Z2576,(R Z5716 u127 127),Z2576,Z2576⟩,⟨Z3715,(R Z6576 u99 99),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4019 u76 76),(R Z6798 u68 68),(R u65 Z25 65)⟩,⟨Z1032,Z4934,Z7772,Z1032⟩,⟨(R u7 Z1990 7),(R Z5345 u90 90),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u104 Z2914 104),(R Z6014 u68 68),(R u104 Z2914 104),(R u104 Z2914 104)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4383 u93 93),(R Z6952 u99 99),(R u7 Z306 7)⟩,⟨Z1212,(R (R Z5053 u117 117) u127 127),Z1212,Z1212⟩,⟨Z2219,(R (R Z5453 u100 100) u127 127),Z2219,Z2219⟩,⟨(R (R Z3233 u61 61) u64 64),Z6222,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z519,(R (R Z4747 u76 76) u117 117),Z7159,Z519⟩,⟨(R u62 (R u30 Z1516 30) 62),(R (R Z5125 u20 20) u84 84),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨(R u126 Z2393 126),Z5618,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3506,(R Z6422 u99 99),Z3506,Z3506⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4842 u76 76) u100 100),Z7508,(R u71 Z742 71)⟩,⟨Z1757,(R Z5222 u93 93),Z1757,Z1757⟩,⟨Z2632,Z5777,Z2632,Z2632⟩,⟨Z3760,(R Z6638 u99 99),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4105 u117 117),(R (R (R Z6846 u28 28) u68 68) u116 116),(R u1 Z41 1)⟩,⟨Z1079,Z4958,(R Z7827 u99 99),Z1079⟩,⟨(R u57 Z2086 57),(R Z5363 u90 90),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2956 121),Z6056,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4419 u93 93) u127 127),(R Z7014 u116 116),(R u71 Z330 71)⟩,⟨(R u121 Z1277 121),(R (R (R Z5072 u20 20) u84 84) u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2248,(R Z5519 u93 93),Z2248,Z2248⟩,⟨Z3337,Z6272,Z3337,Z3337⟩⟩,⟨⟨Z559,(R (R (R (R Z4767 u20 20) u76 76) u84 84) u127 127),Z7227,Z559⟩,⟨Z1579,(R (R (R Z5147 u20 20) u84 84) u127 127),Z1579,Z1579⟩,⟨Z2426,(R Z5652 u127 127),Z2426,Z2426⟩,⟨Z3591,Z6484,Z3591,Z3591⟩⟩,⟨⟨Z783,(R Z4865 u76 76),(R (R Z7590 u28 28) u99 99),Z783⟩,⟨Z1791,Z5241,Z1791,Z1791⟩,⟨Z2672,(R Z5810 u127 127),Z2672,Z2672⟩,⟨Z3823,(R Z6710 u116 116),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4170 u20 20) u84 84),(R (R Z6872 u68 68) u116 116),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1127 u94 94),Z4983,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2145,(R (R Z5389 u90 90) u127 127),Z2145,Z2145⟩,⟨(R u57 Z3022 57),Z6114,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u1 Z404 1),Z4594,(R Z7069 u80 80),(R u1 Z404 1)⟩,⟨Z1375,(R (R (R Z5088 u20 20) u84 84) u93 93),Z1375,Z1375⟩,⟨Z2267,(R (R Z5547 u93 93) u117 117),Z2267,Z2267⟩,⟨Z3385,(R (R Z6324 u80 80) u99 99),Z3385,Z3385⟩⟩,⟨⟨Z626,(R (R Z4789 u76 76) u90 90),Z7287,Z626⟩,⟨(R (R (R Z1655 u80 80) u94 94) u128 128),(R (R Z5178 u20 20) u84 84),(R (R (R Z1655 u80 80) u94 94) u128 128),(R (R (R Z1655 u80 80) u94 94) u128 128)⟩,⟨(R u104 Z2482 104),(R Z5685 u100 100),(R u104 Z2482 104),(R u104 Z2482 104)⟩,⟨Z3652,(R Z6534 u28 28),Z3652,Z3652⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4885 u76 76) u117 117),(R Z7630 u116 116),(R u65 Z854 65)⟩,⟨Z1879,Z5285,Z1879,Z1879⟩,⟨(R u126 Z2815 126),(R (R Z5859 u117 117) u127 127),(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3862,(R Z6737 u68 68),Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z3986 u76 76) u90 90),(R (R Z6777 u68 68) u116 116),(R u1 Z13 1)⟩,⟨(R Z941 u20 20),(R (R Z4915 u20 20) u84 84),(R Z7744 u28 28),(R Z941 u20 20)⟩,⟨(R u104 Z1954 104),(R (R Z5333 u90 90) u93 93),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨Z2858,(R Z5980 u68 68),Z2858,Z2858⟩⟩,⟨⟨Z287,(R Z4294 u90 90),(R Z6899 u116 116),Z287⟩,⟨(R u71 Z1172 71),(R Z5032 u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2189,(R Z5425 u93 93),Z2189,Z2189⟩,⟨(R Z3120 u128 128),Z6184,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4707 u127 127),(R Z7126 u116 116),(R (R Z487 u76 76) u90 90)⟩,⟨(R u30 Z1449 30),(R (R (R Z5112 u20 20) u84 84) u93 93),(R u30 Z1449 30),(R u30 Z1449 30)⟩,⟨Z2344,(R Z5589 u100 100),Z2344,Z2344⟩,⟨Z3470,Z6386,Z3470,Z3470⟩⟩,⟨⟨(R (R Z704 u80 80) u94 94),(R (R (R Z4825 u76 76) u93 93) u127 127),(R (R Z7461 u80 80) u99 99),(R (R Z704 u80 80) u94 94)⟩,⟨Z1724,(R Z5199 u90 90),Z1724,Z1724⟩,⟨(R (R Z2586 u54 54) u58 58),Z5730,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3727,(R Z6596 u116 116),Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4030 u76 76),(R Z6812 u68 68),(R u65 Z29 65)⟩,⟨Z1044,(R (R Z4940 u90 90) u100 100),(R Z7792 u116 116),Z1044⟩,⟨(R u7 Z1996 7),(R Z5349 u90 90),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2940 57),(R (R Z6022 u68 68) u116 116),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4392 u93 93),(R Z6964 u99 99),(R u7 Z314 7)⟩,⟨Z1224,(R (R Z5060 u20 20) u84 84),Z1224,Z1224⟩,⟨(R Z2236 u99 99),Z5500,(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨Z3318,Z6232,Z3318,Z3318⟩⟩,⟨⟨(R Z540 u76 76),(R (R (R Z4751 u20 20) u76 76) u84 84),(R Z7191 u80 80),(R Z540 u76 76)⟩,⟨Z1553,(R (R (R Z5130 u20 20) u84 84) u100 100),Z1553,Z1553⟩,⟨Z2402,(R Z5631 u127 127),Z2402,Z2402⟩,⟨Z3522,Z6440,Z3522,Z3522⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4846 u76 76) u100 100),Z7518,(R u71 Z749 71)⟩,⟨(R Z1761 u100 100),(R Z5228 u93 93),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2652,(R Z5783 u117 117),Z2652,Z2652⟩,⟨Z3776,(R (R Z6648 u99 99) u116 116),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4124 u20 20) u84 84),(R (R Z6854 u68 68) u116 116),(R u65 Z66 65)⟩,⟨Z1088,(R Z4968 u93 93),Z7837,Z1088⟩,⟨(R u121 Z2112 121),(R Z5371 u90 90),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2960 121),Z6068,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4474 u100 100),(R Z7032 u116 116),(R u7 Z336 7)⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R (R (R Z5076 u20 20) u84 84) u90 90) u100 100),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2252,(R (R Z5523 u93 93) u100 100),Z2252,Z2252⟩,⟨Z3352,Z6292,Z3352,Z3352⟩⟩,⟨⟨(R Z570 u28 28),(R Z4774 u76 76),(R Z7249 u28 28),(R Z570 u28 28)⟩,⟨(R (R Z1601 u93 93) u127 127),(R (R Z5154 u20 20) u84 84),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨Z2434,(R Z5665 u100 100),Z2434,Z2434⟩,⟨Z3611,(R Z6496 u28 28),Z3611,Z3611⟩⟩,⟨⟨(R u1 Z821 1),(R Z4869 u76 76),(R (R Z7595 u28 28) u116 116),(R u1 Z821 1)⟩,⟨Z1826,(R Z5246 u127 127),Z1826,Z1826⟩,⟨Z2680,Z5829,Z2680,Z2680⟩,⟨Z3827,(R (R Z6716 u68 68) u80 80),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4192 u90 90),(R (R Z6881 u68 68) u116 116),(R Z164 u20 20)⟩,⟨(R u7 Z1135 7),Z4989,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2160 u58 58),(R Z5395 u90 90),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u57 Z3032 57),Z6128,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4610,(R (R Z7075 u80 80) u99 99),(R u65 Z422 65)⟩,⟨Z1381,(R (R Z5094 u20 20) u84 84),Z1381,Z1381⟩,⟨Z2280,(R (R Z5558 u93 93) u127 127),Z2280,Z2280⟩,⟨Z3412,(R Z6340 u80 80),Z3412,Z3412⟩⟩,⟨⟨Z647,(R (R Z4793 u76 76) u90 90),(R Z7303 u80 80),Z647⟩,⟨(R u1 Z1663 1),(R (R (R Z5182 u20 20) u84 84) u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2507,(R Z5691 u100 100),Z2507,Z2507⟩,⟨Z3666,(R (R Z6544 u28 28) u99 99),Z3666,Z3666⟩⟩,⟨⟨Z882,(R Z4892 u76 76),(R Z7641 u116 116),Z882⟩,⟨Z1894,Z5290,Z1894,Z1894⟩,⟨Z2825,Z5866,Z2825,Z2825⟩,⟨Z3868,(R Z6742 u68 68),Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z3998 u76 76),(R (R Z6785 u68 68) u80 80),(R u1 Z17 1)⟩,⟨Z961,(R (R (R Z4920 u20 20) u84 84) u127 127),(R (R (R Z7752 u28 28) u99 99) u116 116),Z961⟩,⟨(R u104 Z1961 104),(R (R Z5337 u90 90) u93 93),(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R (R (R Z2877 u103 103) u117 117) u127 127),(R (R Z5990 u28 28) u68 68),(R (R (R Z2877 u103 103) u117 117) u127 127),(R (R (R Z2877 u103 103) u117 117) u127 127)⟩⟩,⟨⟨Z293,(R Z4308 u90 90),Z6906,Z293⟩,⟨Z1182,Z5039,Z1182,Z1182⟩,⟨Z2200,(R Z5431 u100 100),Z2200,Z2200⟩,⟨(R u126 Z3198 126),(R Z6196 u28 28),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R Z491 u90 90),(R (R Z4737 u76 76) u93 93),(R Z7138 u99 99),(R Z491 u90 90)⟩,⟨Z1461,(R (R Z5116 u20 20) u84 84),Z1461,Z1461⟩,⟨(R u126 Z2377 126),(R (R Z5597 u100 100) u127 127),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3488,Z6398,Z3488,Z3488⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4834 u76 76) u117 117),(R (R (R Z7472 u80 80) u99 99) u116 116),(R u7 Z713 7)⟩,⟨Z1734,(R Z5203 u90 90),Z1734,Z1734⟩,⟨(R Z2608 u116 116),Z5744,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3737,Z6614,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4046 u76 76) u127 127),(R Z6818 u68 68),(R u65 Z33 65)⟩,⟨(R Z1070 u93 93),(R Z4945 u90 90),(R (R Z7801 u99 99) u116 116),(R Z1070 u93 93)⟩,⟨(R u104 Z2072 104),(R (R Z5353 u90 90) u100 100),(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6032,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4406 u93 93) u117 117),(R Z6985 u99 99),(R u71 Z318 71)⟩,⟨(R Z1231 u84 84),(R (R Z5064 u20 20) u84 84),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R Z2240 u99 99),(R (R Z5509 u93 93) u100 100),(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨Z3322,Z6248,Z3322,Z3322⟩⟩,⟨⟨Z545,(R (R (R (R Z4756 u20 20) u76 76) u84 84) u100 100),(R Z7198 u80 80),Z545⟩,⟨Z1558,(R (R (R Z5135 u20 20) u84 84) u100 100),Z1558,Z1558⟩,⟨Z2411,Z5635,Z2411,Z2411⟩,⟨Z3547,Z6452,Z3547,Z3547⟩⟩,⟨⟨Z771,(R Z4854 u76 76),Z7561,Z771⟩,⟨Z1768,(R Z5232 u93 93),Z1768,Z1768⟩,⟨(R (R Z2662 u99 99) u116 116),Z5791,(R (R Z2662 u99 99) u116 116),(R (R Z2662 u99 99) u116 116)⟩,⟨Z3784,Z6664,Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4133 u20 20) u84 84) u93 93),(R (R Z6861 u68 68) u116 116),(R u65 Z70 65)⟩,⟨Z1112,(R Z4972 u93 93),(R Z7849 u116 116),Z1112⟩,⟨(R u121 Z2121 121),(R Z5377 u90 90),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2964 121),Z6080,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4510 u100 100) u127 127),(R Z7043 u28 28),(R u7 Z342 7)⟩,⟨Z1361,(R (R (R Z5080 u20 20) u84 84) u90 90),Z1361,Z1361⟩,⟨Z2256,(R (R Z5529 u93 93) u100 100),Z2256,Z2256⟩,⟨Z3372,(R Z6304 u80 80),Z3372,Z3372⟩⟩,⟨⟨Z606,(R Z4781 u76 76),(R Z7265 u99 99),Z606⟩,⟨(R (R Z1605 u93 93) u127 127),(R (R Z5166 u20 20) u84 84),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R (R Z2451 u103 103) u127 127),(R (R Z5671 u100 100) u127 127),(R (R Z2451 u103 103) u127 127),(R (R Z2451 u103 103) u127 127)⟩,⟨Z3633,(R Z6506 u99 99),Z3633,Z3633⟩⟩,⟨⟨(R u1 Z828 1),(R Z4873 u76 76),(R Z7610 u116 116),(R u1 Z828 1)⟩,⟨Z1833,(R Z5253 u100 100),Z1833,Z1833⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z5836 u127 127),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3835,(R (R Z6721 u28 28) u68 68),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4221,(R Z6886 u80 80),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1143 7),(R Z4994 u100 100),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2166,(R (R Z5402 u90 90) u127 127),Z2166,Z2166⟩,⟨(R u121 Z3048 121),Z6138,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4632,(R (R Z7080 u80 80) u116 116),(R u65 Z430 65)⟩,⟨Z1389,(R (R Z5099 u20 20) u84 84),Z1389,Z1389⟩,⟨(R (R Z2293 u76 76) u100 100),(R Z5567 u93 93),(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,⟨Z3424,Z6350,Z3424,Z3424⟩⟩,⟨⟨Z652,(R (R Z4797 u76 76) u90 90),(R Z7393 u116 116),Z652⟩,⟨(R u1 Z1675 1),(R (R (R Z5186 u20 20) u84 84) u127 127),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u121 Z2535 121),(R (R Z5701 u100 100) u127 127),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3674,(R Z6556 u28 28),Z3674,Z3674⟩⟩,⟨⟨Z909,(R Z4901 u76 76),(R Z7683 u116 116),Z909⟩,⟨(R (R Z1920 u103 103) u117 117),(R Z5306 u127 127),(R (R Z1920 u103 103) u117 117),(R (R Z1920 u103 103) u117 117)⟩,⟨Z2829,(R Z5872 u127 127),Z2829,Z2829⟩,⟨Z3882,(R (R Z6749 u68 68) u80 80),Z3882,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4006 u76 76),(R (R Z6790 u68 68) u80 80),(R u65 Z21 65)⟩,⟨(R Z968 u84 84),(R Z4925 u100 100),(R (R Z7764 u28 28) u116 116),(R Z968 u84 84)⟩,⟨(R u104 Z1966 104),(R Z5341 u90 90),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R (R Z2900 u54 54) u64 64),(R Z6000 u68 68),(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨Z297,Z4347,Z6928,Z297⟩,⟨(R Z1205 u20 20),Z5048,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2209,(R Z5439 u117 117),Z2209,Z2209⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),(R Z6206 u99 99),(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩⟩,⟨⟨Z509,(R Z4743 u76 76),(R Z7152 u99 99),Z509⟩,⟨(R u62 (R u30 Z1509 30) 62),(R (R Z5121 u20 20) u84 84),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨(R u126 Z2386 126),(R Z5604 u117 117),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3500,(R Z6410 u28 28),Z3500,Z3500⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4838 u76 76) u100 100),(R (R Z7484 u80 80) u116 116),(R u7 Z720 7)⟩,⟨Z1744,(R (R Z5207 u90 90) u127 127),Z1744,Z1744⟩,⟨Z2613,Z5759,Z2613,Z2613⟩,⟨Z3756,(R Z6624 u116 116),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4090,(R (R Z6832 u68 68) u99 99),(R u1 Z37 1)⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z4949 u90 90),(R Z7815 u116 116),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u104 (R (R Z2079 u100 100) u103 103) 104),(R (R Z5357 u90 90) u100 100),(R u104 (R (R Z2079 u100 100) u103 103) 104),(R u104 (R (R Z2079 u100 100) u103 103) 104)⟩,⟨(R u121 Z2952 121),(R Z6044 u80 80),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4414 u93 93),(R (R Z6994 u28 28) u99 99),(R u71 Z324 71)⟩,⟨(R u57 Z1239 57),(R (R Z5068 u20 20) u84 84),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2244,(R Z5514 u93 93),Z2244,Z2244⟩,⟨Z3326,Z6260,Z3326,Z3326⟩⟩,⟨⟨Z551,(R (R (R Z4763 u20 20) u76 76) u84 84),Z7211,Z551⟩,⟨Z1566,(R (R Z5141 u20 20) u84 84),Z1566,Z1566⟩,⟨Z2417,Z5644,Z2417,Z2417⟩,⟨Z3570,Z6464,Z3570,Z3570⟩⟩,⟨⟨Z777,(R Z4861 u76 76),Z7572,Z777⟩,⟨Z1787,Z5236,Z1787,Z1787⟩,⟨Z2667,Z5799,Z2667,Z2667⟩,⟨Z3803,(R Z6696 u116 116),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z4142 u20 20) u84 84) u100 100),(R (R Z6866 u68 68) u99 99),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1121,(R (R Z4978 u93 93) u127 127),Z1121,Z1121⟩,⟨(R u121 Z2128 121),(R (R Z5381 u90 90) u127 127),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3018,Z6100,Z3018,Z3018⟩⟩,⟨⟨Z387,Z4570,(R Z7051 u116 116),Z387⟩,⟨Z1370,(R (R (R (R Z5084 u20 20) u84 84) u90 90) u117 117),Z1370,Z1370⟩,⟨Z2260,(R (R Z5538 u93 93) u117 117),Z2260,Z2260⟩,⟨Z3378,(R Z6316 u80 80),Z3378,Z3378⟩⟩,⟨⟨Z620,(R (R (R Z4785 u76 76) u90 90) u93 93),(R Z7275 u99 99),Z620⟩,⟨Z1614,(R (R (R Z5171 u20 20) u84 84) u127 127),Z1614,Z1614⟩,⟨Z2461,(R Z5677 u100 100),Z2461,Z2461⟩,⟨Z3645,Z6524,Z3645,Z3645⟩⟩,⟨⟨(R u65 Z847 65),(R Z4878 u76 76),(R (R Z7616 u99 99) u116 116),(R u65 Z847 65)⟩,⟨(R Z1840 u40 40),Z5270,(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨(R Z2745 u61 61),(R Z5853 u117 117),(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨Z3858,(R Z6731 u68 68),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4259 u90 90) u93 93),Z6890,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1149 7),Z5013,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2175,(R (R Z5411 u90 90) u127 127),Z2175,Z2175⟩,⟨Z3071,Z6160,Z3071,Z3071⟩⟩,⟨⟨Z452,Z4650,(R Z7093 u116 116),Z452⟩,⟨Z1393,(R (R (R Z5104 u20 20) u84 84) u93 93),Z1393,Z1393⟩,⟨Z2310,(R (R Z5576 u93 93) u127 127),Z2310,Z2310⟩,⟨Z3430,(R Z6362 u28 28),Z3430,Z3430⟩⟩,⟨⟨Z657,(R (R Z4812 u76 76) u127 127),(R (R Z7421 u80 80) u116 116),Z657⟩,⟨(R u65 Z1703 65),(R (R Z5190 u20 20) u84 84),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2548 121),(R (R Z5707 u100 100) u127 127),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3708,(R (R Z6564 u28 28) u116 116),Z3708,Z3708⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z4906 u20 20) u84 84),Z7708,(R (R Z914 u84 84) u90 90)⟩,⟨Z1924,(R (R Z5315 u90 90) u100 100),Z1924,Z1924⟩,⟨Z2834,(R Z5960 u68 68),Z2834,Z2834⟩,⟨Z3931,(R Z6756 u68 68),Z3931,Z3931⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z3978 u20 20) u76 76) u84 84),(R Z6763 u68 68),(R u1 Z7 1)⟩,⟨Z930,(R (R Z4912 u20 20) u84 84),(R Z7738 u28 28),Z930⟩,⟨(R u104 Z1951 104),(R (R Z5330 u90 90) u93 93),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨Z2842,(R (R Z5972 u68 68) u80 80),Z2842,Z2842⟩⟩,⟨⟨Z268,(R Z4279 u90 90),Z6895,Z268⟩,⟨(R u71 Z1167 71),Z5021,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2186,(R Z5418 u93 93),Z2186,Z2186⟩,⟨Z3107,(R Z6176 u80 80),Z3107,Z3107⟩⟩,⟨⟨Z462,(R Z4672 u127 127),Z7114,Z462⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z5109 u20 20) u84 84) u93 93),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2332,(R (R Z5585 u93 93) u127 127),Z2332,Z2332⟩,⟨Z3446,(R Z6374 u99 99),Z3446,Z3446⟩⟩,⟨⟨(R (R Z701 u80 80) u94 94),(R (R (R Z4822 u76 76) u93 93) u117 117),(R (R (R Z7446 u28 28) u80 80) u99 99),(R (R Z701 u80 80) u94 94)⟩,⟨Z1714,(R Z5195 u90 90),Z1714,Z1714⟩,⟨(R (R Z2581 u54 54) u58 58),Z5720,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3716,Z6580,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4022 u76 76),(R (R Z6808 u28 28) u68 68),(R u65 Z26 65)⟩,⟨Z1034,(R Z4937 u90 90),(R Z7774 u116 116),Z1034⟩,⟨(R u7 Z1992 7),(R Z5346 u90 90),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u104 Z2920 104),(R Z6016 u68 68),(R u104 Z2920 104),(R u104 Z2920 104)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4387 u93 93),Z6955,(R u7 Z308 7)⟩,⟨Z1217,(R Z5056 u127 127),Z1217,Z1217⟩,⟨Z2222,(R Z5472 u127 127),Z2222,Z2222⟩,⟨(R (R Z3234 u61 61) u64 64),Z6224,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z531,(R Z4748 u76 76),(R Z7161 u116 116),Z531⟩,⟨(R u62 (R u30 Z1518 30) 62),(R (R (R Z5126 u20 20) u84 84) u127 127),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R u126 Z2394 126),Z5623,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3517,(R Z6424 u99 99),Z3517,Z3517⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4843 u76 76) u100 100),(R Z7510 u116 116),(R u71 Z745 71)⟩,⟨Z1758,(R (R Z5223 u93 93) u100 100),Z1758,Z1758⟩,⟨Z2633,(R Z5779 u117 117),Z2633,Z2633⟩,⟨Z3762,(R Z6640 u99 99),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4121 u20 20) u84 84),(R Z6848 u68 68),(R u1 Z42 1)⟩,⟨(R u30 Z1081 30),(R Z4962 u117 117),(R (R Z7828 u99 99) u116 116),(R u30 Z1081 30)⟩,⟨(R u57 Z2089 57),(R Z5364 u90 90),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2957 121),Z6060,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R (R u71 Z333 71) u103 103),(R (R Z4420 u93 93) u127 127),(R (R Z7020 u99 99) u116 116),(R (R u71 Z333 71) u103 103)⟩,⟨(R (R Z1282 u90 90) u93 93),(R (R (R Z5073 u20 20) u84 84) u90 90),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2249,(R (R Z5520 u93 93) u127 127),Z2249,Z2249⟩,⟨Z3339,Z6280,Z3339,Z3339⟩⟩,⟨⟨Z561,(R (R Z4768 u76 76) u90 90),Z7232,Z561⟩,⟨Z1584,(R (R Z5150 u20 20) u84 84),Z1584,Z1584⟩,⟨Z2427,(R Z5654 u100 100),Z2427,Z2427⟩,⟨Z3608,(R Z6486 u116 116),Z3608,Z3608⟩⟩,⟨⟨Z811,(R Z4866 u76 76),(R Z7591 u28 28),Z811⟩,⟨Z1820,Z5242,Z1820,Z1820⟩,⟨Z2674,(R Z5815 u127 127),Z2674,Z2674⟩,⟨Z3824,(R Z6712 u116 116),Z3824,Z3824⟩⟩⟩,⟨⟨⟨Z156,(R (R Z4171 u20 20) u84 84),(R Z6878 u68 68),Z156⟩,⟨(R Z1128 u94 94),Z4985,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2151,(R Z5391 u90 90),Z2151,Z2151⟩,⟨(R u57 Z3029 57),Z6116,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u65 Z415 65),Z4598,(R Z7071 u80 80),(R u65 Z415 65)⟩,⟨Z1376,(R (R Z5089 u20 20) u84 84),Z1376,Z1376⟩,⟨Z2269,(R (R Z5550 u93 93) u127 127),Z2269,Z2269⟩,⟨Z3386,(R Z6328 u80 80),Z3386,Z3386⟩⟩,⟨⟨Z629,(R (R Z4790 u76 76) u90 90),(R Z7288 u116 116),Z629⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z5179 u20 20) u84 84) u117 117),(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨(R u104 Z2485 104),(R (R Z5686 u100 100) u127 127),(R u104 Z2485 104),(R u104 Z2485 104)⟩,⟨Z3656,(R Z6536 u28 28),Z3656,Z3656⟩⟩,⟨⟨(R u65 Z856 65),(R Z4886 u76 76),Z7631,(R u65 Z856 65)⟩,⟨Z1885,Z5286,Z1885,Z1885⟩,⟨(R u126 Z2816 126),(R Z5863 u117 117),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3863,(R (R Z6738 u28 28) u68 68),Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z3990 u76 76),(R (R Z6780 u68 68) u80 80),(R u1 Z14 1)⟩,⟨(R Z942 u20 20),(R (R Z4916 u20 20) u84 84),(R Z7745 u28 28),(R Z942 u20 20)⟩,⟨Z1957,(R (R Z5334 u90 90) u93 93),Z1957,Z1957⟩,⟨(R (R (R Z2872 u103 103) u117 117) u127 127),(R Z5984 u68 68),(R (R (R Z2872 u103 103) u117 117) u127 127),(R (R (R Z2872 u103 103) u117 117) u127 127)⟩⟩,⟨⟨Z290,(R Z4295 u90 90),Z6900,Z290⟩,⟨(R u71 Z1174 71),Z5034,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2194,(R Z5426 u93 93),Z2194,Z2194⟩,⟨(R (R Z3123 u116 116) u128 128),Z6188,(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨(R Z488 u76 76),(R (R (R Z4733 u20 20) u76 76) u84 84),(R (R Z7130 u28 28) u99 99),(R Z488 u76 76)⟩,⟨(R u30 Z1450 30),(R (R (R Z5113 u20 20) u84 84) u93 93),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨Z2345,(R Z5591 u100 100),Z2345,Z2345⟩,⟨Z3471,Z6390,Z3471,Z3471⟩⟩,⟨⟨Z705,(R (R Z4826 u76 76) u100 100),(R (R Z7466 u80 80) u116 116),Z705⟩,⟨Z1726,(R Z5200 u90 90),Z1726,Z1726⟩,⟨Z2592,Z5732,Z2592,Z2592⟩,⟨Z3729,Z6600,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4034 u76 76) u117 117),(R Z6814 u68 68),(R u65 Z30 65)⟩,⟨Z1046,(R Z4941 u90 90),(R Z7797 u99 99),Z1046⟩,⟨(R u7 Z1997 7),(R Z5350 u90 90),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2945 57),(R (R Z6024 u68 68) u116 116),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4399 u93 93),(R Z6975 u99 99),(R u7 Z315 7)⟩,⟨Z1228,(R (R (R Z5061 u20 20) u84 84) u100 100),Z1228,Z1228⟩,⟨(R Z2237 u99 99),(R Z5502 u127 127),(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨Z3319,(R Z6236 u80 80),Z3319,Z3319⟩⟩,⟨⟨(R Z541 u76 76),(R (R (R (R Z4752 u20 20) u76 76) u84 84) u90 90),(R (R Z7192 u28 28) u80 80),(R Z541 u76 76)⟩,⟨Z1554,(R (R (R Z5132 u20 20) u84 84) u100 100),Z1554,Z1554⟩,⟨Z2404,Z5632,Z2404,Z2404⟩,⟨Z3524,(R Z6442 u116 116),Z3524,Z3524⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4847 u76 76) u100 100),(R Z7520 u116 116),(R u71 Z751 71)⟩,⟨(R Z1762 u100 100),(R Z5229 u93 93),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2657,(R (R Z5785 u117 117) u127 127),Z2657,Z2657⟩,⟨Z3778,(R Z6650 u99 99),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4127 u20 20) u84 84) u90 90),(R (R Z6856 u68 68) u99 99),(R u65 Z67 65)⟩,⟨Z1103,(R Z4969 u93 93),(R Z7838 u116 116),Z1103⟩,⟨(R u121 Z2115 121),(R (R Z5372 u90 90) u127 127),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2961 121),Z6072,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4478 u100 100),(R Z7038 u80 80),(R u7 Z337 7)⟩,⟨Z1341,(R (R (R Z5077 u20 20) u84 84) u90 90),Z1341,Z1341⟩,⟨Z2253,(R (R Z5524 u93 93) u100 100),Z2253,Z2253⟩,⟨Z3353,(R Z6294 u80 80),Z3353,Z3353⟩⟩,⟨⟨Z599,(R Z4775 u76 76),(R Z7251 u28 28),Z599⟩,⟨(R (R Z1602 u93 93) u127 127),(R (R Z5155 u20 20) u84 84),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨Z2440,(R (R Z5668 u100 100) u117 117),Z2440,Z2440⟩,⟨Z3613,Z6500,Z3613,Z3613⟩⟩,⟨⟨(R u1 Z823 1),(R Z4870 u76 76),(R Z7596 u28 28),(R u1 Z823 1)⟩,⟨Z1827,(R Z5248 u100 100),Z1827,Z1827⟩,⟨Z2683,(R Z5831 u127 127),Z2683,Z2683⟩,⟨Z3829,(R Z6717 u68 68),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4199 u93 93),(R (R Z6883 u68 68) u116 116),(R Z166 u20 20)⟩,⟨(R u7 Z1137 7),(R Z4990 u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z2161 u46 46) u58 58),(R (R Z5396 u90 90) u127 127),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u57 Z3034 57),(R Z6130 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4614,(R Z7076 u80 80),(R u65 Z424 65)⟩,⟨Z1384,(R (R Z5096 u20 20) u84 84),Z1384,Z1384⟩,⟨(R Z2289 u100 100),(R Z5561 u93 93),(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨Z3413,(R (R Z6342 u80 80) u116 116),Z3413,Z3413⟩⟩,⟨⟨(R Z649 u93 93),(R (R Z4794 u76 76) u90 90),(R (R Z7305 u80 80) u116 116),(R Z649 u93 93)⟩,⟨(R u1 Z1666 1),(R (R (R Z5183 u20 20) u84 84) u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2509 57),(R Z5696 u100 100),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3670,(R Z6546 u28 28),Z3670,Z3670⟩⟩,⟨⟨(R Z885 u20 20),(R (R Z4894 u76 76) u117 117),(R (R Z7650 u28 28) u116 116),(R Z885 u20 20)⟩,⟨Z1897,Z5292,Z1897,Z1897⟩,⟨Z2826,(R Z5868 u127 127),Z2826,Z2826⟩,⟨Z3875,(R Z6744 u68 68),Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4002 u76 76) u100 100),(R (R (R Z6786 u68 68) u80 80) u99 99),(R u1 Z18 1)⟩,⟨(R Z964 u84 84),(R Z4921 u90 90),(R (R Z7753 u28 28) u99 99),(R Z964 u84 84)⟩,⟨(R u104 Z1962 104),(R (R Z5338 u90 90) u93 93),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨Z2878,(R (R Z5992 u28 28) u68 68),Z2878,Z2878⟩⟩,⟨⟨Z294,(R (R Z4311 u90 90) u127 127),(R Z6910 u99 99),Z294⟩,⟨Z1197,Z5040,Z1197,Z1197⟩,⟨Z2202,Z5433,Z2202,Z2202⟩,⟨(R u126 Z3204 126),Z6200,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z4738 u76 76),(R Z7145 u99 99),(R (R Z492 u76 76) u90 90)⟩,⟨(R Z1473 u61 61),(R (R Z5118 u20 20) u84 84),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u126 Z2380 126),Z5599,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3489,Z6400,Z3489,Z3489⟩⟩,⟨⟨(R u7 Z714 7),(R Z4835 u76 76),(R Z7476 u80 80),(R u7 Z714 7)⟩,⟨Z1735,(R (R Z5204 u90 90) u117 117),Z1735,Z1735⟩,⟨(R Z2610 u116 116),(R Z5746 u127 127),(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3738,Z6616,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4059 u90 90),(R Z6821 u68 68),(R u65 Z34 65)⟩,⟨(R Z1072 u117 117),(R Z4946 u90 90),Z7812,(R Z1072 u117 117)⟩,⟨(R u104 Z2076 104),(R (R Z5354 u90 90) u100 100),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u121 Z2949 121),Z6036,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4407 u93 93) u117 117),Z6988,(R u71 Z319 71)⟩,⟨Z1232,(R (R Z5065 u20 20) u84 84),Z1232,Z1232⟩,⟨(R Z2241 u99 99),(R Z5510 u93 93),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3323,Z6252,Z3323,Z3323⟩⟩,⟨⟨Z547,(R (R (R Z4758 u20 20) u76 76) u84 84),(R (R Z7200 u80 80) u116 116),Z547⟩,⟨Z1560,(R (R (R Z5136 u20 20) u84 84) u100 100),Z1560,Z1560⟩,⟨Z2412,Z5636,Z2412,Z2412⟩,⟨Z3548,(R Z6454 u28 28),Z3548,Z3548⟩⟩,⟨⟨Z774,(R Z4857 u76 76),(R Z7562 u116 116),Z774⟩,⟨Z1770,(R Z5233 u93 93),Z1770,Z1770⟩,⟨(R (R Z2663 u99 99) u116 116),(R Z5792 u117 117),(R (R Z2663 u99 99) u116 116),(R (R Z2663 u99 99) u116 116)⟩,⟨Z3786,(R Z6668 u116 116),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z4134 u20 20) u84 84) u93 93),(R Z6862 u68 68),(R u65 Z71 65)⟩,⟨Z1114,(R (R Z4975 u93 93) u117 117),(R Z7852 u116 116),Z1114⟩,⟨(R u121 Z2123 121),(R (R Z5378 u90 90) u117 117),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6092,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z363 71),Z4518,Z7045,(R u71 Z363 71)⟩,⟨(R Z1364 u28 28),(R (R (R Z5081 u20 20) u84 84) u90 90),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2257,(R (R Z5530 u93 93) u100 100),Z2257,Z2257⟩,⟨Z3373,(R Z6308 u80 80),Z3373,Z3373⟩⟩,⟨⟨Z609,(R Z4782 u76 76),Z7268,Z609⟩,⟨Z1606,(R (R Z5167 u20 20) u84 84),Z1606,Z1606⟩,⟨(R (R Z2452 u103 103) u127 127),(R Z5672 u100 100),(R (R Z2452 u103 103) u127 127),(R (R Z2452 u103 103) u127 127)⟩,⟨Z3641,(R Z6508 u99 99),Z3641,Z3641⟩⟩,⟨⟨(R u65 Z840 65),(R Z4874 u76 76),(R Z7612 u99 99),(R u65 Z840 65)⟩,⟨Z1834,(R Z5256 u100 100),Z1834,Z1834⟩,⟨(R (R Z2741 u54 54) u61 61),Z5845,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3837,(R (R Z6724 u68 68) u99 99),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4239 u117 117),Z6887,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1145 7),(R Z4997 u100 100),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2167,(R (R Z5408 u90 90) u117 117),Z2167,Z2167⟩,⟨(R u121 Z3058 121),(R Z6142 u99 99),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4636 u117 117),Z7083,(R u65 Z431 65)⟩,⟨Z1390,(R (R (R Z5101 u20 20) u84 84) u127 127),Z1390,Z1390⟩,⟨(R (R Z2294 u76 76) u100 100),(R (R Z5568 u93 93) u117 117),(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨Z3425,Z6352,Z3425,Z3425⟩⟩,⟨⟨Z653,(R (R (R Z4798 u76 76) u90 90) u127 127),(R (R Z7404 u80 80) u99 99),Z653⟩,⟨(R u65 Z1692 65),(R (R (R Z5187 u20 20) u84 84) u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2541 121),(R (R Z5702 u100 100) u117 117),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3675,(R Z6558 u28 28),Z3675,Z3675⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z4903 u76 76) u127 127),(R Z7693 u28 28),(R (R Z911 u84 84) u90 90)⟩,⟨(R (R Z1921 u103 103) u117 117),(R Z5312 u127 127),(R (R Z1921 u103 103) u117 117),(R (R Z1921 u103 103) u117 117)⟩,⟨Z2830,(R Z5954 u68 68),Z2830,Z2830⟩,⟨Z3883,(R Z6751 u68 68),Z3883,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4010 u76 76),(R (R (R Z6791 u68 68) u80 80) u116 116),(R u65 Z22 65)⟩,⟨Z969,Z4927,(R (R Z7766 u28 28) u116 116),Z969⟩,⟨Z1968,(R Z5342 u90 90),Z1968,Z1968⟩,⟨(R (R (R Z2904 u40 40) u54 54) u64 64),(R (R Z6002 u68 68) u99 99),(R (R (R Z2904 u40 40) u54 54) u64 64),(R (R (R Z2904 u40 40) u54 54) u64 64)⟩⟩,⟨⟨Z298,(R Z4367 u127 127),(R (R Z6939 u80 80) u99 99),Z298⟩,⟨Z1206,(R Z5050 u127 127),Z1206,Z1206⟩,⟨Z2210,Z5441,Z2210,Z2210⟩,⟨Z3230,(R Z6208 u99 99),Z3230,Z3230⟩⟩,⟨⟨Z514,(R Z4744 u76 76),(R Z7154 u99 99),Z514⟩,⟨(R u62 (R u30 Z1510 30) 62),(R (R Z5122 u20 20) u84 84),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨(R u126 Z2388 126),(R Z5607 u127 127),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3501,(R Z6412 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4839 u76 76) u100 100),(R (R Z7486 u80 80) u116 116),(R u7 Z722 7)⟩,⟨Z1746,(R Z5208 u93 93),Z1746,Z1746⟩,⟨Z2619,Z5768,Z2619,Z2619⟩,⟨Z3757,Z6626,Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4091,(R (R Z6840 u28 28) u68 68),(R u1 Z38 1)⟩,⟨Z1076,(R Z4950 u90 90),(R Z7817 u116 116),Z1076⟩,⟨(R u104 (R Z2080 u103 103) 104),(R (R Z5360 u90 90) u100 100),(R u104 (R Z2080 u103 103) 104),(R u104 (R Z2080 u103 103) 104)⟩,⟨(R u121 Z2953 121),Z6046,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4415 u93 93),(R Z6997 u28 28),(R u71 Z325 71)⟩,⟨(R u57 Z1242 57),(R (R (R Z5069 u20 20) u84 84) u117 117),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2245,(R Z5516 u93 93),Z2245,Z2245⟩,⟨Z3328,Z6264,Z3328,Z3328⟩⟩,⟨⟨Z553,(R (R (R (R Z4764 u20 20) u76 76) u84 84) u117 117),(R Z7217 u28 28),Z553⟩,⟨Z1574,(R (R Z5142 u20 20) u84 84),Z1574,Z1574⟩,⟨Z2418,(R Z5647 u117 117),Z2418,Z2418⟩,⟨Z3572,(R Z6468 u99 99),Z3572,Z3572⟩⟩,⟨⟨Z779,(R Z4862 u76 76),(R Z7578 u28 28),Z779⟩,⟨Z1788,Z5238,Z1788,Z1788⟩,⟨Z2668,Z5800,Z2668,Z2668⟩,⟨Z3805,Z6700,Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4147 u20 20) u84 84),(R (R (R Z6867 u68 68) u99 99) u116 116),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1123 u94 94),(R Z4979 u100 100),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2131,(R Z5383 u90 90),Z2131,Z2131⟩,⟨(R u57 Z3019 57),Z6104,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4582,(R Z7061 u99 99),(R u1 Z389 1)⟩,⟨Z1372,(R (R (R Z5085 u20 20) u84 84) u90 90),Z1372,Z1372⟩,⟨Z2261,(R Z5539 u93 93),Z2261,Z2261⟩,⟨Z3380,(R Z6318 u80 80),Z3380,Z3380⟩⟩,⟨⟨Z621,(R (R Z4786 u76 76) u90 90),(R (R Z7276 u99 99) u116 116),Z621⟩,⟨Z1637,(R (R Z5172 u20 20) u84 84),Z1637,Z1637⟩,⟨(R (R (R Z2475 u40 40) u46 46) u64 64),(R Z5678 u100 100),(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R (R Z2475 u40 40) u46 46) u64 64)⟩,⟨Z3647,(R Z6526 u116 116),Z3647,Z3647⟩⟩,⟨⟨(R u65 Z849 65),(R Z4881 u76 76),(R Z7621 u116 116),(R u65 Z849 65)⟩,⟨(R Z1844 u40 40),Z5275,(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R u126 Z2809 126),Z5854,(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z3859,(R Z6732 u68 68),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4260 u90 90) u93 93),(R Z6891 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1158 71),Z5016,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2177,(R (R Z5413 u90 90) u117 117),Z2177,Z2177⟩,⟨(R (R Z3092 u58 58) u64 64),(R Z6162 u116 116),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨Z453,Z4654,Z7095,Z453⟩,⟨Z1427,(R (R (R Z5105 u20 20) u84 84) u93 93),Z1427,Z1427⟩,⟨(R (R Z2316 u46 46) u61 61),(R (R Z5577 u93 93) u117 117),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3439,(R Z6364 u28 28),Z3439,Z3439⟩⟩,⟨⟨Z663,(R (R Z4813 u76 76) u93 93),(R (R Z7427 u80 80) u99 99),Z663⟩,⟨(R u65 Z1704 65),(R (R (R Z5191 u20 20) u84 84) u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2556 u117 117),Z5710,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3710,(R Z6568 u28 28),Z3710,Z3710⟩⟩,⟨⟨(R Z915 u90 90),(R (R (R Z4907 u20 20) u84 84) u93 93),(R Z7710 u116 116),(R Z915 u90 90)⟩,⟨Z1931,(R (R Z5326 u90 90) u127 127),Z1931,Z1931⟩,⟨Z2836,(R Z5962 u68 68),Z2836,Z2836⟩,⟨Z3939,(R (R Z6757 u68 68) u99 99),Z3939,Z3939⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39397 ok39397)
