import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s25646 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 8855256896282189807644) (lf 90117) (lf 90117)) (node (lf 783720904639398026) (lf 1116998268757737524) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 53332287348809) (lf 1026932873683042380) (lf 53332287348809) (lf 53332287348809)) (node (lf 3522857) (lf 999900281473581064) (lf 3522857) (lf 3522857))) (node (node (lf 1663115) (lf 94561490010152) (lf 1663115) (lf 1663115)) (node (lf 4228341787) (lf 136347898544180) (lf 4228341787) (lf 4228341787)) (node (lf 15101305049) (lf 138001058430984) (lf 15101305049) (lf 15101305049)) (node (lf 3506539) (lf 8191093040436098662420) (lf 3506539) (lf 3506539))) (node (node (lf 10256777044239291965446) (lf 1026938369496236072) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1026937276495052932) (lf 116553870278714) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 69826572574823) (lf 138000118136864) (lf 69826572574823) (lf 69826572574823)) (node (lf 3892740107) (lf 12349374500) (lf 3892740107) (lf 3892740107))) (node (node (lf 10671579287) (lf 1116987273641525292) (lf 10671579287) (lf 10671579287)) (node (lf 16175079569) (lf 8412634137495366893632) (lf 16175079569) (lf 16175079569)) (node (lf 16712130777) (lf 1130534361105285182) (lf 16712130777) (lf 16712130777)) (lf 1008923973335646294))) (node (node (node (lf 1204363) (lf 7822284264148849655836) (lf 1204363) (lf 1204363)) (node (lf 4228243499) (lf 1008918473160097844) (lf 4228243499) (lf 4228243499)) (node (lf 1117015867454570708) (lf 1026937270387376212) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3211591) (lf 7231799293808627335180) (lf 3211591) (lf 3211591))) (node (node (lf 385055) (lf 105557411659816) (lf 385055) (lf 385055)) (node (lf 69823350956091) (lf 8043645207327418089526) (lf 69823350956091) (lf 69823350956091)) (node (lf 1603336999258325028) (lf 1130494775330652172) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3375481) (lf 7305604289999667413014) (lf 3375481) (lf 3375481))) (node (node (lf 14564139157) (lf 131949851967528) (lf 14564139157) (lf 14564139157)) (node (lf 126458200121478) (lf 1008922871206674490) (lf 126458200121478) (lf 126458200121478)) (node (lf 974947) (lf 1103500666968145956) (lf 974947) (lf 974947)) (node (lf 126450682724363) (lf 999900283486847014) (lf 126450682724363) (lf 126450682724363))) (node (node (lf 2886000675) (lf 9150566939844758159404) (lf 2886000675) (lf 2886000675)) (node (lf 14430134419) (lf 8855419045659984740416) (lf 14430134419) (lf 14430134419)) (node (lf 3195139) (lf 5682227753418909384712) (lf 3195139) (lf 3195139)) (lf 85766739132444))) (node (node (node (lf 9463472261) (lf 85770363273244) (lf 9463472261) (lf 9463472261)) (node (lf 3691405347) (lf 1026938369496236084) (lf 3691405347) (lf 3691405347)) (node (lf 14832853205) (lf 9150611998930776129622) (lf 14832853205) (lf 14832853205)) (node (lf 3424597) (lf 7231871351402665394188) (lf 3424597) (lf 3424597))) (node (node (lf 2214731785) (lf 100064014286888) (lf 2214731785) (lf 2214731785)) (node (lf 12953567416) (lf 8486457137089800208438) (lf 12953567416) (lf 12953567416)) (node (lf 15504007335) (lf 16845537300) (lf 15504007335) (lf 15504007335)) (node (lf 3539327) (lf 8191246163922941165590) (lf 3539327) (lf 3539327))) (node (node (lf 981871590655615114) (lf 819749694074175532) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 99740291233317385788735498) (lf 119855223881786) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2056419) (lf 1130525563401519142) (lf 2056419) (lf 2056419)) (node (lf 112159514787898) (lf 122058944790596) (lf 112159514787898) (lf 112159514787898))) (node (node (lf 55528894308389) (lf 963870381587218484) (lf 55528894308389) (lf 55528894308389)) (node (lf 119311307415701) (lf 112158642372680) (lf 119311307415701) (lf 119311307415701)) (node (lf 3178765) (lf 675614713043927048) (lf 3178765) (lf 3178765)) (lf 8412490002516081475612))) (node (node (node (lf 1237127) (lf 8412679153700431380508) (lf 1237127) (lf 1237127)) (node (lf 105015777091735) (lf 1080987063388209204) (lf 105015777091735) (lf 105015777091735)) (node (lf 105785658228184424664121374) (lf 9150666047623862812768) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3440993) (lf 8191327223218675843084) (lf 3440993) (lf 3440993))) (node (node (lf 46732801187861) (lf 105561572507688) (lf 46732801187861) (lf 46732801187861)) (node (lf 46734143692867) (lf 1035927978309894198) (lf 46734143692867) (lf 46734143692867)) (node (lf 61030076604459) (lf 1130507970141470742) (lf 61030076604459) (lf 61030076604459)) (node (lf 94560953106443) (lf 972867685371379744) (lf 94560953106443) (lf 94560953106443))) (node (node (lf 86321998758028) (lf 1116987273641410604) (lf 86321998758028) (lf 86321998758028)) (node (lf 112713566560397) (lf 1117024657037197370) (lf 112713566560397) (lf 112713566560397)) (node (lf 8523800663) (lf 16443293766) (lf 8523800663) (lf 8523800663)) (node (lf 8456192011) (lf 999917876880851032) (lf 8456192011) (lf 8456192011))) (node (node (lf 127005875298467) (lf 125351036928052) (lf 127005875298467) (lf 127005875298467)) (node (lf 119311441649815) (lf 1080987063388209224) (lf 119311441649815) (lf 119311441649815)) (node (lf 3293463) (lf 7231862342004387381256) (lf 3293463) (lf 3293463)) (lf 1035913683047710748)))) (node (node (node (node (lf 548883) (lf 918820090991296540) (lf 548883) (lf 548883)) (node (lf 1417261) (lf 117653516124212) (lf 1417261) (lf 1417261)) (node (lf 66526963769429) (lf 8265105231896812109908) (lf 66526963769429) (lf 66526963769429)) (node (lf 3391797) (lf 7969876220142187741192) (lf 3391797) (lf 3391797))) (node (node (lf 81000834017446539126980612) (lf 94562832187432) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 532539) (lf 954863182198292534) (lf 532539) (lf 532539)) (node (lf 7181475939) (lf 1130512367248523272) (lf 7181475939) (lf 7181475939)) (node (lf 3309935) (lf 108861583835156) (lf 3309935) (lf 3309935))) (node (node (lf 14429708439) (lf 119855223881768) (lf 14429708439) (lf 14429708439)) (node (lf 47833655337027) (lf 125351037042746) (lf 47833655337027) (lf 47833655337027)) (node (lf 110620845065368920025317422) (lf 138001460477984) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 4832264203) (lf 118758262374436) (lf 4832264203) (lf 4832264203))) (node (node (lf 14966579351) (lf 7896161321232462676012) (lf 14966579351) (lf 14966579351)) (node (lf 16107962512) (lf 7896161332227578953792) (lf 16107962512) (lf 16107962512)) (node (lf 2056411) (lf 1130514570432561222) (lf 2056411) (lf 2056411)) (lf 1080981567373705302))) (node (node (node (lf 1597587) (lf 8412580074508629049372) (lf 1597587) (lf 1597587)) (node (lf 7449600047) (lf 1117004865827602484) (lf 7449600047) (lf 7449600047)) (node (lf 1558297154224275530) (lf 8855473099850629562452) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3408201) (lf 7305604284502109274124) (lf 3408201) (lf 3408201))) (node (node (lf 1187975) (lf 117653515960360) (lf 1187975) (lf 1187975)) (node (lf 96114251522628260181950494) (lf 864791191127326774) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 15369789605) (lf 134702523580428) (lf 15369789605) (lf 15369789605)) (node (lf 3473785) (lf 828752501456273430) (lf 3473785) (lf 3473785))) (node (node (lf 118759605059732) (lf 94562832252972) (lf 118759605059732) (lf 118759605059732)) (node (lf 48933166964745) (lf 116556688949306) (lf 48933166964745) (lf 48933166964745)) (node (lf 811059) (lf 16443031590) (lf 811059) (lf 811059)) (node (lf 131950724382772) (lf 12349423658) (lf 131950724382772) (lf 131950724382772))) (node (node (lf 11476967587) (lf 8486529189186280128556) (lf 11476967587) (lf 11476967587)) (node (lf 1744981) (lf 8486511185782886891584) (lf 1744981) (lf 1744981)) (node (lf 3285391) (lf 7231754255613330292744) (lf 3285391) (lf 3285391)) (lf 1008892084880736284))) (node (node (node (lf 10000375941) (lf 8412634117704157593628) (lf 10000375941) (lf 10000375941)) (node (lf 100067571941522) (lf 1117010363385823284) (lf 100067571941522) (lf 100067571941522)) (node (lf 15101305037) (lf 1035947768177016922) (lf 15101305037) (lf 15101305037)) (node (lf 3359063) (lf 12349177868) (lf 3359063) (lf 3359063))) (node (node (lf 1204243) (lf 123151745237032) (lf 1204243) (lf 1204243)) (node (lf 1597507) (lf 8265105215404137693238) (lf 1597507) (lf 1597507)) (node (lf 15503777959) (lf 1103489670777962516) (lf 15503777959) (lf 15503777959)) (node (lf 85765396856839) (lf 891797393312579610) (lf 85765396856839) (lf 85765396856839))) (node (node (lf 18143888236565) (lf 819749698637578284) (lf 18143888236565) (lf 18143888236565)) (node (lf 119860392116362) (lf 1080987063388209210) (lf 119860392116362) (lf 119860392116362)) (node (lf 1859763) (lf 1130507971483648042) (lf 1859763) (lf 1859763)) (node (lf 117657073008698) (lf 130855172161606) (lf 117657073008698) (lf 117657073008698))) (node (node (lf 94569074278532) (lf 1035927976698888244) (lf 94569074278532) (lf 94569074278532)) (node (lf 9002984002601856041108) (lf 1035944469373550664) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3162383) (lf 7305586267904576503816) (lf 3162383) (lf 3162383)) (lf 9150359765465805717532))) (node (node (node (lf 40134925950981) (lf 981870489130188828) (lf 40134925950981) (lf 40134925950981)) (node (lf 7010591510958326464662) (lf 1080989262411497524) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123710025162911) (lf 125352782151780) (lf 123710025162911) (lf 123710025162911)) (node (lf 3391845) (lf 828747003763834900) (lf 3391845) (lf 3391845))) (node (node (lf 10537312403) (lf 126450682888232) (lf 10537312403) (lf 10537312403)) (node (lf 55531042054213) (lf 918839882200645690) (lf 55531042054213) (lf 55531042054213)) (node (lf 1630361895557480490) (lf 1130534358420930582) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 112155286634507) (lf 13153894432) (lf 112155286634507) (lf 112155286634507))) (node (node (lf 120956816359564) (lf 7822284272944942678060) (lf 120956816359564) (lf 120956816359564)) (node (lf 14832738445) (lf 954868679756546112) (lf 14832738445) (lf 14832738445)) (node (lf 7986667575) (lf 16443441240) (lf 7986667575) (lf 7986667575)) (node (lf 125353386082376) (lf 7969885257028256448574) (lf 125353386082376) (lf 125353386082376))) (node (node (lf 1035927981531652230) (lf 136347495383092) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 122609976533143) (lf 136347495776328) (lf 122609976533143) (lf 122609976533143)) (node (lf 3244315) (lf 7453232278088559411208) (lf 3244315) (lf 3244315)) (lf 85770363109404)))) (node (node (node (node (lf 1138821) (lf 1008892084880883740) (lf 1138821) (lf 1138821)) (node (lf 130303739076749) (lf 126450682888244) (lf 130303739076749) (lf 130303739076749)) (node (lf 136903762043093) (lf 9150548947436481200212) (lf 136903762043093) (lf 136903762043093)) (node (lf 3359031) (lf 8191327221019652587528) (lf 3359031) (lf 3359031))) (node (node (lf 95118293049477) (lf 1008900880973791272) (lf 95118293049477) (lf 95118293049477)) (node (lf 532533) (lf 1026920777309962294) (lf 532533) (lf 532533)) (node (lf 15369789635) (lf 1130522262853320712) (lf 15369789635) (lf 15369789635)) (node (lf 3457393) (lf 999900282278887444) (lf 3457393) (lf 3457393))) (node (node (lf 10134659209) (lf 1035953265466703912) (lf 10134659209) (lf 10134659209)) (node (lf 98530627489893313900199942) (lf 8456306746) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 131957436235950) (lf 138002265882656) (lf 131957436235950) (lf 131957436235950)) (node (lf 116557561364532) (lf 7305793448880598712356) (lf 116557561364532) (lf 116557561364532))) (node (node (lf 53330676293649) (lf 9150539918246993887276) (lf 53330676293649) (lf 53330676293649)) (node (lf 5704933395) (lf 9150539929242110165056) (lf 5704933395) (lf 5704933395)) (node (lf 2007261) (lf 1130534361642156102) (lf 2007261) (lf 2007261)) (lf 1117015861950873696))) (node (node (node (lf 872488965) (lf 864776898818342940) (lf 872488965) (lf 872488965)) (node (lf 12819226791) (lf 1026937269984591924) (lf 12819226791) (lf 12819226791)) (node (lf 122610379350171) (lf 1117009263874359380) (lf 122610379350171) (lf 122610379350171)) (node (lf 3195211) (lf 101164465258508) (lf 3195211) (lf 3195211))) (node (node (lf 1433739) (lf 126450682724392) (lf 1433739) (lf 1433739)) (node (lf 105565935550638) (lf 1116992771199664182) (lf 105565935550638) (lf 105565935550638)) (node (lf 9003074083391570215076) (lf 1103490769752735756) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3219847) (lf 8191102048734865047574) (lf 3219847) (lf 3219847))) (node (node (lf 50031738724379) (lf 981879282806980652) (lf 50031738724379) (lf 50031738724379)) (node (lf 1477229061188648968) (lf 1080981565829988410) (lf 1477229061188648968) (lf 1477229061188648968)) (node (lf 2056437) (lf 1103489671985922086) (lf 2056437) (lf 2056437)) (node (lf 8456142859) (lf 13154844740) (lf 8456142859) (lf 8456142859))) (node (node (lf 12013854883) (lf 1035922480751755308) (lf 12013854883) (lf 12013854883)) (node (lf 1531272257522516036) (lf 8486529200181396406336) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3514795) (lf 5682263782215928414216) (lf 3514795) (lf 3514795)) (lf 6715389547731715719196))) (node (node (node (lf 13221666949) (lf 7896161312436369653788) (lf 13221666949) (lf 13221666949)) (node (lf 1499191) (lf 1035947767908483124) (lf 1499191) (lf 1499191)) (node (lf 14832738461) (lf 8486529217773582450784) (lf 14832738461) (lf 14832738461)) (node (lf 3391835) (lf 122055186694156) (lf 3391835) (lf 3391835))) (node (node (lf 10403094675) (lf 8456192040) (lf 10403094675) (lf 10403094675)) (node (lf 13624713411) (lf 981884782781349942) (lf 13624713411) (lf 13624713411)) (node (lf 16711999717) (lf 1130488178931875862) (lf 16711999717) (lf 16711999717)) (node (lf 85771235573788) (lf 882806692369694746) (lf 85771235573788) (lf 85771235573788))) (node (node (lf 1946378261) (lf 954857684640153644) (lf 1946378261) (lf 1946378261)) (node (lf 1495237412451287052) (lf 125351439925306) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 2007269) (lf 1130522265135022122) (lf 2007269) (lf 2007269)) (node (lf 125351036928011) (lf 891820490707484740) (lf 125351036928011) (lf 125351036928011))) (node (node (lf 1368103) (lf 100064014286900) (lf 1368103) (lf 1368103)) (node (lf 52232775721031) (lf 116556688949320) (lf 52232775721031) (lf 52232775721031)) (node (lf 3293455) (lf 828747002958528520) (lf 3293455) (lf 3293455)) (lf 864776894657495068))) (node (node (node (lf 79174032212100) (lf 1026906484061798428) (lf 79174032212100) (lf 79174032212100)) (node (lf 9076653869361651826838) (lf 1080990361923141684) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 122610177982622) (lf 1130484879457419272) (lf 122610177982622) (lf 122610177982622)) (node (lf 3539301) (lf 8191048004439824875540) (lf 3539301) (lf 3539301))) (node (node (lf 14295474325) (lf 112157300195368) (lf 14295474325) (lf 14295474325)) (node (lf 125908377182403) (lf 1008911876090232890) (lf 125908377182403) (lf 125908377182403)) (node (lf 16175177901) (lf 16845586458) (lf 16175177901) (lf 16175177901)) (node (lf 136348502523944) (lf 107764488110112) (lf 136348502523944) (lf 136348502523944))) (node (node (lf 4228128799) (lf 8412580083304722071596) (lf 4228128799) (lf 4228128799)) (node (lf 6375989323) (lf 1026926274868215872) (lf 6375989323) (lf 6375989323)) (node (lf 16577781975) (lf 16443621486) (lf 16577781975) (lf 16577781975)) (node (lf 1026932871938015243) (lf 8191327254005001420868) (lf 1026932871938015243) (lf 1026932871938015243))) (node (node (lf 162730472669192) (lf 954868679756480564) (lf 162730472669192) (lf 162730472669192)) (node (lf 9076798002144061571222) (lf 8486457149184428113996) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3244321) (lf 107761266884616) (lf 3244321) (lf 3244321)) (lf 7527091322972686172188)))) (node (node (node (node (lf 1138823) (lf 1116978477548388380) (lf 1138823) (lf 1138823)) (node (lf 1062944631225090188) (lf 8456306740) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 16711885015) (lf 8855446078252865290324) (lf 16711885015) (lf 16711885015)) (node (lf 3277119) (lf 828743704692031500) (lf 3277119) (lf 3277119))) (node (node (lf 6346382602072256233604) (lf 1116987273641295912) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 434205) (lf 864791188845625398) (lf 434205) (lf 434205)) (node (lf 1876069) (lf 1103464381473275916) (lf 1876069) (lf 1876069)) (node (lf 3391859) (lf 8191237155624174780436) (lf 3391859) (lf 3391859))) (node (node (lf 14563860617) (lf 1080990361923141672) (lf 14563860617) (lf 14563860617)) (node (lf 127008023044291) (lf 1080976068271767610) (lf 127008023044291) (lf 127008023044291)) (node (lf 24696987758) (lf 16845668388) (lf 24696987758) (lf 24696987758)) (node (lf 119856096297012) (lf 12349390886) (lf 119856096297012) (lf 119856096297012))) (node (node (lf 1335331) (lf 963864885371519020) (lf 1335331) (lf 1335331)) (node (lf 14295916739) (lf 8855401031261475225664) (lf 14295916739) (lf 14295916739)) (node (lf 1720444884563640414) (lf 1130534362850115672) (lf 1720444884563640414) (lf 1720444884563640414)) (lf 774704900767809564))) (node (node (node (lf 1409392645) (lf 1008892084880998428) (lf 1409392645) (lf 1409392645)) (node (lf 1466419) (lf 1117009263874179124) (lf 1466419) (lf 1466419)) (node (lf 9224371956933029675162) (lf 8486484176279750525014) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3457357) (lf 6125057699778824273932) (lf 3457357) (lf 3457357))) (node (node (lf 783713206245867654) (lf 8456142888) (lf 783713206245867654) (lf 783713206245867654)) (node (lf 105015575691422) (lf 918834387998048310) (lf 105015575691422) (lf 105015575691422)) (node (lf 13208400242012121219142) (lf 1130488178797658132) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3408255) (lf 855785094336987158) (lf 3408255) (lf 3408255))) (node (node (lf 85232590957989897410068490) (lf 94565113954348) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 58829979639883) (lf 1035947767908483130) (lf 58829979639883) (lf 58829979639883)) (node (lf 2056439) (lf 1130514568285077542) (lf 2056439) (lf 2056439)) (node (lf 105557411708939) (lf 15973417070) (lf 105557411708939) (lf 105557411708939))) (node (node (lf 8338730055520019054755) (lf 864791188308672564) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1531272257522401300) (lf 1116998268758081600) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3211529) (lf 7231790284410349322248) (lf 3211529) (lf 3211529)) (lf 7527046286976412385308))) (node (node (node (lf 188423) (lf 8855392004271011168284) (lf 188423) (lf 188423)) (node (lf 11437512784544503578646) (lf 119855223881780) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 69825498701911) (lf 9150621011627589025888) (lf 69825498701911) (lf 69825498701911)) (node (lf 3277151) (lf 909828289194442764) (lf 3277151) (lf 3277151))) (node (node (lf 12013723795) (lf 963875879145439272) (lf 12013723795) (lf 12013723795)) (node (lf 14161600707) (lf 1008906380545622070) (lf 14161600707) (lf 14161600707)) (node (lf 16644882660) (lf 1130496975025029142) (lf 16644882660) (lf 16644882660)) (node (lf 1008892087498440732) (lf 7453376403172240179226) (lf 1008892087498440732) (lf 1008892087498440732))) (node (node (lf 1946329101) (lf 1026915279751823404) (lf 1946329101) (lf 1946329101)) (node (lf 15906480331) (lf 126452293746746) (lf 15906480331) (lf 15906480331)) (node (lf 8121147495) (lf 2056376) (lf 8121147495) (lf 8121147495)) (node (lf 9329000506) (lf 909835988728627270) (lf 9329000506) (lf 9329000506))) (node (node (lf 30239724199971) (lf 116553870164020) (lf 30239724199971) (lf 30239724199971)) (node (lf 103367511432038939215151174) (lf 1080981565829988424) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3162391) (lf 882780298318970888) (lf 3162391) (lf 3162391)) (lf 963856087936040988))) (node (node (node (lf 614411) (lf 1080949679992946716) (lf 614411) (lf 614411)) (node (lf 16711622839) (lf 136347495776308) (lf 16711622839) (lf 16711622839)) (node (lf 1585320401457315872) (lf 134699301470216) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3457383) (lf 891794094777696276) (lf 3457383) (lf 3457383))) (node (node (lf 1237015) (lf 1035944469373550632) (lf 1237015) (lf 1237015)) (node (lf 125908377182341) (lf 1080969471201902650) (lf 125908377182341) (lf 125908377182341)) (node (lf 1080994217999302828) (lf 1130525562596212762) (lf 1080994217999302828) (lf 1080994217999302828)) (node (lf 94567328596012) (lf 999917870841004064) (lf 94567328596012) (lf 94567328596012))) (node (node (lf 6375596059) (lf 9150449846254446313516) (lf 6375596059) (lf 6375596059)) (node (lf 7449862223) (lf 105561572573248) (lf 7449862223) (lf 7449862223)) (node (lf 206716307161176) (lf 1130512370872401982) (lf 206716307161176) (lf 206716307161176)) (node (lf 1026937272333533268) (lf 8191327255104513048646) (lf 1026937272333533268) (lf 1026937272333533268))) (node (node (lf 90068884478223274941366282) (lf 1026926274868150324) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1777753) (lf 8412724216084984234060) (lf 1777753) (lf 1777753)) (node (lf 3260711) (lf 855785093397463048) (lf 3260711) (lf 3260711)) (lf 8264961085922410414108))))) (node (node (node (node (node (lf 155653) (lf 819740902544556060) (lf 155653) (lf 155653)) (node (lf 95669055742090) (lf 105561572507700) (lf 95669055742090) (lf 95669055742090)) (node (lf 66526963769431) (lf 9150621000632472748108) (lf 66526963769431) (lf 66526963769431)) (node (lf 3195179) (lf 7231979435594699227144) (lf 3195179) (lf 3195179))) (node (node (lf 1155085) (lf 819749693805658152) (lf 1155085) (lf 1155085)) (node (lf 3959775259) (lf 864791188308705334) (lf 3959775259) (lf 3959775259)) (node (lf 123709958095064) (lf 1130507969201946632) (lf 123709958095064) (lf 123709958095064)) (node (lf 3539307) (lf 8191102047635353419796) (lf 3539307) (lf 3539307))) (node (node (lf 84023517546408279781031942) (lf 1035945568885194792) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 8412670172895966150788) (lf 117653516124218) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 69826438324327) (lf 2007072) (lf 69826438324327) (lf 69826438324327)) (node (lf 9328607284) (lf 104464611000356) (lf 9328607284) (lf 9328607284))) (node (node (lf 12819095707) (lf 7822338316140471222316) (lf 12819095707) (lf 12819095707)) (node (lf 16107962572) (lf 8486421113790339317824) (lf 16107962572) (lf 16107962572)) (node (lf 16712130745) (lf 1103490773510832196) (lf 16712130745) (lf 16712130745)) (lf 1008923973604081750))) (node (node (node (lf 1335435) (lf 7896071240443822080028) (lf 1335435) (lf 1335435)) (node (lf 7449468971) (lf 1026932871938015284) (lf 7449468971) (lf 7449468971)) (node (lf 1794139) (lf 9150611997831264501844) (lf 1794139) (lf 1794139)) (node (lf 3227975) (lf 6051225687487578062860) (lf 3227975) (lf 3227975))) (node (node (lf 647215) (lf 4832264232) (lf 647215) (lf 647215)) (node (lf 69823350956087) (lf 8265006136212335362102) (lf 69823350956087) (lf 69823350956087)) (node (lf 1603336999258325028) (lf 1130496974353940492) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3408249) (lf 882787994900365334) (lf 3408249) (lf 3408249))) (node (node (lf 14564139145) (lf 819749693805723692) (lf 14564139145) (lf 14564139145)) (node (lf 1035945575395639430) (lf 116555346772026) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 974931) (lf 1130525563267301412) (lf 974931) (lf 974931)) (node (lf 7113965579) (lf 7969876236634862157862) (lf 7113965579) (lf 7113965579))) (node (node (lf 3422871587) (lf 981879285223211052) (lf 3422871587) (lf 3422871587)) (node (lf 14698569923) (lf 9150566950839874437184) (lf 14698569923) (lf 14698569923)) (node (lf 3227907) (lf 630578716770140168) (lf 3227907) (lf 3227907)) (lf 918820090991149084))) (node (node (node (lf 10000343173) (lf 7822338307344378200092) (lf 10000343173) (lf 10000343173)) (node (lf 3691405331) (lf 1035945568885194804) (lf 3691405331) (lf 3691405331)) (node (lf 14832853197) (lf 1117010363385987158) (lf 14832853197) (lf 14832853197)) (node (lf 3473749) (lf 7305658327697637818380) (lf 3473749) (lf 3473749))) (node (node (lf 9731940489) (lf 105557411708968) (lf 9731940489) (lf 9731940489)) (node (lf 12953567416) (lf 954863183674900534) (lf 12953567416) (lf 12953567416)) (node (lf 16040911047) (lf 134702523645972) (lf 16040911047) (lf 16040911047)) (node (lf 85770966892555) (lf 738675003700281370) (lf 85770966892555) (lf 85770966892555))) (node (node (lf 981870491076804746) (lf 7084369473998944649260) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 981896882577490058) (lf 1026943867054456890) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 2056403) (lf 1130534359494672422) (lf 2056403) (lf 2056403)) (node (lf 116553870163979) (lf 111063962566726) (lf 116553870163979) (lf 116553870163979))) (node (node (lf 55528894341157) (lf 981884780365135924) (lf 55528894341157) (lf 55528894341157)) (node (lf 121510330671253) (lf 963886874261880904) (lf 121510330671253) (lf 121510330671253)) (node (lf 3195149) (lf 6124994647185017716744) (lf 3195149) (lf 3195149)) (lf 8486276978811053899804))) (node (node (node (lf 1368199) (lf 9150548916650155622428) (lf 1368199) (lf 1368199)) (node (lf 101717107859607) (lf 1117015860944044084) (lf 101717107859607) (lf 101717107859607)) (node (lf 105785658223678075989245982) (lf 1080987064327864416) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3490145) (lf 8191029990041315360788) (lf 3490145) (lf 3490145))) (node (node (lf 46732801122309) (lf 112155286896680) (lf 46732801122309) (lf 46732801122309)) (node (lf 55531042021443) (lf 100064014712886) (lf 55531042021443) (lf 55531042021443)) (node (lf 1630363545429098570) (lf 1103489670912180246) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3489988619) (lf 11140382752) (lf 3489988619) (lf 3489988619))) (node (node (lf 120956816408724) (lf 94566456180780) (lf 120956816408724) (lf 120956816408724)) (node (lf 14832738501) (lf 131949851967546) (lf 14832738501) (lf 14832738501)) (node (lf 8523800631) (lf 16845946950) (lf 8523800631) (lf 8523800631)) (node (lf 9329164346) (lf 1071978769453793374) (lf 9329164346) (lf 9329164346))) (node (node (lf 819750800901554310) (lf 126450682773556) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 122609976631495) (lf 1117015860944044104) (lf 122609976631495) (lf 122609976631495)) (node (lf 3326231) (lf 91268592222216) (lf 3326231) (lf 3326231)) (lf 85769020932124)))) (node (node (node (node (lf 548899) (lf 954848888547131420) (lf 548899) (lf 548899)) (node (lf 3020251173) (lf 119852807815220) (lf 3020251173) (lf 3020251173)) (node (lf 66526426865737) (lf 8412679184486756958292) (lf 66526426865737) (lf 66526426865737)) (node (lf 3473717) (lf 8191237149027105013768) (lf 3473717) (lf 3473717))) (node (node (lf 95118293082253) (lf 918828887084204072) (lf 95118293082253) (lf 95118293082253)) (node (lf 483381) (lf 963870381587251254) (lf 483381) (lf 483381)) (node (lf 6778806339) (lf 1103492968507588616) (lf 6778806339) (lf 6778806339)) (node (lf 3375473) (lf 855785094202769428) (lf 3375473) (lf 3375473))) (node (node (lf 14429905047) (lf 1026943867054456872) (lf 14429905047) (lf 14429905047)) (node (lf 56629748359235) (lf 7114129466) (lf 56629748359235) (lf 56629748359235)) (node (lf 110621361578709332299202606) (lf 134703328296992) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (node (lf 112155286732811) (lf 882806693040783396) (lf 112155286732811) (lf 112155286732811))) (node (node (lf 14966841503) (lf 8043735273822407524396) (lf 14966841503) (lf 14966841503)) (node (lf 1728595) (lf 8265096213702441074752) (lf 1728595) (lf 1728595)) (node (lf 2056429) (lf 1103500669249847366) (lf 2056429) (lf 2056429)) (lf 1117010364392734806))) (node (node (node (lf 1597603) (lf 8486367050803601473564) (lf 1597603) (lf 1597603)) (node (lf 11745452199) (lf 112158642372660) (lf 11745452199) (lf 11745452199)) (node (lf 1558297154224275482) (lf 9150621005030519259220) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3457353) (lf 7969687071156861091852) (lf 3457353) (lf 3457353))) (node (node (lf 1302673) (lf 119852807651368) (lf 1302673) (lf 1302673)) (node (lf 106115691372719) (lf 954863182198407222) (lf 106115691372719) (lf 106115691372719)) (node (lf 15906676933) (lf 1130507969470382092) (lf 15906676933) (lf 15906676933)) (node (lf 3506553) (lf 7969732112650693017622) (lf 3506553) (lf 3506553))) (node (node (lf 118759605059720) (lf 918828887084269612) (lf 118759605059720) (lf 118759605059720)) (node (lf 48933166948361) (lf 1008923970718318650) (lf 48933166948361) (lf 48933166948361)) (node (lf 679987) (lf 16845684774) (lf 679987) (lf 679987)) (node (lf 136348502523956) (lf 108863060230186) (lf 136348502523956) (lf 136348502523956))) (node (node (lf 12013838499) (lf 9150611975841031946284) (lf 12013838499) (lf 12013838499)) (node (lf 48933972369429) (lf 8855446067257749012544) (lf 48933972369429) (lf 48933972369429)) (node (lf 3318163) (lf 7453115184498247565320) (lf 3318163) (lf 3318163)) (lf 1026906483658653724))) (node (node (node (lf 11074117765) (lf 8486421093999130017820) (lf 11074117765) (lf 11074117765)) (node (lf 3557187621) (lf 117656200593460) (lf 3557187621) (lf 3557187621)) (node (lf 15101304989) (lf 1035947769519194202) (lf 15101304989) (lf 15101304989)) (node (lf 3408215) (lf 107761535320076) (lf 3408215) (lf 3408215))) (node (node (lf 1543675923) (lf 7114014760) (lf 1543675923) (lf 1543675923)) (node (lf 4765294659) (lf 8412679167994082541622) (lf 4765294659) (lf 4765294659)) (node (lf 131407143297191) (lf 1130514567077117972) (lf 131407143297191) (lf 131407143297191)) (node (lf 85765396856843) (lf 972862187813208090) (lf 85765396856843) (lf 85765396856843))) (node (node (lf 18143888236557) (lf 864785690750566444) (lf 18143888236557) (lf 18143888236557)) (node (lf 1679437) (lf 1117015860944044090) (lf 1679437) (lf 1679437)) (node (lf 1728691) (lf 1130511270018580522) (lf 1728691) (lf 1728691)) (node (lf 119852807700491) (lf 122060286967896) (lf 119852807700491) (lf 119852807700491))) (node (node (lf 125355869642914) (lf 100062672109620) (lf 125355869642914) (lf 125355869642914)) (node (lf 9003002017000365523092) (lf 116555346772040) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3211535) (lf 7453160220494521352200) (lf 3211535) (lf 3211535)) (lf 774704906270769180))) (node (node (node (lf 40134926016521) (lf 8412724189696705167388) (lf 40134926016521) (lf 40134926016521)) (node (lf 9076653869361651925158) (lf 1117018059967332404) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 123160269373654) (lf 136347898544234) (lf 123160269373654) (lf 123160269373654)) (node (lf 3424613) (lf 7231817312605183361044) (lf 3424613) (lf 3424613))) (node (node (lf 14295408787) (lf 136347495497768) (lf 14295408787) (lf 14295408787)) (node (lf 55531042086981) (lf 954868679756480570) (lf 55531042086981) (lf 55531042086981)) (node (lf 13355938164155175485482) (lf 137999044313114) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 116557292929064) (lf 13288128544) (lf 116557292929064) (lf 116557292929064))) (node (node (lf 1302559) (lf 7896071249239915102252) (lf 1302559) (lf 1302559)) (node (lf 15906480269) (lf 963875879145504832) (lf 15906480269) (lf 15906480269)) (node (lf 16712130791) (lf 16846094424) (lf 16712130791) (lf 16712130791)) (node (lf 126452897726536) (lf 7969885260326791331908) (lf 126452897726536) (lf 126452897726536))) (node (node (lf 22542605918217) (lf 8456192052) (lf 22542605918217) (lf 22542605918217)) (node (lf 135804116066455) (lf 8456585288) (lf 135804116066455) (lf 135804116066455)) (node (lf 3277083) (lf 7969741112153366380552) (lf 3277083) (lf 3277083)) (lf 819740897981153308)))) (node (node (node (node (lf 1204357) (lf 1026906483658801180) (lf 1204357) (lf 1204357)) (node (lf 95119165653132) (lf 7114129460) (lf 95119165653132) (lf 95119165653132)) (node (lf 14564384981) (lf 963886876946251860) (lf 14564384981) (lf 14564384981)) (node (lf 3424567) (lf 8781623031379431981064) (lf 3424567) (lf 3424567))) (node (node (lf 112710479093893) (lf 1026915279751708712) (lf 112710479093893) (lf 112710479093893)) (node (lf 532525) (lf 1035927976698921014) (lf 532525) (lf 532525)) (node (lf 15369789603) (lf 1103503963624030216) (lf 15369789603) (lf 15369789603)) (node (lf 3482023) (lf 1071957876316946452) (lf 3482023) (lf 3482023))) (node (node (lf 12416376981) (lf 1117018059967332392) (lf 12416376981) (lf 12416376981)) (node (lf 98531217785703672605851654) (lf 954875276826345530) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040902830) (lf 134704670638112) (lf 16040902830) (lf 16040902830)) (node (lf 117656804573236) (lf 7969876235535350530084) (lf 117656804573236) (lf 117656804573236))) (node (node (lf 10625612834976808796176) (lf 954857687458938924) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 6107619411) (lf 954868682575216704) (lf 6107619411) (lf 6107619411)) (node (lf 1941725) (lf 1130522267282505802) (lf 1941725) (lf 1941725)) (lf 1117015860944044043))) (node (node (node (lf 1409359877) (lf 918820090991411228) (lf 1409359877) (lf 1409359877)) (node (lf 16040452263) (lf 1035944469373550644) (lf 16040452263) (lf 16040452263)) (node (lf 121510733373595) (lf 116556689129556) (lf 121510733373595) (lf 121510733373595)) (node (lf 3244363) (lf 882782497342226444) (lf 3244363) (lf 3244363))) (node (node (lf 1302663) (lf 7113965608) (lf 1302663) (lf 1302663)) (node (lf 105565935550622) (lf 100064014434358) (lf 105565935550622) (lf 105565935550622)) (node (lf 1892455) (lf 1130512367516958732) (lf 1892455) (lf 1892455)) (node (lf 3416479) (lf 107762206408726) (lf 3416479) (lf 3416479))) (node (node (lf 85231410240267290920763402) (lf 1008900880973856812) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1663051) (lf 1117010363385823290) (lf 1663051) (lf 1663051)) (node (lf 2007267) (lf 1130511269750145062) (lf 2007267) (lf 2007267)) (node (lf 100064886734902) (lf 13289062470) (lf 100064886734902) (lf 100064886734902))) (node (node (lf 15235080355) (lf 94566456573996) (lf 15235080355) (lf 15235080355)) (node (lf 1531272257522515988) (lf 1026926276613275712) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3547567) (lf 666607513789169672) (lf 3547567) (lf 3547567)) (lf 774704901707366428))) (node (node (node (lf 13221798021) (lf 8043735265026314502172) (lf 13221798021) (lf 13221798021)) (node (lf 30239992635415) (lf 119853881704500) (lf 30239992635415) (lf 30239992635415)) (node (lf 1826911) (lf 9150612004428334268512) (lf 1826911) (lf 1826911)) (node (lf 3440987) (lf 855785093665898508) (lf 3440987) (lf 3440987))) (node (node (lf 12013707411) (lf 105557948629032) (lf 12013707411) (lf 12013707411)) (node (lf 14161584323) (lf 8412724203990356328502) (lf 14161584323) (lf 14161584323)) (node (lf 16712081639) (lf 137998775877654) (lf 16712081639) (lf 16712081639)) (node (lf 954848891969896476) (lf 891813891624452122) (lf 954848891969896476) (lf 954848891969896476))) (node (node (lf 18143888187405) (lf 963864884029112364) (lf 18143888187405) (lf 18143888187405)) (node (lf 182524098150412) (lf 1117018059967332410) (lf 182524098150412) (lf 182524098150412)) (node (lf 2007253) (lf 1130525563669954602) (lf 2007253) (lf 2007253)) (node (lf 126450682773515) (lf 909834889216999492) (lf 126450682773515) (lf 126450682773515))) (node (node (lf 30239321546787) (lf 105557411708980) (lf 30239321546787) (lf 30239321546787)) (node (lf 52232775720983) (lf 1008923970718318664) (lf 52232775720983) (lf 52232775720983)) (node (lf 3195157) (lf 747672307484590088) (lf 3195157) (lf 3195157)) (lf 85766739230748))) (node (node (node (lf 106507) (lf 8855464061865049227292) (lf 106507) (lf 106507)) (node (lf 9076653868811560468630) (lf 1117019159478976564) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1843297) (lf 1103464381204840456) (lf 1843297) (lf 1843297)) (node (lf 3359079) (lf 738671705165398036) (lf 3359079) (lf 3359079))) (node (node (lf 14295408773) (lf 1117004865827602472) (lf 14295408773) (lf 14295408773)) (node (lf 125908377247941) (lf 1026926274868150330) (lf 125908377247941) (lf 125908377247941)) (node (lf 15906676941) (lf 1130507970409906202) (lf 15906676941) (lf 15906676941)) (node (lf 94561490010123) (lf 108863999754272) (lf 94561490010123) (lf 94561490010123))) (node (node (lf 6375612447) (lf 8486367059599694495788) (lf 6375612447) (lf 6375612447)) (node (lf 7449731147) (lf 1035933474257174592) (lf 7449731147) (lf 7449731147)) (node (lf 16577781943) (lf 16846274670) (lf 16577781943) (lf 16577781943)) (node (lf 112157300195339) (lf 8781623064364780814404) (lf 112157300195339) (lf 112157300195339))) (node (node (lf 1400875) (lf 963875879145439284) (lf 1400875) (lf 1400875)) (node (lf 9076770979996205891734) (lf 9150539935839179931724) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3277089) (lf 108860778528776) (lf 3277089) (lf 3277089)) (lf 7822239228152575868956)))) (node (node (node (node (lf 1204359) (lf 85770363158556) (lf 1204359) (lf 1204359)) (node (lf 129753983254668) (lf 954875276826345524) (lf 129753983254668) (lf 129753983254668)) (node (lf 15101272277) (lf 9150593983432754987092) (lf 15101272277) (lf 15101272277)) (node (lf 3350935) (lf 7305577262904345001996) (lf 3350935) (lf 3350935))) (node (node (lf 7526974222789667537028) (lf 94566456066088) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 368669) (lf 7527136373262611120182) (lf 368669) (lf 368669)) (node (lf 55531981545509) (lf 1130488178260787212) (lf 55531981545509) (lf 55531981545509)) (node (lf 3424627) (lf 7969885233938512265236) (lf 3424627) (lf 3424627))) (node (node (lf 14564139159) (lf 126452293746728) (lf 14564139159) (lf 14564139159)) (node (lf 117661100425350) (lf 1117004865827602490) (lf 117661100425350) (lf 117661100425350)) (node (lf 3014769) (lf 134702523777060) (lf 3014769) (lf 3014769)) (node (lf 123154362794036) (lf 107763280150566) (lf 123154362794036) (lf 123154362794036))) (node (node (lf 2617548835) (lf 8265123224305089069100) (lf 2617548835) (lf 2617548835)) (node (lf 14295916691) (lf 9150548936441364922432) (lf 14295916691) (lf 14295916691)) (node (lf 1720444884563640382) (lf 1130534363252768862) (lf 1720444884563640382) (lf 1720444884563640382)) (lf 85765396955164))) (node (node (node (lf 2483200005) (lf 1035913683047874588) (lf 2483200005) (lf 2483200005)) (node (lf 3691421747) (lf 116556688949300) (lf 3691421747) (lf 3691421747)) (node (lf 9224371956933029609626) (lf 9150566962934502342742) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3490125) (lf 90169349013516) (lf 3490125) (lf 3490125))) (node (node (lf 1187857) (lf 100059450884136) (lf 1187857) (lf 1187857)) (node (lf 1581121) (lf 7896161326730020814902) (lf 1581121) (lf 1581121)) (node (lf 13208400242012121219110) (lf 137998641659924) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3441023) (lf 999900282413105174) (lf 3441023) (lf 3441023))) (node (node (lf 120407060603027) (lf 1080958476085526572) (lf 120407060603027) (lf 120407060603027)) (node (lf 58829979607107) (lf 119853881704506) (lf 58829979607107) (lf 58829979607107)) (node (lf 2023651) (lf 1103500667102363686) (lf 2023651) (lf 2023651)) (node (lf 9060286522) (lf 108864805060676) (lf 9060286522) (lf 9060286522))) (node (node (lf 1351717) (lf 100060390408244) (lf 1351717) (lf 1351717)) (node (lf 119311307530437) (lf 105561572851776) (lf 119311307530437) (lf 119311307530437)) (node (lf 3227913) (lf 7305577260705321746440) (lf 3227913) (lf 3227913)) (lf 7822194192156302082076))) (node (node (node (lf 319495) (lf 9150539909450900865052) (lf 319495) (lf 319495)) (node (lf 11437512780695877238806) (lf 1026943867054456884) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 69825498701855) (lf 1035951068054077536) (lf 69825498701855) (lf 69825498701855)) (node (lf 3318163) (lf 7305793435686459179020) (lf 3318163) (lf 3318163))) (node (node (lf 14161207443) (lf 1026926274868150312) (lf 14161207443) (lf 14161207443)) (node (lf 15235342531) (lf 8486529194683838267446) (lf 15235342531) (lf 15235342531)) (node (lf 16644964582) (lf 16442900502) (lf 16644964582) (lf 16644964582)) (node (lf 1026906486007955484) (lf 7969903251635556663322) (lf 1026906486007955484) (lf 1026906486007955484))) (node (node (lf 86322065875085) (lf 1035922479140782124) (lf 86322065875085) (lf 86322065875085)) (node (lf 13758980237) (lf 131948912394298) (lf 13758980237) (lf 13758980237)) (node (lf 8121147479) (lf 16845881406) (lf 8121147479) (lf 8121147479)) (node (lf 131948912001035) (lf 999907981276201030) (lf 131948912001035) (lf 131948912001035))) (node (node (lf 88858040197222780681601030) (lf 117653516009524) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 103367511432038939215151126) (lf 1117010363385823304) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3211543) (lf 891787497707929608) (lf 3211543) (lf 3211543)) (lf 981870486713958428))) (node (node (node (lf 1155211) (lf 1116978477548781596) (lf 1155211) (lf 1155211)) (node (lf 16711688377) (lf 8456585268) (lf 16711688377) (lf 16711688377)) (node (lf 193520556769312) (lf 1130493675550572552) (lf 193520556769312) (lf 193520556769312)) (node (lf 3391851) (lf 972858889278324756) (lf 3391851) (lf 3391851))) (node (node (lf 47832446984211) (lf 116555346772008) (lf 47832446984211) (lf 47832446984211)) (node (lf 1026937276964839618) (lf 1116998268757737530) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1957999) (lf 1130534358689366042) (lf 1957999) (lf 1957999)) (node (lf 918828887084204043) (lf 828753601907441700) (lf 918828887084204043) (lf 918828887084204043))) (node (node (lf 4228112407) (lf 864785694911365164) (lf 4228112407) (lf 4228112407)) (node (lf 16175079629) (lf 7822338327135587500096) (lf 16175079629) (lf 16175079629)) (node (lf 25233924214) (lf 1130514569895690302) (lf 25233924214) (lf 25233924214)) (node (lf 1035944471588290644) (lf 8781650087062056714310) (lf 1035944471588290644) (lf 1035944471588290644))) (node (node (lf 90068884532267570048622602) (lf 1035933474257109044) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 53332287348821) (lf 9150593979034708475980) (lf 53332287348821) (lf 53332287348821)) (node (lf 3309863) (lf 882806691161735176) (lf 3309863) (lf 3309863)) (lf 8412535038512355262492))))) (node (node (node (node (node (lf 286725) (lf 864776894657544220) (lf 286725) (lf 286725)) (node (lf 94569476931722) (lf 112155286896692) (lf 94569476931722) (lf 94569476931722)) (node (lf 66526426882121) (lf 1117004865827848268) (lf 66526426882121) (lf 66526426882121)) (node (lf 3391789) (lf 7305766411889671651336) (lf 3391789) (lf 3391789))) (node (node (lf 80999653353768227677749252) (lf 94561892663336) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 34638576050203) (lf 100060390441014) (lf 34638576050203) (lf 34638576050203)) (node (lf 1859683) (lf 1103489669972656136) (lf 1859683) (lf 1859683)) (node (lf 3244399) (lf 12349243412) (lf 3244399) (lf 3244399))) (node (node (lf 14429642899) (lf 1035947767908483112) (lf 14429642899) (lf 14429642899)) (node (lf 1026937276964839556) (lf 119852807815226) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 61030076833871) (lf 2056224) (lf 61030076833871) (lf 61030076833871)) (node (lf 105557411659787) (lf 107763145932836) (lf 105557411659787) (lf 105557411659787))) (node (node (lf 14966579355) (lf 8265060173910305767468) (lf 14966579355) (lf 14966579355)) (node (lf 15034056848) (lf 8855355995265201438784) (lf 15034056848) (lf 15034056848)) (node (lf 16711884985) (lf 1103500669115629636) (lf 16711884985) (lf 16711884985)) (lf 1035945571099918422))) (node (node (node (lf 1597579) (lf 8043645193033766928412) (lf 1597579) (lf 1597579)) (node (lf 4228243495) (lf 112157300195380) (lf 4228243495) (lf 4228243495)) (node (lf 52232909905995) (lf 1026937271729553492) (lf 52232909905995) (lf 52232909905995)) (node (lf 3260743) (lf 828747003226963980) (lf 3260743) (lf 3260743))) (node (node (lf 81605370723245044590002182) (lf 112155286732840) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 69823216705591) (lf 8412580088802280210486) (lf 69823216705591) (lf 69823216705591)) (node (lf 195719848296484) (lf 16442818572) (lf 195719848296484) (lf 195719848296484)) (node (lf 3424633) (lf 891795194289324054) (lf 3424633) (lf 3424633))) (node (node (lf 101165137297544) (lf 94561892728876) (lf 101165137297544) (lf 101165137297544)) (node (lf 48933166964805) (lf 1080980466318344250) (lf 48933166964805) (lf 48933166964805)) (node (lf 974899) (lf 1130534359360454692) (lf 974899) (lf 974899)) (node (lf 9329000500) (lf 8191237165519779430438) (lf 9329000500) (lf 9329000500))) (node (node (lf 6644097059) (lf 8412724198492798189612) (lf 6644097059) (lf 6644097059)) (node (lf 14698569875) (lf 981890280339488832) (lf 14698569875) (lf 14698569875)) (node (lf 3252619) (lf 6124949611188743929864) (lf 3252619) (lf 3252619)) (lf 954848888546983964))) (node (node (node (lf 11074084997) (lf 7896125283639350624284) (lf 11074084997) (lf 11074084997)) (node (lf 12282388643) (lf 117654858416180) (lf 12282388643) (lf 12282388643)) (node (lf 14832853149) (lf 1117010363788755030) (lf 14832853149) (lf 14832853149)) (node (lf 3490133) (lf 7453232280287582666764) (lf 3490133) (lf 3490133))) (node (node (lf 1187981) (lf 4832313384) (lf 1187981) (lf 1187981)) (node (lf 1581246) (lf 9150539923744552026166) (lf 1581246) (lf 1581246)) (node (lf 16040911015) (lf 138001058529300) (lf 16040911015) (lf 16040911015)) (node (lf 112159246352395) (lf 101165404782618) (lf 112159246352395) (lf 112159246352395))) (node (node (lf 981871590588432522) (lf 819749695013699628) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 112163810721930) (lf 1035951066443415610) (lf 112163810721930) (lf 112163810721930)) (node (lf 2056371) (lf 16443064362) (lf 2056371) (lf 2056371)) (node (lf 116557561364538) (lf 118760544075846) (lf 116557561364538) (lf 116557561364538))) (node (node (lf 125905692565667) (lf 1008906378532012084) (lf 125905692565667) (lf 125905692565667)) (node (lf 9003002018649834406084) (lf 1008922871206674504) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3244301) (lf 82472499068936) (lf 3244301) (lf 3244301)) (lf 774704904928591900))) (node (node (node (lf 1630343) (lf 8486484144393913319452) (lf 1630343) (lf 1630343)) (node (lf 135802102669479) (lf 123153758814260) (lf 135802102669479) (lf 135802102669479)) (node (lf 123710025195735) (lf 1117015861346893920) (lf 123710025195735) (lf 123710025195735)) (node (lf 3514795) (lf 6051225691885624573972) (lf 3514795) (lf 3514795))) (node (node (lf 10182836931262867980292) (lf 116553870278696) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 46734412161093) (lf 1116992771602710582) (lf 46734412161093) (lf 46734412161093)) (node (lf 1630363545429098538) (lf 1103490770423824406) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3892641803) (lf 891803990382395424) (lf 3892641803) (lf 3892641803))) (node (node (lf 120956816408716) (lf 864785691287486508) (lf 120956816408716) (lf 120956816408716)) (node (lf 15906480325) (lf 136347898544186) (lf 15906480325) (lf 15906480325)) (node (lf 7986798679) (lf 16443326538) (lf 7986798679) (lf 7986798679)) (node (lf 963875882433953856) (lf 7305793463174249873470) (lf 963875882433953856) (lf 963875882433953856))) (node (node (lf 1035923583015338118) (lf 7114014772) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 122609976631447) (lf 123153758814280) (lf 122609976631447) (lf 122609976631447)) (node (lf 3162395) (lf 828753600028393480) (lf 3162395) (lf 3162395)) (lf 1080949679992504348)))) (node (node (node (node (lf 77978150488493595035746308) (lf 963856087936090140) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 24741897609229) (lf 123151745351732) (lf 24741897609229) (lf 24741897609229)) (node (lf 66526963769417) (lf 963886875604074580) (lf 66526963769417) (lf 66526963769417)) (node (lf 3506485) (lf 7969885227341442498568) (lf 3506485) (lf 3506485))) (node (node (lf 112710479126669) (lf 954857684640038952) (lf 112710479126669) (lf 112710479126669)) (node (lf 483373) (lf 981884780365168694) (lf 483373) (lf 483373)) (node (lf 7181492323) (lf 1130514566271811592) (lf 7181492323) (lf 7181492323)) (node (lf 3408241) (lf 882806691967041556) (lf 3408241) (lf 3408241))) (node (node (lf 118209782145171) (lf 1035951066443415592) (lf 118209782145171) (lf 118209782145171)) (node (lf 47834058006599) (lf 131948912115770) (lf 47834058006599) (lf 47834058006599)) (node (lf 16108085478) (lf 138001863180320) (lf 16108085478) (lf 16108085478)) (node (lf 112159514787892) (lf 891813892295540772) (lf 112159514787892) (lf 112159514787892))) (node (node (lf 35736342732817) (lf 8265096202707324796972) (lf 35736342732817) (lf 35736342732817)) (node (lf 5839167571) (lf 8412670166292385923136) (lf 5839167571) (lf 5839167571)) (node (lf 2056413) (lf 1103503967784779846) (lf 2056413) (lf 2056413)) (lf 1026943869403299936))) (node (node (node (lf 7158066364012550996100) (lf 864776897476165660) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12819226795) (lf 963886874261880884) (lf 12819226795) (lf 12819226795)) (node (lf 1558297154224209946) (lf 1035944470984310868) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3490121) (lf 738667307118886924) (lf 3490121) (lf 3490121))) (node (node (lf 1433745) (lf 123151745187880) (lf 1433745) (lf 1433745)) (node (lf 106115691372703) (lf 981884780365283382) (lf 106115691372703) (lf 106115691372703)) (node (lf 15369543845) (lf 1103489670241091596) (lf 15369543845) (lf 15369543845)) (node (lf 3539321) (lf 91269531746326) (lf 3539321) (lf 3539321))) (node (node (lf 118759605043336) (lf 954857684640104492) (lf 118759605043336) (lf 118759605043336)) (node (lf 1477229061188665412) (lf 1035945568885194810) (lf 1477229061188665412) (lf 1477229061188665412)) (node (lf 1666396739890462770) (lf 138001058676774) (lf 1666396739890462770) (lf 1666396739890462770)) (node (lf 136347495333899) (lf 7969903260431649685546) (lf 136347495333899) (lf 136347495333899))) (node (node (lf 15235063971) (lf 1026915281496997932) (lf 15235063971) (lf 15235063971)) (node (lf 46734814781461) (lf 9150593972437638709312) (lf 46734814781461) (lf 46734814781461)) (node (lf 3449251) (lf 8190984947447971807240) (lf 3449251) (lf 3449251)) (lf 85770363011100))) (node (node (node (lf 13221601413) (lf 9150503880653881835548) (lf 13221601413) (lf 13221601413)) (node (lf 3557072917) (lf 1008926169741606964) (lf 3557072917) (lf 3557072917)) (node (lf 14832804045) (lf 1117012562409242714) (lf 14832804045) (lf 14832804045)) (node (lf 3424599) (lf 108861046964236) (lf 3424599) (lf 3424599))) (node (node (lf 1812111379) (lf 131948912001064) (lf 1812111379) (lf 1812111379)) (node (lf 5033746499) (lf 9150548930943806783542) (lf 5033746499) (lf 5033746499)) (node (lf 9076870067985174806694) (lf 1103500665894404116) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 85771235524636) (lf 108861986488346) (lf 85771235524636) (lf 85771235524636))) (node (node (lf 2214830107) (lf 94562832302124) (lf 2214830107) (lf 2214830107)) (node (lf 182524098199620) (lf 123153758814266) (lf 182524098199620) (lf 182524098199620)) (node (lf 9224480056518695862450) (lf 1130512369530224682) (lf 9224480056518695862450) (lf 9224480056518695862450)) (node (lf 119856096297018) (lf 882809992917844030) (lf 119856096297018) (lf 119856096297018))) (node (node (lf 125355399856260) (lf 1080963973643681844) (lf 125355399856260) (lf 125355399856260)) (node (lf 9003002018649834291348) (lf 1080980466318344264) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3244303) (lf 8191029983444245594120) (lf 3244303) (lf 3244303)) (lf 819740897712701468))) (node (node (node (lf 9740061023700435124228) (lf 8486511165991677591580) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 9076653869361651925142) (lf 125352782102580) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123160269373598) (lf 1103458883646619656) (lf 123160269373598) (lf 123160269373598)) (node (lf 3457381) (lf 7305604288900155785236) (lf 3457381) (lf 3457381))) (node (node (lf 117108525670547) (lf 954875276826345512) (lf 117108525670547) (lf 117108525670547)) (node (lf 117111747289283) (lf 963875879145439290) (lf 117111747289283) (lf 117111747289283)) (node (lf 16175177957) (lf 1130494776270176282) (lf 16175177957) (lf 16175177957)) (node (lf 117656804573224) (lf 14496235552) (lf 117656804573224) (lf 117656804573224))) (node (node (lf 2214846491) (lf 8043645201829859950636) (lf 2214846491) (lf 2214846491)) (node (lf 8707854107422429315212) (lf 981890277923422272) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16712130775) (lf 16443490398) (lf 16712130775) (lf 16712130775)) (node (lf 954875280248963148) (lf 8191246189211708604484) (lf 954875280248963148) (lf 954875280248963148))) (node (node (lf 162730472685604) (lf 105557948629044) (lf 162730472685604) (lf 162730472685604)) (node (lf 9076798002144061571270) (lf 136347898544200) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3178785) (lf 93467615510536) (lf 3178785) (lf 3178785)) (lf 7084369465202851627036)))) (node (node (node (node (lf 1335429) (lf 85769020981276) (lf 1335429) (lf 1335429)) (node (lf 129753983303844) (lf 131948912115764) (lf 129753983303844) (lf 129753983303844)) (node (lf 136904298930391) (lf 9150566961834990714964) (lf 136904298930391) (lf 136904298930391)) (node (lf 3522871) (lf 6051198665889813790732) (lf 3522871) (lf 3522871))) (node (node (lf 112711552835717) (lf 1035922479140667432) (lf 112711552835717) (lf 112711552835717)) (node (lf 532509) (lf 100062672142390) (lf 532509) (lf 532509)) (node (lf 15504007363) (lf 1130525561388253192) (lf 15504007363) (lf 15504007363)) (node (lf 3506545) (lf 7305793440084505690132) (lf 3506545) (lf 3506545))) (node (node (lf 14563860629) (lf 125352782102568) (lf 14563860629) (lf 14563860629)) (node (lf 98531217821735768226848774) (lf 1008918473160097850) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1974385) (lf 138004682096672) (lf 1974385) (lf 1974385)) (node (lf 117653515960331) (lf 7969885242734605287460) (lf 117653515960331) (lf 117653515960331))) (node (node (lf 10625756950164884652048) (lf 8265105209906579554348) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 14430150867) (lf 8265105220901695832128) (lf 14430150867) (lf 14430150867)) (node (lf 137455329968348) (lf 1130525565817438282) (lf 137455329968348) (lf 137455329968348)) (lf 1035953267681312868))) (node (node (node (lf 2483101701) (lf 954848888547246108) (lf 2483101701) (lf 2483101701)) (node (lf 16040583343) (lf 116555346772020) (lf 16040583343) (lf 16040583343)) (node (lf 122610245066907) (lf 1080980467258097748) (lf 122610245066907) (lf 122610245066907)) (node (lf 3260747) (lf 891789696731185164) (lf 3260747) (lf 3260747))) (node (node (lf 1433735) (lf 131948911951912) (lf 1433735) (lf 1433735)) (node (lf 105565935485086) (lf 918834386655871030) (lf 105565935485086) (lf 105565935485086)) (node (lf 61029808365639) (lf 1103500665357533196) (lf 61029808365639) (lf 61029808365639)) (node (lf 3359103) (lf 108861718052886) (lf 3359103) (lf 3359103))) (node (node (lf 85232590831888008332066826) (lf 1026915279751774252) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 50033081294923) (lf 117656200593466) (lf 50033081294923) (lf 50033081294923)) (node (lf 2007251) (lf 1103490771497566246) (lf 2007251) (lf 2007251)) (node (lf 100064618414134) (lf 14497022040) (lf 100064618414134) (lf 100064618414134))) (node (node (lf 12013887651) (lf 1116987274044571692) (lf 12013887651) (lf 12013887651)) (node (lf 12544182333624451366932) (lf 9150620994035402981440) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3383707) (lf 81372987424776) (lf 3383707) (lf 3383707)) (lf 7084324429206577840156))) (node (node (node (lf 1105927) (lf 8412670146501176623132) (lf 1105927) (lf 1105927)) (node (lf 34638307581975) (lf 1080983764853276724) (lf 34638307581975) (lf 34638307581975)) (node (lf 53332690034775) (lf 1035951066711900256) (lf 53332690034775) (lf 53332690034775)) (node (lf 3473755) (lf 882806691430170636) (lf 3473755) (lf 3473755))) (node (node (lf 14161191059) (lf 918839882200645672) (lf 14161191059) (lf 14161191059)) (node (lf 15235326147) (lf 1008906379203444790) (lf 15235326147) (lf 15235326147)) (node (lf 16712081637) (lf 1103472078725873686) (lf 16712081637) (lf 16712081637)) (node (lf 963856091224653852) (lf 972878684917268506) (lf 963856091224653852) (lf 963856091224653852))) (node (node (lf 2214830101) (lf 981879282807029804) (lf 2214830101) (lf 2214830101)) (node (lf 13758980293) (lf 125352782102586) (lf 13758980293) (lf 13758980293)) (node (lf 2023543) (lf 1130534359763107882) (lf 2023543) (lf 2023543)) (node (lf 9060565050) (lf 999906881764573252) (lf 9060565050) (lf 9060565050))) (node (node (lf 30239724216359) (lf 4832313396) (lf 30239724216359) (lf 30239724216359)) (node (lf 48934106488855) (lf 1026938369496236104) (lf 48934106488855) (lf 48934106488855)) (node (lf 3227925) (lf 9127067656) (lf 3227925) (lf 3227925)) (lf 918820090991247388))) (node (node (node (lf 221195) (lf 1026906485403975708) (lf 221195) (lf 221195)) (node (lf 12953526455) (lf 126452293746740) (lf 12953526455) (lf 12953526455)) (node (lf 53332690018337) (lf 1130485978969063432) (lf 53332690018337) (lf 53332690018337)) (node (lf 3408231) (lf 101165002129428) (lf 3408231) (lf 3408231))) (node (node (lf 117108525670533) (lf 963886874261880872) (lf 117108525670533) (lf 117108525670533)) (node (lf 117111747289221) (lf 1035933474257109050) (lf 117111747289221) (lf 117111747289221)) (node (lf 15906676909) (lf 1103490770692259866) (lf 15906676909) (lf 15906676909)) (node (lf 94567328546860) (lf 891817184522125344) (lf 94567328546860) (lf 94567328546860))) (node (node (lf 2080595991) (lf 864785693569187884) (lf 2080595991) (lf 2080595991)) (node (lf 6375989319) (lf 1080969471201968192) (lf 6375989319) (lf 6375989319)) (node (lf 16577650871) (lf 138001461477438) (lf 16577650871) (lf 16577650871)) (node (lf 963886874261880843) (lf 8191264204709729747014) (lf 963886874261880843) (lf 963886874261880843))) (node (node (lf 58827831877675) (lf 981890277923356724) (lf 58827831877675) (lf 58827831877675)) (node (lf 9076798002144061472918) (lf 9150548943038434689100) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3162407) (lf 111059801817096) (lf 3162407) (lf 3162407)) (lf 7896026204447548293148)))) (node (node (node (node (lf 1335431) (lf 864776895194464284) (lf 1335431) (lf 1335431)) (node (lf 1433647) (lf 963882476215304244) (lf 1433647) (lf 1433647)) (node (lf 16711885013) (lf 1008922873220038740) (lf 16711885013) (lf 16711885013)) (node (lf 3547567) (lf 7969660049559096819724) (lf 3547567) (lf 3547567))) (node (node (lf 7527046280383705464964) (lf 100059182432296) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1564735) (lf 7822284278442500816950) (lf 1564735) (lf 1564735)) (node (lf 195719848542276) (lf 137998104789004) (lf 195719848542276) (lf 195719848542276)) (node (lf 3506547) (lf 8191264177221939052564) (lf 3506547) (lf 3506547))) (node (node (lf 12416360585) (lf 131948912394280) (lf 12416360585) (lf 12416360585)) (node (lf 126457193447558) (lf 112158642372666) (lf 126457193447558) (lf 126457193447558)) (node (lf 1974511) (lf 1103489671851704356) (lf 1974511) (lf 1974511)) (node (lf 123154631229492) (lf 108862791794726) (lf 123154631229492) (lf 123154631229492))) (node (node (lf 3422855203) (lf 8486484153190006341676) (lf 3422855203) (lf 3422855203)) (node (lf 14698602707) (lf 963875881829974080) (lf 14698602707) (lf 14698602707)) (node (lf 1720444884563509310) (lf 5460866824533992112136) (lf 1720444884563509310) (lf 1720444884563509310)) (lf 85765799608348))) (node (node (node (lf 4630683653) (lf 85769021095964) (lf 4630683653) (lf 4630683653)) (node (lf 3959857203) (lf 981902372551442484) (lf 3959857203) (lf 3959857203)) (node (lf 9224362949183415074970) (lf 8412724221582542372950) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3375445) (lf 828752500785184780) (lf 3375445) (lf 3375445))) (node (node (lf 1140957193) (lf 864791188308672552) (lf 1140957193) (lf 1140957193)) (node (lf 4362592289) (lf 8265096208204882935862) (lf 4362592289) (lf 4362592289)) (node (lf 13208400238163494748198) (lf 1130494775867523092) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3473791) (lf 7305793441184017317910) (lf 3473791) (lf 3473791))) (node (node (lf 711654513434574986) (lf 1116987273641361452) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 99739700883462732043010058) (lf 1080983764853276730) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2023635) (lf 1130522264866586662) (lf 2023635) (lf 2023635)) (node (lf 4832313355) (lf 111063828348996) (lf 4832313355) (lf 4832313355))) (node (node (lf 29140078370853) (lf 918834384642424884) (lf 29140078370853) (lf 29140078370853)) (node (lf 117112149942421) (lf 1035940071326974024) (lf 117112149942421) (lf 117112149942421)) (node (lf 3260681) (lf 7969660047360073564168) (lf 3260681) (lf 3260681)) (lf 8043555121041219354652))) (node (node (node (lf 581639) (lf 954848891365916700) (lf 581639) (lf 581639)) (node (lf 101717107957927) (lf 1035951066443415604) (lf 101717107957927) (lf 101717107957927)) (node (lf 69825364451415) (lf 1080987063388291168) (lf 69825364451415) (lf 69825364451415)) (node (lf 3375457) (lf 7453376395475658784780) (lf 3375457) (lf 3375457))) (node (node (lf 14161240211) (lf 1035933474257109032) (lf 14161240211) (lf 14161240211)) (node (lf 15235375299) (lf 1026920777712959542) (lf 15235375299) (lf 15235375299)) (node (lf 16644964580) (lf 16845553686) (lf 16644964580) (lf 16644964580)) (node (lf 1035913685262712860) (lf 8191327230915257237530) (lf 1035913685262712860) (lf 1035913685262712860))) (node (node (lf 121506572230797) (lf 94565114003500) (lf 121506572230797) (lf 121506572230797)) (node (lf 121509793849541) (lf 136347495776314) (lf 121509793849541) (lf 121509793849541)) (node (lf 8121147447) (lf 16443277380) (lf 8121147447) (lf 8121147447)) (node (lf 136347495383051) (lf 1071965575314260038) (lf 136347495383051) (lf 136347495383051))) (node (node (lf 88859811084653856798556166) (lf 119852807700532) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 103367511405016791359471638) (lf 117656200593480) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3227927) (lf 972852292208558088) (lf 3227927) (lf 3227927)) (lf 1008892084880834588))) (node (node (node (lf 1269899) (lf 85770363551772) (lf 1269899) (lf 1269899)) (node (lf 136352328261814) (lf 1117024657037197364) (lf 136352328261814) (lf 136352328261814)) (node (lf 15101321437) (lf 16442785800) (lf 15101321437) (lf 15101321437)) (node (lf 3441003) (lf 999880487445200916) (lf 3441003) (lf 3441003))) (node (node (lf 10256632915856606773254) (lf 1117009263874179112) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 954875284410613892) (lf 105561572507706) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 62129856929895) (lf 134701180551200) (lf 62129856929895) (lf 62129856929895)) (node (lf 1026915279751708683) (lf 7969741127546529169444) (lf 1026915279751708683) (lf 1026915279751708683))) (node (node (lf 6375596055) (lf 954857684640268332) (lf 6375596055) (lf 6375596055)) (node (lf 15101173905) (lf 7896125303430559924288) (lf 15101173905) (lf 15101173905)) (node (lf 206716307161176) (lf 1130522266477199422) (lf 206716307161176) (lf 206716307161176)) (lf 116555346771979)) (node (node (lf 90068884532267569981440010) (lf 105560230330420) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 48934106603593) (lf 8486529206778466173004) (lf 48934106603593) (lf 48934106603593)) (node (lf 3408169) (lf 891813890416492552) (lf 3408169) (lf 3408169)) (lf 8486322014807327686684))))) (node (node (node (node (node (lf 286739) (lf 85766739279900) (lf 286739) (lf 286739)) (node (lf 95668988559498) (lf 116553870278708) (lf 95668988559498) (lf 95668988559498)) (node (lf 53332287332425) (lf 1117004866230616140) (lf 53332287332425) (lf 53332287332425)) (node (lf 3522861) (lf 7969849198544423469064) (lf 3522861) (lf 3522861))) (node (node (lf 81000833945388945089052676) (lf 864785690750451752) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11584834533905444192282) (lf 918834384642457654) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 6913040483) (lf 1130511267736879112) (lf 6913040483) (lf 6913040483)) (node (lf 3285391) (lf 107762072190996) (lf 3285391) (lf 3285391))) (node (node (lf 12282224791) (lf 1117012562409111592) (lf 12282224791) (lf 12282224791)) (node (lf 1630279) (lf 123151745351738) (lf 1630279) (lf 1630279)) (node (lf 69826438291503) (lf 16443179040) (lf 69826438291503) (lf 69826438291503)) (node (lf 9060286516) (lf 108862657576996) (lf 9060286516) (lf 9060286516))) (node (node (lf 12819095703) (lf 9150503889449974857772) (lf 12819095703) (lf 12819095703)) (node (lf 16107798672) (lf 918839885556187200) (lf 16107798672) (lf 16107798672)) (node (lf 1121531563521802424) (lf 1130525565414785092) (lf 1121531563521802424) (lf 1121531563521802424)) (lf 1035945568885194763))) (node (node (node (lf 1335443) (lf 8265006121918684200988) (lf 1335443) (lf 1335443)) (node (lf 7449468967) (lf 1080976068271767604) (lf 7449468967) (lf 7449468967)) (node (lf 52232909840411) (lf 1035944469642133588) (lf 52232909840411) (lf 52232909840411)) (node (lf 3342663) (lf 7231817308207136849932) (lf 3342663) (lf 3342663))) (node (node (lf 1187979) (lf 116553870114856) (lf 1187979) (lf 1187979)) (node (lf 96114251527134608856825886) (lf 8486367065097252634678) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 15369789637) (lf 16845471756) (lf 15369789637) (lf 15369789637)) (node (lf 3449251) (lf 90170020102166) (lf 3449251) (lf 3449251))) (node (node (lf 118757323341960) (lf 864785690750517292) (lf 118757323341960) (lf 118757323341960)) (node (lf 40136939708425) (lf 1117009263874179130) (lf 40136939708425) (lf 40136939708425)) (node (lf 811091) (lf 1130496976098770982) (lf 811091) (lf 811091)) (node (lf 131948911951883) (lf 7969885243834116915238) (lf 131948911951883) (lf 131948911951883))) (node (node (lf 11208532131) (lf 9150593961442522431532) (lf 11208532131) (lf 11208532131)) (node (lf 8043744303020015894674) (lf 8412724209487914467392) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3260675) (lf 76974940848136) (lf 3260675) (lf 3260675)) (lf 981870486713860124))) (node (node (node (lf 13221568645) (lf 8043699236229295472668) (lf 13221568645) (lf 13221568645)) (node (lf 12282388627) (lf 1080981565829988404) (lf 12282388627) (lf 12282388627)) (node (lf 15101305045) (lf 9150593986731289870426) (lf 15101305045) (lf 15101305045)) (node (lf 3539285) (lf 8191102043237306908684) (lf 3539285) (lf 3539285))) (node (node (lf 1187977) (lf 117653516009512) (lf 1187977) (lf 1187977)) (node (lf 1581240) (lf 954863185017077814) (lf 1581240) (lf 1581240)) (node (lf 16577781959) (lf 1130507970007253012) (lf 16577781959) (lf 16577781959)) (node (lf 116557292929035) (lf 882790193923620890) (lf 116557292929035) (lf 116557292929035))) (node (node (lf 1286173) (lf 8412535047308448284716) (lf 1286173) (lf 1286173)) (node (lf 119860459298954) (lf 123152416636986) (lf 119860459298954) (lf 119860459298954)) (node (lf 1859795) (lf 16845717546) (lf 1859795) (lf 1859795)) (node (lf 117653516009483) (lf 122059079008326) (lf 117653516009483) (lf 117653516009483))) (node (node (lf 125905692565637) (lf 1026920777309929524) (lf 125905692565637) (lf 125905692565637)) (node (lf 9003002018649834406036) (lf 1026937269984591944) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3260685) (lf 828744803935240200) (lf 3260685) (lf 3260685)) (lf 8855211860285916020764))) (node (node (node (lf 1122313) (lf 9150566931048665137180) (lf 1122313) (lf 1122313)) (node (lf 105015642742935) (lf 125351439925300) (lf 105015642742935) (lf 105015642742935)) (node (lf 123710025195679) (lf 1035953267077333092) (lf 123710025195679) (lf 123710025195679)) (node (lf 3375461) (lf 84672327663636) (lf 3375461) (lf 3375461))) (node (node (lf 10182981046450943836164) (lf 125351037042728) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 55530505183301) (lf 105557948629050) (lf 55530505183301) (lf 55530505183301)) (node (lf 1630363545428901930) (lf 1130514567211335702) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 9060286504) (lf 1507360) (lf 9060286504) (lf 9060286504))) (node (node (lf 990878240020267148) (lf 7527136367765052981292) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 13758931085) (lf 918839882200711232) (lf 13758931085) (lf 13758931085)) (node (lf 7986798647) (lf 16845979722) (lf 7986798647) (lf 7986798647)) (node (lf 112159246352456) (lf 7969876249829001691198) (lf 112159246352456) (lf 112159246352456))) (node (node (lf 1035927981061849222) (lf 131948912001076) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 135804653068487) (lf 1117018059967332424) (lf 135804653068487) (lf 135804653068487)) (node (lf 3195163) (lf 7231871349203642138632) (lf 3195163) (lf 3195163)) (lf 1116978477548339228)))) (node (node (node (node (lf 1106053) (lf 981870486714007580) (lf 1106053) (lf 1106053)) (node (lf 1351104630041640972) (lf 125351037042740) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 123709622509781) (lf 8855401042256591503444) (lf 123709622509781) (lf 123709622509781)) (node (lf 3522869) (lf 8191246156226359771144) (lf 3522869) (lf 3522869))) (node (node (lf 112711552868493) (lf 963864884028997672) (lf 112711552868493) (lf 112711552868493)) (node (lf 483357) (lf 1008906378532044854) (lf 483357) (lf 483357)) (node (lf 15504023779) (lf 1103500665089097736) (lf 15504023779) (lf 15504023779)) (node (lf 3441009) (lf 891813891221798932) (lf 3441009) (lf 3441009))) (node (node (lf 7896026205551422750854) (lf 123152416636968) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 56630687899719) (lf 136347495497786) (lf 56630687899719) (lf 56630687899719)) (node (lf 16108085422) (lf 138001997414432) (lf 16108085422) (lf 16108085422)) (node (lf 116553870114827) (lf 999900283352629284) (lf 116553870114827) (lf 116553870114827))) (node (node (lf 53330676293661) (lf 8486457131592242069548) (lf 53330676293661) (lf 53330676293661)) (node (lf 6107603027) (lf 8855392024062220468288) (lf 6107603027) (lf 6107603027)) (node (lf 2007277) (lf 1130525565549002822) (lf 2007277) (lf 2007277)) (lf 1035951068658057312))) (node (node (node (lf 1089541) (lf 8855301932278463594524) (lf 1089541) (lf 1089541)) (node (lf 16040452267) (lf 1008922871206674484) (lf 16040452267) (lf 16040452267)) (node (lf 1558295504352788506) (lf 1080980466318524500) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3162443) (lf 9395503116) (lf 3162443) (lf 3162443))) (node (node (lf 1302667) (lf 125351036878888) (lf 1302667) (lf 1302667)) (node (lf 864796144030826654) (lf 1008906378532159542) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 130307497435301) (lf 1130511268005314572) (lf 130307497435301) (lf 130307497435301)) (node (lf 3187075) (lf 7305658333195195957270) (lf 3187075) (lf 3187075))) (node (node (lf 1269787) (lf 963864884029063212) (lf 1269787) (lf 1269787)) (node (lf 12101460469257547055112) (lf 117654858416186) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 2023669) (lf 1130507971215212582) (lf 2023669) (lf 2023669)) (node (lf 136348770959412) (lf 12752191550) (lf 136348770959412) (lf 136348770959412))) (node (node (lf 11476983971) (lf 1035922479409578028) (lf 11476983971) (lf 11476983971)) (node (lf 48933972254741) (lf 1008911878103760960) (lf 48933972254741) (lf 48933972254741)) (node (lf 3482023) (lf 8781280757807751200776) (lf 3482023) (lf 3482023)) (lf 774704901304713244))) (node (node (node (lf 11074183301) (lf 918820094346887196) (lf 11074183301) (lf 11074183301)) (node (lf 1387137825643986964) (lf 1026940568519524404) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 14832803997) (lf 1117012562812010586) (lf 14832803997) (lf 14832803997)) (node (lf 3359067) (lf 118756651761676) (lf 3359067) (lf 3359067))) (node (node (lf 1812127763) (lf 136347495383080) (lf 1812127763) (lf 1812127763)) (node (lf 13356277955) (lf 963870384271835190) (lf 13356277955) (lf 13356277955)) (node (lf 16175128805) (lf 1130534358286712852) (lf 16175128805) (lf 16175128805)) (node (lf 85765799510027) (lf 855785094605422618) (lf 85765799510027) (lf 85765799510027))) (node (node (lf 15944730714125) (lf 918828887084318764) (lf 15944730714125) (lf 15944730714125)) (node (lf 182524098199564) (lf 1035953265466703930) (lf 182524098199564) (lf 182524098199564)) (node (lf 2040053) (lf 1130514568553513002) (lf 2040053) (lf 2040053)) (node (lf 123154631229498) (lf 891817192172601406) (lf 123154631229498) (lf 123154631229498))) (node (node (lf 125355869642884) (lf 1116992771199516724) (lf 125355869642884) (lf 125355869642884)) (node (lf 1761367) (lf 1117009263874179144) (lf 1761367) (lf 1761367)) (node (lf 3260687) (lf 693629111553441800) (lf 3260687) (lf 3260687)) (lf 85765799706652))) (node (node (node (lf 9740205138888510980100) (lf 9150593952646429409308) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 9076626847213796245654) (lf 126450951569460) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123160269340830) (lf 1130480481410842632) (lf 123160269340830) (lf 123160269340830)) (node (lf 3506533) (lf 7969687075554907602964) (lf 3506533) (lf 3506533))) (node (node (lf 10537312389) (lf 1026932871938015272) (lf 10537312389) (lf 10537312389)) (node (lf 125907840311491) (lf 981890277923356730) (lf 125907840311491) (lf 125907840311491)) (node (lf 16175177933) (lf 1130496975293464602) (lf 16175177933) (lf 16175177933)) (node (lf 123154362794024) (lf 104465953177632) (lf 123154362794024) (lf 123154362794024))) (node (node (lf 2214846487) (lf 8265006130714777223212) (lf 2214846487) (lf 2214846487)) (node (lf 5302214727) (lf 1008911876090298432) (lf 5302214727) (lf 5302214727)) (node (lf 16712130743) (lf 16846143582) (lf 16712130743) (lf 16712130743)) (node (lf 1026932874287022156) (lf 7969903274725300846660) (lf 1026932874287022156) (lf 1026932874287022156))) (node (node (lf 1333088032240467976) (lf 918839882200645684) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 8191327264458147414166) (lf 8265096220299510841420) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3211553) (lf 12349145096) (lf 3211553) (lf 3211553)) (lf 819740898920677404)))) (node (node (node (node (lf 1597573) (lf 1080949679992553500) (lf 1597573) (lf 1597573)) (node (lf 129753983303820) (lf 136347495497780) (lf 129753983303820) (lf 129753983303820)) (node (lf 15101272279) (lf 8412724220483030745172) (lf 15101272279) (lf 15101272279)) (node (lf 3391803) (lf 81373255860236) (lf 3391803) (lf 3391803))) (node (node (lf 112711552966797) (lf 1080958476085461032) (lf 112711552966797) (lf 112711552966797)) (node (lf 434221) (lf 1116992771199549494) (lf 434221) (lf 434221)) (node (lf 15504007331) (lf 1130484879725854732) (lf 15504007331) (lf 15504007331)) (node (lf 3359091) (lf 7969876226739257507860) (lf 3359091) (lf 3359091))) (node (node (lf 12416376969) (lf 126450951569448) (lf 12416376969) (lf 12416376969)) (node (lf 98531217821735768159698950) (lf 112157300195386) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 24696987758) (lf 16443015204) (lf 24696987758) (lf 24696987758)) (node (lf 119852807651339) (lf 8781623046772594769956) (lf 119852807651339) (lf 119852807651339))) (node (node (lf 10625756967207516225552) (lf 8412679162496524402732) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 14698586323) (lf 8412679173491640680512) (lf 14698586323) (lf 14698586323)) (node (lf 69826438225983) (lf 1130534361910591562) (lf 69826438225983) (lf 69826438225983)) (lf 1117019160485757030))) (node (node (node (lf 4630585349) (lf 981870486714122268) (lf 4630585349) (lf 4630585349)) (node (lf 1071961176664260774) (lf 1080980466318344244) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 9224371956933029675210) (lf 1117009264277127252) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3391821) (lf 972854491231813644) (lf 3391821) (lf 3391821))) (node (node (lf 1433759) (lf 136347495333928) (lf 1433759) (lf 1433759)) (node (lf 864796144030826654) (lf 9150503894947532996662) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 61029808136231) (lf 1130534357749841932) (lf 61029808136231) (lf 61029808136231)) (node (lf 3383707) (lf 118757322850326) (lf 3383707) (lf 3383707))) (node (node (lf 85232590957989897477251082) (lf 1035922479140732972) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 58829979623499) (lf 1026940568519524410) (lf 58829979623499) (lf 58829979623499)) (node (lf 2007219) (lf 1130512369261789222) (lf 2007219) (lf 2007219)) (node (lf 963870384875814966) (lf 14899675230) (lf 963870384875814966) (lf 963870384875814966))) (node (node (lf 15235113123) (lf 100059450884148) (lf 15235113123) (lf 15235113123)) (node (lf 1531270608053633044) (lf 1035933475868033088) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3178761) (lf 828743704423596040) (lf 3178761) (lf 3178761)) (lf 774704902646890524))) (node (node (node (lf 73735) (lf 8486457122796149047324) (lf 73735) (lf 73735)) (node (lf 11437512784544503578662) (lf 1117012562409111604) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 69825498701915) (lf 8855473106447699329120) (lf 69825498701915) (lf 69825498701915)) (node (lf 3490139) (lf 891813890684928012) (lf 3490139) (lf 3490139))) (node (node (lf 10403111059) (lf 954868679756480552) (lf 10403111059) (lf 10403111059)) (node (lf 13624729795) (lf 9150593966940080570422) (lf 13624729795) (lf 13624729795)) (node (lf 16108011748) (lf 1130494776001740822) (lf 16108011748) (lf 16108011748)) (node (lf 981870489734168604) (lf 7305793443383040573466) (lf 981870489734168604) (lf 981870489734168604))) (node (node (lf 2214830093) (lf 1008900880973905964) (lf 2214830093) (lf 2214830093)) (node (lf 14832738507) (lf 1117019159478976570) (lf 14832738507) (lf 14832738507)) (node (lf 8523817079) (lf 2007224) (lf 8523817079) (lf 8523817079)) (node (lf 7114014731) (lf 1071964475802632260) (lf 7114014731) (lf 7114014731))) (node (node (lf 56628540153895) (lf 112155286782004) (lf 56628540153895) (lf 56628540153895)) (node (lf 52232641372183) (lf 117654858416200) (lf 52232641372183) (lf 52232641372183)) (node (lf 3277077) (lf 101164196823048) (lf 3277077) (lf 3277077)) (lf 954848888547082268))) (node (node (node (lf 352267) (lf 1035913684658733084) (lf 352267) (lf 352267)) (node (lf 136902151184567) (lf 131948912394292) (lf 136902151184567) (lf 136902151184567)) (node (lf 193520556818520) (lf 1130488177992351752) (lf 193520556818520) (lf 193520556818520)) (node (lf 3424615) (lf 882786895388737556) (lf 3424615) (lf 3424615))) (node (node (lf 954848892909928580) (lf 1026937269984591912) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 125907840311429) (lf 105560230330426) (lf 125907840311429) (lf 125907840311429)) (node (lf 15906480301) (lf 1130514567479771162) (lf 15906480301) (lf 15906480301)) (node (lf 94561892663307) (lf 972886377069330464) (lf 94561892663307) (lf 94561892663307))) (node (node (lf 4228112411) (lf 8855301941074556616748) (lf 4228112411) (lf 4228112411)) (node (lf 7449731143) (lf 1116998268757803072) (lf 7449731143) (lf 7449731143)) (node (lf 2039929) (lf 138003206307928) (lf 2039929) (lf 2039929)) (node (lf 1008922873824018516) (lf 8781560015069509140550) (lf 1008922873824018516) (lf 1008922873824018516))) (node (node (lf 90067113590792198824411146) (lf 1008911876090232884) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 9076798001593970114710) (lf 9150566957436944203852) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3227943) (lf 118756383326216) (lf 3227943) (lf 3227943)) (lf 8043600157037493141532)))) (node (node (node (node (lf 1597575) (lf 7527136358968959959068) (lf 1597575) (lf 1597575)) (node (lf 3154468903) (lf 981896874993221684) (lf 3154468903) (lf 3154468903)) (node (lf 16711950553) (lf 8486529211176512684116) (lf 16711950553) (lf 16711950553)) (node (lf 3162439) (lf 8191020978444014092300) (lf 3162439) (lf 3162439))) (node (node (lf 647185) (lf 3892740136) (lf 647185) (lf 647185)) (node (lf 35738356244535) (lf 7896071254737473241142) (lf 35738356244535) (lf 35738356244535)) (node (lf 195719848542244) (lf 1103472078054785036) (lf 195719848542244) (lf 195719848542244)) (node (lf 3252619) (lf 8191327227616722354196) (lf 3252619) (lf 3252619))) (node (node (lf 14563844233) (lf 136347495776296) (lf 14563844233) (lf 14563844233)) (node (lf 1035945575395639430) (lf 963886874261880890) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1974509) (lf 1103490771363348516) (lf 1974509) (lf 1974509)) (node (lf 125351036878859) (lf 118758396592166) (lf 125351036878859) (lf 125351036878859))) (node (node (lf 6644080675) (lf 981879283881033772) (lf 6644080675) (lf 6644080675)) (node (lf 14430134467) (lf 8412697187890150195264) (lf 14430134467) (lf 14430134467)) (node (lf 3162371) (lf 5534653800828964536328) (lf 3162371) (lf 3162371)) (lf 864776894657396764))) (node (node (node (lf 4630814725) (lf 1116978477548503068) (lf 4630814725) (lf 4630814725)) (node (lf 3959873587) (lf 1008923970718318644) (lf 3959873587) (lf 3959873587)) (node (lf 15101305051) (lf 9150593984532266614870) (lf 15101305051) (lf 15101305051)) (node (lf 3391829) (lf 7969732107153134878732) (lf 3391829) (lf 3391829))) (node (node (lf 2214731789) (lf 1026920777309929512) (lf 2214731789) (lf 2214731789)) (node (lf 12953567416) (lf 8412670160794827784246) (lf 12953567416) (lf 12953567416)) (node (lf 15504007367) (lf 16442884116) (lf 15504007367) (lf 15504007367)) (node (lf 3506559) (lf 8191237156723686408214) (lf 3506559) (lf 3506559))) (node (node (lf 8043492070650799079562) (lf 94566456131628) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 99740291233317385855918090) (lf 1117012562409111610) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 2023603) (lf 1103503965637296166) (lf 2023603) (lf 2023603)) (node (lf 112155286781963) (lf 118760409858116) (lf 112155286781963) (lf 112155286781963))) (node (node (lf 55528357437477) (lf 954863182198259764) (lf 55528357437477) (lf 55528357437477)) (node (lf 121510599237829) (lf 1117004865827602504) (lf 121510599237829) (lf 121510599237829)) (node (lf 3293449) (lf 5682272789415183171592) (lf 3293449) (lf 3293449)) (lf 8264916049926136627228))) (node (node (node (lf 1122439) (lf 8265105201110486532124) (lf 1122439) (lf 1122439)) (node (lf 105015777091751) (lf 123152416636980) (lf 105015777091751) (lf 105015777091751)) (node (lf 69825364418591) (lf 1117015860944126048) (lf 69825364418591) (lf 69825364418591)) (node (lf 3408225) (lf 7969885229540465754124) (lf 3408225) (lf 3408225))) (node (node (lf 1220629) (lf 105560230330408) (lf 1220629) (lf 1220629)) (node (lf 1613893) (lf 1026920779055136822) (lf 1613893) (lf 1613893)) (node (lf 61030076801099) (lf 138001058545686) (lf 61030076801099) (lf 61030076801099)) (node (lf 1116978478555529244) (lf 11006148640) (lf 1116978478555529244) (lf 1116978478555529244))) (node (node (lf 121506572181645) (lf 1080958476085575724) (lf 121506572181645) (lf 121506572181645)) (node (lf 130305886871749) (lf 8456585274) (lf 130305886871749) (lf 130305886871749)) (node (lf 8523800679) (lf 16845930564) (lf 8523800679) (lf 8523800679)) (node (lf 136348770959418) (lf 972888582535184458) (lf 136348770959418) (lf 136348770959418))) (node (node (lf 88859811120685952352403462) (lf 123151745237044) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 122610110881991) (lf 1117012562409111624) (lf 122610110881991) (lf 122610110881991)) (node (lf 3277079) (lf 828752500516749320) (lf 3277079) (lf 3277079)) (lf 1026906483658752028))) (node (node (node (lf 1400971) (lf 1116978477951549468) (lf 1400971) (lf 1400971)) (node (lf 4228341803) (lf 131949851967540) (lf 4228341803) (lf 4228341803)) (node (lf 15101321433) (lf 16845438984) (lf 15101321433) (lf 15101321433)) (node (lf 3457387) (lf 7969732111551181389844) (lf 3457387) (lf 3457387))) (node (node (lf 10256777031044682629126) (lf 1008923970718318632) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1026932878448541828) (lf 112155286896698) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 69826572574827) (lf 137999849668640) (lf 69826572574827) (lf 69826572574827)) (node (lf 94565113888779) (lf 93469494558756) (lf 94565113888779) (lf 94565113888779))) (node (node (lf 6375858207) (lf 1008900880974020652) (lf 6375858207) (lf 6375858207)) (node (lf 16174915729) (lf 8265060184905422045248) (lf 16174915729) (lf 16174915729)) (node (lf 25233924184) (lf 1130525565012131902) (lf 25233924184) (lf 25233924184)) (lf 1117009264881107028)) (node (node (lf 96218878664867) (lf 1080969471201902644) (lf 96218878664867) (lf 96218878664867)) (node (lf 66526426882133) (lf 9150611993433217990732) (lf 66526426882133) (lf 66526426882133)) (node (lf 3457321) (lf 909828288926007304) (lf 3457321) (lf 3457321)) (lf 819740901202378780))))))
set_option maxRecDepth 524288 in
private def p25646 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x31fc0fc80c120f11b0616290970306061c0c58cf90b1214e42a1828b14a6117422b8a452006297a328c28b13f9185635986508c230a2c84b909914f218442c48a530ac6163430a861d0d821674229845d08ae291452f84150905184611f86110d6e199c2c48a530ac642442c5825904ae03e40eb8a6f09a2299c50990951fae1ae435986170ca20a1c146828f03e610ac49c87e30432149c04b849d05ce289284ac58914a614e42a190948c23162452985630a72150c30886b504b2167407c909588a6117422b8a45212a297a84cc563047e162c145857b0d461acc30b8287051a07cc10a8938a12f0a2c53d5095882a0fc2352c6a70d493386679904319c1422e235908a8c7f1acc31f509191960a2c4594bbb85762eec8488b5ea1272bdc5ddd093053e0a945dd509395c60a84554509185462a52847c56108b21672846c1830571422e22b8cf8a0870604821415b80fa16240ad4fa580fa162401880331956331c0adc0d102b6050a67bc6b70d6a3f8a677ccef09c233da63bcfa518ed42260689016a00f13142894ceb8f5e1ece14587b2993702ac0579006992f33ac8448c970292326a844c153029632e2675ccbb19d6053c64e508784f609e41585085846a420e28e850ea1030ae413a82b4a0ff34440b78ce6a0cf2574145893899a3419c668816d19a541f60b58d0102da05bc677904319b141ee0fc9079814a18d43015077851624fa83ac0411fe541ce2c48d4f098e3532838c589068e41a41a58031010d41be34f85baa0db162464684c71911040e02c80a52072040a835c589079e0f5c2388d40a0d3162404084c7068e0d6c659506782de05d46754d399a7212dc6c450618d62170a809c52d2026199a088c11120c141960b6814b014a021c831c5c90d5e1702830c07b00820262088c58d0222058a82fc58d0082010c0b3505d86e60ddc6c445a58b4a416e2e680a4a0b31a7c31150578342077282acd63096e0b3418b501180f6162480850538a8a14e41379018a0a30b341eb8316a0971624825504f80ea01dc6788d471fe208b40138206a09b08b4103500b82da05bc678900b19b9412e1f48470a09316241b98377208f359c822c4c71ac5410e03e900aa083131c6c7503f80da000c07e4cdf808a3eaa19fc33f1ab2409c0e7823100c616342c4825f0572078c057818b030600ac0d38165069234146788ca71a32351c6b78d670296109c10687bc867f08c4031833f034e337a81ed039014916a62d480a4a0771a7c2ee50398bba1a7c2e645a98b52173a81bc07500ee33ba81ac503126d402635785d8867f0cfc118806319bf078c12f8d588bd701b405290090b6d0cfe2c5823100f640d410a8d730b120054015902f015605ac0c5809d01320d241a581471a8e009c80b807719be33c46b78d67019e0de421384e1067e17ac09a4cdf846240dc15c825f04ce337a81bc18719b940d60d78206a067070461e503180823e822d4c5a90bbe03f2817c23105720ad412f82c68beb1abc2fa502d85720ad4815c275058d40a635885e6a04f162c812c217043601fc1169020a047086c810c1a9040d18d635885ca8bd717ac3438634a03f17b40ca501d8b12406e03e8140999f333c0a5807b196d406616382b0a02f060c7f8501581fa01b42ec86af0b6d174e35885d2a0271adc34b41cf80fe073a808c35b068d403e35c867b8d6619ea2d5c5fb014a16ac2e8500b8b12402a0e7c22d0405072e0e58015039d403603e900b81ae0512804c6af0b91333e0a381490296333c65b900780920262802c58906ea0dc46c884c71b2d400e20b83f0a00302ac05682b88d23069c0f145af8b5e1a427ffc0ab015a3ff616382b49ff715e42d6c6a50b5a1a3c28b4ff98aae16d42cd4ff7802e00ac0e44ff5808e3e827f9c0c300e13fc62c48fef80fa05127c6c5571f190ace2ab857a85630acc05b82b09fdb10347dd45b38b6618520d9c5530822161a0d8c1b103661532046c45101193fae1d98fe98c8a15f42d8c5b10d553f9e7eb85b58b6a1ad27f2c5590af13f8e2ab859c9fc31a8c304c6b30c1116d62da86a10af93f7e2b2830f07b109de2b7854f04ee161a7eec959051624d27edc5570af93f660d5802c9faf158c2ce4fd58d6e18427e9c4770c7e1acc32f4fd181e2058a7e7c553072a104c22780f1078d3f3614889349f970e3c1d94fc98886165234dc69b0a59190635386408c9f1adc3274fc78c9e1adc3504fc58b5a184c12c4fc387b218f4324c6b70c91023604681649f8315042998f989f7f16647dec5170d6a1adc3454fbb8af23ee623b8fb78d4a1a9c3304fb58ac60a8c12b4fb387fa3ec61c683b0898f020416b8348897f1a1c2ef41ad897e131c2a641ab835606b42a64faf80ca0c6a7d6c08106913eae02f8070868702041a143f58a720fc459743ef87ea14f41f74fa988fa16527d3c0ab08d93e96646842719293e7604082d11f393e8e03282cf06393e8602f80c700e13e7e02f831c9f3b0d541a14f9b89ee150c29a8f9988a216527cbc57b093e3e5635186698d6619a27c9c4490b293e462a5853d0302060c1364f8f866e10ba7c6c57b0b361a847c5c6b70d693e26206857e9f0f15742be4f85905e0a3c57c4f8387320e6c0164f8188aa0e4c2144f7d88023df27bfcf7f080610145b74f7f96d610345ca41ed83ae07b27bec30f0659) (q (ReplayFast.packedGroup 6 0x5ac02b8001000600c407f861f03aa35bc05283d706e241a46b3461f879e02dc05980571a3235bc10f905707ae12cc1908d628bf305ac0608193032e001412882b1058e062c0ad8cf11ade052423a8cc1024235aa2ecc0c102b605ac02b81eb006a16dc2dd86af0d3e17642f8819719e2062c0b580cf01fe35bc2c4845508b2242201ac05703d600d403645df9a5600148538d2a8a0b033c03a85df0265077e15d81df0a0a094415890a68bbf16242f485e70d3e1ac42ee85ef01fe06541e7847308d5141615d81df04a20ac4060815b02d6015c2c68ced1a5e01d4067829f054634b4282814702c604cc07881210bd2179c5948d3d0d3e1ac42ee85ef01fe0fec0ca450582b633b405580af103605240a58cbd19420124090809b1a7a0d9c699832b1621077e6958005818205ac02b85c300ea425c2ec85df0d5e1a1c2db85cf0bf200140f5816b016e34640d0821f014a077c8248504800b03040b580b700ae0014036821f006a34622e1c15b19e1141625985131ae5056e2828d2b213640542e18cab02b5170e03b807300f2328c8088d4e82b7056c265d09b1a8d056e2df861f0bf6060c0b5805702b6000c7d280fd044240f20adc5bf202a187c2fd818302d602dc05980af00ae16240ad8143004e00a4064834901fa177c34385cf0c4a0294110822303ca35ec6c084b3099641446bc415b8b7e060c64e8147202a187c2fd812f19c205ac02b80a50b9217342e7815b0d5e1a7c34385c30bda177430c81f5020234146ad819508b20aa264ec2211ab5056e30f85fb02d6015c2c485c90b9a173c357869f0d0e17b42ee80fd0202032c0ad90ad198e065422c82891681056e64e815b1975170e05e90150c3e17ec0c1816b0166015c04285c50b861a7c35885dd0b96040405283cf07ae08841118d791b02132c1905015830a35ba6a4c4cb0a25187e30f818504a214146a0909b1aa604bc67080b7016602bc2c481e3005617841a48d9b09c2365230fc5051a56187c655c3790bc2401230fd09b0bf6060c80a861f0c461894357869f0d0e17042e685df207e352465582230bc2360281fd0150c461a7c2e6909b02d6015c8548d01018240fc03c85e1014a42be1148d54a1534054311869f0b9a05ac02b8077044216fc0525015a02a40fe84d82510bf606140c1904302d602dc05980af00ae162429c854303c607a4013802b02860d240a38d111af6353c0608077044202942e486af0bda13240c98d8907ee0a8c14f83d71669405684d82510bf604bc67080b70166015c80a84e103d212cc26490511a991a4605b80b30d21405612885fb016e02cc02b81e9096641442f084c91b212b4619383128bf7410c66e45e1816e401a282d04319ba14142dfc0c11a09141685490430306151429c81d104e604bc670818502d602dc02b85bf03d6356c6b78d051a32141434385df0be642b45468cc68b7f42a40b58ad1044a001602b85bf0cb617ec0ed8007000a40522dfc0570b7e178481f50ab86f24012568d0a92086060c2a2853903a209cc0c2816b015e015c2c48fa51a1235fc060806d0b6e16ec2de86af0d3e1a1c2ec85f1215a03f40808ad1019211648554a8d8b122b441508a8ca15b17cc2ef816b015e015c2c480fd0202032422a90ab8286051c0ca4cc782d602bc02b858901fa064c0648cc6a153060c82190a4a14f09546ad4cc7828e050a655c1831a1203040c28d7f02d6015c2c48cab198e032c07f83d71af2131c6bd807906e20292655c1831a1203040c28d7f02d602bc02b858902b60344655814300e6051c052837106ea41c46bd50a59ab6095466e4505843e068403b85cf0bf202940ef84b30a0a144c8028d9a82eb033c0ba8077050a09540999097207617a231ac00d014a18d42d04d199a32351c810c07f2041428e1a48d668c4f06a410b461b8c36189a850c28b100d418e83180a4a13f172c052509d9a8e0a146ad509b80fe184284cd06f0b89425e06780fca12b28641458b10a1272d041458a58a1230e4c22a842aa1170e3c1d846518ca241e6148828913c92d6e53b828b16b519463288af6a09f3fc406881689aeb0a2c5af4ce199e205040338d7519c209d4801d00313c9406614689e4a0170a2c4ae5003851227f26bac14119e2019c670827519e70a2c1488af699c3410c2a28539024a422413646178d66185a65cc057018205bc0c980fd207617c23aac4c91f451b0614588148d6b155c22b8fec8c2306bc11582068bff1a4c2ff45b1802601040b48142828305045dd90930a630a7416243f584f60b0a0fcc5b10c8905060fc853119c233cc2c487591aea03e41fa8611028a004c0a087550b1a1ad40b48ff3024d1ad62c48d7501f22cec5af86b5168e115c6bf846b08321b0413e46b5883e1ad413e461181f2162459d8b5f0a8606143088d7e87eb162459d8b5f0a8603447f881851afe117409083f48d8303e435a8d748a6340640fc89e505621b0429890430d6b162459d8b5f0a8609ec35a8b5c8a63162459d8b5f0b1a14c42a18cb902c620540708b23078e106c209908b168d1b068448cf08d6b0acc35086b70d6a3f8c229861188ba115c59783f5082e2d1a0fcc1f90516272a0fcc2890ca2184484882c520021b0415c80b1043a08b411882351a56074c6789017004e004c0e482091a0a34ac02d8d7319be413c8058d472092) (ReplayFast.packedGroup 6 0x2a541148177055201d400080570b1202942e6869f0c4617745af909b1a9e328c6a6904b03fa3362651d09b059a189600080570b1211c423683cf06220ca43124b5f952a0aa45af82a902ee08a403a8057014a173434f85dd194632ee00080570b1234dc8258cd703fb07f42384ca38452015c05285cd0d3e177414e80010b1211c41e78d632096040602b90a5020233725afc22902ee359c03a8057014a173434f8623000216241668b5f08e211b41e783110652328623f8d3c96bf0b3402b80a50b9a1a7c31180010b1212dc6508316952b0aa45af829d0002151429c8d551b2e01fc3088d431946170c19c904b04e633a45dd80cf04aa345454a81311971328e6aa807f0c22350c14e82a702ee01d400080570b1202942e6869f0c46328c6c8904b19d211c40678255079e040a651c0010b120b3465183291b3232ae23f846c9947000402b8589062232861e7847096bf2d7c64dc233200d2d7e1128b5f0c32130c6a346198c3224246a6461986de1862112c2251a552d7e000817700ea015c05285cd0d3e188c5af8d630b1211c41e7817700ea412c2618d270b4a3362261c22f0986144a5afc589000211c41e7846d00ae18641668317062212cc1948513045e189623f8d508c3324246a745a5819e095408142a99ade2d7c65586250b4a0aa4189c33f1ab50aa60bc8075050a328c040858906920b44164802b0442131c8558057014a35cc2e685cf0b2e1a7c34386230c320aa464d83131ac5326e12880630966079a189c057062516963128ca31956189464d8d73010216241a482d105920874263817900ea358c2d284b71a55326e3128ca316be32ac6b982230a72162431284c70a821334855817900ea015c05285cd0d3e358c64d8d731a5612dc1418b5899370204000858908ae3e7464d83470692007c16480b919420df4281850118b92d7e5af8d47197608b46ad4cbb9a8e18942c4808119752d7e2658b5e994740446514b5f995614e42c48625098e15042668081068e04bc2c685431ae6165c808828116be2d6427e8b6306f62d3422a8b3507ee0fb408a8165192e206a65dc20700560d2265bc03101112b4604085890692007c568850e995732ac6b74cb3896632be28e850c9957420c10e80b1084e05e403a85891ace131c1a3901106aa0d241648ca30a3a14342598d630b4b015c1ba85a51941328e05e8ca69943015c311831386260c9c6af4c9b8b1202041a4801f15a12a8603f8207003a2a82568c58901022b441a34aa18b1601fc5504003800601ba59dd083046a356a568c37f01712a861018207035202e4062821a951b01fc1178207005616241a44909845e420a45dc3cf01fd1a666a48d628d23366c1eb8ce8800316fc00045df8676177a18dc3cf0635187e02b80fe8bef133c0e645e199c233bc67d45df89c20d02282c221215d07f61e7815b819e03fa000c00102b6356c2f0833e82b700040ad90490bc235ca0fdc14b100d001e27081fd03f6001c14d8132867708841428009001604e419d81fc82b7056c000909b206e351c110816b00ae02942e786870c32173434f85dd02b633c4000909b1a8e0a140b580b7016602bc02b858b0bc235cc68285df1ade062466e80cf01fa141412881470292052c6608ca70d22085464d45dfa136351c11082850b12165c5a082a9084e09446b383490056078a2e1d05d1b220dbc6cb45ab8b9202920edc4c31ac5000605b90830002061c0ed82a7854e089c1148d2e854f350c1128d8083b716fc00081870bbe056c0b580b7015e015c0ed8d4319f634546c08d9b200a01d405285c90d5e16dc1538d55040e06a401a8d24854f056c67d807502d6015c80280a50b961ac430185e7015602bc2c48285034207dc1048ccf026604dc00184271b2e0d1c1a59065202232da0edc5bf0002061c2ef815b0b12076c6a08d7f19f20a9c6a982850b560dcc1bb90411b2916ae1538d530342056c67c807502d602bc02b8589014a172c2e686b10d3e180c31181fd09c2365426383491b1e0b2416884b715a2361a153c15b19f201d40b580b7016602bc02b8589040e00ac0cc81a90692348c6ca81eb06e616ac25984b7063a363a0edc5bf000205ac02b8379054e170c03a80a50b9a1a7c311861f1a5602dc2fb81db03d634622fbc0b7033634620edc37902d6015c03a80a50b9a1a7c2fb8187058a076c1288d5b0b2e1a6431281de8d3316245d28625884e359a153c15b054e33c230fc0b7015e015c2c48333069200ac16482d1040e352c693861f20e50a9e1bc85bf02d6015c03a80a50b9e1a1c30c85cd0d3e17dc31185c90d5e17040008187015e162415384c7068e0d241a582c905a2404431288bb0d3232cc0a59070917701d46998ca1006e052c043469980ea015c25b9057062601a41939065195d189602b8cff1a1e343430fc4b715a10a9e0b585890c4a0a9c30f8d7a854f165c14282bd054d18962c48d091a220a142708427167516ae2d581dc8003000466e461f884e17e627082831675177e000818919b9176635986990a5900060008d048b770a8445d41df8b122a3414f82a3168100162c48aa1174a0a9457740018bbe077c695818b0182056c0b580af00ae162400285d90bf217c42f9869f0d0e168c2dd85dd0bee173c000806d03aa074c6788d6f00ea033c052800d06e20b2485140018182))) (q (q (ReplayFast.packedGroup 6 0x410c261800b0c4a118415382c9027201e42c4807d0002051406485bf2086015c05285cd0d3e177402b8cdd000f001c695400b88c2000c6708103213607ec82185bf02b607ec2c4807d000205140688505060e170c02b833b08c6353c6658077006602942e486af0b6e01bc005846c88c7162403e8001028a032482185050006338402b8079026e02942e6869f0bba22ec238433b83f6162403e8001028a032482183070b86000c670805708c601e405285cd0d3e177409b833b09c21a4407f433b80ae0cec6a94137826e33a2231c0571a9e339c6ca807707ae0c52119cd671a8e13846b941038592410c26182c90b12000429c9043060e150c1198461054e0b2403e90430b7e1624000814501920c1c2e180570a1602942e6869f0bba118c23082a70592410c2c4807d0002051406485bf060e170c081450b8a8614e418383f70a82133403c8d9719ce365469c83d70f0d040e6b390a519ba169403c810288c316240008461059201f40a2801b0052142c18e8d628a17076c230cc9b0592410c26185bf210608bc2308d66898705ec0b88cd288c30b341b78079044a162403e8001028a03248218057014a172c2e686b10d3e16842ee8d4708c2118e66b906b01fd11862c4807d0002051406880c900ae06840068033198108ce238823308d90b260018cf08467105c1f941fb800617820efccd9197234020adc17b19d2339c09bc4e119b1001e12a80fc800716fc0018139210a000c09c80030002001c119869915a20022003cd5b026e000c00380010a8a14e40ad8d630c4a0dc46b7904b058a09cc002c1df0009056e001836f02b6359a09bc003026e04e68248d72826f000c6a38a8d09861862080c34b070d000e00380010b12000c0808d73026e189409c85f91a8d04e61168aa0826f0cfc6958d730b12150429c858b060e12dc2668c49167224140f5813703e613840fa8d67133a404410b41379a8e08b468c4101a10a000e003807500ae356c0bb81371ae608a405285cb0b9a173c2e886b10d3e1a1c32d85e70c0618c42ee86590d12000c6b186250202426c2ef8d46820301946ad8d73045205dc00380011a5604046b7846303f6165c6a383cf08c22a8423980ad0712145428584b30641000e6ad817700ea015c09b8d73045202942e6869f0c46001c00085890272426c6a3800308c60ca46b78cab1ad504e66b982c90c2104de64d8d5b02ee001c03a8057044a34ac05285cb0d62179c30181391ac6130c6a3909d026d04e66ad8177000e01d44848d47213a000c09c8329019a033c28746258b12411a080c0010b1211c41f483cf020118862ec86748c230c1c29c8541099a16246ad8d2b1ae635bc2cb84b71895000e03a8057193a02942e586b10bce172435785b703e6001c84e80028b4b35bc1eb8cdc88c7356c2318d728a27087c695450f99ba35ac08a8cc088c71624142859716810cee1eb80fe826f068419d8136868f1884188c6b10c610aa604083468007000c09c41fb8b2e118a003c5bf03f6001c1189007067d07ee18885890552000423883cf025e143c0fd8d6320963344824807500ae02942e6869f0bba3374067861e8a1f001c6b984c7846a00048164007800e356a18ac0a5207203fa189c23503b6144a188c0070622326c1894311855201d402b83111ae60ddc16481fb0c461a7c2e680a502da3412188c00716750b261bb83070b12000423883cf08da015c18882c9059a0cd469c800b06290cd62c48fac86230ddc2c4800108e20f3c236805706220c5c19484b7194107f648c891d0a0624820fdc2271a55001e2df800703f6162482241fb800e131c0adc0810b120d2416882852022163409781651abe329c682832703f5001e6b382a9098e001c0048589000211b41428373066a0ce458b81fd1ae608cc0ad41fd853a00042a285391ac6412c1398bbb058a2bda0adc37b0a1d00261b78d66800f131c1108177055201d400080570b1202942e585cd0d621a7c2f386030bba00240ad80071b12412c0fe8ce682b70024263822100ea05dc02b80a50b9a1a7c2ee82a902b6326c308415b8b12000423883cf00ae056c2d246118b120aa40008471079e131c110807502ee015c05285cd0d3e177465d82370b4a076c65745a59b22412c674423782ee01d42d24009898e088403a817700ae02942e6869f0c46172c35886030bce0a1415480010b1208dc003847108da0f3c00580090621002e194847f1b25002630185e700ea0024005813306770a6c0fb4007850a08840bb8075000d08de11b833b1936365a19dc4c7044201d40bb8057014a173434f86230b961ac430185e7055200042c4833b152a08cc238862508d908de6b384c7044201d40bb8057014a173434f86230b961ac430185e703e60a7415480010b120cec3088471046e0f3c6598316952b131c110807502ee015c05285cd0d3e188c2e586b10c06179c154833b0c2118961e7831108fe0ca46cc46118002015c2c4847108da0f3c1888317065212cc289847f1b31131e0bb82a900ea162454a84c70c22351c5468d6306ee35ca308c589000211c41e7808106920b4416484c7053a015c3128611151a0a9c05285cd0d3e188c6b98d6300ae0c4418b8327096e34ca312c589000202041a482c90666015c83986250c461a7c2e680a5043a2b442824a95952a2d7c1b98d6696bf) (ReplayFast.packedGroup 6 0x18c62a985948c5f113c2ca42d985b60b642a6462d871e10a2315d009203d189627882188c470654043861fa0c217ba30ec0e50c3316c42e242d5a0de16c481d82d500dd184e22683c68c2300c4036460f8a3e1652303c02b05fd18162a78594801b16ac80f400980120032108c2110b29180e22685948c0312b418042af819e05b42e285c7207612c407e819304a20aec15745f3810a17cc2e245fb818a0d9c04e45f9859e0c0216ac0e707fa03fa169c2d505a615322f9d06f00d9179e2cf84768a7f0e3c17283b084e30a2c072426984d214fc138400b80e6002a2f2c0bf20c917861b89050834305bc0d045df82de187a2eec073196d175e0008c768bab013c0e4406d80ae01b2037c05700dd04ce03a8132826b01d409a408580e6021218bc05d062d077602d81dc81ff016407f40fd80b203f219ec0790679021e0398086868301e41a045d18d4e1a6a2e7c6a70ced1736353864c8b971a9c30945c98d4e19aa2e1c6b30c6d16fe3598604887b1a7c21e45b18d3e17522d5c6af0b5510e635784388b4f1abc31745a58c3a183a2d1c61d0c0d168630e86008b3f199433145878cca195a296c6650c89144e332863a8a1f1994316450d8d2619fa285c6930cf11416349863889971a4c31544c78d2619b2230c6b708c1130e35b867289631a1c2f9443b8d6210ea231c69d0a59118634b852c801b169c006443d8b46003221dc5a1001910e62cf800c886f08b410343cd889e3f4205dc16d017506ce2b681b28797031c1c4409d80f602720f1c06303c50d16040834483cf018c0f341e580c607920f4c06303d1081e03f8206840301fc100420380fe080a102c07f04090f1e2a983c68793162421c43c58b1210ea1a4c58908790cee2c48436863b019418e410f80c2043a04dc07b0135026603d80988673154425843238aa60f32190c55307910c7e2a983c48637154c1e543138a9e161a09fc07d027d04f603e813c828701f40a142c980ca0c82153c00120d90a1616b8fae846f031c66f423380023252112c001192107ee0008c8c83ef000464441df8002321a0edc00118f505de0008c74828b00046384141800231ba088c0011905032610481c8817701d40668149026502962798594811313dc10a407180ca0c8a003c6af0bc90016002818d011205dc02f8071011205dc02f807d0b1a162480e814501a2001a002c00500c602240818177023a0294038c0ab00e10296044810302ee018c2c68007203900160028d5a800f3fcc0b44005811200040028c8d02ee3e82002c0892086151429c8273058a0014112812f0282044403c83390bf605ec06480ab0176001c05240c98112040c0bb8faa800f410c088807d0b120514064817b0b9a1a7c2ee80068343032c07e418d800232020bbc04300fa16342c485b0826f07047cb411180b2016c66b408999e2356c6b380890206132c1428111026d04e60d381cc826f031c0318070822316342c4858b0086010482f8047192e0db44078815066e2022044ccf11ab6359c04482c5026e062468285450a7209cc69590a5057a04e2044cd670222022209cc281150502261628225000231fc6958d05027235cc02f80891ade41d402d817700ea162465380bf014a173434f862308e20f3c11b8cdd209641520bac07f0b16408c10140898a8a14e40444111822201fc117820702ea02ac00e8015000201c463f41758b1601fc1178203040e06a410d801d000231fc06180b88223044405b90828223359c695805b026e0894162858908e211b40ef8d47050a03141e7847f000231fc6828d6b03f6068408881db031a35640ba811719b9076e57b833715d20d9c1bd8d5f0a1a2b9c19281da8343151429c836f0672358c57b904b04e62eea088c00118fe0684142805b02ee01d405282370b963374358860303ee082408841fb8a8a14e4002810b04e5077e2c681651a8e0a141e785891a0a329c05f814b102a206c407880506720a8c11b87eb021633720adc5cf014904de16281030a8a14e46b78089884e0224002811704e5040e0008c7e8113151429c826b05820012005d0630111000e3f582a31009000600085890006020409b4003801600042c482c900fa0514013904d0592410c08180031ae5002634385d6800700240018ce120fa138483f4103898e002a004c10300160024000902e801316fc00580010b12002410e82b505720aec12882c900fa410c80e8145028e009c06482070a26077a004c00b00021624164807d028a009c826800319c208cc0ad800b00120c4a0adc00319c2002c164815b045a08d4119415b8b1201f400081450192009c80e81472086002c02b82b50572081c15d825103be01dc05285c90b9a1abc34f85ed0bba064c07e8cd28017356c081800a826f0b240a280290691040e0018001066a00a47f88cf08017000c67084610206426c0fd904302b61184081909b03f6162403e8001028a034406480290b7e410c282800b00ae019c09b8d8919ce353c03b831b014a42ac1538d948637018c02b85cd0d3e177418d413788c2040c84d81fb0b1201f4000814501a2032401485bf20861414005805700ce01e409b80a50b860dc41b98d9b054f11c41ef8126826f000c670909b026e018c02b85cd0d3e177415384e11a9a0c6e18d80fe854f173434f85dd00c6015c6c880ff079e132418f41038592)) (q (ReplayFast.packedGroup 6 0x3446289866e9a1f15d41f64d0d88ae10a2684c4fd091a138a682c4f7012e085a680c41b16751a3e2e4868e8e07037c12746f9883a0c4a37ac6f50e061be23a6c6d10e9933fe0df84a4878b020403e8445078933ee28e838899f309242a64cf7882a335a37ac28d0de933be7c5859a88c7118c676c52d076133a6276859499cf39d4734814b1c311bd614586f499c315ec66ecbbb0d51336603d8cd3802201fc01181cd043123de03d807f042e084c27a86cc8ebf164c10b4703852e1c0a3a7c55d0af51d16223840f12091cbe739814b1c291c960df871d8912127a38cc0b1015e020415c80048e2313d40e6470d866e10a2368c08100fa11041cb83488d9b004401181cc8b6716cc2bd46ad9f8a1aea2d9c5b30d59006600c86d1051e0a2c366428388ae10aa046c39d069100663978021015e334c0878fcf0da202c400c807b00fa02343a28165088a0a2c388870d0e3a1c642048725010201fc03e83371e5a0a0c76d474580f601f422581648e67044c0b0472f8da200840578cd3021e01ec03e81610226335c145872e8da30084057810f11ee1b446698cd902261ccc66b875e8e6723dc3688021015e336406f810f1f9e1d14399807b00fa15740b2844508961d343a7838f08123faa66cc8f70da201ec03e816099af15b41894cd380f601f408a816099a315b420c831291ef0a6438148ed829e38da472c22b035e07920dbc8f711da0b9c47241b5836a06dc2a64347834e07921a0c36f059a0c5c1a383408873016c0cd8438999f157c2cd4ccb99ee1a8265ec4a50edf3e542bd476980c232f23b3c7690ece0ba43b7476985d60b943b44cc78b5e1aa2660c6410cf932f603283ee997701fc11680b8996f08c40f14ca7887616e218ac05906293286029802c993b125464dc5730a99321e27b808f042d31fe0c080d7021d198633084768b0f161c35f86550a1a13fc27185210b3131ee1528fe68aab114404b8168896b12d463d8289051631fc6438c7705160a3c144856f0ada15ac2aa853d13f627cc3e889b913ee112c152823f083e120c1e3845313e23f5c1c689fd0d7212342ec4c878ade31ec144828f05160a3463f856d0ad61554297853918ee27ec4f987d11372249c22c82a5211e1afc2cf8c870b2a13c464e4c87889e321c4f84c7f98ee280a63dcc770ad631ec2b7856d0aaa14bc29c8cb718fe0a4c14a8291124a1f3c4ed89b70546326c4ef8459211e1afc2cf8ca70b2a113c64389d8993731fc14882950f9e0a4c4928cb70ad631ec2aa852f0a72112c641859508a6329a63fccb713a6326c63f8af099370a5c4a58299100a15b4576856b18f61554297853908b232ec2cc86bf0b3e32842ca84f119362be265dc50315ed32862278aeb190f0fec23b4c7f93a60a5c4a58299100a32dc2b58c7b0a5e14e4225859509e232ea25ac56d0aaa037c63f8ca118ee32dc25a8c8705320a444028aed15f203c42808aeb198232f45784cc1992a116431e8f8b0b3132f663f8ca118ee32dc25a8c87052232ee57c8501053220142aa8c831973114c7df4c87896a328463b8cb718fe037c2b7856d0aaa14bc29c89db136e279c4e982a30a020a4c14a859b124a1f3c35c80f10c7e276464a838d13be0edc225859509ee13d44eb82eb13c112d66508c77196e037c2b7856d0a5e14e425a89db136e274c1518293052a24943e784f101e216544ec844b190e277a25acca118ee32dc63f80df0ade15b42aa852f0a720a6414b8291100a252c5418aed01e213c411d8aeb0b2a0e34222844b15de2bc422a8c9507f618f47c5864908c2166425a83d8996f2bf414889ea996727ac14b8962995f277c655c29712ad329e2788c9b13cd328e26a8382994331fc63b828d05160a3c14480df0ade15b42aa852f0a72249c4dc87d1140627cc15280f113e2321c4fb841f0896165424184f108a632764ff8c9b8a023efa64bc487093d32561c683fb0765321e1c68c869923121c644c669093d31fe2b58c8918fd32362cf86be99130a2c1448c7713f5321e1fd908f0766190435d4c83883e3206225848298ff15ac63dc9e305222bd463bc27b058d31d6223859498e3111c18f43c9873a0f22637c0d10279312e1cb831e989309ec18943058b12165217dc2fb002e0c125ddc5af0a352d7e062809c967711041cb83c696731a8c7ed4ad18c7e19a424e852707612a861c6863f07612a562a88594951b0e5c18d49218b86197a48ec10b0aea0fda48cc395064124262298598920b0e541e348bb85e60ce2273c4ff09cd205631f84590f0f197c23b47538aea042c20983f0885b115c21647218d4615f2052c5510149198632f86610c7e1a941d985230af91ade07a831a8d67124c248802c8d6310241d980df02d11abe07883c68d4f04840b1469f8e420a2c3a9469d8a0a195234dc07900e60d3a34cc07900ee1a4234bd0910ca61a942be4693870202e2348c48909d11a261c7842e8d0f08b4846467f80260722046c451011a02e403d81648cf30b3c7d746218c4212ea30fc1930c3e021233bc04d013519ce02781cc8cdb00e402c80bf0cda068480485c08cdb054c042466b8aa20732332c44b02d1198e32d8f4506563cea32dc32706523cfa32cc0410135195e0c080d70279193627b836c8c8b011c7d5417b82f6095407e463b873a10fc232833a8c7312042ca4637889a) (ReplayFast.packedGroup 6 0x29606783bb014a08cc38d83270652196c3c6847d1ee1196e119871b014a0c9c194865b0ed71db46c2465b800216543b3865a8e37029438d8d928ecf02a41b2876b070d1c6e119832b0776033c052871b08fa1d9c00080651aaa360c3074d5580021db4307476784660294032866301520e1c1dd80cf014a08cc38d847d00021db41b285948e37000405480651ef236341958f6d0ece1c6a3c7cccb05651e3600f800f07861e1622482fc84670eec06780a504661e346aa878f0f0a1db405483870ed63ea26aac0a9070e1e1423e805f191e183a664c00f16be324e27885948f1b02943c6805f1bee1e3e3c7879180be01946f9478f80be0c946f8478d8776033c05282330f0a0d943b68fa88f0b02cc03280610a8614e42c483f308e11de602f81028eef132c198476d803e003c2a98551060108ce032805f1c22383c1928e0b04661d9e00f800f06c60f0c17e423380be01947078e11064a382c1198c9301521c6e307859506ca0e1a052c3bb019e017c052847f0242380236cc7670eda0b9c3bc40a58776033c36c80a48ddf16541acc0a90a3e0d641c346d9864e019423f86d8814b0eec067847f01491b660908f5a814b120420d80a502423d52330c38709e61372052c001003e003c18080a505f90eee33086e70f221c6c1dd83f90db21e3c18785590f0215e4351863f0dde0c9c1fc841307721dda36cc0cf0e360eec36c86ef80be37bc067812107751b66054801f001e1b641e08301099e0e2236cc32702423cc21ddc6d90cc21b9c3c880a900c6017c3bb840b0dde37ac1dd8e0905d21e143c643bb8cc21b9c3c8877708160b7c1dd857e8f0b0e2467d84cf0f0a1e3a377c6610dce1e443bb840b0e36196c30080630ddd1c6e33086e70f22033c03286d90eee102c7a281211a9d1bbe6ad86ee8db3198406780f10db20a6438d43bb9abe1a8a067cd891ade0c9c0678cc900be05146aa40cf9ade0c9c1948d951992017c0a2806300c2015474f8e831cc63a642408e7d018236641a5836506aa033c74e8e7106de0b34138842306760cf41dd86330c0241bc01a8e809b33007c0078d9788360bf2067c0cf02de03041a5835506ce3a7470f836f029635ea6cac05f00c2069623f8126834706940d184609b0f15e4395c4610d41198602f84730cc21cac6da4d6f80be36d2395c4730e5534ee00d800f089a114407b47978a8e14ec1f9472b8cc21cac090877f80be37ba395c6610dce1cac3cb840d080e1dfa3cbc05f1bed1cae0548385089a35bc3bd86308de3137426d848f067119863308d8702421cac1948d8101520e243958329064e361c3738063003a36543cb8d3b1b2e1bc425686729b2f33ec7b94d9580c6007426786730de31bc46adcf0903d63c7a69dc329064e35bc0548063096e34ec6ad8f228e57361c3738d93081a101c3bf80f10e560a6436f4d9380ca3d126c8c77b0b29356e1c2877b1ab5361e6c38d889b1f11344824d8980ca3a226c3cd6f064e33246aa4d819f7215fa664c01f001e154c2a88301199135560548385071235547434d7f86ae183a2f5c0310bd519866b780a900ca19847478cc307120e141938e8d1aab0d8c307466180c2017c09586610dce10841e080b30dd611bc7aa46eb80ca0c9c799466187f2104c6a783270cc21bac7988601803e003c30046eb9aa63552330c6e70de219843754d4d895a35326bdc0730062021c2e285c120de40ec2d5806d03aa03f230cc1530c3135e66bc8ec9029e38d26bcc153029238a2327c44304e118f62ab859888570b3419e42718166006c7cc813e81770e3c1d8863d0c9e10ac0a48271017535ce22085949adf02cc02f858908da08ca6b5c7891b6636740a58db08f131e246d1814f1b9d1e260a981491b411dae00f800f09de12ac17f4619810e18640734765890e127239dc38d1fbd1cd6145873a8ddb1e2426986ec8e2708ec39a46e78ed61b9c38987649aa307ac6fb478580ca017c70984b71c191d96059806500c211bc6b7846c8e6f0a741394735890e325c2b390128e2702cc2b6846e8dcf1dac7a5876b0e261d9439b806500c601846b58eb11d820ca413c87850dce1cd42698d509ad71c4c1ea80651e8d1d96032806100be38446e683d51c1d1c4e39b827b00c21dac03283ef0eca0a4438947378ed635ac39b478581520e2239bc06100ca0fbc0318f611eb63aec79083d5062615ac2b786ed8f0a1cdc0eb86ec9adf0e741f94d6b8166335c23747958b1202a41c28fc90ef702a41c484ef07091dae20c85850166018c2378f210ed602cc237858500ca33ec7ad84b71ec51dae2c280b3083a106423780a9003e003c1c484d309aa1dac3bd879506020ba47aa4d678b3a358e2f386be9abf18fc1dc4d5b86c616526acc4450b2935560318f189aa707ac7804d5183ae1daa6a7c0651e653536007801d0399346668c878699f702a467d460389de180a6a5c4f71f9110ce00f835708660d0a6a4c57505b1351e22281689a8713241a34d4185a20d0a21ac4351fdd34f60d881e29a730a444f34d3782ca19940688fee8cab143432a4d33872a15d42a64d2f87320bfa696c529049d34ae1748d2789121272692c2e70939348e69184c7093e1484294857b1fc2093a691c60b0d52093c292857a8b0f115c2c385270a46138c80785988b0f115c2c38d0c9a33101c68ac2e915a1)))) (q (q (ReplayFast.packedGroup 6 0x50419a81fa8283050403c805f032a0da41ad836b191616520cac0a900be0e14362841b0dd61b1c1728c84828301d403c807300be31b40a08da11b5610cc37741938bb6427c18680fe8193054c050c0bf0c3d00d600d8001064e00d4050819d1dd102ee1c285c70711028601a80631dc600d400d80a50176028405e8e2e801f02a400f800f0955028601980cb00aa38bc0508d4d1dbd02ee01a801b064e3ba201ac01b064e029411980cb01520154060816f006a12041c2834b06c60da41ab81931c963cf40a9836f1af500d600d8327014a000411980bb006a0324054819d0712357430740c980aa030419380330196077472580c901423c1201ac16f018200cc065801f001e11cc23f841b0342065417e834b0c4600d416a8e50806b030425f85bd006a180471d419582de032c0cf903b0be206540a98e4a834311cc0b780c1000202a4007819d033e40ec25f85f10b7a065401a8147013235741088f04833f0b547a0419d8eda193a05dc16f0182006c19380a50066000411980cb00c602ec23f841b082e107c0ce819f05aa34fc3278f24833f11cc06080010152018c007903b0be206540a3809b01320dec1b583671a620844378419d846611fc239816f014a032c00d8063033a390479281530c560b520cec23308fe11cc0b783f9014a032c00d806300aa007c00782fd06960d540d086010c4639147238e3906de0b341eb82d50f16176c2f1857f062210ec30d86a3067a067c0ce85e1084a15642ec40bb83ba064a003c0870c320dbc16685c50b8216c481d80070b4e0b5405d833c83bb02a43b683890002183a0d0c07300f239120c9c0631e3503260a98073018200cc02a800f003a064c03681a10bb641840648084834305bc0608033019606842ef81d503a60c2418686348327054c0b780c1006616e42de9061096202141498192814301cc0cd80a1006a0c2465340a1833607ac03980bd006a16dc80485f5087203fc18580a103b908ce05280df046507660a981491c5503f601c8073019605bc04380bf0b8a170481d843d0b56076407e464f8ece02a41b383850ed21652255cd9707090b860c6863885ab05f41eb80fe855f05f407e406585d20ff47b5401b80ca006c77541a585421e3a0bdc0a501be018402f81248037006c0b7806100ca05cc760816d1d42029402f80df034a01840328ce500be07dc05483850ef60e24327860e80371e4405280c1006602cc0548065003612ac1c2877b06960b5436b86ed0e361134228844306c604fc6bc86c30da605ec17082af0b8a021c72642af818200cc032806100aa41bc0368eb52076032c0d081d3087905ee05a80b300ca018472d8ebd1dae021c06582af0b8a3d9481d817a8ddb037c03280610aa216443b68ce51b0632c40b480cb02a6186417486da8daf02a43bd838500ca0da46b0871a85ab02a41c483850f22019402f81f7014a018c69a82d51c86171e1b4860e85ab018403280631d5e032c69a80a9070a0d2c3bd80c10066017c0fb8153010e18642e285c7075240ec16a84b10bbe3c9c0ca83cf08421b9c22a85950f2a114436b45ef83d63c1a255c791014a1bb42f884ab0ed641bc060803300ca017c0fb806300c217bc7578d3501960b543758f268bdf0304032805f03ee037c03080350bde049c375c4810dd517be032800f003a19ac68f44ab8f22029401985ef20c2037c032806300c2017c02a866509561b0c09383f90836105c20f86d30daa1b7c1c6855b0af21aa435084cb0c920cb41ee82e505c2032c043843b0346390a376c4730f2203040ca84ab8166051c00d8065014a1e443b58d79027e10fc0a98e570dda1d9c72d832b0956397a376c06519621bb23b5c149028e019402f81f7016602a400d800f013611241b3876b027e1dfc6c186ea8eff02a4007809b06b61124032805f03ee0cac3bf85351b1611fc19d477f8152003c04d84490dd51dae032805f03ee33d4375408782a602fc0434769803e003c22387848c47054c31140cf8a8e0c6a052c0a5019e1da40908d6e8ed3033c3bf46eb8b2a02a41b58cc9070d1986054838709da1b6210fc21f1bd90f46030805f02ee31cc2408585028b0f442ca40cf819e051405286eb00ca048474444ab8b0a0f46054851f0cc1033e0a280cf014a01947a881211d29051605280cf064e3a1c09083271e62033e052800f003e033c17f84ab00be0bf41e08145077e0eea067c0cf014a048402f814507a107e60fc857e87a30d8c1e840cf819e017c0c683d18ece0eee3b68594819f029400f800f077e0d8c17e40a5814a007c00d800f019e1124225844705fa0f4407b83ba8cb7156c2be43d18036003c07b806500be0f446dd832b1d290f4619483251b71033e030805f019e049a1ddc06500be36f474d83271d2d033e05280a91a760e12052c0cf014a0f4432d800108a61da4054806507120eec3b58d8b0c1d1dae2298769077602a41c48001064e1dac30743bb86520eec194806500c20f4c75a43bb80ca018c3c083bb08ea3b921e8c0cf1e6a0ca46a740cf80c2017c09580a508a61da4031805f0f1a323c06783d10f020eec23a8dd2819f0194030805f019d323e02f8c8f044a36423c6c65b01491c6e03286ed80be07dc2ca465b88a6120a1ddc0a907121e0428a840d0f1609e4376423380c2017c09340cf9b92376c1e984750f01) (q (ReplayFast.packedGroup 6 0x13aa3c0c52d0cdd198633086ba8eff105c1f6477b8812102c5f046a58d4a3f6a3b8c18101ae04fa3b6c2df06711dae14c88588ed31a8c2bd44e789ce155c188471b8d4615fa362c71b0d891d9e33d87398d1a145a395c5851bad1c9e2af85010b311c8e14c88748c331c8c61745c18b821862391c501184d1c6e14c829110611c2e27f850318ad1c1e27f850318511bfe14c885c8dfb100c2068bc28df727d44f889f71402280c371c38f1a1a155c37146018c020ff451f46f387421532377c2e915a21a8a376c29910511bae22b878e8dd309f409246e7802e0732371cfc70af51b867f483b88dbf10241dc46dd85162d7236dc04f04351b6636c828b05222baa36cc9d9051227c22e8c28913d513ae2e884ea8daf13f4616457d999615f236ac30f097113ae246850309d51b4e1748fb28b931724255430588860c1205ac0b500591b1e27f8ff88d8b1fa414a8a0285ef0bdc361c1c706711a0e7458e930b2e3a42330c6a5056517462e8867c8cb31404667464f800e1c1a315c40708122f9a2d3c5c50b4d188e14787d08c3f27e414a87de8c37186c14c82911041186e3eb829513e118663f1829513f9180620383fb141117d64f3828f0fc917ce203840907f62f6a2f8cb450a062d322f7c5e505320a2c40845e593be178e14787dc8bc317742efc28b0532202a2eec7d7051e27622e4c2990d8117161488299051620122e0c291053220b22dec5570aba27422dac9e1051e1f7a2d3c5870901168e20483fb1491161e14a82890f9d12fe2038409142d12ae4f2828f0fc512063e8828f13a510ee4f6828913a910e63e9828f13a910d62258d368867158c63d41778ab605da212c4ff0b0d0fde2a98d32810f00e404343dd84f61be21e8c2a31fad0eee05e85dc875b16240a1802920363eb40c1800481670614059437584f633421afc2a9068a0e5c168831a86bb12342744359872e0d5e078831a867b0a44145873885ab087c16a828b0ead0b56145829705aa13d437b43118cfa1a942bd42d585160b5403c807300ee0c4427486810a260d3a188c4890ea10b5616a84f509e60c4216ac2d50ee213dc14b86fc86230a5c37d42d5852e0b5427b87730d32122433e85c904e21ba216ac6ff0d32122433e85c90dc209c60e0849e843f01cc03b821f0e4e13c427686f30e461c7c34c86830b46083c0df86e2843f1c8c13886830b460b5410f869e861713fc28c42d584e219ec34684fd0a31087e138867d0b92087c37984f509ee1c7c3858489093a0b9c384421f85aa1cb4371807300ee083c0df821e84e30b54138872c85ab0b5403c80770e62139c39142d58cfa1a94159873084e301e4684869904671a7c10fc4d10e3d07660df8c968347009c00981cc8343069c0f3419f8a36331c2bf419d8a9609ba0c9c18b08d905ee02780f682ef0ffc1c683dc828b0a6414d893c828307644768eca8203111c1e340dd85d60ba447140638062018a059c0dd086902a60618658814b061463740a3892e00b204fca6b05162d4a007c557001d018e05e85f280bf17bc78e405580aa017c3d781c10f81017e0de81bf0fbd01563cc87ab03861e6a01ac44b19250076280859b0d76172c2e782570a5212ea00dc72b0af5001e119806100be001c00d809f003a37040548385064e018c03083631d45007604f80070036007419380a3006a015403083631d65018e19380a300ab018402f81771b2100d60548384803b027c0548385014a001c030805f0166367c01c807300c6370c639809f02ee006c05a8055003a0d2c3bd803508860d5c1388dcb1b7e0dbc2f28207043d00d602f806118e600d205dc45102d102ce003809f00be01846398177015202ea04fc0070036029404f8327014600cc240847f08e6018402f81770152165437587671d463afc71080c102e6147c0808622814701843b68ce2813f001c1e8817a806b05dc2ca401f889a0c6a007c5b50b31001e11980a502f6006c01a809f003e02cc16f800f069600e41fc80cb00c6017c0518dd31bd202fc00340a380be01546ea803900e6032c0b780bf0146021a059c0b300be06746d3401f803e0d1404f801f066a0d741af814081471714830903b032603fc051830901f905061dd809f806a08cc052801b00be05040a281a1034637c4054838506b60d2c0b780cb00be0154165803d033e028c04f8377032641840438cfb1b5d067e054838506b6017c16a8c6d033d0b5605483850696018c02f805501fa378a0eec3f70841068e0d0801f066a11cc23f841b03460b2c01e81dd0db21544330863883bb05bc02f834b06b6077404f83750c4636b20eec06300be01546f180fd1b4d068e02f8df08343017c63c819f86b2007c19a80a90c720e146bf8388828b00d402f81451be906560e48338828b006c166836f02f602cc119803502820294054805f032a05141c2877b07120d2c1b681a10b221144221844d007a09c43c486d3075a0ba436d819f0346106437383d70da9068e0b7803504660fe405280cb00c6017c02a84210dbe0f3c267857f01fe1b7435085db0ab2418421d8087034636920cfc05f1ba9051605984810836107c0cf81448343018c02f80551bce376407e8da8833f017c2c78551190a0db436c4195832a017c63e86ea832b02a402f83850ef60da463e8594816702d405990810009050602f801f00f2) (ReplayFast.packedGroup 6 0x37ba414c82905220a244f448299052280254ecaeb054a2a72759cb27167e2c6c5a58e2f161d2e8e5d18457175920864108a028b97172c35d40d381a603542a64acd8aae2b32758c44f02d11936228864c9d5f3fbc0b04ea3888a0cea57ec28b169527de4fb89ed13ea27bc4f884571c5d1b8e1458af115de2bac3718afc9d4302e4045843494eb15ec1598a749d3f0a2c5b04e9d8516233a74dc28b11853a664dc82a513a51986330863c9d2f0a8c7fc4e9588961652749c08b042d3036523840514292f5e7e78a4a97972f2c20583ff17ad2f2e5e5840518193a1e5b4840517113a0e4f68e8189123492274c1f3066613a273ec0ad01560ada73ac48909c50f6e2b083da9ce30cdc5fa4e478aba3692704ce091c8d373e1758dce8b3b037c2ce47398cd21ce2566c5610ac62b32734c41f1891373e1748bbe99ff0b9c67f4d9786fa02e239bc44f078d16760418168892b15c42a680a3892a028a1edc6491f160e4c22e83db0b3a03e439b420b89fe082a352c4891b2d15f62ab857c8ab31a94847451988061562105c5190d1a19a433d871d041639326c3c55d1b0d33be2bc8f950e3907b633885a103d91a2e677868a98c7373c4fb470b812602ea120c70b0482318a731ccff116534662038d189b6b10444824d7f9afe0a5c6da4d7f9afe24fa704c2911c11391e72389fe9cbf0a445364e5b81e210741e34e518a0625ca726c48909c9392e20382e92115391e14b89769c8b075c25d4e438226058a32ac6890caa138a720c337069934de7208d3713f134d61748a0499eb33d469a496992d227c2720c2931f99259e4b3829713dd38ee175908b1c731e042524e3788da0fc234bc3331a1115662ad8696862315641888d089c6b0b7c3784815880e20547d94787880e1e1a717c2e5080e38ae7e9908a9c531164393424389fe166a120c4fd18b503961728fb28013090c120800901c9387e05083528f0f0e3c1728e1f21160cdc31f8e130f0d38861c78337080e387e1728c9a9c3300e46cac1730141326e1d8834d0a0a190a61fc38f1f1d307600a802b05f930262a8848f19350a0e1c7828292db115c4b6497992f236525f1cc1d081a2f4200ec56300390ed656b8407156107e60fc83b484af08ec2ae8256978b2f145c54a758ab229d25e9cc47071e306a25fc4bf142e298c2038a38897f2f4c25f840d140d2f4e506840b145d2f162068b688dfb2af42058aae814f029c1c445f3978a17cc37e8e18978b2f145e98be2978b302460d840517892f4e1ff840b17a52f8e5f183fd187d38666088401179d38562ab855d0ab22b826c9c3371b25384e53d845714a5383e2018a089c1b0a4c4914e0b925e0a4c4f94a3d947a296422a8a4a947b116422b8a3c9c1324ec14989fe9beb05a406181269bdb124c0dc4deb9f5a0db26f4c0c5071133a62a88ce89bcf0b441a24425866e10926e6c44f1b99378e2d68fda9bb703c40b44dd98b5a0aca6ebc39508220c7a2ccc45d0b31374e0d581c89b9f0a5c148896e885f04bc2174dcd883a37323c2c3950f092b8e2ab855d15c533d61488cf49b9b03c41914dcb89de18126e4c2a3211d370e0e181c111211e1620887849b2b365450044978ae6125c2a64dc18386070444c4dbf88ba115c61f4357889e0d5a6dcc5470a7a36e26dec1c1112936ee14b89729b7307842664db5837e22e26d9cf950af136c602882fe9b5f15c42a6490b837a242a33ec67d0b9e12ea6d6c441072e014c027831a832b13b40ca4dab8a0634348078cce9b53155c1888d0c9b4f3ee47ed4da58ede349a6d1cd0d201e366a69acd35127133b61748d2b0f6b33b433743518f6a0d423e8c1c30382221a1a8c3510fa11ed614882990f6933ee14c8cfa81fb016c07e4da185321f0a6cfc9fb052624da6cec40705d20ec24bcc29112f117a614989a88b63014c1804133826617a42d880e49b37140c2af85989b0f08ec6c34d9985d62b426cbc1bf1f2d25e614b89789b2b0a4c49e4d9393ea0a4c4984d919b220a4414b897a9b2324fc1498a029b1b0dec1544d89925a0a6c3eb4ca7994e19ba6bfc1c1113535ee14d87cc9adf11642cc4d5f85361f7a6aac4870ab23e5a6a7c23b0ace11826a6c40914b91b5624685030da934fe2cf8d3b88b211da69bc29712e134d614989fc9a6715d408583f09997332c5014d31a06a24fa3dac2970f691f463d782930fa1347e2ac857a832b00ac00b81949a1b123428184e286a30a541a847bb852e1eea4b4c29712d133ee14b87c099eb0a5c4ba43518536249a16ec51306a1065616e82d10329339617e833899c7012c04d46a58d4a1aea665c50313f5332614887dc998f0a644fb4cb1818a026a653c52d07712ce65688b38991f1f5414a89ee991707043cf4c8585d63ec216bc2d7068931ee1c7801a98f331b4639c29905161b3a636c6cb051e1c02617c44d06aa0c7c1cc83971f5930a62b884cc984f10e414c90a097c30a3c3e9443b97c210ea35bc44d05ea1ada5f0c29105162b9a5edc28b16152f0e1458af896a70a244f14afb93be0a244fb48ed85162c9a471c29105162bc2414c28b15f520861458afc8f570a443cac28b15dd1e464ee828913e91e3611d824e8f170a445c646b188121ac42bf459b8ac60a8c2cd46b188a21a8c31f86b08f1315c41f6401b891a156400d47858ada0fb2275c48d0abe))) (q (q (ReplayFast.packedGroup 6 0xe6c7f7400f9342003c074823d038a11442768551042e081c05b891c81d3154427689a1001e25e4074821b042e06a43304979934213b4007821b042e06a4225866092df0a2c50540e99d2a19940b2858901d213ac4b6c2a9000925a624989f692cb0a2415189b68cc3085c15ec95b040d089611284be847b13b410d42258516266a007c23d12f2089400783f9057a268427685510cc23a5403e854318e11986007823d134e19824abc2891249198621d840b12d117c674383ff08162daa1acc8a3081a22b2139cfab024d089611e800f057a26846ed8b76801f133c007837b0aa213b40078d5905521544276800f047a3a541398545000a19fc11282b519bd09ce27685511d2a150419c89b31d29003e0078956834b0a2c58e419585e20e6418d400f899e003c15e89a109da0694179836d032a0d646f541a5847a25e415e85f1001e08f41ac81a5052633d414b8d9f15fa36a20d2c27312da06922f8c23d12f2003c16f823d14a217c463d8453134517c64b2829304e7069433082a11ff209cc22b85f092cb3f6c35484cb0d4625944b78afd99ea259c14b8d9294a308f47ed82df0666269c351896f8b8625bc2e1828b069a27ba4b7c34d15d125964b2897312de3df47e7896a8de715c437949f789da313a4d9cff50205003e0078957847a3642371c2a305422502330c66112ad003e4d382bd134208f40078ba3099e13b42a886e306660db47fa81030c1d003e2a8823d057a003c2c4860e91870a2c576488791860a3444349a785220a241498924930f0a7c4e8491d8b2a413c0b245d5923a343a15ec44f08960af411e8b76857b112c11e8451089e1114007c4cf001d07d61488e0c801f36444fb81f512f20af42cb800e85870a747c6423d934213b42a8823d08963a540b2816921120b1211ec9a109da154411e844f0b2a1e1c276844f0aa216542a0807d0baa0ce211ec9a109da154411e82c30b2a17543c3d027058917560b281691b461752007c00f0f0d0b0e4d082c309da085c162822d058e114413a898585722606055838485870b0c5d68445097e133c4c0495b815a0e12275c1831fdd0b0e2288445099e256c161829d09d5256e228844504ea256c4c38bb892b711442228c0712b519fe013867e8ef330ec7388c42847b26842768551047a16542a0833900fb1de40b2816900fa368c068908900a20014168802c92b72bf43c3c985195d003e007845712b61e1c14689309337266c583840b1641266e20489b2930b3f6c351863f051a26344c2897f0a7e266a4c8c34309220b4419c423d88a2111427689a10436133c11e82c3053a13ac5d684bf130338844ad8ee489d72d040fac4eb1302317c5a589a703ea298a4c0c5f11ff113ae4c08fdb1ff21a847c58fe308ae294414b8272847b26844c88bad097e13b410d844508a2133c6728e2083eb2f4c5fd8c59188e07d411e84ea9c430a5c7284ce5897e256c4c0499193422644276821b088a11445a0cbb90afe1a8c31f8b4118d70a3483b4bb9986e2ee4632499184ea2642627c01500563392603c44508a2301a4c8c4ed1342086c2228451099e301c57e85311321301e603898193022cfe52b828b167d301e774899081ff032c07f4bb998d62fb46038e21189d13ae19b84ea9303260422b828d1d652686717844b1771264e10a8437058926467c6878f0be2256c52845f18be20a2c1468932930f38542bc86a30c7e2d0414689929303261c4d089911d822602774c95b0f0e0a9414689228f0f27644ee89d50f0e275a4adc28b052e19864ad895508ae1982772c29712e938be27690311c5d3b6e7d183f296832ca45a08b110a7e2c7257ecafd14c53b5e2768e2f8aa2384e08185949b4700ac0139017066b0cd40024aab80962d7a410c821052217424cfc5430b291bf637e840d155526067178980933b0b941a94273933e140c4ce422588963a540c6822504e609f26acc5891d29332e11881e49747162467446fb8aa22bba371cba30dc61bea4b6c96d12dd2ee62288bb5818a0e125d1cba31772368c5da4347888a0d1a577c5891ab10d1e1d2813b068a0d22139c5390d4e046c80b8ff104e602dc1a34a519c26115c2818a5093ef27dc1458aeb15ce2bc45778af71c422ba2555caab155e102455848d18ae63afc2a648c185422a1245ecb4b08b22cca2ddc8c111a20a7c470447988f216ec45e4c7b872e3a8a4dac9f105162baa4d9c40d160126c6517828b16410ad605680ab0569268e15e8cca9327258c4da89b31326268c4d88949047e31ea4bec97f081225f20d2c1a5001d3afe1228ebe8bf701342fd49759302269c2038990834b25d40d2895b92b6140c4ae4e518516255a4bace5112e93b2e1ce8ea29d83269c22b89a09d7f091c016447985460a9446142bd8566003c3c786ab0542167c2f882bd08f12aa65548503154d332e0078b4705162bdc2818af4968f332c4fe45f18be22d1a15ec2bd0f1d3af65ae850316ad3aee5a6828b14c93a6e2278f83005a03b41e34be397c60a24148889e97cb0a2c4684be39d36228250bcb0f0516285a5d6cebb17ca2f8a5bbcb7717230a4425f48ed91da28e2135c54b04d5247648e842095170a841518a8a876b0ed45624b77978a2ddc5c8840717592f165e2840b08122dba75dcbed186e101c6324be5881610245f24d5388162c0a500cf191aa6) (ReplayFast.packedGroup 6 0xa2c4a74cd58aea0fc265dc291052e0a2c4a542219dfe088478145a9819616a2218c1850862406a656c2a105462a3a629c2a51acd230615188c098832b1c594829f17252e7659a8acf053e2e72614c8a10fa2236a60dc27904d12e6e00a8ec095af13c466c4ad380f601fc10b43d988b20f621d9c38d07fe0eca55ec4f3157905060a08d58957b113417980808c4b01ec03f8624952f23dc0e44a9589ee3e62397c72f1cc926967168ec3029e39ca485cd7919e9095675482551df521be1e08300904713fc6ec4787805600a412440cf889a0bcc06788ba8ed336cc69346c3812e13dc3c38f988d2703c42aa45b389ea2a5223ac4f505f21b0a1ddc493038a22ea1d5c5510aa635742fc8d60847b0bac69340e7a1320eea030c5510a9e137201dc8ad14b606fc499401980c2039c06f83f90076049c00c854f02162924096c40b141100661fc80df0076049c0968591003208f424181891b2616443498482847b153c0308553097d018607383af07f2037c01d8127025a164423a823d02d2386c1d580610b6615542fdcd5d0aa2154c17d45b38aa2072c2fd8d1c80c30fe40938e1b0a9e04b413e82c50376060403085b30aa20f4c204862a8b67163c4d08cbb04290f4e6e1890b13490eae63f80d70b22120c1d5846509d508f623a823d0076039c2a780e107a61024145881887a703841fc80df024e04b42d9823b0a9e03e42c8886f09060eac22983d310fd16ce1fc80df024e08ec09680f90aba16cc12c829d075511d606f83f9007604b4093810b04ea11d4148882288eb037c1fc803b025a09d4093810b01ce153c23a840905222e6a23ac0df07f200ec0968275024e042c07383af049a11d22e9d03311fd11d62c88169010615442a78c5308ea0dec26e44758aa2153c23a8c4108162f5223ac3e905222df21f4c3531a22129211ec0e701c20fe406f803b024e04b42c8823d18fe390c3fa43ab8a9e174a11ec54f047a10241458a96847b037c1fc812d024e00642c8823d09060fa4349423d87560ebc2a8854f15a62b5c3b48ad881cf039c1fc80df0076049c07c812d0a9e154c614810b04fa08f460d8a2f157a157411d85b30a62096211ecd030a9e154c23a823d097e08ec1628bad07a70a741e94c298a9e154c2f940e781ce154c516828b163d1a4e0c480610aa214cc297854f09ba1364349851d099a098c11885d3858a09f2073c3f901be00ec093859109060624030812d0aa214cc2a7810b07d209f400c84dd09b214741628c2904621a4a01dc03b075e174c1d780df0b2215442c790311dca05a47fa8d1d01ce32b264fc15300a9174e7fa8d0a8077340c64f81bb01be16442a8858f206205a401d811701ce32a201dc0df0b2240c40b485510376163c01d8c9901cf054c10d8054807740c401d80cb15fa176c2e980e702a6329264fccfd046e346c08b8cd501962bf42ed85d32062327c01c815301cd3b962a88045039a06a40e5858f2062085a67ec23719f93b1e0df892c9d8b014c0e68ec180560c023b4c5570d5a1da2759d01309393a1e1138d70811f023c10d4e7b86ce19da73cc4871a9d314e1488b948c57153c2a984bf0aa225d40e18c230c56314a411c553171227cc07088229c8b159c722462f8aa618ba73bcad10e41181e00a86069ce313d410d4e6f889a0bcc18f4b3985ca2ce2736c32d0d5e422a735c3950aea042c1f94d738aa616246b9463d88ae18f272dc55b08aa3eea728c41b0645030e02080c29c9b256449281c1110938ce19a82d1000938c608989048ea70e543a94e2f9a56102c6d94e278e8a111c2078ce580a20c7a657cfb1071a3f0a386c3930e192ede5db8caf19c93896227831a9c3b14042af8fbe9c3716440b14bb782a63392135c53d04d52a9e5db8af5054a2a9a117c22f040d383622683229bb7376c0a781491c65376e71381531d8d33d667a8e1a9b270fa408780291f5d356670e8e6f029639ea687ce6b029639da67ace79029639b2672ce3102923892657c14f1d89226648988b703862262535c1bd037e29aa4a3ccaf138e06f44a34caf838206fc4914c7b804a0bfa62fd0a10fa519ce0d586728c63111c3184201836a080262cc423027d313e2bb84dc989702ac1c34c478e8a111c20d812d0906049c1e38275031230ee06d810e980f004c6034c378516257a603c02905fd08ae0c4846c83c71fe43d481d710d906be0d7822b03c519662808fbd0cb1016e02c805b04b52fb627882148ab3100c2ac4bd38b121114302468f85ce145c347849c97730ab415f4aa18a161af23b3c3a107e5143624484c70a1a2ee424f42c389fe0b0c16244e38ece138a39ac3ff15411ab6334863f094a09341db43d38ac61ab47eb416d82fa0f4c07f4135819a05b409a46af8c7e18a232dc65b08b23ee2327c44f0d5d001e32780070e69172e2cd85cb1f692ee672681bb03e60852550cfdb15421a8a5d1c4f5019e0ce2326c0970c992dde2278e5a85ef13dc17b48bb89e622ea2c3c2910b0d2d062208c4a936715bc13c89b28b5301642d44afd82de03fa528c669094927de22585c89367107c1894101883604024d3c41b0905268e22b8fd69343022c10d408180f602041b64979821a1bf618e83f28cc3043413740c38186027205acc4517da0ff461b40b1816202d22dcd0290b710ed61c783b6847b1bf41da40e9872e)) (q (ReplayFast.packedGroup 6 0x35be2438d249acf32842664d3f9cde151c45d4a9389aa15b41ca84111bae2a4c0d9890505da0c7268cc39508260c7c7d18a449a2b0e546d98413148a03ac167831e99ef23045884c7b802231ea678c85d08162102667c8e5042531d6014801701ed1e5e18e879698933764118819c97a727ac40d80e116512b9602984ad0bf1000e00187ed95ca20c415287ec8c2302f43084bb9872a31c24c3c98713d52b96150829f10052b7e7c58cce959f1524137481f8532207a0c7ca5b0fbe063c4fc4a938ada38c40d9497b92f62a4a2fac5f514f70a2c14c8816836f06dc1a44a79854a423a4edca7913b60a3c3ec4a7985320a2c4064a778aba155c56746038aa6180a537cb33051629222b4cacd0ad22b92075c0eb01e600b225dc55f0975299e1fe8d3e94bf15846b7442b86de10aa529c20915bd29162098e6a826b052409a4a3584ea2ee2512c4f10435284e1ca8e268303060480649fd818a39ea4c9c4f113251d7e0788eb0892f091424b41a9839607340d4875e8fc7013c7ec4361809a0b441b082fe833b14f40ce471b846207a2361c2cf05fd1af617584091ced05460a890028cbb104448281b28cb711646b344ab89e218ba233c569061e121c0eb84bc82a3119c52f865d148a12ac201815114f112ae53d815114f2119c52f865d0cb629120a8c65d148a29ec2338a5f08b2054453b84ab14251976719865d08ce297c20489fc8cbb27f40a8819f14ed054616285c902a229142338a5f0cba294c35e845914f51af62338f2d09e22f4c53c8e43146a054452289cb14bd19760a88a450d7a119c52f845508ee0544522846714be0a7432e8f8b211e29ea0a8ca1302a238ca1d6c4f11d82086a0a8c9fd189205445338d150e35054662481510d463f942678a6e82a315dc62483ad02a228921d6c63f0b860b941a983b902b2003c3f141518c2a18fc62486c3146a34545338a7b0aa2119c52f800f0fc60eb42218a53050605447e546c39e5a154c22686c3075931262338a5f081a27f61ba8a7893cb051c2e449cb8ab610247dd46bd88ce297c2008a128bcf13bc6b944ab88ce297c25586bf1c5229bc49c84d1083a299c68c8a348957119c52f84010bcd119e4f28a7918ea29bc2b5846714ee12ac2298a7b1892272c35e8e6913f91af61e88bbb0d7931d62338a770956114c70e8a7a989327944d98a789673106c32749e594f612ac229878f053a279415082c513f9269e24788ba895712ac4d38a45082e120a4d3ca7b0956120c1fc841f14f215842338a7719ba15e2255c44b095514fe205853e927315ac62443ad875a1f8c14d859509ee24e22e0c4871c89119e23389a714f1119e63b8467190617024fbc41707dd269e4fb85c914f6119c24183f91fb61aa426589a70aee284c0078a6706f628941738b39066228d40008630934f284c233859309da13bc2788a67144a24e417389a70d4619a473149a794f6155c2bc83f9090522ce22389a6875b1f8c2c483ad19e227940988a5288cf0dec5128467146a284c17288b314f231d4529846514f61cd45224c7586f628945098467146a0b9467b88b314f2422c29686ab1fb629ea233c55306f63cf47a5846703160aa40028c749e973cf47a58d7308e13d2e23f83950c9e172267bccf7142538ce51a8fcf0b9133de1fc88b314f210142058a45146a3cf42238553116629e41ca8a7b063e0acc53c84530d423e2c7f1829d1c661652459c8b319ee15b420a84d31e9628d422383951bae3e8c718ce3107e53d2e22988b30ada29ec2698a6f09aa299c24389b31cd2272c4fe83d10d7219a47168f4a9167284c45984d514cd22ce52288b31e970dec51248b389a629bc18784870aca349433384c3097a22cc0eb89b313953d062058b389e7b13c4796d019127117ae0398057017a17aa2b8c57107e512ee246850309753c9e5c980e110611ce627f87391a4d1a2e34585169e4b113418f4f2380ee41ea437c05110dd31be637863a9b5f123c6d74f218f0e0b62137c26d04de08c40d84905872a241418f805105fe0b3c08983f292c30a2c4b045fd8bfa07ba781c23f0bb13bfe2d2824e9df70a2c4a84ee9860e0fca771cf1d064a3c6a76fc27919a13b0e2018cee9d83072c0e684f10c4d233614588cc9d3f3a7c53e48ef961a0a2c50a41b7827a050c0c2833a81bb03740db88ee9d532814473c2eb140d06de0db80dd05ca239a06ec0dd036d39ce14f82a516f139960b2804902c5390e2788d72996301246584dd58092026a54fca8b153d34b676f8dd503d63b8a24fc6690c1234b424f4dcb889a372a716c2eb0939386e17a801e9bcf13dc10d4dd98a7a152c136467d9a1a123433e4dc389e213dc1c34db9872e155c59d831b07f20b7c3b44db3882624126c9c4f5067135e616f83330c9932161ff8c849ab30a344ef4d1d818a0262049c44f01260bd41b64d1183060582685cd471fdd33f613e8585024d2e262018409171106c60d881e499eb09146dc849699cf06d41034bb7976e3e7a650c2d91f5d0b4e1698ca098df0d546f34bb7802e3e825acc08b02d12b861e3864f18dd2b7e65d828d0526274a553cbb719cd2a965538b59053e2b82549cadf17660a7c5aa497b92f62a941528af292f70a8c1508a9092972a9c15182a115251b8e371894312960a944bd46e38dc6252414f896295472a8c1528af099b3) (ReplayFast.packedGroup 6 0x24d24a1c0ad01560ae416241f583ea2a0c146894292af32ec5298957124d398614d8925851e24921ecc38d07b138ce14b8d7a96ab2d5410a4e3181a22cea31bc4f70c6d37665ea8dcf92760a344f34da1818a27f404d831b02423c926ccc0c519c5348e2098395089a0bb40758db29833422c52a47c78f8e306414d87e499cb10142058c0a997b2e342058b7092b30a2c14b8958915f224c14b88ae991f0bc474d4c5f8096013c0b449f7821627da4bcc3a112f12ab61788aac98730a5c6d04c19852e1f1a5f0c937051a278a5eac297186d233646688b4955b123c17c8aac978f103460c47359fb61a8c31f8735211630e2080cf6101d604020a5ce611dba052c77c4bb984ea0ab4083826896432c7c2018b209187230c4f94b8997122e541ff8b8a92f315d44bc4b5599c6085a559c575072a2aca588c45518b5240e40a89028f2f12443cb4b0d85120a444f04b0b8522367a582c43f0b2904ae6ec81b0825304a409581b780863e82068c397088206dc0688348910b2c14145829711092c1644f828d11012bfe055846e9567154c2a6858d078d2abe4e5802c955b154c7b088d091c322e414888e0950b11341cc8f6101d60bd41914a7988de06141a44a1397aa0ffc5e3496f942625ba4e5cce5078d0a1e2ab82869337284c207896f85fe2ee24a2c18b0171185e22c89ca8b3b0a2c5aa457d855a02e224ac39f092915661758da48867103c5dc422582ce317c1478e7702cf059c2ce822508660fe4078864f1ede150c3014433a12a3f6c3508f8b086615641528ec1134625bc7218eac8ab342545848b0b0912155c7194433950a10cc721828d128910ce5578557155a0a1e22b8fba844b167411281670b3a3df484a8fdb0d423e2c2ac82a51d82268c4b784451fb61a847c582a51d82268c4b7843308a608fc35186170afa0f24097828d05160a1c49481f309e2341474983848afb3b0453c8c8e8ab310ec2ce8f7d212a3f6c3508f8b16122c0458382c5053a15f42ac89a308a62c0c582844507921a1c24e8aff1a0a39ea2cecf6b0876059c7be90950b3a0a94507899b07f22a624cdc55d06f6373c145871314091676584853116022acc2258fdb0d46170c31f837b15fe0bac1a9859d07711b1e22283c88937025c228816482cf059c50b4181883606020b3cc271efa059c756849b0516286450a86c707f203c457346c7854a1b1a24dcead1efa059c58489d51622126c1fc899b15cf3dbc04b8eb089370acc355859f0aba126c582899b072e389416f8d991979266e06f8d991a45126e5738f6b160d059e50b816717c20a2c50c8a1513760a9424d86c78d8e054224dc3f9153212fa0b3cead16122c045868a8513aa2c442b1829904760acc40386a30d42059c582849b07f20ffc4cd8b0308ca320224dc67b0e262b4457f82df0c9a0ccc58584ff1ce9059e30a838f08c21ab424d82df05d6127c0b38afe99ef13fc286416781be059a573c45708ed2ace1fc899b16222a66718878e82cf11440b348c191822acc54c4181889619940b190310302049a559c8c11ce62b9a460ccf7053e23045594e339c6627527bec9bb05162a1273cc3931cf13dce2c9821a9edf113c1e3832307320bfc02681689d7313ac16246bd85161af2707ce0f1419231675c88c49acf151c2a58d669edb060c0b14f6b889e2ce4078841b090602cc0b14a9385321fba41cc299107107b60f68299053624a20f6c7d3052e1eda0ecc1bf03da0762003c00715250e8e00383a28643001c1904d15800e34523f1c0070fc503ae00380ea8147001c0514495800e1252169c00705a5234600388d08d67001c3594e9b800e3a6a6cbc0071b2d3afe0038ebe9d43001c75040b9800e02e2016c00700593d860038f829e970cdc7b7481d9e7a207414c89ec9e7b0a4414a87d29e5b284414c883a9d872d9c6428b6a9d830a2c5064d99838223123dac5271c591af614b894c893b0bac35e85210a461ed424e47139b321c82217c1c10e25059e04b864d02ce0ccc2174ead9d5a39ea75cc28b11453ab6146828b125139ee4a6829713a92f861458be09cef201c14c89d49cd713dc04b82189cd30a2c0a84dcf8516281a507c28b141d2f9e5e78dcf17cd398e2098b3a9cb70ccc1a64e5385d62da2719c13711890bb61768f249c63114c6404e278806396a00ec1d700392a362208a8c9c4707ac7564d5f812e379a67dccfb1abe24d23e3c7c7053224ea6d4c2e707d1318678085851e1128f62278322934b142c722472f83ae095a1e9c3371b51054e204892c80770f4c01d41498e5e26940a981491c4525fe51e897f14990cfe19f8334983331843bd8c188cdb3bbc75c866d1ca5323e1458a0898bb3d241118f2a97fb21fc433845d10c529de2ad8a7695273e0c18d432181d60c821d2c55b1d850e8e1d283a30059016602c805d1d69035606a817a8943134c549432f890e190c26384cb0a16128419781eb09791be613c856f0df1207e6478291103d16e6147828b0fcd04d609a85b91c4d2fc61208c5c977b2ef45f882e917f91fb605583888007000c3f6881a9c53121c0e084a092ff299422e8a3e927f102c204897e8f670a6414b87b28f9306fc0e0893e828b051440c828d0f9110c621881609c4f00cc060806c8863351c0c040a58166029421883c69c3b025c27b8dea8d5f0ff47d986af0659))))) (q (q (q (ReplayFast.packedGroup 6 0x11242a880970aaa059406f8c7f04fa1db41c681f905be1214094823705c11db65238e6114951ba651b8e6114751b86324855d003615ec351863f0dc2137c374881f052a1f6407287d28dd30a543eb46e18036002432484df007e15742bd86a30c7e25f43708e61149628640728a3a8dc3291c51b80e514291b264288857061e20d2358d0310435192600d800905c605de0bb858685c7006c17184bb8aba338469c42e389be002400d8577001e0a542ae857b0d423e2c3ee87d91b921fa201fc577001d002600d84bb05c60a440048a4107fe28c2004c55d0af61a8c33d8669091236947cb869905be00fc0dd85f107fe38b450e800909d2382a2f8ca2d080a281a2ecccbb145a100c517452399ca284a171c4bb00360b8c26f861f0aba15ec351867b09121da46778699007e00262ae857b0d4618fc35082950c361b2400487d885c7148c73a4009871a0b8c1d9800908c1148e25d855d003615ec351829119de06ec3b482df0cf61224144895709d232120b3c0f102cd137e148801a8977255c00d84bb0b0e0fe42ae857b0d423e2c0788f6b147a0b7c6d284de8977006c25d8f6b0b0d12ee00d85870aba15ec3508f8b0976137e1488c8b148112ee078855d0af61a8c33d866919da1da416f8291151a249c4bf8fba869f2af41dd8a851cdd09ce3cf84bb105509361798a8c8037006c240423f849a1c720b3c44b02d202442aa8b39083634bc51e401b803615742bd86a302ce05dc13985f1069e08fa242c4f30de108fe225816302d205dc2f8895718fe020c2e1855d0aee13d42aa8b59090a08fc5b5899d16f908fe31f838d1f6208fc3b6448599be1ba211fc485047e17621a7c55d0af61a8c31f860901be0ecc3708b6b13e60b9414b878d16fa25ac0dd8d5e84e726d40bbc44b01e2106c0b18a3d18fe0be46fa827282cf15742bd86a30c2a19a400d816702ee0d3c26f855512ad137e2f8863f0a4623621a7c55d0af61a8c33d863f0cd2037c73983b30912349c38e82eb16fa094c73d4177803615742bd86a30cd218540b38b8d0aba15ec35186690e3a18fc46b89f082cf112c59c80f1083634041c5816902c628f409782df1a4e2e7c7c783671701006e0b38b890aba15e4351863f00362e2c5ca8b6f01ca2dfc1d980df0aaa318a00dc34f0aba059c5c485790d5216bc2bb84df0036003c0bb80970d620e3428d8b9882ef15e435485af0a36382200dc55d02ce2e242bc86a90b5e0d3c26f88c30aba15e435086490d52142c351863f071a006c07281771706133c1c1401b8aba15e435485af1d0627b4267823b00362dca26fc577001e146c5c7434f82ce0d3c26f48d9971a2e5c5b880e51701148e31f866911b2148c76148d996f63a045b444df8aba2e242bc86a317162e545d3838d09123c0c578434f8aba059c1a78b8912ae15e4351867b19da025c5c68b97071a1ac21a7c167171239d42ae85790d4618fc334871d11b209341458aeb0af21a8c31f871307662df20b3cf7f0aba15dc0b3834f001e2eac7fd84ff175d0d3e5b78e1d174d059e22785530aee059c007834f05e613cc4cf835682cf03c426f81671c3a155469b41678aee059a26fc55d0af21aac2cf86a30c2a113c07884df1c3a2e5c69d8bb289bf2dac5b88b6716f211646dc870d16d90d3e2ae85790d5216bc35185c3069e146c5c2434f889e03c42ae816901060d4c1a782df066e0d5c54689f507162e846c384df1ff53a0e28d8b749c3b15742bc86a30cd2113c07884891b4a3a0416f8357151a0e2c1cc89571b0e38744f74e7b93e60a5c4b54cc988660b7c6938e6a998f0a546644827998e209a11fc23b047d171614b81508977075c25d88308903171424040ed81ea03b43594e7792b607a2735c2910c3d322e5368dc914b532164ec871313ad249e5068e811441235614c8c8a91a7157424488d3026e3a0c4f748d391aa3a0446947d18fa230a40df892691b327cc4f78c8513e1235e0e0824d11ae0ecc46c4d6796a21c4c58b478b954a27ea11fc23f13a51bb637689f882ef0e342ae81768c9b1e2c148864d140d33b667784890ed2094e0dd82df09d105de246801b061e12f412981768f2f123c3cb449d881212722b4c55b0ad12b860c1901a868f00a41a3407d8b1a01f232ec56d0cb919f6281867c92eb03a4570493f927e25d2326c4891a4e1c747408e2f05be06ec2748a1a844b15dc11244e99cd613a4326497d944e27bc4de8e61145524fe4be893f081a2632291ce2f0a4633b229ec53d1acd36ee00b809500a237aa068c34501a1304e1598cf70d512c4e17482e716252f1e2bb8bc697bb06ec6774bd198262f741ff8bd0982710142058c1293cf0a3414b89e69b3f367c496828d13b1367e14b8efa96172c2c6dd8d9e8f171e2c5184bc39a722f0c4ff4d39851234e273acb0d15e60a2c4fc4e73972e0ecc5c64e6189fe3a5a719c0f11fea311a3e7ce610f9e1eba6a6c8ad0812229a3e7c28d0f9d1eee14c87ba997710241ff8a3e96a70a6471987b095eb2d4c4fd4aa585160a4457a494b92962a922f4c5e91761278614b828d13c1316e616840918b51e6614c82970f3132ce6a68a328caf195c3cc82970f35195e14c829b11010f261ce83c90676195c16b83ee98d731ac659494192820a3414589229283250414b89b6963b2e1c14f8b1c92b3256449ac9e1051a) (q (ReplayFast.packedGroup 6 0x1ebe49287ae8cef0a5c3e74645870605d622385510c8a13d42d986e90a8226446c98005042a4004116867702e9191622387c708360e0446086451f5603cc19148c18f8e111c76b47c78f8e14541c380c51ce21ece3d987ce90d315dc26d47bb8f763622413ca21081a28123eec1ed081a209c3df82970fb9209e14d882690a328442068a5c906b29342068a0a904f0a64499482585360a644954611a11621a2073c0e70c21207e37988c1061e252a3d3c7a721161e920eec11b03b9207610a8dd5015a081a40ac40b211501fe03f807b04251f4e20989188f6b017c6f943fb96962c9c1fd8b32817313c405c479f95ba2b0c56a849d156909366b38b22819f09340674795982230ac1878bce8f171bb45f347899bb6343c70b477b85ca0ba442442e185c20ffc2058bd88edb2c841ff840916550a7e14f8cad15451cae5f48bbf066e2f7a370c76d0e561b823b6cf651c060ca47b3472b86560c9470247078e0e0a941518ae88e0f2a1c1508a9a813b05a404e80ab1fdd1b5e75e8b648c331b5c3838618853f2d345d7829f15b11bce5ce8a9f054a2a2c57646d7986a1b5c61946ed8dda1bcc61146fb98822a7415082a315111bce17282e917fd1bb617382e917e51ba62c48b048dc3381c1938f688cfb339c10942d985b20fca2b1c56303ae19f236fcc1705ca2fe2362c2e705d2260a359c2e705d22fba207c40f08660b3c4b746978ace075c34b45878b0e247a34bc3370cf9193637984950059192601483008c770ba440a462589da124c19c4623889a0db230ecf1f1aa23c222f8c90d11f2240c48d45ad86c60bea019cbcb188630c41fe8be8806300cc0188e16832f03040cb458791e60cdc483455985d238e436944bb994e1d92240c2e50d5d10fe3958ddc88531dec5e38bcc87931acc75f83f6832b0be407a8a8c819f033c55e82f3089a13cc0ca8deb0096001c1dd8d1c8147327405188d084fb156c2ab8bd684a7103423d8fb71f11006e00d8ba28013002412989b905162a0a129c29104870a244db41918a4e0eda004c0090ca104ce3da86ac8037071c0034009801212ec004801b0aee003c2c3408580fe01ec10c401b92ae006c00480850b0d0026004855d026615ea0bbc413072a3c92099cbc307222082094c4891b4a094c38e400992ae00242bb800f0901002600d837b0012006c042855d104e04a4376861b081233bc46a89d28013002400d808508260e54226831f05be0dec2ae88270dda20742068768810b357c0dd855d0af61a8c334871d1ce9006e042801b0aba36442148e08803702141a8801b010a002420b855d0896120c22981330af61a847c583d11b2104ce2bb800f1f9e15744b385ad1a6d033624685031c8902160c880850aba15ec3508f8b1042090c5e14085810a13d42ae81910af61a8c30a863f0012006c20b8577001e09f4099861b052a0a44144881f0fb603342058f3c826705dc21940858012006c0c8855d0af61a8c21f8133010a0a442ae857b0d423e2c1e48a2b0486289a1e4c55d0af61a847c586a30cd208f41e4824314d110fe3348fcf199104ce0c8801b001204cc21f861b103e15742bd86a30cd208f4735443f8aba15ec3508f8b0d4619ec33484170896120c22983d10c9a0f246008d2b17810f262ae857b0d4619a411e8e5e826713c40c8801b00123f3c219813302ef35040bb427d887e11941e442739a3e123428189a50d5106462f881910012006c20b855d0c36207c2ac86ed103a102c17285790d461aa431f85af211609cc7c2830b0d8909ce2ae85790d52142c2bb827d1aee133c6748273087e0a644fa45598c3615742ac45f180360644004855d0aee17c4007857b082e1a8c31f867b0c3a188c1c88b8717262e9429f8b788c472e3c5ba8b850a7e2e8230fc5af0615187631d8465073a187416b87888c3b18ec5e186970f1517c60c8855d0be22e045bd8e2f16cd17c600d844b0322002420b855d05f616b45c68cbd16e20b94241846505523d2c5cf45ad9b4a0b9c72944298af60e4627f85ac8323006c004843305be3f3c72386ed09ea0bc4637834302ef18c401cc2b10009006e01c801b02ee331c2068f3c82ef00e400d8827081a2072094c28b0c4500e600d80091f9e00e42bb8b90810b0a2414889d88073006c0048fcf1789006e4ab812900363e1c355859f0d4618fc2e18009041215dc14a8291198e207c13e881d08f6064479a84130c360b9436f8353076200e404283910c3904ce209855d16820b7c1488da50c3d03361c78fcb211630fc19b8429007a03340bc8132825304a425d801a825300fc00d800902ee0a24148812913ad05de14482911f9e2762094c55d0e262c3200dc9570aba15e4355859f0d4618fc2e181770412006c004881f103a209c23d81290c360b9431283b88253104c2f8881f0aee09f409482a90ee23d7c76a8337029a2092312c47708f60d4c0aa8e188be313d46b941778aba15e4351863f003600240bb81f909be422c21d82e513de0a2c57444df8f2a27d20fcc4f50df502e631289a1017105de7e789b4803739d42ae85790d4619a4469400989be07e4004801b089205dc096c5f107fe04b2224ce0f081a101451f42e39602101458f42e1981e10145e641f98036161c004801b0aee003c0fc8e091cc236420fcc01b0012192417186e109be15dc00786e909e6) (ReplayFast.packedGroup 6 0x1e642ee849d0bdd1e6e18585f4815302a4363c03f189d02a62788a2501521b1c08186308d8f40ac01f86c70f331f5414789d68d8f17747a082248d5b40ac01f879914b6030c15986a90b5e1ab4363851b14d11b1e4e382b30d423e2c5f682c5053a1a1c3c789a3211e114c52786c714811e66061803f0d5a1c9453482c302a11c962258bed058a0b1c14e86870d4e2a62356c03f0b69030e0618c6a8cef0a5c145896281871efc3568725052e3364061829705661aac2cf86a909961a8c2e186690cee22441a088888cef0a5c15986a30cd20a2c0e084a505ce2532061c0c3052e19dc3cc829705661a8c33481c1094a0a6417387b68e4b1ab415986a30cd21efc3cd87a10f4e1c9445247a785661aac2cf86a909961a8c2e186690f4e22b41a088a28f4f0acc35186690e4b1c940a847a18f4e1ab23cdc2b30d56167c35484cb0d46170c334892b0f4e24cc49483419ade0d02356c2b30d461efc01f879b052e1ab414b82b30d4619a414581c1094a2544175894e8f371e6c15986a30f421ec23cdc2b30d4619a4495892d0f3622023dfc03f1fba00fc4f047bd852e0a344f54341881a11dc1738e8108ae11641a6834106591ee60e0893a8f4306fc3d047b185661a8c33488af0d5a0a5c45388a5047a0542356c66911162204446813385d604ca293c5270d591e8633482970f4212923d3c0c30f651e863d08d3514351e8667f88e68f370bac7a084a5038224a236fc40d08ed0ebe7fa811d0645030e07882c70186311a0a9c3af0076054c2048d4d052e22321d7c4a5192e32cc62d82b30d460a5c24f83af131d054e01d81bf0382054a359c5770f4d0bf635986de830307a411882c08187030c08e86648143225414b88b0807f00fc3d080a1091e364c26782fd08ea0bc42a887ad0f360e0c078818085fb1e8424780a11b2613d401f821b009a0bf410a42e385160b8c1ff8d528f5b1624368839711a11e9e25f8297127d09be086826e814302844ab47a18f3615dc00784da86430e5420983208f3702842d3476d9e4e280a076c54701da38921e4c5470a822b3a168c2f905e20f22068ce3116762d0416880d081eb113c07a81688e6b35d40a8435986b2054217ec573183a0bf4167822fa13608bc266472f9a32110414d4645883622cc718847085370e542098575021638da050d02b007f028401f86450536250232bc475191d0a6e01f80a10536191627a89a1070d187e1618c6a8bcb0a2c3b644178516255214dc29b052e0a6c20b8009051631ac161895c882f00fc61b829a86b30a5c805429b8aba054401f857b0d5216bc14d8a27061628aa14dc55d007e1e6c14d4311983228da14dc03f0aba05442bd86a91bb2187c63541af92620a344ee403f807e02820bac15114ea1aa46358be10a1603320a6cd59126502860d7814d014225a42d389930f7502860a681af12d2169c4c9817501422d4a0bac0a1035e05344b485a7132605d2050c5a7029a06bc4b480a113261f3a139c9fd144902860a682730aba06bc2d382bb053615e435186ab0b8618fc2cf829901421e8c3d487a105ca0ee423d847706a60a5c0718d94814325a415d8993052e0a643db87bf0f720b94050429b8816102441c4273835e133c0a685a704e60c442d3814d035e15742bc86a305321a847ea863f099e25a40f384ed0aa21ba41ac8a252062179430e84170536212c41d82e50e6917963d187a105ca1e9a1acc2970f6e0d6417287b8862315742bc82990d423f543d688770537075c298825684e7133c205829910761e8441e827319e106be2fa814d0cae06bc0f68645053226f40a882990536154427a86e913860e3c19b85e5062227222f2c48f1b2617944dd46458ffe1f343f88b530aa213d437487f7071e0cdc32283110ff919162478d930fde179616f840b193506be32b814d035e07b632289be835f07b432b8299138a06bc4de84090bca15fa0f6c6570aee1fc43fc84090afe06bc35184f50b861cba050c297014207b23cdc57b0bcb1a8c2e185e48caf1574670464585321fca14dc29b12450d663dd8299052e1ba41ac462585320a2c3f5435d8f360a3c44f4359a1161ef20d7cb5302eb35ec491414d8b4e05d41ac814d0c8a133c0d782c5053a1ec42ae857b0d423f5412b81d705323cb420681e2835f169c32b864517da06bc512903106b2390c0a6820902ea187420982c50c4a0d7414c87f51c4e1fda312c29d0afe1a847ea84cf04ae075c3128299109518962bf86a11faa0a7412b81d7045a133c2d382bb0f863cb405082df0c4a081a3e1c29903c51ec61ae840d15250d7614c87f8814315fc355859f0d52132c35185c304a611dc198835302e601a414c80a0829b0d6432b8175029a26f44e289bb1f12103435185c30bca28945f68e43206206bc4e1861d1c4e104c4e0414d82ea195c2ae857b0d46170c33d814d104e1ec42678bed1c8621440f9883502a20cdc1ae47b1904e179627a85770e5d05361ac85a70cae17943228a2517da390c81881af0c3a280420981211a5a0b14570814d0fb6389c3ec414d829a0554733472f8436020c71a83528bcb05d42f2435986b21cbc3d7c28b0f391cbe14c835982ea195c1ac88ad033e22d472188ab050e22e232bc1750fba195a33bc8250f71195e32286770b4e195c3d7857f0d423f542678299058a1ec43e1829d0e5d))) (q (q (ReplayFast.packedGroup 6 0x3742342c2eb0e7119862a886608b7703c472843e787ce0f8c0d540b597a202d21eac7b507aa3a9c7118dc488f311e42dd42a7856200141998111103e0a9a324c0130c9119862798f928c470a4c447461f80ae01746fe460386f20ddc7ad401b8b72113c078801a8bcb13dc04b8451123905063c48141064a242a2eec4f511ca07940568b5484df15d475f826f005916e627a8493038a0ce22d1c54708ea3d822aec4571fa63f2a11ac1ab04690ae62ba82b8883711642ae4101888e106c0808f6105e20c7a2bcc44b01e20bcc7284565888e34522aec5611b362a8436a4559872e16242a98dad1ba514de22c852188ee323439344a794ce1afa076c4a701d9142622884f31239133643a8a6d01c2309224ecf9101d112560e08ec689171ce46bc84e288c7114c1f7443d838215621b6cdbd126d0cbe187832f0da50cfe19f87b9112d0cfe0df81c3116904ae2b7854f025609a215cc2470cc10ab61748a1a850b16e44f48299103109c6138893d051a27a2138c29712c109661c6856508c5095e142867906d9093653185a3147108f624c8bbd05d6125211ac1b5042904c60988b0e84633474311422597ea0c3c60141cf9a4e05420dcc4990fa105d62908c8882db154c3af83cd012207346d18a3501d2125a07ac09101e9009600880250602020209dc03d0011016e5528af4807b177401e805b0d2604ea0a9c36506ce01f474a413b8276016c7e785dc82770b142ee803d08a2016c07881631eda29dc074897506360fe416f876906b102e60b387e280b7177401e805b012e11440b282c50d0e341202dc5dd007a016c05c84ef1f81016e02d80b986b2187c6ec405b858a0a7402d84fb1f1a31aa02dc5dd00b600f427782c508a23db40b680ef0932072c4a186b31f56221405c8cb700560cfc2ca82c7024235a205cc2c70242187202dc5dd007a11440b684ef017203bc24c86f512860b140e782b9058e08d41188fab0d66089409d8e130a5e1334183888502a6016c3e4855d049a1c820a9c55705661a8c354866909960cb417487b104e21a940a8413b839615dc57785370a5e06e42668d690d4e108409d8319005902e60b681531c2a15e43518669017205d444240b98e3a054414b80b882eb12644a381c102e9054e24c8e150ede054a077c0ef0e15074e2f285d8834b06946c5416d8f6e0dec01e416780561b9a01ec499189e177424c803d0f7e059c7b5838480b7180c4e8403d8a2a02a416281bb053a08f424e84990aae0acc7c6878f0d461a841bc86690c123f5438e82ad02a21e7c11d82570f1a35547cb84a500b609640ea81d3007a032c24585090d0a40ec21e816d0efa1c4c3b9423d8f861774162829d015206ec24c844b18be0eb40418225047a0934351874f1b522ae2126c6690e3a1cd211ec55705662a6435183f90cd209341458151047a38bc50d449d8f4212723e1c4990f7d09362ab8499049a2c4c6d247bf839602a22eec5dd0b4d1b1e29886ac8bbb1b1c2ee85308d8f17743564603852e25222eec5c90f660acc35486c709ee33dc2fa87bf05661a8c33485c90e3a06ec3d986c70932289404a8369044a34ac2ee86030a86368416345dd853217723dfc5570b92369416f87b305661aa436384f719ee1efc3e187e50516205a3e1c44d0c06150c00f831f023e04840c647bf8566172435186690932089469585df0fad1ede24c8c4e8f6315dc4c5898d127e0a1a363c4990d8d1ebe1748814868300a41a0479b992e2b7c33346c78f5e1b1c3cd47af8f321b1e36382990d8e0a3c2da81bb0f5e3e5c24481508f5f15744db46c78b6a06ec3d786250aba1b1a3d7c7cd0aba16d40dd86c78af61a8c33484a505ce089232dc81d04350ede17583b68b6b02a42d3456989661362292c86b0532296a24eca6514761274515449585ce2f220a6ce2102990e96014897886bb0f3c2b442ed87320bb21a0c025092909f62b0865a834b0c9c6c2416781161d7a099c27d0b69030e1ae82990f5d02e66aa89ae815302a401f80b901861b1c099859d17ca07041458735169a0e947e78b348267030c05c80a90f420d02061c6c7026600fc0b380c2826702e40548be50d8e0d0405c80a9034a07041458b2905d604cc25286a30ce215ec2d28525049e0fa406f80830cc91e860d2828b169a127459446c7817202a4298c2990a330a2c40d4341817202a401f859c84e30a2c0e0871d164502e636380c317da09c405c902b058a08b44c2427184e202a428c82b30d56167c35484cb0d46170c3348299051617bc4048341100d146628c80a8826719a40994271815200fc13888b308a614c43c7427184fa09c43cdc28b0a4f0a64404427185661a8c33482990516177c3ce827105d6149a392c28b102516f60e08a508a3300fc13ec28b0532204a097c55d158d02a605480c3007e29b451587250b7a299424e8a3b079a3f3c13e812f149615ec28c86a914b216bc721851b14fd16f639280a9007e28ac0a88a6d1ed628ec1758da5205616f2392c0a90d5b1fa414789ea855b243c478849d11f502a605486c6847b3a0411e8a068153030c35680a9017213c44d0838481732fb439282c5045a0ab405c40a985661aa42d780a90f4205443d8879b02a11ec615986a30cf619a45f68e4303e61a443d88a21143e209c14347b19d020cdc50547a793c60a3c3f047a18152) (ReplayFast.packedGroup 6 0x35ba066c4470cb9017e39287de806f154427686e900de1724037837b00be151c2678037051e0a6406689e30d46347a011c02300222a5a066c5c30bc210e43cc89dd05ca3902037c4d5001d00de02f8547099e13541bd800f006e210c42b885307a6217201bc4d5001e0dec02f80370a8e133c23e806f0a5a1aac159887719e23f92037c06f019a0b94420883707a620ea066c307109e20cc3d1884b08160c3c7f288450d52142c06689f70fe101be098814300de211c40a8832828733c4308413190762054432406f891a140c037883708163f947fc86a30cf6139413f880e80df0cdc098405f8a8e133c26a837b0dce017c007806f10f6213441f885b10ce05b417281319a1a1a042898e4080df135402f837b099e151c373806f026227940a18c1511fa1a5c562414382861afc172833711d6158c55841438902140c24683371a1a19540a18681029e0b72098c4d5099e00dc183854708fa04c44fb87948263135426786e700be0dec06b8503091a05745ef872b026219520aec4d5099e00dc373847d060e0c3c4fb8a6e82870cdc1da8cc11a19035e36e815081ab140c0668aa10b3501be2a3837b09aa2fcc5fb838f099e1b9c02f8c050a061234479855f145201bc55b81d704761882037c4d506f600dc2678bbf044a0c1c23e89f680bf1354007887f05322a0201bc037099e151c26a814308fa13b42a882c905b60c74254802b00520e7c00781030c7234cc0bd812707d633e201bc47d06f600dc154851d00dd00de28e84d5099e00dc3738547028611f41bd84731b1a035436b80571e863d1c7758f4900f21cac2c380d702ba239478e805f03ae089c2568f3320b6198c08d903b02423ad40f08e8882bb01e47a48f4700ae3174795800d09c2051c6028c4d1862109c17286af1cda3b343bc877107f20fba06ac0d51be500de23e86d71b1a1474037803701ab0304775406f80de0dc41bc8f7680df3dd41b98f7a806f03542a8837b028607dc01f8d8d02ba1b5c239847d095a147479d803700de035c7a3415d80e601e403a8e5d1db23664555815d042101be03782271e91035e0b9817902fe05f47648ef51d4a035c275406f80ae16ac2db85ed1dd601bc0cb8f330cc60aec090811b00123a2475a82510b5103561bd803f0952050c0fb8547099e135427685511e3a06840078f3304c60974132854d01aa18e409346d7828637ca2a3c47d1165120614c8a5682db21ec43383371099050e11b84d50a3a11f40b6853b001e13b426782db0a8e1dfc7fa8fa100861c2c009837b007e1b9c81886d70246050c50b814109011b5e1bd803f0dce11f40a186d7154e2ff47b1447d88fa33a42a0816d02051b5e36b828b02a2140c54042db863a3e8c16d83388923124419c448190b6218c426875f090117c62f888e88e5315446d741c3928e227444181c3117d185e6bf8915135a06f453645d585da2aba245c4ff0915129e04183e882cb0594732836b818a0daa1d1c4a71b910c466e78a7f05661a8c31f878f0ee628dc19f8a1508160c441728a270683081c2fa433f8f1e154419f8a6113ce1ba427a893a867f1dcc51b84090f1e0cfc01f84731bb215fc351867b0e5207140e383a302a216242a885770bea0d1c1578a7f0c2e291c3cd84531d960ccc16b8d0d14e20d042ea87868f371dcc51b84091b011e3e5348bc30efb40ac01e47738bea29fc15986ab0b3e1df43b98a61080634ea3becfcf148d1dce3b98c0d1f9e17d23b9c33f14fe155c3b98a69178602a45ee81508ee717d419f803f0e52373c2238c5f038a040219fc5f5067e29fa118cfad04610cfe15986a30cf619a42ab81510ee629a438e8129067d1dce1038dd88edf13fc6f1476983ae3c623afc863061e20fa39dc0e110d507f639d81fc87cb0f9461d474f915206fc497473b8a0213fc48b436b86d6370c5af446b94f211aa2ecc4231f3909362ec824c8e6b328c17d40b98d9a02e2245c48909150b0681282c08e4f0624237472187fa1cea389c6610a1314242a285410a72150c27a86d506ce086a284c2370205081e2a8809709362a542848da3016e081c682470b888e3942373c6e716ad0646251852d03211bd62258a2518be0eb2373c28b14e516662b084ff0b310036060800c8dab154419c858b0a991afe60a8bf705ca2f7a1eac3d50c391ade22c8d6314bd027604e81428d67371c1338de48d4f108c235462f8c5e22620e4cc5f039118be3178a6b1b8224f2317c91314d626aa29ec0171f42040a286cbdb02a113ee281879a877b06ec054435f94120a2c58142af838e071401641e181960aba0dcce9d116d05b627682371fea0ce202ec05d00f20dbc82d40f5837230a44fc81bd12e1024e1f983ef073a3e9a003c13b0ae6024c09d862f0932001c0b680a881d3014c026821a800f024c078862f09322b9c1fc857f0d4619a400380e905be0ef2074c44f063603a40b14007812603c409d862f1f9e03d424c8ae707f215fc35186690d522b5c22785531eda0d7c00284fb077a0b7c18d800703c214f227dc4f109f61434328462f8932072c0548956877b129469381bb02a202a414881c111bd024e2f38093077a13bc31743bd8d6e0dfc7d5810281270e641ca854b0a8613bc227855319423eb404986a71ec202041de85550de91a9e2a9813b0a3a33d2352c2911efd1a4e6ff8e01084e)) (q (ReplayFast.packedGroup 6 0x4c2039c07300ea1a8c03b817680eb1544351861500ea01e40c5828b0aa2049c2bb82dd006e1a8c14581f7043e185403a80790e6210b40c0871683171d6c3b084ed006e0574216874b15de31e2039c6a300e601de33d869903fd01ce039807702a101ce3518177051616fc372818b0dee06f4039418b8516170c0c582990d9d062e103869b0e7d01de0c5813080e701cc03b820e8317049c03c807709cd049e093818a84170d6c5da41ff9cd21d5a0c5c33d0e0a0a2438041778ea20a2c38f413183161d82093c12702ee107c0684127824e04c40bb81ff0e2e0a2c3a541ff81a210741ba81ff0516082a0ffc1ff0ca6173432087150e121c3c1c984551b3a1c84119420b83fe194c2e686410e861d1c39e838f08aa3674390875109a21a7a0ffc07500f21a247c0877482631e4c108813083032bbc0c0418b85161cc20c0c28f0d95049e09381778e5a0a2c3ae41278a9e049c10f8aef18d9049e16a854f15de31ca086c9ef0512275a085c28b05222ba2074c7bd14a603a405482090932072a074c29704120534074828d13ba115c2ab8fed13a903a614b80e90bce0cfc105815081d308240a68d9f0812060205cc2ab0af9028e1678db0812b390c75c40818c6e16cc32e404786c20862010c62704350046010807b00220e5452284130ea6011c18c80810b12163419a8193063e409c1b3899a8103291418c8575072a154c0d586cd03460b4c1904047948a154c68c831d0b1a3522010c0210826042c0088575072a154c48c831f0b261634042821505b206d4075402180422914209810b00f6181c6038c7b059e03ac0168047024d0086209810b072a13dc0bb861305ea021403d80110aea0e541e083f319aa0b3c18e82ff0042162419a8215045a064c0c58d9680430e542a98021014501ee008807b07ee042c209879680f7104c2c6854108ea14242c484f500220e54559831f1a82001403d826104be33540c9818b15a6409c6588ea10cae07fc0e28dec80f706347ff8faa80233b7c008405180de169a008c549002201ec27a847500a210cc1228fcf148a020426785dd0e5e2ee42d3408189b60c645698ebe80f73f3c03d405180220914028407b8022091c12285450aea0e542a9841302ee1f4c18f80b90b26196a028c44d09ee02046914011848e0914008805100f60252028c24500a223dc2b24051802209141238051012b09bc016405181d209141238051012a31ea074c2470a8a0b4405786d1053502561ca844d09ee175455e8cd280a3154c2a283bf002210441e0816900a21654122871080a3086c27b810c8023091404a805100a6013407480110b2610440b4810c812b0e5427b80950db6386a008c01700220e544e5859301d20c8215cc0d10b4d09be1678a44821b16d414240298026009c2fb4021804e008401480eb021a047409083a1048e19241d2810318110436137810d057215d43aa876684df091c013802100520e84009886f023e15440c6872904dd0bb610385a685c3330c662859485b72b341ae8c4484f702b41c440d184f60342157c2fb060201346f3424f854a007204cc3951db62462044c0990112026a0c8c1c105d6093c305860d098e064212dc28b1659074e0e9874f1481074e0e0837281f308ec2b38fd50986353c12d84bd071603e4774417b86ca0e0a0a1c40104f9034625a8312816b271c07087fa80670fe40bd8033016a03440bd8033016a22cc0c582c481a3098c459847105b630bc068412d8a7a0cd205ac17b00663dac2d34033806602d41ff86d8816b00cc1da812c806700cc16382750276148a019c03313b600cc1ff85e0806705ec1fc80370aee00cc05a82e10aae13fc0a1417b83a605ec201822484630bb406782f309e603cc5a0823082f705ec09d83f906be07dc61e8783052e0a644ca885f055e193a1afc40d06bd0dce0de8996855f0e6c1cc82af06e505ee1fc83c904ea0f741e9844f02f6193a1eec0f107a717bc20189da87931a9422443b585160a4457643af8eee190a1cfc71d02a109061208c5486e734fc01f432f8de61b841af42778a7609da16ec31114f906260c483e485b7098c32242d9873e0b6213fc123075d09de29983c884cb154c3d64263889638cc2dd425d8b1225b2113ca0f161108960fb8211851605720fbc13114c6084457d803d14b617bc09881f7001e2982108d02b15f504c657d81f714c222b45328a0d042229742af8375147e135452d822502620f7451085391b9508460fb84d314c107de0a88a6509fe084452d848903ee089c51041f7829a299410881f714b5084628a82110299089e3478a0c844b26c41748a3f0c020cba098c4871a4a199c261813108ce26c437c89c4842305742f18207070506062bf8ead0dde367a0bdc49d02c505760c0815d1692277c14c8811029a081c0bd415d82ba06044ef8299001e20420f0c5851bdd06065a189df03c205745a585ef0302037c2aa8caa83032d3415986a30302127a0fbc48b0bdd07860f0815d169507865a18b07162a0b9c4ef8b4d05661a8c3348181094905ee28a838282bb05740bd4181838223220bdc9df05222bc20bcc1c119210576464827b06ea05741fa8b2b083a2c1c4d889df02f22d148158a8f0e361da20bcc4d1087a2d0a0aec27b119209dc49c8a8f168a075c0c08f18829f22ec01f414399723202098c6d30f02) (ReplayFast.packedGroup 6 0x32610b80c105661a8c3048075017a00f41458a91077a1e3203ac00d089613dc03a8a95012e126c3748dbb1b46073410d40c1817a00f42ce40bd801a00f409b8c4f017a085c0a88935006a1bd42c4853d2062025c024834303f60cdc51140bd801a29b40fb840d017a1f7c06084f1050e01242c48e430b2a28c422181571445030667d80bd83ee1034536893500bb0034278828715de01260c58c7700ba012426f405d85120a444ee4049967e1df402481af00ba2cfc849806d99ba0aca030d06103fd017603781bc80a703241a94049966e0a2c527403185d204da00cc1c7038a13d431887190201003603080311a2e355c006811d0b1e40c42c881690062086c00c85510a9e18bc12d826e8033003411b80c7001a16442a8858f20623eac10d804300a6048c00c8d21196a012468940538b1e086c2c885511a360b846548d07009305a464f4019801a048c00c40319dca003200cc11d1999003600c800d026e01842a8855306f60bec1394019801a006465f800d026e31f4194832b0aa6153c25f8297127e0eac2c780490db5003663e8031001a153c2a98d6907be11fc2104031826e003422985510a9e154c02982fb006217ec376847f1b020bf2029c13700a635741938d6080a73584030837b1ad20d9c05e8355001a153c2a98421079e114c036846d032602dc0b58d6500ba15442a7858f00a6086c10182210c5e00ec6d3861680bb0b341b785510a9e0a6c02e406d86aa153c2a98421079e0d2c2118d650aa2153c1b782cd08560a6c3194031834a0cac1948d82801b003409b8c7d00c215442a98d69065209cc6b082fb059e2b9468b837b04be09ba006c5530aa200346ab85350a5e153c03082fb06f6077416785b106ce3e8c2fc801504be0484102813118fa00c421083cf023602f41a58d6d1a0605cc060806d01ce16dc64c8e17201203fa060c4c9051900366b68c7d00c235740658d03026e0c9c0b980c108e6015c6b0851d1ae20de40be800d02b612c414a819682fb35c474382231a52351426488e4819704dc63e80611aae35b46ae85910aa214bc2a785530a6a0774210811b079e048468180c1055a1bb44ad8385018a05a42da851d1a8635c46948cdb197e0de474380cb02f90ab66ab8121197e355c08d8cdb0696153c2a98421079e355c29a852f03ba032c57e85db20c2021c6528c7d018235b403085510a9e0d6c6b2851d09b20dc4264817d1d0e34a200cc54f0aa6006214dd0590ad20c5a00cc019079e17ca0cbc173032d02d605a8abe851b31f468b81eb1a5104c60988ca484e731f41958d5c84df04dc2a9810d0c5502f605e8ca482ff05fc005405380a615442a9858f0396059c335830306ce0082113cb6516c213fc5ae41598b2e185a0abc2e502b20ee4321863f0a0a197c1a9815708f505660aa815908f624841a94219823e40c45534137887631dc10c8137184d086650b822702760724351866914322fac10c871c826f04dc1138a170276072435186690a1a349c16f85570d5216bc33d8ead0252078418588ef06ae150c2554137844e285c28684890aae04dc46242278a1a285c7568227087601bc4778823212908660e088c4821b102c10c410b82160432093c1271c9109860d180a884bf16c4157425b86f616d210bc03d0265083601e895883df0e5c2a88aef095e0d5a0c0cc390fc102be057846e82fb05f410640e580de014204dc8e303ed01ce00a809b004101be039806f09ea154428485c704ea0b02039c03709ea0e1416280c5204901be1628073045a408403785b900e600dc27a8551144a0ce42a085c7057901be03784ad04e501ce27a8bed042e01bc039894319c501ce27a82170aa214242e3403384b6290a011c25f00460b8c12f828b04be00cc07284cf00460724351863f0d56114410384f30aa215dc14b86bd1b3e254c1d98fb118d6037c16f8a67090a01cc0ae40e584be0a2c072829120562ba2072c25f03921a8c14580230c7e060426780e4830333740e440e5964a2cc407288ee8067008c12f81c90d4618fc0c0828b0a4e178461382e500650606011825f03921a8c31f86ab05161ecc28485e1184e276c33083b302ba299c5e940338bc2309c7d989da8047008c3d9825f0516008c0c08033088e11040ae829913b6389c407418183921a8c30a8abd0e921d643a687410e1a11743b14033891e053c0e280230376097c2b981c90d4618242d182610a8a162400081c9051600cc35485ff030207bc0e881c905161a8414c880d101e0f6c40d418185321e72011c181091e053c00dc023095a006a130c48f0aa215cc55682610a99060612f84cf0392123c0a7828b0ae61a847c58559052e06044a9895d12be166463542618a9608e4381831a84bf133c188825f14962864202819e84bf0544267831107220722123c2ed12ad091623d81f6846705441858820843f16243304219881a26c2108c1c705ee00fa0e4d02b05662082039ce9502c6368c0e4400d80e60032107c0730c690836039831482b701cc0ad41ff80e6427a058c0b103c9064617581c1032214a429584a30f020eda0f0cea905ce0ab20d7c181035d06f652a828b1679062e3d5879083030a5c20b417983ae05e40e085fc82ef07846fb41319a2e08346a241279e5208347804079891a13f42714077989610d203ac0970cc901ce09380730566)))) (q (q (ReplayFast.packedGroup 6 0x4ec0e486a30c7e04dc369855b003e001435485af0cf619a4003849f0516023c094830b102e390c2ef40e98532001200fc0050516001409d81c90d46007c06f849f0382001c0908011118e03a400f80df027600140e486a30912127c02486a10ab60e4c0c940e9800a04ec0e486a3003e037c047849e803f04ec0e486a3000a19a407481c102da001407481c10242007c4658489000a070409d80070022231c1c5800502760724350855b0327092c23040e9800e04ec0e486a3000a04840c9866901d1064e226809702d2025c27b80df093e06ec10d416d85be349c465412182760724351863f026e01243d780050cf619a40038b231652155c09485de81d31c742e440cb85be294205cc49f0516023e0e088ca80ff1b3403f400582760724351867b0cd2001c27b8151073e06ec074812102da2fb4512808f03e61a441998369019602e4002416d8276054400384f70622304c0e48151000e1a8c3348d2705be0e7c0dd867b091213a43564121827607243518669073e06ec33d8151000e122469382df09d2169a074c8f7000f001c2e29067000f255c01e81c90d4619a424c871d0c2e255c01e81c90d4619a438e81bb0f6e02a4003837b01d1001e090804912ae00f40e486a30cd21c743db86a11f16185424c8e4d051e01540b68225051618f437588811a620a040038283092905b63db8957007a072435186690e3a06ec1bd80a882431edc4ab803d03921a8c334871d037602a427781210f65058e19d8048829309443838b1c828b314426a8c56823b0b9409b407780ea162c2c4858d009201dc6af821520560b14163868703260aa40b1811d0bad01de081858d18be3e8203acc7704c601dc03a81450f1640ac014414580ee098c03a82fb18ee051426e407780de081c0fc807701160e1a0a2c0350dea40c40ef413f87fa04da064c0c90399028e277801880db13c4090404d819605ec00c4001826e070417384a50ce216840f881c1026e01341948c610932070409b834b05ce01b400084dd1e0a0bec1df80ca80db04dc026832903823c22026c13703820b9c0268f070cf23c12026c1c1026e0b9c252866f0a26143c24c804d038204dc17384a50ce21684337850f0696126405180cd00da06946f083311bbe0bec1fc84d90b063f3c48289fd1ee5028e0e0813705ce129433885a10146033603381f0814704dc0e082e70696126403680cd09ba147c253821a809b0d2c09b8307032e0cb41fc8f0505f6301c36180a3072a103c0268b3b0e6e0e0c4c0813f0b6a0d340a484d302d901b60e0813705ce12640e58f05093207040e5813706960b9c0d580cd05f612640e58a451f9e01b40a240cd819a056e2698382819b04dc066841505f6056a0d5c1c1026e0b9c252866f0a1e0d2c24c81cb032e06946f083311bbe0bec1fc84d90b060e543c2865d019a0fcc220822a834b136409b81a5065206ac0d982fb1e1506ae09b85851ab6056c17d8607019a256c0f241a58ada076c78882fb072a03343da895b0299065e7d18f0482b7056c6f0418b9eaa3d4c2138ed082d705ac449417d96ee0d420b5c29311b5056e78883291e250036006823482af00347904155801a0f9a0a9c00d0bc9053600681b082630034649412f801a19f2091c00d035904860068aee823700343264035801a00d2086c00d0fc504060068ca081ff003433940f1801a0802077c00d1529034e00680d281db003474a40e7801a125a072c00d1a79033e00681b48197003430740c9801a06aa060c00d1f510276006854c803700342c48d4a801f003c00d8029013a0d3c11840bd9bd2095a04ec029001e006c0678121058e002200cc00d0b29003e00d803f0052003c00c87b2801f003c1c1401b805200fc00d80bd089e00fc01480f118be058c33f81ef013902f6014803f0376003c09b857905e6081c6358941029a3764159840d050e1a8c024876f0c122a340a8809581be1e3201fc029007e01b404a814f157a03b204ac029007e01b4103800f026e0254086857f0d5216bc28d8dd8812b003401f84f31d2a150c29c85410a8a054c36a4091856604bc2bd406d805200fc03689a700b901b6014803f026e0244205800f0aee13cc37882df00da15fc351863f21160124355859f012a0ee42fa80bd0532055412240bd8afe1aa42d7851709fe14c43f44095843e00fa048c137005200fc048810d0e261eea048c00f0aee02443b582dc8123003c036876f0dfe28ea036c151053221e4036887c80bb003c434405388860122007c02900a615dc00787b280a70394014c13b1cea083405e803d026e00a402e809100a610342924053807a1c8c01e820905760a647ed86ab0b3e1a8c2e186090b6a06ec3fd886b10921e3436f847b01be0a1c22d84590092218473188550ef6038c029409180ba00f405e8723026e025405e802900ba024401e86b50092390c09b840d053221cc3b78870812b00a402e803d0a49024601e8525021a00f439184f701220a1c0244091801a0c1202ec0bd007a167409b8029012209842bb8095021a017204ac3cd012a137202ec00d026e00a47ed86a30c7e024401e8c4f09e201745778bf9136214fc02440918aee025c07783ad09b900a60068217018201d422580bd007a032406f866516b2058c04882c5053a1a1c7c6828b16a2140c1b58387169e3a5410a8029202d) (q (ReplayFast.packedGroup 6 0x2fc186830903aa05bc07d820e818304dc1fe86d8814304dc050830f1e8a10041fe89b106f6037479d40a1922223e417483fd1e7d01567fa80410136134c5db851d046e3e8400a813b09aa01541bd80c10142135406e80d102d6034444387650cce3e2c149888f1106226c66883d1022e118a060c4d50082026c269851d1fea2edc11b8fa1002a04ec02a837b01a2079c09b80c1136a03c406a80cd0d8a0a5c0f040d59842309406a8abe81e3263c60f81bf047a3c12060c4d50082026c269851d1fea2edc11b8fa1002a04ec02a81e70a3e03c479a81170b0605141f983ef0a860302078c4d50082026c269851d1fea2edc11b8fa1002a04ec06881e701e217a409b8ff503ea075c77140f19fea010404d84d3176e147411b8fa1002a04ec06881e7026e13541748b0b019b3fd407887650ce216840e180cc81e3075c78d40559f4200540f38043206204dc5db8ff500aa03c407e80330282101c61e8ac903b226520a0cc0b1312076455d40fd81a204dc033856d19a2045c1f983ef073a11b40c28161028203f4203861a81fb2bec43687f902f221aa078c0d11f42010c81881371fea03c42b68cd1022e0fcc1f7839d08da06140b081410f4a101c3d44055826e2edc7fa80fd00aa23d448082e91e7d01567d08043206204dc11b8ff50ada334408b83f307de0e74236818502c2050402a8f0881fb3e840219031026e08dc5db8ff5018e3cd408b8583028a0fcc1f7839d08da0e140c2834b02c2050402a8f151e2e3b8477e8e7f1e263aac71f8377059603f20a2c03303a63c5478b84b71df904ee0f3813709aa019c1fc85850232107420c841f02763c640a2803303ae2aec56582e91e6105160c084d50a2a060c56d8145183e319c0a183a3053a0afc5d841838306263c6168ac1136206fc12a814283071b4c17483ae8277079c09b84d51e3204ec0c1891b122223e431d890c830704dc0c0c30f1e6504ee01988f512023ce417484b71ea103c631188c2813713c404d4065826e1bcc40f86fb00ca25ea020c51f1f42010404dc2370d610106021804109aa072c2b7825109a614744d982791dbe0c4c1fc811901e202dc2378c610c2e026c3418269057e239407a81271c9a0a84336409b8c2e046462480b708de04dc02180410026072c14e822d0556049c09d8eaf1d46026c1998181028626620c0c617030226a420d8996830335fc6d5836c827704f410c87cb030201543e284fb0f8103c613c856f0626046402080150396079460d819d20a603c40938ffd008601040c18d11043233aa085cef30b0a3bda071c3f302ae0c7205cc19700e701b40c9406f80de134c0c9406f80de134c036406f89a6065a036c06d06f60b14036807509e20e045aa8073086d01b60b6807701de02e4037813b00da012409b809f003e349c33785130a5a39040858e4b01c506e614780d6817302e40b64037851600da002c00511d9027e002809e836b001411341b1800a22f20d7c00505b506b60028e9e835700140dc41a5800a1b9a0cfc0050c5d065e002882883270014138416d800a0a120a7c00507f504ee002878a825300146df4121800a2cca08dc0051491042e0028bf281d3001451440e3800a2fea06bc00513d102a600289ce8123001451c408f800a2d9203dc005188901760028c6480a3001458d403f800a2c9a01ec005150100de00288ce805300143f34023800a22da00fc00501ad003e27982ef092100261cb8048800f21840708c0a800b001c0048005006e123c0a7800f004601ec2b98559044a012463586b5026d003e0078009800e0144145815d00a200140038009003e00f4014805d05661aa42d7830b000a001c004801f006e00f4028805d05320a2c01f81c50376123c108806f068210a409b82bb16320acc355859f0d46170c304820904a61b7c143817308a61164024808f100221643c680e305ca387a047c589078a0d1c598824902350176145806f16c615dc5d6819e80a300140038009007a15dc03782dd03ee0144204819e80a3001401e8577001201bc16e801f005228ec1c88090805301bc571857b0d5216bc014403d86b231ac4118005006e133c6ec4037803e0172014c51b16b5007e0048275058e00260048051000900265e1800903921aa42d782330012072435485af10420c2c6794007803e001c363800700ea208200fcc6b000f001400380370052007c2e4402994f60c4200fc2c30b4e001e0028037000e01d45e1807510461942003c00705661aa42d7801f0616419a00fc8230b89001e002803717aa0c42002c029205639d400381bb003e194409d81c90d4619a40028e81026d001e09d81c90d4619a400284a505ce04da002c08f007a07243518669000a02a40dd871d000d032e5468048817301dc255408f800a042a00fc0050151001e7348b16800b04dc002813b03921a8c00f800701720a2c5978fcf011e2c8c1748a50817303a400386c10009001e002829902760724351867b0912001c334871d0376349c16f84e9026e34ac00f80b91016004440640b98516001200fc00502760724351867b0cd2001c0748121003e1224693871d05be06ec2748518803f001409d81c90d4602e409d81c90d4618fc09b86d3003e001406f80ca824304ec0e486a30c7e04dc369801f000a19a409080df047e032e1458b23011e032c546412181d2) (ReplayFast.packedGroup 6 0x120c0c56b000905f60478ba882f7023c4154179811e2ba20b7c08f106105b604788c282d7023c5c14165811e2e120b1c08f105d057604782b082b7023c15b4157811e27ea0a7c08f13fd050e04788a08283023c4fc413b811e280a09bc08f15ed04b604788de8243023c416411b811e26e2085c08f11b904262c28004820b0c4c00240ff811e25c2079c08f12e503c6047897681db023c40240eb811e2a0a071c08f13a5034e0478af28163023c57c404f800a069c02781a1016215bc06940d184f20012067c08f17c5032e2568ec4817f107400240bd811e259474c401180360024008807a8153334400240a788320012052c00507f21614085843f01fa3bc204fc08f11c1003e002841d00360034638800f0011026604785a681231b64047cc77000902061648080811b1cec4d840178026005c09e831d010b1e2448580fd1ad502067868f0b01fa377a03bc031097500ce2af8561006501d62b0845902f101ce02980a280db00c408b8ad10c5100a6014818a80bb147c0bd405589a20012028c1e903ce02dc013810e808f075c040403f8b2e3cda01ec03d007e38140788f68807f03b407e8e06807b3d9c70180fb1ec900de39a800480531a4c07e80988037113c15c8004801f312c0ba4005832e064c0b28005001a00a40528029007a00a4002800d0036017400781af051607dc05480d718a500a6002800d00e60574090808f036a04da00dc193000a0024006801b02da0a2c1ab802902ba0484047805103620b7c06b84770cbe00dc2e18e5a806f0024048800d08d600da014c00500f218da007c00f005213d40c9402980e606ac09d81ad007e027c002800d0516023c0d881b50051003e039800f070500fe00d8192801f00fc2b98073000a003422680a7008e123c4d38085046e003c1dd822f190e0e22007c275031a0014179803f134e15cc0068181001e28d4237805500ba3d6c7aa80fd1c010156004810d0195011e03984dc807f064c03684da806f00240a0401f816e11ba002c193003605b41458193032e01d400280df007e1554028808f02ba015406a811d02de026c0b4808306a6144c34a851a800b00dc0cb819300ea0a2c002815d011e007c0a781b102423f4c64a401f8326015428a828b011e001405e84dd032e01d40ae807700aa081c0288047034a14042af8fbf0a2e114c22b868d0136023433d81630666342400f404781aa04742ae83b9008e191c11c8efe817b064c02a819700ea0a2c0ae80050276081c02880d5023a0ee45dd8642807b0a2c01e40a58516046a04ccf5b1da6109c7ac408985f626cc1b1817b079609e40c68604810b02f41c1408180661174588407f82863a32024c3450091011e046872880870cdc0b5402d9e9a03f47a740119b620c7a006cfcf02da00346da8091072a104439b802d1b1e2464603856d002202640848c590e8a3e8c2ec80430f090046208800d1b1e1d140ad400d882203440088085001a111c04082b1025900360428395005a15b42088011008e13c425081b315ae16341e1800d02260c840ab83f2808f0e542088105008e038c2b8404788220e545bb856d02fa0fc405283950ada10440be83f101a200b4042810500fe0c6407580f316ee0044158833501fe033c04480bf0086024416b8dd709ee011a044c0b7015602240974043817e0244021417d8822038a082c4d7005b13441ca856d082200b46eb8db305e21bf4071c11319ad021620880d1072a05f2016c39516ee15b420880d10b26163407182f905e212b41e18099020a0d44042800d0059038e208856d036616341ca80110fa6044c07141818cfe269a008c6f90022064a0bcc0e9195d05d60668482801f3fdc007416f88ae0474715416b823a18b434e8e4082cb01d40b641459eae03f47ae41439b6e03f474741418122058a09dc09f0382006c0cf413781ae1ada094ce7d071101ee0048091078d0176094805d08aa01ea08bc331026d03f6193813681f70ca409b406980d204da035c06b026d03c6195813681db0c9409b40e9861e04da06bc401026d03562038136819b108c23840c188460e9a05fc42308d902e62118fee80930d2402440a188ca012204dc445009102462208048811b0e7402440798b12012202cc4d50c0d015605c81ac808711bc046846c8047164c0b2401b803602e416e401b807a006c024816d032e01d401140298a2e3efc0ba868c804701540fb401b8046006c07440238046027c0218136804700a401e80d700b202e40b6819705ba01d40fb8091034a157c280809b014201e41fc8cb9073a34cc054824f004501e603a81f70136028429084531d960ccc03c801e814307dc08d824d0a6d026e280855f1f9e046c22c8fbe812301d40fb80d7091e028404883971f9e065408d835701360bc415282650151028616e80e900ea0ea405085c30c7e04dc25f82e506a60ee404180df1a8d0286346851a8137050c09b40598172012427a803d05ba01540fb816d032e01dc0764055803e109407480550053081c0dc802880ab027c21280e901ae0a3c2458028808700f41738739003d00be0638ff50082026c2698bb70a3a3e8411b8015008604ec017870b1c1a0e12017cff50082026c2698bb70a3a08dc7d08015027603440f3802f206204dc26a80550142030479a811718c201647768f451e3e393c75b819b0386))) (q (q (ReplayFast.packedGroup 6 0x18fc265865f022e11dc23d806b00d205cc791800b09c23962008c005004e0b2430f8007017e135c28f851d002216b401b8b9b004a0d2c1bf83670026005c5008f3911ca07946658ccf0c06049c10e8f2f003e01ac03480291c7a05fc7874029807e185a00fcddf02b2380200bc027000a135c05f8011006e0dfc28f85ad004a004c1b382df0a3a0b241fc809f0be205dc79b80171e72392428386030bd5005e22d845f11fd004600880ce8027003c002818d003e00a2008c00f000a001c04082c9031a280479888e50022004c00b8e01003e02bc014c727128a04aa00bc007000a003c26b851d01023ce47988a0111ca0b240088f2900260e140148dfd03a2165c00b802d03ee174c1eb86b28053009c05f86170426082c0488dff0062138463440178102135c0c6845708b2014c09881d28027031457f82131c02185c01d845903a5004607e8f32800b003c0138119030a004413685450256001413d40118022009c818811f01760262008c1ab0709001e0088033001e009c0b38237017e3b140388013022a01fc05280070096041c014801700bd001e013800f030a08dc0c681cb017e0fe4064813904d60a740d583851f36063c266808d04fa001a019c027017e003c24c8167034608dc0c684d700660304022813904d606ac0398384808b009c24c8013022a00a404c4033801e12640b38027030a08dc0c680bf1d8a01c4064804b002604540838029002e3ccc79880310d9100a602584308027059c3668237031a068c092800f04ee0614086804f0339003e019806f0026009c05380510232072408a8193017e01140ee8f1900c600a4023800f013604c40e58a00808f009c1fc8db700fe07ac06581b48053018c019806f0026009c05380511e3231fc08a8119032602fc02281dd0d4e00a40b0800f1d22011c02440638186018c0098027014e31fc08a811902ba07546fc8ecf1d1604d47774063804e029c01981930d4e004c63f8115023202fc037804502c200a6105802906ce00da022c3e1059100ce01380a7004e011403284d70316004c0e4806303261fb461d810f01b202742548a01119a027c01981fd03aa1a2a032c0270026064c03287ed021d0196022818d00ca009c05f806300aa004c06c80db0c92068c0918a0103aa00b2032c027032609ec009818702b5018e0138193008a004c03181810982063403287ed18750196072809d016e0364087406380a2004a022c0130232009a020c09b0261008e01183828027004c04c8045004301bc01383830042008e818811f017500860c680ef0371004e0098099008a00841c18023110a07740c68147041212ac09882fb01ba37ec092815f00c63952011c04500420e0c0ee8e770082059c022895b13020c7428e815b004501060228013004239dc500402180820264228801300410106022806500820754797406581320114009806504f607a2032c18d01de009c1fc8a0109ae3fdc256831d02ee00be79980fd1e61004e01380450132047c01780c70fda3eac00990311a16058202cc0bf004d00ae0158eba8093009c1fc81ed0c4a272403b89c6801f3c64054802707f2003c0f680b50062012402c81f7138201d44e84059806203842de81e30fea200c32580e90ac20f62024c9c901c21ff2007c1d70f4e0a4400740458326009a016c02d1bf100ae120850117e1008e79780230361009e0cf81048007337c02280030399008e78c8f39096e3cca010c18d0145005605e89870275000e0638002801f0244070817a8007000c0c280cc8007000c007801183ba079c1c1400f815600ac007800d003605d41be800912ea0122007c0ab015a056c015800f063a0df460e803d035a004408e80fa802305240df8ab8800700ac007831d09ae0e0405681e90156056c19a8027000604f405c809b0262072c4ba8b9b007a07540e281ad01aa1872001c00f09ae009c0558021021e003c05681e902b600ac18e801506fe031402c803d022601940d480110342000a010c02b001e0c740068183032e2e6c1c080c501261ccc042400f8042003c27b81b8801f0154015801505fe060401081050b2601bc1c1848301ce02cc011814b004e00540c481d9001e03da073c0550056005417f812f036600f401085930b16039c18f80eb01f504be01085930b1601540378181015a00ac7d780c50706120c1f18155025e13e20d9c181020a0344800414b8302033606881048043031401081b88007070c0018175019a06cc0a580d7038903ee6f88f3b01f63cfa089c1db007a0f540ea4085a002024c01e80c50006044c04241b388aa117475d412989de13cc26b40eb835a00c40d9408f851603aa020c08f025100160208004805f00bc00240898112001202cc0590009019604780648293023c0a441e7811e091a0eec4d5000905de0bb800480b7023c02d4039811e00e20edc08f065d07660478cfc83ab023c23c41c9811e0a9a095c12b0009071e047876c838b023c14f41c3811e1bca0dfc08f0e0d06f60478e748377023c5e141b9811e255a0dacc610009063e047818e8007023c00141b3811e25ea0d8c08f129506be04786e281eb023c07a41ad811e1bea0d5c08f0569069e0478b46834b023c55441a19b9a00120cfc4b50009066e6418004832f335c0024195a10e00120c9c41f0009062e2c08004830b15bc00241838ada) (ReplayFast.packedGroup 5 0x46008823b03ae172c00e829701fe0774078400d800a0244004800d000e004a006c009002a00c4259849909ae005c00680110ace08ec24386750d7212e42cd830702da3acc0cf800b071624241f64017813e10bc1c78677003614c200ac0090476005a004c009019d003633487648013002400681bc801300242e8800703ba015400f89cd1392005432c401f83ba06ec00482a300aa196402d400d837200340dd801f02a200842458098804300140f0801f0e72054200fc005003e12643638005000e28ec01080d5027e07dc525819b08a611a4050815102a6010c515402180160084077801502ba35f2010c00500160bec79f400d801a1744004400d800e0014011800900de00842cd86b90d7619a42e785c1146600c40e74009827600340ee814300aa055c0a780e3049e0022006c005028204ec04881510062349c334868d001a0c2c0a7400d82a201bc0ab81a70019006e03c8040801b00140a08143012200c46938667098612247228009800e046a002c007017e00240028473001a017400d85d900720062006c01b000a11cc03c804c8013067c00d800508e60574006831f0646150c2a58009036e1a9c01281c301ae11547088f7101fa04047bc4025820200f2002c005004e0712002c15d001a002c0cf801b000a0c7c19185430a9604040124005804e0174005801b02ba00140888018804f3dac04c4025836e00f2011c06f0022016a010c2430235004e148808e8023140c0088007096641e40d240118022140c0a8401185220044009842f019d004e0058011093214041c580210122003400d816d063e0e4c16f80790eca004c0dd813101e900860088503071a05b40cf800b090e008c07c8667004238a4096402383ae04b2010c00d003f00c404840178062121c09f82588027199c3388e790b4a025403d40118a020a440de81dd051602c2002c27f0009003e0ca800480170424002400781a2001601381930022030c773800b1bde0014013800b00aa02fc008800f0992001c63a886f005d001e005800500aa003c09280071d09003e01380a7017e28040b38ec51f5e00ba003c06b000a003c013800b09921314133810700ae015405380bf00de11bc1c18389069603140448145005a001c301817104520184043401180420012005c00500de009c011800500aa04cc02c8067004e0fe403685e0800b009c0538004800f395407e8e56800b001c00282c90022077413d87ed0a2211bc0058f3903ba07f404f400b83ba009c13d8511001e0e0c094834b0c3e063405f818507f2280479c88e503ca05343018f290332124c1c5802b0c32088c19c82df06aa0d9c1d881270c86)) (q (ReplayFast.packedGroup 3 0x5a40908685038d000e00281bd000202440188009019e0704252866f0a260fa404182990516002c10d80030206006409b86851c82026c0b74001800a06f40488009000200340b280cf053206440b180df08960a5c0b48387011603c2006c007001201bc007800d006a0a5c079400d800e002414c817a80030e0c003800100de05f2000c0050122035400281bd0122001c004806f021605ac0e08001053238ec0e5801b02f5001e0088007001a002414580d2800f001c04c8207002616cc007c00f04b9004e0038099040e0774225838280230a44004400798d622140088007128100460048297001200340088251035d) (ReplayFast.packedGroup 2 0x100aa001c02d400180120a4400281bd012200c400081b9000603bc04b855500fa06dc0ef400380120a6414580ec800300140de8091001200c417d80cf038200040e58f0480030004004828b02f1000600281bd000202440188009019e07041f480830322037c14c80030b26))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25646 : (runProg 6 (evenMask 217) (s25646,get4 s25646 0) p25646).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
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
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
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
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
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
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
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
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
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
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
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
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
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
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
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
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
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
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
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
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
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
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  intro h24 h28 h30 h64 h76 h80 h84 h88 h90 h93 h100 h103 h104 h116 h117 h127 h128
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u94 := (R u30 Z1500 30)
  have u40 := (R u104 Z2030 104)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have good : Claims4 f s25646 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4963,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1072 u117 117),(R Z5350 u90 90),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z2247,(R Z5742 u127 127),Z2247,Z2247⟩,⟨Z3515,(R Z6845 u28 28),Z3515,Z3515⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z5057 u84 84) u90 90),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u30 Z1450 30),(R (R Z5417 u90 90) u127 127),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨(R u104 Z2491 104),(R Z5992 u28 28),(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨Z3808,Z7092,Z3808,Z3808⟩⟩,⟨⟨(R Z518 u12 12),(R Z5159 u84 84),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R Z1762 u100 100),(R (R Z5522 u93 93) u100 100),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2830,(R Z6304 u80 80),Z2830,Z2830⟩,⟨(R (R Z4259 u90 90) u93 93),(R (R (R Z7512 u24 24) u28 28) u88 88),(R (R Z4259 u90 90) u93 93),(R (R Z4259 u90 90) u93 93)⟩⟩,⟨⟨(R u71 Z742 71),(R Z5256 u100 100),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u104 Z2076 104),Z5602,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u116 Z3105 116),Z6600,(R u116 Z3105 116),(R u116 Z3105 116)⟩,Z4594⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4981,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u7 Z1143 7),(R Z5366 u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2289 u100 100),(R Z5775 u117 117),(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨Z3644,Z6909,Z3644,Z3644⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z5075 u84 84) u90 90),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1557,Z5435,Z1557,Z1557⟩,⟨(R (R Z2584 u52 52) u58 58),Z6052,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3858,Z7181,Z3858,Z3858⟩⟩,⟨⟨(R u76 Z588 76),(R (R Z5191 u84 84) u127 127),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R (R Z1816 u100 100) u103 103),(R Z5544 u93 93),(R (R Z1816 u100 100) u103 103),(R (R Z1816 u100 100) u103 103)⟩,⟨(R u57 Z2939 57),Z6386,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨(R Z4295 u90 90),(R Z7594 u28 28),(R Z4295 u90 90),(R Z4295 u90 90)⟩⟩,⟨⟨(R u1 Z823 1),Z5290,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u121 Z2125 121),Z5629,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3319,Z6715,Z3319,Z3319⟩,(R (R Z4909 u84 84) u100 100)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5001 u100 100) u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u57 Z1250 57),(R Z5384 u90 90),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u126 Z2380 126),Z5805,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3710,Z6963,Z3710,Z3710⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z5101 u84 84) u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R (R Z1654 u88 88) u94 94) u128 128),Z5468,(R (R (R Z1654 u88 88) u94 94) u128 128),(R (R (R Z1654 u88 88) u94 94) u128 128)⟩,⟨(R u116 Z2643 116),(R (R Z6128 u24 24) u88 88),(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3886,Z7275,Z3886,Z3886⟩⟩,⟨⟨(R Z649 u93 93),(R Z5208 u93 93),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1897,(R (R Z5565 u93 93) u127 127),Z1897,Z1897⟩,⟨(R u121 Z2958 121),Z6440,(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨(R Z4380 u93 93),(R (R Z7709 u24 24) u88 88),(R Z4380 u93 93),(R Z4380 u93 93)⟩⟩,⟨⟨Z879,(R Z5318 u90 90),Z879,Z879⟩,⟨Z2177,(R (R Z5662 u100 100) u127 127),Z2177,Z2177⟩,⟨Z3372,(R Z6749 u80 80),Z3372,Z3372⟩,Z4931⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z5023,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1373,(R Z5400 u90 90),Z1373,Z1373⟩,⟨Z2425,Z5850,Z2425,Z2425⟩,⟨Z3760,Z7031,Z3760,Z3760⟩⟩,⟨⟨Z459,(R (R Z5126 u84 84) u127 127),Z459,Z459⟩,⟨Z1714,(R Z5502 u127 127),Z1714,Z1714⟩,⟨Z2735,Z6200,Z2735,Z2735⟩,⟨(R Z4123 u84 84),(R Z7407 u80 80),(R Z4123 u84 84),(R Z4123 u84 84)⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R Z5233 u93 93),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨Z1957,(R Z5584 u93 93),Z1957,Z1957⟩,⟨(R u57 Z3030 57),(R (R Z6506 u24 24) u88 88),(R u57 Z3030 57),(R u57 Z3030 57)⟩,⟨(R (R Z4419 u93 93) u127 127),(R Z7763 u28 28),(R (R Z4419 u93 93) u127 127),(R (R Z4419 u93 93) u127 127)⟩⟩,⟨⟨Z958,(R (R Z5334 u90 90) u93 93),Z958,Z958⟩,⟨Z2224,(R Z5690 u100 100),Z2224,Z2224⟩,⟨Z3428,Z6798,Z3428,Z3428⟩,(R Z4947 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4968 u93 93),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1076,(R (R Z5354 u90 90) u100 100),Z1076,Z1076⟩,⟨Z2254,Z5754,Z2254,Z2254⟩,⟨Z3564,Z6859,Z3564,Z3564⟩⟩,⟨⟨Z270,(R (R Z5061 u84 84) u100 100),Z270,Z270⟩,⟨(R u62 (R u30 Z1504 30) 62),(R Z5421 u93 93),(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨(R u57 Z2512 57),Z6004,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3824,(R (R Z7121 u24 24) u88 88),Z3824,Z3824⟩⟩,⟨⟨(R u76 Z526 76),(R (R Z5171 u84 84) u127 127),(R u76 Z526 76),(R u76 Z526 76)⟩,⟨Z1767,(R (R Z5526 u93 93) u100 100),Z1767,Z1767⟩,⟨Z2848,(R Z6316 u80 80),Z2848,Z2848⟩,⟨(R (R Z4267 u90 90) u100 100),(R (R Z7518 u24 24) u88 88),(R (R Z4267 u90 90) u100 100),(R (R Z4267 u90 90) u100 100)⟩⟩,⟨⟨(R u71 Z749 71),Z5268,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u104 (R (R Z2081 u100 100) u103 103) 104),Z5608,(R u104 (R (R Z2081 u100 100) u103 103) 104),(R u104 (R (R Z2081 u100 100) u103 103) 104)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6632,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,Z4610⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4985,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u7 Z1149 7),(R Z5371 u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z2316 u46 46) u61 61),Z5780,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3653,Z6925,Z3653,Z3653⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z5079 u84 84) u90 90),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1579,(R Z5439 u117 117),Z1579,Z1579⟩,⟨(R u116 Z2590 116),(R Z6062 u28 28),(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3862,(R Z7205 u28 28),Z3862,Z3862⟩⟩,⟨⟨(R (R u76 Z595 76) u80 80),(R (R Z5196 u90 90) u100 100),(R (R u76 Z595 76) u80 80),(R (R u76 Z595 76) u80 80)⟩,⟨Z1827,(R (R Z5550 u93 93) u127 127),Z1827,Z1827⟩,⟨(R u57 Z2946 57),(R (R Z6406 u24 24) u88 88),(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨(R Z4304 u90 90),(R (R (R Z7633 u24 24) u28 28) u88 88),(R Z4304 u90 90),(R Z4304 u90 90)⟩⟩,⟨⟨(R u65 Z843 65),Z5298,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z2136,Z5633,Z2136,Z2136⟩,⟨Z3324,Z6723,Z3324,Z3324⟩,(R Z4914 u84 84)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5006,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z5388 u90 90),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R u126 Z2388 126),(R Z5828 u117 117),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3716,(R (R (R Z6982 u24 24) u28 28) u88 88),Z3716,Z3716⟩⟩,⟨⟨Z387,(R (R Z5108 u84 84) u93 93),Z387,Z387⟩,⟨Z1659,Z5474,Z1659,Z1659⟩,⟨(R u116 Z2649 116),Z6138,(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨(R Z4057 u90 90),(R Z7300 u80 80),(R Z4057 u90 90),(R Z4057 u90 90)⟩⟩,⟨⟨Z653,(R Z5221 u127 127),Z653,Z653⟩,⟨(R (R Z1923 u103 103) u117 117),(R Z5569 u93 93),(R (R Z1923 u103 103) u117 117),(R (R Z1923 u103 103) u117 117)⟩,⟨(R u121 Z2962 121),Z6460,(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨(R Z4388 u93 93),(R (R Z7717 u24 24) u88 88),(R Z4388 u93 93),(R Z4388 u93 93)⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5322 u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z2186,(R Z5667 u100 100),Z2186,Z2186⟩,⟨Z3382,Z6757,Z3382,Z3382⟩,Z4935⟩⟩,⟨⟨⟨Z157,(R Z5035 u127 127),Z157,Z157⟩,⟨Z1388,(R Z5405 u90 90),Z1388,Z1388⟩,⟨Z2434,(R (R Z5859 u117 117) u127 127),Z2434,Z2434⟩,⟨Z3776,(R Z7058 u28 28),Z3776,Z3776⟩⟩,⟨⟨(R u76 Z467 76),(R (R Z5133 u84 84) u100 100),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1726,(R Z5510 u93 93),Z1726,Z1726⟩,⟨(R (R Z2744 u54 54) u61 61),Z6232,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨(R Z4147 u84 84),(R (R (R Z7436 u24 24) u80 80) u88 88),(R Z4147 u84 84),(R Z4147 u84 84)⟩⟩,⟨⟨(R (R Z704 u80 80) u94 94),Z5237,(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨(R u104 Z1965 104),(R Z5588 u100 100),(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u57 Z3034 57),(R (R Z6518 u24 24) u88 88),(R u57 Z3034 57),(R u57 Z3034 57)⟩,⟨(R Z4490 u100 100),Z7778,(R Z4490 u100 100),(R Z4490 u100 100)⟩⟩,⟨⟨(R Z968 u84 84),(R (R Z5338 u90 90) u93 93),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z2233,(R (R Z5703 u100 100) u117 117),Z2233,Z2233⟩,⟨Z3445,Z6812,Z3445,Z3445⟩,(R (R Z4951 u90 90) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4972 u93 93),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1121,(R (R Z5358 u90 90) u100 100),Z1121,Z1121⟩,⟨Z2271,Z5759,Z2271,Z2271⟩,⟨Z3572,Z6878,Z3572,Z3572⟩⟩,⟨⟨Z290,(R Z5066 u84 84),Z290,Z290⟩,⟨(R u62 (R u30 Z1513 30) 62),(R Z5425 u93 93),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨(R u121 Z2541 121),Z6016,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3829,(R Z7134 u28 28),Z3829,Z3829⟩⟩,⟨⟨(R u76 Z574 76),(R Z5178 u84 84),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1787,(R (R (R Z5531 u93 93) u100 100) u127 127),Z1787,Z1787⟩,⟨(R (R Z2876 u103 103) u127 127),(R Z6328 u80 80),(R (R Z2876 u103 103) u127 127),(R (R Z2876 u103 103) u127 127)⟩,⟨(R Z4276 u90 90),Z7539,(R Z4276 u90 90),(R Z4276 u90 90)⟩⟩,⟨⟨Z778,Z5275,Z778,Z778⟩,⟨(R u57 Z2093 57),Z5615,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u126 Z3205 126),Z6652,(R u126 Z3205 126),(R u126 Z3205 126)⟩,Z4666⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4990 u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u71 Z1172 71),(R Z5376 u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2325,(R Z5784 u117 117),Z2325,Z2325⟩,⟨Z3663,(R (R Z6936 u28 28) u80 80),Z3663,Z3663⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z5083 u84 84) u90 90),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R Z1601 u93 93) u127 127),(R Z5452 u100 100),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨Z2611,Z6074,Z2611,Z2611⟩,⟨Z3868,Z7224,Z3868,Z3868⟩⟩,⟨⟨Z609,(R Z5200 u90 90),Z609,Z609⟩,⟨(R (R Z1844 u40 40) u52 52),(R Z5556 u93 93),(R (R Z1844 u40 40) u52 52),(R (R Z1844 u40 40) u52 52)⟩,⟨(R u121 Z2950 121),Z6418,(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨(R (R Z4311 u90 90) u127 127),(R (R (R Z7689 u24 24) u28 28) u88 88),(R (R Z4311 u90 90) u127 127),(R (R Z4311 u90 90) u127 127)⟩⟩,⟨⟨(R u65 Z851 65),(R Z5306 u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z2157 u46 46) u58 58),Z5638,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3337,Z6732,Z3337,Z3337⟩,Z4922⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5012,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1341,(R Z5392 u90 90),Z1341,Z1341⟩,⟨(R u126 Z2394 126),Z5838,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3735,(R (R Z6989 u24 24) u88 88),Z3735,Z3735⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R Z5114 u84 84) u93 93) u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u65 Z1692 65),(R Z5487 u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u116 Z2694 116),Z6172,(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨(R Z4068 u93 93),(R Z7354 u28 28),(R Z4068 u93 93),(R Z4068 u93 93)⟩⟩,⟨⟨(R u30 Z658 30),(R Z5225 u93 93),(R u30 Z658 30),(R u30 Z658 30)⟩,⟨(R (R Z1949 u46 46) u54 54),(R (R Z5573 u93 93) u117 117),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6480,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,⟨(R Z4399 u93 93),(R Z7741 u28 28),(R Z4399 u93 93),(R Z4399 u93 93)⟩⟩,⟨⟨Z917,(R (R Z5326 u90 90) u127 127),Z917,Z917⟩,⟨Z2194,(R (R Z5671 u100 100) u127 127),Z2194,Z2194⟩,⟨Z3388,(R Z6769 u28 28),Z3388,Z3388⟩,(R Z4939 u90 90)⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R Z5043 u117 117),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨Z1392,(R Z5409 u90 90),Z1392,Z1392⟩,⟨(R (R Z2453 u103 103) u127 127),Z5960,(R (R Z2453 u103 103) u127 127),(R (R Z2453 u103 103) u127 127)⟩,⟨Z3783,Z7065,Z3783,Z3783⟩⟩,⟨⟨(R u76 Z479 76),(R (R Z5144 u84 84) u117 117),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1746,(R Z5514 u93 93),Z1746,Z1746⟩,⟨(R u126 Z2813 126),(R (R Z6252 u24 24) u88 88),(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨(R Z4182 u84 84),(R (R Z7445 u28 28) u80 80),(R Z4182 u84 84),(R Z4182 u84 84)⟩⟩,⟨⟨(R u7 Z713 7),Z5241,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u7 Z1992 7),(R Z5592 u100 100),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z3058 121),(R (R Z6530 u24 24) u88 88),(R u121 Z3058 121),(R u121 Z3058 121)⟩,⟨Z4531,Z7812,Z4531,Z4531⟩⟩,⟨⟨(R (R (R Z996 u24 24) u28 28) u52 52),(R Z5342 u90 90),(R (R (R Z996 u24 24) u28 28) u52 52),(R (R (R Z996 u24 24) u28 28) u52 52)⟩,⟨Z2238,Z5712,Z2238,Z2238⟩,⟨Z3471,(R (R Z6831 u24 24) u88 88),Z3471,Z3471⟩,Z4955⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4977 u93 93),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1127 u94 94),(R (R (R Z5362 u90 90) u100 100) u127 127),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u76 Z2278 76),Z5771,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3610,(R Z6891 u28 28),Z3610,Z3610⟩⟩,⟨⟨Z294,(R Z5071 u84 84),Z294,Z294⟩,⟨(R u62 (R u30 Z1519 30) 62),(R Z5431 u100 100),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨Z2560,Z6034,Z2560,Z2560⟩,⟨Z3835,Z7149,Z3835,Z3835⟩⟩,⟨⟨(R u76 Z581 76),(R Z5184 u84 84),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1805,(R Z5539 u93 93),Z1805,Z1805⟩,⟨(R (R (R (R Z2900 u24 24) u52 52) u54 54) u64 64),(R (R Z6360 u24 24) u88 88),(R (R (R (R Z2900 u24 24) u52 52) u54 54) u64 64),(R (R (R (R Z2900 u24 24) u52 52) u54 54) u64 64)⟩,⟨(R Z4284 u90 90),(R (R (R Z7578 u24 24) u28 28) u88 88),(R Z4284 u90 90),(R Z4284 u90 90)⟩⟩,⟨⟨Z811,(R Z5281 u117 117),Z811,Z811⟩,⟨(R u121 Z2117 121),Z5622,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R Z3232 u61 61) u64 64),Z6700,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩,(R Z4904 u84 84)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4995 u100 100),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1235,(R Z5380 u90 90),Z1235,Z1235⟩,⟨Z2344,Z5791,Z2344,Z2344⟩,⟨Z3675,Z6946,Z3675,Z3675⟩⟩,⟨⟨(R (R u71 Z333 71) u103 103),(R (R (R Z5087 u84 84) u90 90) u127 127),(R (R u71 Z333 71) u103 103),(R (R u71 Z333 71) u103 103)⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z5463 u127 127),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R Z2634 u52 52),Z6108,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3882,(R Z7248 u28 28),Z3882,Z3882⟩⟩,⟨⟨Z625,(R (R Z5204 u90 90) u117 117),Z625,Z625⟩,⟨Z1885,(R Z5561 u93 93),Z1885,Z1885⟩,⟨(R u121 Z2954 121),Z6428,(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨(R Z4371 u93 93),(R (R (R Z7696 u24 24) u28 28) u88 88),(R Z4371 u93 93),(R Z4371 u93 93)⟩⟩,⟨⟨Z859,(R Z5314 u90 90),Z859,Z859⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z5648 u117 117),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3352,Z6740,Z3352,Z3352⟩,Z4926⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5018,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1364 u28 28),(R (R Z5396 u90 90) u127 127),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2407,Z5845,Z2407,Z2407⟩,⟨Z3754,(R Z6995 u28 28),Z3754,Z3754⟩⟩,⟨⟨(R u65 Z427 65),(R Z5118 u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u65 Z1700 65),(R Z5493 u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u116 (R (R Z2716 u84 84) u100 100) 116),Z6188,(R u116 (R (R Z2716 u84 84) u100 100) 116),(R u116 (R (R Z2716 u84 84) u100 100) 116)⟩,⟨Z4094,Z7377,Z4094,Z4094⟩⟩,⟨⟨(R u30 Z669 30),(R Z5229 u93 93),(R u30 Z669 30),(R u30 Z669 30)⟩,⟨(R u104 Z1953 104),(R (R Z5580 u93 93) u127 127),(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R u57 Z3020 57),(R (R (R Z6496 u24 24) u28 28) u88 88),(R u57 Z3020 57),(R u57 Z3020 57)⟩,⟨(R (R Z4408 u93 93) u117 117),(R Z7748 u28 28),(R (R Z4408 u93 93) u117 117),(R (R Z4408 u93 93) u117 117)⟩⟩,⟨⟨Z928,(R (R Z5330 u90 90) u93 93),Z928,Z928⟩,⟨Z2210,(R Z5677 u100 100),Z2210,Z2210⟩,⟨Z3422,(R Z6785 u80 80),Z3422,Z3422⟩,(R Z4943 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5051 u117 117),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u76 Z1430 76),(R (R Z5413 u90 90) u117 117),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z5970 u80 80),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3789,(R Z7075 u80 80),Z3789,Z3789⟩⟩,⟨⟨Z493,(R Z5152 u84 84),Z493,Z493⟩,⟨Z1758,(R Z5518 u93 93),Z1758,Z1758⟩,⟨(R Z2821 u117 117),Z6284,(R Z2821 u117 117),(R Z2821 u117 117)⟩,⟨(R Z4200 u93 93),(R Z7483 u80 80),(R Z4200 u93 93),(R Z4200 u93 93)⟩⟩,⟨⟨(R u7 Z720 7),Z5245,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u7 Z1997 7),(R (R Z5597 u100 100) u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z6576,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩,⟨Z4566,Z7827,Z4566,Z4566⟩⟩,⟨⟨Z1046,(R Z5346 u90 90),Z1046,Z1046⟩,⟨Z2242,Z5732,Z2242,Z2242⟩,⟨Z3503,(R Z6839 u28 28),Z3503,Z3503⟩,Z4959⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4965 u127 127),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z1073 u93 93) u117 117),(R (R Z5351 u90 90) u127 127),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z2248,Z5745,Z2248,Z2248⟩,⟨Z3519,Z6848,Z3519,Z3519⟩⟩,⟨⟨Z247,(R Z5058 u84 84),Z247,Z247⟩,⟨(R u30 Z1455 30),(R Z5418 u93 93),(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨(R (R Z2503 u80 80) u128 128),Z5996,(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,⟨Z3809,Z7104,Z3809,Z3809⟩⟩,⟨⟨Z519,(R Z5160 u84 84),Z519,Z519⟩,⟨Z1763,(R (R Z5523 u93 93) u100 100),Z1763,Z1763⟩,⟨Z2836,(R (R (R Z6306 u24 24) u80 80) u88 88),Z2836,Z2836⟩,⟨(R (R Z4260 u90 90) u93 93),(R (R Z7513 u24 24) u88 88),(R (R Z4260 u90 90) u93 93),(R (R Z4260 u90 90) u93 93)⟩⟩,⟨⟨(R u71 Z745 71),Z5258,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u104 (R (R Z2077 u100 100) u103 103) 104),Z5603,(R u104 (R (R Z2077 u100 100) u103 103) 104),(R u104 (R (R Z2077 u100 100) u103 103) 104)⟩,⟨(R u116 Z3106 116),Z6602,(R u116 Z3106 116),(R u116 Z3106 116)⟩,Z4596⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4982,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u7 Z1145 7),(R Z5367 u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2295,Z5777,Z2295,Z2295⟩,⟨Z3645,Z6918,Z3645,Z3645⟩⟩,⟨⟨(R u7 Z316 7),(R (R (R Z5076 u84 84) u90 90) u100 100),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1560,Z5436,Z1560,Z1560⟩,⟨(R (R Z2585 u54 54) u58 58),Z6056,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3859,(R Z7194 u80 80),Z3859,Z3859⟩⟩,⟨⟨(R u76 Z592 76),(R Z5193 u90 90),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R Z1817 u103 103),(R (R Z5547 u93 93) u117 117),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u57 Z2940 57),Z6392,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨(R (R Z4299 u90 90) u117 117),Z7608,(R (R Z4299 u90 90) u117 117),(R (R Z4299 u90 90) u117 117)⟩⟩,⟨⟨(R u1 Z825 1),(R Z5291 u127 127),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u121 Z2126 121),Z5630,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3321,(R Z6716 u80 80),Z3321,Z3321⟩,(R Z4910 u84 84)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5002,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u57 Z1251 57),(R Z5385 u90 90),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u126 Z2382 126),(R Z5812 u117 117),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3712,Z6964,Z3712,Z3712⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z5102 u84 84) u93 93),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R (R Z1655 u80 80) u94 94) u128 128),(R Z5469 u117 117),(R (R (R Z1655 u80 80) u94 94) u128 128),(R (R (R Z1655 u80 80) u94 94) u128 128)⟩,⟨(R u116 Z2645 116),(R Z6130 u28 28),(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3899,(R Z7293 u80 80),Z3899,Z3899⟩⟩,⟨⟨(R Z650 u93 93),Z5209,(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R Z1919 u103 103),(R Z5566 u93 93),(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R u121 Z2959 121),Z6448,(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨(R Z4383 u93 93),(R (R Z7712 u24 24) u88 88),(R Z4383 u93 93),(R Z4383 u93 93)⟩⟩,⟨⟨Z882,(R Z5319 u90 90),Z882,Z882⟩,⟨Z2180,(R Z5663 u100 100),Z2180,Z2180⟩,⟨Z3373,Z6751,Z3373,Z3373⟩,Z4932⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z5027,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1375,(R Z5401 u90 90),Z1375,Z1375⟩,⟨Z2427,(R Z5851 u127 127),Z2427,Z2427⟩,⟨Z3762,Z7050,Z3762,Z3762⟩⟩,⟨⟨Z460,(R (R Z5127 u84 84) u100 100),Z460,Z460⟩,⟨Z1720,(R (R Z5505 u117 117) u127 127),Z1720,Z1720⟩,⟨(R (R Z2740 u54 54) u61 61),Z6202,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨(R (R Z4127 u84 84) u90 90),(R (R (R Z7412 u24 24) u80 80) u88 88),(R (R Z4127 u84 84) u90 90),(R (R Z4127 u84 84) u90 90)⟩⟩,⟨⟨(R (R Z701 u80 80) u94 94),(R (R Z5234 u93 93) u127 127),(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨(R u104 Z1961 104),(R (R Z5585 u93 93) u127 127),(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u57 Z3031 57),(R (R Z6508 u24 24) u88 88),(R u57 Z3031 57),(R u57 Z3031 57)⟩,⟨(R (R Z4420 u93 93) u127 127),(R Z7767 u28 28),(R (R Z4420 u93 93) u127 127),(R (R Z4420 u93 93) u127 127)⟩⟩,⟨⟨(R Z964 u84 84),(R (R Z5335 u90 90) u93 93),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2226,(R Z5691 u100 100),Z2226,Z2226⟩,⟨Z3430,(R (R Z6807 u24 24) u88 88),Z3430,Z3430⟩,(R (R Z4948 u90 90) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4969 u93 93),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u30 Z1081 30),(R (R Z5355 u90 90) u100 100),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨Z2256,Z5755,Z2256,Z2256⟩,⟨Z3568,Z6860,Z3568,Z3568⟩⟩,⟨⟨Z287,(R Z5062 u84 84),Z287,Z287⟩,⟨(R u62 (R u30 Z1507 30) 62),(R Z5422 u93 93),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨(R u57 Z2515 57),Z6006,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3826,(R Z7128 u28 28),Z3826,Z3826⟩⟩,⟨⟨(R u76 Z529 76),(R Z5172 u84 84),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1768,(R (R (R Z5528 u93 93) u100 100) u117 117),Z1768,Z1768⟩,⟨Z2850,(R Z6318 u80 80),Z2850,Z2850⟩,⟨(R Z4271 u90 90),(R Z7523 u28 28),(R Z4271 u90 90),(R Z4271 u90 90)⟩⟩,⟨⟨(R u71 Z751 71),Z5269,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z2083,Z5610,Z2083,Z2083⟩,⟨(R u126 Z3197 126),Z6638,(R u126 Z3197 126),(R u126 Z3197 126)⟩,Z4614⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4986,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u71 Z1167 71),(R (R Z5372 u90 90) u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2318 u46 46) u61 61),Z5781,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3656,Z6928,Z3656,Z3656⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z5080 u84 84) u90 90),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1584,(R Z5444 u100 100),Z1584,Z1584⟩,⟨(R u116 Z2598 116),Z6068,(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3863,Z7211,Z3863,Z3863⟩⟩,⟨⟨(R (R u76 Z597 76) u80 80),(R Z5197 u90 90),(R (R u76 Z597 76) u80 80),(R (R u76 Z597 76) u80 80)⟩,⟨Z1833,(R Z5552 u93 93),Z1833,Z1833⟩,⟨(R u57 Z2947 57),(R (R Z6408 u24 24) u88 88),(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨(R Z4306 u90 90),(R (R Z7636 u24 24) u88 88),(R Z4306 u90 90),(R Z4306 u90 90)⟩⟩,⟨⟨(R u65 Z845 65),Z5301,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z2140,Z5635,Z2140,Z2140⟩,⟨Z3326,Z6725,Z3326,Z3326⟩,(R Z4915 u84 84)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5007,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u30 Z1293 30),(R (R Z5389 u90 90) u127 127),(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨(R u126 Z2390 126),(R Z5831 u127 127),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3718,(R (R Z6984 u24 24) u88 88),Z3718,Z3718⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z5111 u84 84) u93 93) u117 117),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u1 Z1663 1),Z5475,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2658,Z6148,Z2658,Z2658⟩,⟨(R Z4059 u90 90),(R Z7303 u80 80),(R Z4059 u90 90),(R Z4059 u90 90)⟩⟩,⟨⟨Z654,(R Z5222 u93 93),Z654,Z654⟩,⟨Z1924,(R Z5570 u93 93),Z1924,Z1924⟩,⟨(R u121 Z2963 121),Z6464,(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨(R Z4391 u93 93),(R (R Z7727 u24 24) u88 88),(R Z4391 u93 93),(R Z4391 u93 93)⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z5323 u90 90) u117 117),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z2187,(R (R Z5668 u100 100) u117 117),Z2187,Z2187⟩,⟨Z3384,Z6758,Z3384,Z3384⟩,(R Z4936 u127 127)⟩⟩,⟨⟨⟨Z160,Z5036,Z160,Z160⟩,⟨Z1389,(R Z5406 u90 90),Z1389,Z1389⟩,⟨(R (R Z2448 u103 103) u127 127),(R (R Z5871 u117 117) u127 127),(R (R Z2448 u103 103) u127 127),(R (R Z2448 u103 103) u127 127)⟩,⟨Z3778,Z7060,Z3778,Z3778⟩⟩,⟨⟨(R u76 Z470 76),(R (R Z5136 u84 84) u100 100),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1729,(R Z5511 u93 93),Z1729,Z1729⟩,⟨(R Z2745 u61 61),(R Z6236 u80 80),(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨(R Z4150 u84 84),(R (R (R Z7437 u24 24) u80 80) u88 88),(R Z4150 u84 84),(R Z4150 u84 84)⟩⟩,⟨⟨Z705,Z5238,Z705,Z705⟩,⟨(R u104 Z1966 104),(R Z5589 u100 100),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u121 Z3046 121),(R (R Z6520 u24 24) u88 88),(R u121 Z3046 121),(R u121 Z3046 121)⟩,⟨(R Z4494 u100 100),Z7799,(R Z4494 u100 100),(R Z4494 u100 100)⟩⟩,⟨⟨Z973,(R (R (R Z5339 u90 90) u93 93) u127 127),Z973,Z973⟩,⟨Z2235,(R (R (R Z5704 u100 100) u117 117) u127 127),Z2235,Z2235⟩,⟨Z3446,Z6814,Z3446,Z3446⟩,(R Z4952 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4973 u93 93),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1123 u88 88) u94 94),(R (R (R Z5359 u90 90) u100 100) u117 117),(R (R Z1123 u88 88) u94 94),(R (R Z1123 u88 88) u94 94)⟩,⟨(R u76 Z2272 76),(R Z5760 u127 127),(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨Z3575,Z6880,Z3575,Z3575⟩⟩,⟨⟨Z291,(R Z5067 u84 84),Z291,Z291⟩,⟨(R u62 (R u30 Z1515 30) 62),(R Z5426 u93 93),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨(R u121 Z2542 121),Z6018,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3830,(R Z7136 u28 28),Z3830,Z3830⟩⟩,⟨⟨(R u76 Z575 76),(R Z5181 u84 84),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1788,(R Z5532 u93 93),Z1788,Z1788⟩,⟨(R (R (R Z2877 u103 103) u117 117) u127 127),(R Z6334 u80 80),(R (R (R Z2877 u103 103) u117 117) u127 127),(R (R (R Z2877 u103 103) u117 117) u127 127)⟩,⟨(R Z4278 u90 90),Z7542,(R Z4278 u90 90),(R Z4278 u90 90)⟩⟩,⟨⟨(R Z779 u12 12),(R Z5276 u127 127),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u57 Z2095 57),(R Z5616 u127 127),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z3207 126),Z6660,(R u126 Z3207 126),(R u126 Z3207 126)⟩,Z4667⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4991 u100 100),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u71 Z1174 71),(R Z5377 u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2330,(R (R Z5785 u117 117) u127 127),Z2330,Z2330⟩,⟨Z3665,(R Z6938 u80 80),Z3665,Z3665⟩⟩,⟨⟨(R u71 Z327 71),(R (R (R Z5084 u84 84) u90 90) u117 117),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R Z1602 u93 93) u127 127),(R (R Z5453 u100 100) u127 127),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨Z2613,Z6076,Z2613,Z2613⟩,⟨Z3875,(R (R Z7240 u24 24) u88 88),Z3875,Z3875⟩⟩,⟨⟨Z620,(R Z5201 u90 90),Z620,Z620⟩,⟨Z1871,(R Z5557 u93 93),Z1871,Z1871⟩,⟨(R u121 Z2951 121),Z6420,(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨(R Z4316 u93 93),(R (R (R Z7690 u24 24) u28 28) u88 88),(R Z4316 u93 93),(R Z4316 u93 93)⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z5309 u117 117) u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z5642 u127 127),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3339,(R Z6733 u80 80),Z3339,Z3339⟩,(R Z4923 u93 93)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5013,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1355,(R (R Z5393 u90 90) u117 117),Z1355,Z1355⟩,⟨Z2401,Z5841,Z2401,Z2401⟩,⟨Z3737,(R Z6992 u28 28),Z3737,Z3737⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z5115 u84 84) u100 100),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u65 Z1694 65),Z5488,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u116 Z2697 116),(R Z6176 u80 80),(R u116 Z2697 116),(R u116 Z2697 116)⟩,⟨Z4082,(R Z7355 u28 28),Z4082,Z4082⟩⟩,⟨⟨Z663,(R Z5226 u93 93),Z663,Z663⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),(R Z5575 u93 93),(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6484,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,⟨(R Z4403 u93 93),(R Z7742 u28 28),(R Z4403 u93 93),(R Z4403 u93 93)⟩⟩,⟨⟨Z919,(R (R Z5327 u90 90) u93 93),Z919,Z919⟩,⟨Z2196,(R Z5673 u100 100),Z2196,Z2196⟩,⟨Z3413,(R Z6780 u80 80),Z3413,Z3413⟩,(R (R Z4940 u90 90) u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5044,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1393,(R Z5410 u90 90),Z1393,Z1393⟩,⟨Z2454,Z5962,Z2454,Z2454⟩,⟨Z3784,(R Z7068 u80 80),Z3784,Z3784⟩⟩,⟨⟨(R u76 Z481 76),(R Z5146 u84 84),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1755,(R Z5515 u93 93),Z1755,Z1755⟩,⟨(R u126 Z2815 126),Z6260,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨(R Z4191 u90 90),(R (R Z7446 u28 28) u80 80),(R Z4191 u90 90),(R Z4191 u90 90)⟩⟩,⟨⟨(R u7 Z714 7),Z5242,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u7 Z1993 7),(R Z5593 u100 100),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z3059 121),(R (R Z6532 u24 24) u88 88),(R u121 Z3059 121),(R u121 Z3059 121)⟩,⟨(R Z4539 u117 117),Z7814,(R Z4539 u117 117),(R Z4539 u117 117)⟩⟩,⟨⟨Z1023,(R Z5343 u90 90),Z1023,Z1023⟩,⟨Z2239,Z5715,Z2239,Z2239⟩,⟨Z3472,(R (R Z6832 u24 24) u88 88),Z3472,Z3472⟩,Z4956⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4978 u93 93) u127 127),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1128 u88 88) u94 94),(R Z5363 u90 90),(R (R Z1128 u88 88) u94 94),(R (R Z1128 u88 88) u94 94)⟩,⟨(R u76 Z2281 76),Z5772,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3613,Z6894,Z3613,Z3613⟩⟩,⟨⟨Z295,(R (R Z5072 u84 84) u127 127),Z295,Z295⟩,⟨(R u62 (R u30 Z1520 30) 62),Z5432,(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨Z2570,Z6040,Z2570,Z2570⟩,⟨Z3837,Z7154,Z3837,Z3837⟩⟩,⟨⟨(R u76 Z582 76),(R (R Z5186 u84 84) u127 127),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R (R Z1813 u100 100) u103 103),(R Z5540 u93 93),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R (R (R (R (R Z2904 u24 24) u40 40) u52 52) u54 54) u64 64),(R Z6362 u28 28),(R (R (R (R (R Z2904 u24 24) u40 40) u52 52) u54 54) u64 64),(R (R (R (R (R Z2904 u24 24) u40 40) u52 52) u54 54) u64 64)⟩,⟨(R Z4286 u90 90),(R (R Z7580 u24 24) u88 88),(R Z4286 u90 90),(R Z4286 u90 90)⟩⟩,⟨⟨(R u1 Z814 1),Z5285,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u121 Z2119 121),Z5623,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R Z3233 u61 61) u64 64),Z6708,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩,(R (R Z4905 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4997 u100 100),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u57 Z1239 57),(R (R Z5381 u90 90) u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2345,Z5794,Z2345,Z2345⟩,⟨Z3677,(R (R Z6948 u24 24) u88 88),Z3677,Z3677⟩⟩,⟨⟨Z334,(R (R Z5088 u84 84) u93 93),Z334,Z334⟩,⟨Z1606,Z5464,Z1606,Z1606⟩,⟨(R Z2635 u52 52),(R Z6112 u80 80),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3883,(R Z7254 u28 28),Z3883,Z3883⟩⟩,⟨⟨Z632,(R Z5205 u90 90),Z632,Z632⟩,⟨Z1888,(R (R Z5562 u93 93) u117 117),Z1888,Z1888⟩,⟨(R u121 Z2955 121),Z6434,(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨(R (R Z4374 u93 93) u100 100),(R (R Z7705 u24 24) u88 88),(R (R Z4374 u93 93) u100 100),(R (R Z4374 u93 93) u100 100)⟩⟩,⟨⟨Z864,(R (R Z5315 u90 90) u100 100),Z864,Z864⟩,⟨Z2164,(R (R Z5649 u117 117) u127 127),Z2164,Z2164⟩,⟨Z3353,Z6741,Z3353,Z3353⟩,Z4927⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5019,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1365 u28 28),(R Z5397 u90 90),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2411,(R Z5846 u127 127),Z2411,Z2411⟩,⟨Z3756,Z7009,Z3756,Z3756⟩⟩,⟨⟨(R u65 Z428 65),(R Z5121 u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u65 Z1701 65),Z5494,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u116 (R (R Z2717 u84 84) u100 100) 116),(R (R Z6190 u24 24) u88 88),(R u116 (R (R Z2717 u84 84) u100 100) 116),(R u116 (R (R Z2717 u84 84) u100 100) 116)⟩,⟨Z4098,Z7384,Z4098,Z4098⟩⟩,⟨⟨Z683,(R Z5230 u93 93),Z683,Z683⟩,⟨(R u104 Z1954 104),(R (R Z5581 u93 93) u117 117),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u57 Z3021 57),(R (R Z6500 u24 24) u88 88),(R u57 Z3021 57),(R u57 Z3021 57)⟩,⟨(R Z4411 u93 93),(R Z7751 u28 28),(R Z4411 u93 93),(R Z4411 u93 93)⟩⟩,⟨⟨Z938,(R (R Z5331 u90 90) u93 93),Z938,Z938⟩,⟨Z2212,(R Z5678 u100 100),Z2212,Z2212⟩,⟨Z3424,(R Z6786 u80 80),Z3424,Z3424⟩,(R Z4944 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5052 u117 117),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u76 Z1439 76),(R (R (R Z5414 u90 90) u117 117) u127 127),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R (R (R Z2480 u40 40) u46 46) u64 64),Z5976,(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R Z2480 u40 40) u46 46) u64 64)⟩,⟨Z3803,(R Z7078 u80 80),Z3803,Z3803⟩⟩,⟨⟨Z509,(R (R Z5153 u84 84) u117 117),Z509,Z509⟩,⟨(R Z1759 u100 100),(R Z5519 u93 93),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2825,Z6292,Z2825,Z2825⟩,⟨Z4211,(R Z7491 u28 28),Z4211,Z4211⟩⟩,⟨⟨(R u7 Z722 7),(R Z5246 u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u104 Z2070 104),Z5598,(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z6580,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩,⟨Z4570,Z7831,Z4570,Z4570⟩⟩,⟨⟨Z1047,(R Z5347 u90 90),Z1047,Z1047⟩,⟨Z2243,Z5736,Z2243,Z2243⟩,⟨Z3505,(R Z6840 u28 28),Z3505,Z3505⟩,Z4960⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4966 u93 93),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z1074 u93 93) u117 117),(R (R Z5352 u90 90) u100 100),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z2250,(R Z5748 u117 117),Z2250,Z2250⟩,⟨Z3528,Z6849,Z3528,Z3528⟩⟩,⟨⟨Z268,(R (R Z5059 u84 84) u93 93),Z268,Z268⟩,⟨Z1461,(R (R Z5419 u93 93) u100 100),Z1461,Z1461⟩,⟨Z2507,Z5998,Z2507,Z2507⟩,⟨Z3821,(R (R (R Z7118 u24 24) u28 28) u88 88),Z3821,Z3821⟩⟩,⟨⟨(R u76 Z523 76),(R Z5167 u84 84),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R Z1764 u100 100),(R (R Z5524 u93 93) u100 100),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2837,(R (R (R Z6308 u24 24) u80 80) u88 88),Z2837,Z2837⟩,⟨(R Z4263 u90 90),(R (R Z7514 u24 24) u88 88),(R Z4263 u90 90),(R Z4263 u90 90)⟩⟩,⟨⟨(R u71 Z746 71),Z5261,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u104 (R (R Z2078 u100 100) u103 103) 104),Z5605,(R u104 (R (R Z2078 u100 100) u103 103) 104),(R u104 (R (R Z2078 u100 100) u103 103) 104)⟩,⟨(R u116 Z3117 116),Z6614,(R u116 Z3117 116),(R u116 Z3117 116)⟩,Z4602⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4983,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u7 Z1146 7),(R (R Z5369 u90 90) u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2306,(R Z5778 u127 127),Z2306,Z2306⟩,⟨Z3647,(R Z6922 u28 28),Z3647,Z3647⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z5077 u84 84) u90 90),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1566,Z5437,Z1566,Z1566⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R Z6058 u24 24) u88 88),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3860,(R Z7195 u80 80),Z3860,Z3860⟩⟩,⟨⟨(R (R u76 Z593 76) u80 80),(R (R Z5194 u90 90) u93 93),(R (R u76 Z593 76) u80 80),(R (R u76 Z593 76) u80 80)⟩,⟨Z1820,(R Z5548 u93 93),Z1820,Z1820⟩,⟨(R u57 Z2941 57),Z6400,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨(R (R Z4300 u90 90) u117 117),Z7609,(R (R Z4300 u90 90) u117 117),(R (R Z4300 u90 90) u117 117)⟩⟩,⟨⟨(R u1 Z827 1),Z5292,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u121 Z2128 121),(R Z5631 u127 127),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3322,Z6718,Z3322,Z3322⟩,(R Z4911 u84 84)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5003,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u121 Z1276 121),(R (R Z5386 u90 90) u117 117),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u126 Z2384 126),(R Z5816 u127 127),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3713,Z6965,Z3713,Z3713⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R (R (R Z5103 u84 84) u93 93) u100 100),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R (R (R (R Z1656 u80 80) u88 88) u94 94) u128 128),Z5471,(R (R (R (R Z1656 u80 80) u88 88) u94 94) u128 128),(R (R (R (R Z1656 u80 80) u88 88) u94 94) u128 128)⟩,⟨(R u116 Z2646 116),(R Z6132 u28 28),(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3931,(R (R Z7297 u28 28) u80 80),Z3931,Z3931⟩⟩,⟨⟨(R Z651 u93 93),(R Z5210 u100 100),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R (R Z1920 u103 103) u117 117),(R Z5567 u93 93),(R (R Z1920 u103 103) u117 117),(R (R Z1920 u103 103) u117 117)⟩,⟨(R u121 Z2960 121),(R (R Z6450 u24 24) u88 88),(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨(R Z4384 u93 93),(R (R Z7714 u24 24) u88 88),(R Z4384 u93 93),(R Z4384 u93 93)⟩⟩,⟨⟨Z897,(R Z5320 u90 90),Z897,Z897⟩,⟨Z2183,(R Z5665 u100 100),Z2183,Z2183⟩,⟨Z3375,(R (R Z6753 u24 24) u88 88),Z3375,Z3375⟩,(R Z4933 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z5031,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1376,(R (R Z5402 u90 90) u127 127),Z1376,Z1376⟩,⟨Z2428,(R Z5852 u127 127),Z2428,Z2428⟩,⟨Z3763,Z7054,Z3763,Z3763⟩⟩,⟨⟨(R Z461 u12 12),(R (R Z5128 u84 84) u100 100),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1723,(R Z5508 u127 127),Z1723,Z1723⟩,⟨(R (R Z2741 u54 54) u61 61),Z6206,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨(R (R Z4135 u84 84) u93 93),(R Z7416 u80 80),(R (R Z4135 u84 84) u93 93),(R (R Z4135 u84 84) u93 93)⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R Z5235 u100 100),(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨(R u104 Z1962 104),(R (R Z5586 u93 93) u127 127),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u57 Z3032 57),(R (R Z6510 u24 24) u88 88),(R u57 Z3032 57),(R u57 Z3032 57)⟩,⟨Z4434,Z7769,Z4434,Z4434⟩⟩,⟨⟨(R Z966 u84 84),(R (R (R Z5336 u90 90) u93 93) u117 117),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2228,(R (R Z5692 u100 100) u127 127),Z2228,Z2228⟩,⟨Z3441,(R Z6808 u28 28),Z3441,Z3441⟩,(R Z4949 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4970 u93 93),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1082,(R (R Z5356 u90 90) u100 100),Z1082,Z1082⟩,⟨Z2259,(R Z5757 u117 117),Z2259,Z2259⟩,⟨Z3569,Z6865,Z3569,Z3569⟩⟩,⟨⟨Z288,(R Z5063 u84 84),Z288,Z288⟩,⟨(R u62 (R u30 Z1509 30) 62),(R Z5423 u93 93),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨(R u57 Z2518 57),Z6008,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3827,(R Z7129 u28 28),Z3827,Z3827⟩⟩,⟨⟨Z535,(R Z5173 u84 84),Z535,Z535⟩,⟨Z1770,(R (R Z5529 u93 93) u100 100),Z1770,Z1770⟩,⟨(R (R (R Z2872 u103 103) u117 117) u127 127),(R Z6320 u80 80),(R (R (R Z2872 u103 103) u117 117) u127 127),(R (R (R Z2872 u103 103) u117 117) u127 127)⟩,⟨(R Z4272 u90 90),(R Z7524 u28 28),(R Z4272 u90 90),(R Z4272 u90 90)⟩⟩,⟨⟨Z772,Z5270,Z772,Z772⟩,⟨(R u57 Z2086 57),Z5611,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 Z3198 126),Z6642,(R u126 Z3198 126),(R u126 Z3198 126)⟩,Z4650⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4987 u117 117),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u71 Z1169 71),(R Z5373 u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z5782 u127 127),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3658,(R Z6932 u80 80),Z3658,Z3658⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z5081 u84 84) u90 90),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1585,(R Z5446 u100 100),Z1585,Z1585⟩,⟨(R u116 Z2602 116),Z6070,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3864,(R (R Z7216 u24 24) u88 88),Z3864,Z3864⟩⟩,⟨⟨(R (R u76 Z598 76) u80 80),(R Z5198 u90 90),(R (R u76 Z598 76) u80 80),(R (R u76 Z598 76) u80 80)⟩,⟨(R (R Z1839 u40 40) u52 52),(R Z5554 u93 93),(R (R Z1839 u40 40) u52 52),(R (R Z1839 u40 40) u52 52)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6412 u28 28),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨(R Z4307 u90 90),Z7674,(R Z4307 u90 90),(R Z4307 u90 90)⟩⟩,⟨⟨(R u65 Z847 65),(R Z5302 u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z2145,Z5636,Z2145,Z2145⟩,⟨Z3333,Z6728,Z3333,Z3333⟩,(R (R Z4920 u84 84) u127 127)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5010,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u30 Z1305 30),(R Z5390 u90 90),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R u126 Z2391 126),(R Z5833 u117 117),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3719,(R (R Z6985 u24 24) u88 88),Z3719,Z3719⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z5112 u84 84) u93 93),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u1 Z1672 1),Z5479,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2665,Z6154,Z2665,Z2665⟩,⟨(R Z4060 u90 90),(R (R Z7346 u24 24) u88 88),(R Z4060 u90 90),(R Z4060 u90 90)⟩⟩,⟨⟨(R u30 Z655 30),(R (R Z5223 u93 93) u100 100),(R u30 Z655 30),(R u30 Z655 30)⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R Z5571 u93 93) u127 127),(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,⟨(R u121 Z2964 121),Z6468,(R u121 Z2964 121),(R u121 Z2964 121)⟩,⟨(R Z4392 u93 93),(R Z7733 u28 28),(R Z4392 u93 93),(R Z4392 u93 93)⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5324 u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z2188,(R Z5669 u100 100),Z2188,Z2188⟩,⟨Z3385,Z6761,Z3385,Z3385⟩,(R Z4937 u90 90)⟩⟩,⟨⟨⟨(R Z162 u12 12),Z5037,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1390,(R (R Z5407 u90 90) u127 127),Z1390,Z1390⟩,⟨(R (R Z2451 u103 103) u127 127),Z5954,(R (R Z2451 u103 103) u127 127),(R (R Z2451 u103 103) u127 127)⟩,⟨Z3780,Z7061,Z3780,Z3780⟩⟩,⟨⟨Z473,(R Z5138 u84 84),Z473,Z473⟩,⟨Z1743,(R Z5512 u93 93),Z1743,Z1743⟩,⟨(R u126 Z2809 126),Z6244,(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨(R Z4154 u84 84),(R (R (R Z7440 u24 24) u80 80) u88 88),(R Z4154 u84 84),(R Z4154 u84 84)⟩⟩,⟨⟨(R u7 Z707 7),Z5239,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1975,(R Z5590 u100 100),Z1975,Z1975⟩,⟨(R u121 Z3047 121),(R (R Z6522 u24 24) u88 88),(R u121 Z3047 121),(R u121 Z3047 121)⟩,⟨Z4514,Z7800,Z4514,Z4514⟩⟩,⟨⟨(R (R (R Z992 u24 24) u28 28) u52 52),(R (R Z5340 u90 90) u100 100),(R (R (R Z992 u24 24) u28 28) u52 52),(R (R (R Z992 u24 24) u28 28) u52 52)⟩,⟨Z2236,(R (R Z5707 u100 100) u127 127),Z2236,Z2236⟩,⟨Z3469,(R (R Z6818 u24 24) u88 88),Z3469,Z3469⟩,Z4953⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4975 u93 93) u117 117),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1124 u88 88) u94 94),(R (R Z5360 u90 90) u100 100),(R (R Z1124 u88 88) u94 94),(R (R Z1124 u88 88) u94 94)⟩,⟨Z2274,Z5766,Z2274,Z2274⟩,⟨Z3579,Z6887,Z3579,Z3579⟩⟩,⟨⟨Z292,(R Z5068 u84 84),Z292,Z292⟩,⟨(R u62 (R u30 Z1516 30) 62),(R (R Z5427 u93 93) u117 117),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨(R u121 Z2547 121),Z6020,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3831,Z7145,Z3831,Z3831⟩⟩,⟨⟨(R u76 Z576 76),(R (R Z5182 u84 84) u127 127),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1790,(R Z5535 u93 93),Z1790,Z1790⟩,⟨Z2878,(R Z6348 u80 80),Z2878,Z2878⟩,⟨(R Z4279 u90 90),Z7548,(R Z4279 u90 90),(R Z4279 u90 90)⟩⟩,⟨⟨(R Z780 u12 12),Z5278,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u121 Z2112 121),Z5618,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),Z6664,(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩,Z4674⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4992 u100 100),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u71 Z1175 71),(R (R Z5378 u90 90) u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2334,(R Z5787 u127 127),Z2334,Z2334⟩,⟨Z3666,(R Z6939 u80 80),Z3666,Z3666⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z5085 u84 84) u90 90),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R Z1603 u93 93) u127 127),(R Z5460 u117 117),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨Z2625,Z6086,Z2625,Z2625⟩,⟨Z3880,(R (R Z7241 u24 24) u88 88),Z3880,Z3880⟩⟩,⟨⟨Z621,(R Z5202 u90 90),Z621,Z621⟩,⟨Z1873,(R (R Z5558 u93 93) u127 127),Z1873,Z1873⟩,⟨(R u121 Z2952 121),Z6422,(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨(R Z4322 u100 100),(R (R (R Z7693 u24 24) u28 28) u88 88),(R Z4322 u100 100),(R Z4322 u100 100)⟩⟩,⟨⟨(R u65 Z854 65),(R Z5312 u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z2160 u58 58),Z5645,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3341,(R (R Z6737 u24 24) u88 88),Z3341,Z3341⟩,Z4924⟩⟩,⟨⟨⟨Z88,Z5015,Z88,Z88⟩,⟨Z1358,(R Z5394 u90 90),Z1358,Z1358⟩,⟨Z2402,(R Z5843 u117 117),Z2402,Z2402⟩,⟨Z3738,(R Z6993 u28 28),Z3738,Z3738⟩⟩,⟨⟨(R u65 Z422 65),(R Z5116 u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u65 Z1695 65),(R Z5490 u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u116 Z2703 116),Z6178,(R u116 Z2703 116),(R u116 Z2703 116)⟩,⟨Z4086,(R Z7358 u28 28),Z4086,Z4086⟩⟩,⟨⟨(R u30 Z664 30),(R Z5227 u93 93),(R u30 Z664 30),(R u30 Z664 30)⟩,⟨(R u104 Z1951 104),(R (R Z5576 u93 93) u127 127),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨Z3018,Z6492,Z3018,Z3018⟩,⟨(R (R Z4406 u93 93) u117 117),(R Z7745 u28 28),(R (R Z4406 u93 93) u117 117),(R (R Z4406 u93 93) u117 117)⟩⟩,⟨⟨Z922,(R (R (R Z5328 u90 90) u93 93) u100 100),Z922,Z922⟩,⟨Z2198,(R Z5674 u100 100),Z2198,Z2198⟩,⟨Z3415,(R (R (R Z6782 u24 24) u80 80) u88 88),Z3415,Z3415⟩,(R Z4941 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5046 u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u76 Z1426 76),(R (R Z5411 u90 90) u127 127),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2461,Z5964,Z2461,Z2461⟩,⟨Z3786,(R (R Z7072 u28 28) u80 80),Z3786,Z3786⟩⟩,⟨⟨Z484,(R Z5148 u84 84),Z484,Z484⟩,⟨Z1756,(R Z5516 u93 93),Z1756,Z1756⟩,⟨(R u126 Z2816 126),Z6266,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨(R Z4192 u90 90),(R Z7454 u80 80),(R Z4192 u90 90),(R Z4192 u90 90)⟩⟩,⟨⟨(R u7 Z716 7),(R Z5243 u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u7 Z1995 7),(R Z5595 u100 100),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z3060 121),(R Z6536 u28 28),(R u121 Z3060 121),(R u121 Z3060 121)⟩,⟨Z4555,Z7820,Z4555,Z4555⟩⟩,⟨⟨Z1032,(R Z5344 u90 90),Z1032,Z1032⟩,⟨Z2240,Z5723,Z2240,Z2240⟩,⟨Z3498,(R (R Z6833 u24 24) u88 88),Z3498,Z3498⟩,Z4957⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4979 u100 100),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1129,(R Z5364 u90 90),Z1129,Z1129⟩,⟨(R u76 Z2284 76),(R Z5773 u127 127),(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3620,Z6897,Z3620,Z3620⟩⟩,⟨⟨Z296,(R (R Z5073 u84 84) u90 90),Z296,Z296⟩,⟨Z1553,Z5433,Z1553,Z1553⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z6044 u80 80),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3840,Z7160,Z3840,Z3840⟩⟩,⟨⟨(R u76 Z586 76),(R (R Z5187 u84 84) u117 117),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R (R Z1814 u100 100) u103 103),(R (R Z5541 u93 93) u127 127),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u116 (R u104 Z2910 104) 116),Z6370,(R u116 (R u104 Z2910 104) 116),(R u116 (R u104 Z2910 104) 116)⟩,⟨(R Z4288 u90 90),(R (R Z7581 u24 24) u88 88),(R Z4288 u90 90),(R Z4288 u90 90)⟩⟩,⟨⟨(R u1 Z819 1),Z5287,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u121 Z2121 121),(R Z5624 u127 127),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R (R Z3234 u61 61) u64 64),Z6713,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩,(R (R Z4907 u84 84) u93 93)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4998 u100 100) u117 117),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u57 Z1242 57),(R Z5382 u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2346,Z5796,Z2346,Z2346⟩,⟨Z3707,(R Z6949 u28 28),Z3707,Z3707⟩⟩,⟨⟨(R u7 Z335 7),(R Z5089 u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u30 Z1609 30),Z5466,(R u30 Z1609 30),(R u30 Z1609 30)⟩,⟨(R Z2637 u52 52),Z6120,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3884,Z7265,Z3884,Z3884⟩⟩,⟨⟨(R Z646 u93 93),(R Z5206 u90 90),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1893,(R Z5563 u93 93),Z1893,Z1893⟩,⟨(R u121 Z2956 121),Z6436,(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨(R (R Z4375 u93 93) u100 100),(R (R Z7706 u24 24) u88 88),(R (R Z4375 u93 93) u100 100),(R (R Z4375 u93 93) u100 100)⟩⟩,⟨⟨Z875,(R Z5316 u90 90),Z875,Z875⟩,⟨Z2171,(R Z5658 u100 100),Z2171,Z2171⟩,⟨Z3355,Z6744,Z3355,Z3355⟩,Z4929⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5020 u127 127),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1369,(R Z5398 u90 90),Z1369,Z1369⟩,⟨Z2413,(R Z5847 u117 117),Z2413,Z2413⟩,⟨Z3758,Z7016,Z3758,Z3758⟩⟩,⟨⟨(R u65 Z431 65),(R Z5122 u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u65 Z1704 65),(R Z5495 u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u116 (R (R Z2718 u84 84) u100 100) 116),(R (R Z6192 u24 24) u88 88),(R u116 (R (R Z2718 u84 84) u100 100) 116),(R u116 (R (R Z2718 u84 84) u100 100) 116)⟩,⟨Z4102,Z7392,Z4102,Z4102⟩⟩,⟨⟨Z687,(R (R Z5231 u93 93) u117 117),Z687,Z687⟩,⟨Z1955,(R (R Z5582 u93 93) u117 117),Z1955,Z1955⟩,⟨(R u57 Z3022 57),(R (R Z6502 u24 24) u88 88),(R u57 Z3022 57),(R u57 Z3022 57)⟩,⟨(R Z4415 u93 93),(R Z7753 u28 28),(R Z4415 u93 93),(R Z4415 u93 93)⟩⟩,⟨⟨Z940,(R (R Z5332 u90 90) u93 93),Z940,Z940⟩,⟨Z2213,(R (R Z5679 u100 100) u127 127),Z2213,Z2213⟩,⟨Z3425,(R Z6789 u80 80),Z3425,Z3425⟩,(R Z4945 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5053 u117 117) u127 127),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5415 u90 90),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u104 Z2482 104),(R (R Z5986 u24 24) u88 88),(R u104 Z2482 104),(R u104 Z2482 104)⟩,⟨Z3805,(R Z7079 u80 80),Z3805,Z3805⟩⟩,⟨⟨(R Z514 u12 12),(R Z5155 u84 84),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R Z1760 u100 100),(R (R Z5520 u93 93) u127 127),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2826,(R Z6294 u80 80),Z2826,Z2826⟩,⟨Z4231,Z7497,Z4231,Z4231⟩⟩,⟨⟨(R u7 Z723 7),(R Z5248 u100 100),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u104 Z2071 104),Z5599,(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6588,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,(R Z4575 u117 117)⟩,⟨⟨Z1049,(R (R Z5348 u90 90) u117 117),Z1049,Z1049⟩,⟨Z2244,Z5738,Z2244,Z2244⟩,⟨Z3509,(R Z6841 u28 28),Z3509,Z3509⟩,Z4961⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4967 u93 93) u100 100),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z1075 u93 93) u117 117),(R (R Z5353 u90 90) u100 100),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z2253,(R Z5752 u127 127),Z2253,Z2253⟩,⟨Z3534,Z6852,Z3534,Z3534⟩⟩,⟨⟨Z269,(R Z5060 u84 84),Z269,Z269⟩,⟨(R Z1473 u61 61),(R Z5420 u93 93),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u57 Z2509 57),Z6000,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3823,(R (R Z7120 u24 24) u88 88),Z3823,Z3823⟩⟩,⟨⟨(R u76 Z525 76),(R Z5170 u84 84),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1765,(R (R Z5525 u93 93) u100 100),Z1765,Z1765⟩,⟨Z2843,(R (R Z6310 u28 28) u80 80),Z2843,Z2843⟩,⟨(R (R Z4266 u90 90) u100 100),(R (R Z7515 u24 24) u88 88),(R (R Z4266 u90 90) u100 100),(R (R Z4266 u90 90) u100 100)⟩⟩,⟨⟨(R u71 Z748 71),Z5266,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u104 (R (R Z2079 u100 100) u103 103) 104),(R Z5607 u127 127),(R u104 (R (R Z2079 u100 100) u103 103) 104),(R u104 (R (R Z2079 u100 100) u103 103) 104)⟩,⟨(R Z3120 u128 128),Z6620,(R Z3120 u128 128),(R Z3120 u128 128)⟩,Z4603⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4984,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u7 Z1148 7),(R Z5370 u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2310,(R Z5779 u117 117),Z2310,Z2310⟩,⟨Z3651,Z6924,Z3651,Z3651⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z5078 u84 84) u90 90),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1577,Z5438,Z1577,Z1577⟩,⟨(R u116 Z2589 116),(R (R Z6060 u24 24) u88 88),(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3861,(R (R Z7204 u24 24) u88 88),Z3861,Z3861⟩⟩,⟨⟨(R (R u76 Z594 76) u80 80),(R Z5195 u90 90),(R (R u76 Z594 76) u80 80),(R (R u76 Z594 76) u80 80)⟩,⟨Z1822,(R Z5549 u93 93),Z1822,Z1822⟩,⟨(R u57 Z2945 57),Z6404,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨(R Z4303 u90 90),Z7614,(R Z4303 u90 90),(R Z4303 u90 90)⟩⟩,⟨⟨(R u65 Z840 65),Z5296,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z2131,Z5632,Z2131,Z2131⟩,⟨Z3323,(R (R Z6720 u24 24) u88 88),Z3323,Z3323⟩,(R Z4913 u84 84)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5004,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u121 Z1277 121),(R Z5387 u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u126 Z2386 126),Z5821,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3715,Z6968,Z3715,Z3715⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R (R Z5106 u84 84) u93 93),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R (R (R (R Z1658 u80 80) u88 88) u94 94) u128 128),(R Z5472 u127 127),(R (R (R (R Z1658 u80 80) u88 88) u94 94) u128 128),(R (R (R (R Z1658 u80 80) u88 88) u94 94) u128 128)⟩,⟨(R u116 Z2647 116),Z6136,(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3935,(R Z7299 u80 80),Z3935,Z3935⟩⟩,⟨⟨Z652,Z5216,Z652,Z652⟩,⟨(R (R Z1921 u103 103) u117 117),(R (R Z5568 u93 93) u117 117),(R (R Z1921 u103 103) u117 117),(R (R Z1921 u103 103) u117 117)⟩,⟨(R u121 Z2961 121),(R (R Z6452 u24 24) u88 88),(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨(R Z4387 u93 93),(R (R Z7715 u24 24) u88 88),(R Z4387 u93 93),(R Z4387 u93 93)⟩⟩,⟨⟨Z909,(R Z5321 u90 90),Z909,Z909⟩,⟨Z2185,(R Z5666 u100 100),Z2185,Z2185⟩,⟨Z3376,(R Z6754 u28 28),Z3376,Z3376⟩,Z4934⟩⟩,⟨⟨⟨Z141,Z5034,Z141,Z141⟩,⟨Z1384,(R (R Z5404 u90 90) u117 117),Z1384,Z1384⟩,⟨Z2431,(R Z5856 u127 127),Z2431,Z2431⟩,⟨Z3775,(R (R Z7057 u24 24) u88 88),Z3775,Z3775⟩⟩,⟨⟨(R Z462 u12 12),(R (R Z5132 u84 84) u100 100),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1724,(R (R Z5509 u93 93) u100 100),Z1724,Z1724⟩,⟨(R (R Z2743 u54 54) u61 61),Z6212,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨(R (R Z4142 u84 84) u100 100),(R (R (R (R Z7434 u24 24) u28 28) u80 80) u88 88),(R (R Z4142 u84 84) u100 100),(R (R Z4142 u84 84) u100 100)⟩⟩,⟨⟨(R Z703 u94 94),Z5236,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u104 Z1963 104),(R Z5587 u100 100),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u57 Z3033 57),(R (R Z6512 u24 24) u88 88),(R u57 Z3033 57),(R u57 Z3033 57)⟩,⟨(R Z4470 u100 100),Z7772,(R Z4470 u100 100),(R Z4470 u100 100)⟩⟩,⟨⟨(R Z967 u84 84),(R (R Z5337 u90 90) u93 93),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2232,(R Z5696 u100 100),Z2232,Z2232⟩,⟨Z3443,Z6810,Z3443,Z3443⟩,(R Z4950 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4971 u93 93),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z1099 u24 24) u54 54),(R (R Z5357 u90 90) u100 100),(R (R Z1099 u24 24) u54 54),(R (R Z1099 u24 24) u54 54)⟩,⟨Z2269,Z5758,Z2269,Z2269⟩,⟨Z3570,Z6866,Z3570,Z3570⟩⟩,⟨⟨Z289,(R Z5064 u84 84),Z289,Z289⟩,⟨(R u62 (R u30 Z1510 30) 62),(R Z5424 u93 93),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨(R u121 Z2535 121),Z6014,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3828,(R Z7130 u28 28),Z3828,Z3828⟩⟩,⟨⟨Z545,(R (R Z5174 u84 84) u117 117),Z545,Z545⟩,⟨Z1773,(R (R Z5530 u93 93) u100 100),Z1773,Z1773⟩,⟨(R (R (R Z2875 u103 103) u117 117) u127 127),(R Z6324 u80 80),(R (R (R Z2875 u103 103) u117 117) u127 127),(R (R (R Z2875 u103 103) u117 117) u127 127)⟩,⟨(R Z4275 u90 90),(R Z7528 u28 28),(R Z4275 u90 90),(R Z4275 u90 90)⟩⟩,⟨⟨Z774,Z5272,Z774,Z774⟩,⟨(R u57 Z2089 57),Z5614,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3204 126),Z6644,(R u126 Z3204 126),(R u126 Z3204 126)⟩,Z4654⟩⟩,⟨⟨⟨Z35,Z4988,Z35,Z35⟩,⟨(R u71 Z1171 71),(R Z5375 u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5783 u117 117),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3661,(R (R (R Z6935 u24 24) u80 80) u88 88),Z3661,Z3661⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z5082 u84 84) u90 90),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1600 u93 93),(R Z5447 u100 100),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2605,Z6072,Z2605,Z2605⟩,⟨Z3866,Z7220,Z3866,Z3866⟩⟩,⟨⟨Z599,(R Z5199 u90 90),Z599,Z599⟩,⟨(R Z1842 u52 52),(R (R Z5555 u93 93) u117 117),(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R u121 Z2949 121),Z6416,(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨(R Z4308 u90 90),(R (R (R Z7688 u24 24) u28 28) u88 88),(R Z4308 u90 90),(R Z4308 u90 90)⟩⟩,⟨⟨(R u65 Z849 65),(R Z5303 u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z2151,(R Z5637 u127 127),Z2151,Z2151⟩,⟨Z3335,Z6730,Z3335,Z3335⟩,(R Z4921 u90 90)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5011 u127 127),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5391 u90 90),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u126 Z2393 126),(R Z5837 u127 127),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3733,(R (R Z6988 u24 24) u88 88),Z3733,Z3733⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z5113 u84 84) u93 93),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u65 Z1689 65),(R Z5480 u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u116 Z2693 116),Z6168,(R u116 Z2693 116),(R u116 Z2693 116)⟩,⟨(R Z4067 u93 93),(R Z7353 u28 28),(R Z4067 u93 93),(R Z4067 u93 93)⟩⟩,⟨⟨Z657,(R Z5224 u93 93),Z657,Z657⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),(R Z5572 u93 93),(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6472,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,⟨(R Z4396 u93 93),(R Z7734 u28 28),(R Z4396 u93 93),(R Z4396 u93 93)⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5325 u90 90),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z2189,(R Z5670 u100 100),Z2189,Z2189⟩,⟨Z3386,(R Z6764 u80 80),Z3386,Z3386⟩,(R (R Z4938 u90 90) u93 93)⟩⟩,⟨⟨⟨(R Z163 u12 12),Z5040,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1391,(R (R Z5408 u90 90) u117 117),Z1391,Z1391⟩,⟨(R (R Z2452 u103 103) u127 127),Z5956,(R (R Z2452 u103 103) u127 127),(R (R Z2452 u103 103) u127 127)⟩,⟨Z3782,Z7064,Z3782,Z3782⟩⟩,⟨⟨(R u76 Z477 76),(R Z5142 u84 84),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1744,(R Z5513 u93 93),Z1744,Z1744⟩,⟨(R u126 Z2812 126),Z6248,(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨(R Z4162 u84 84),(R (R Z7444 u28 28) u80 80),(R Z4162 u84 84),(R Z4162 u84 84)⟩⟩,⟨⟨(R u7 Z710 7),Z5240,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u7 Z1990 7),(R Z5591 u100 100),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z3048 121),(R (R Z6524 u24 24) u88 88),(R u121 Z3048 121),(R u121 Z3048 121)⟩,⟨Z4530,Z7804,Z4530,Z4530⟩⟩,⟨⟨(R (R Z994 u28 28) u52 52),(R Z5341 u90 90),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨Z2237,Z5710,Z2237,Z2237⟩,⟨Z3470,(R (R (R Z6829 u24 24) u28 28) u88 88),Z3470,Z3470⟩,(R Z4954 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4976 u93 93),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1126 u88 88) u94 94),(R (R Z5361 u90 90) u100 100),(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,⟨(R u76 Z2275 76),Z5768,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3591,(R (R Z6890 u24 24) u88 88),Z3591,Z3591⟩⟩,⟨⟨Z293,(R Z5070 u84 84),Z293,Z293⟩,⟨(R u62 (R u30 Z1518 30) 62),(R Z5429 u93 93),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R u121 Z2548 121),Z6032,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3833,Z7148,Z3833,Z3833⟩⟩,⟨⟨(R u76 Z580 76),(R (R Z5183 u84 84) u117 117),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1791,(R (R Z5538 u93 93) u117 117),Z1791,Z1791⟩,⟨(R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64),(R (R Z6358 u24 24) u88 88),(R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64),(R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64)⟩,⟨(R Z4283 u90 90),Z7563,(R Z4283 u90 90),(R Z4283 u90 90)⟩⟩,⟨⟨(R Z783 u12 12),Z5279,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u121 Z2115 121),Z5619,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3231,Z6672,Z3231,Z3231⟩,Z4702⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4994 u100 100),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1177 u88 88),(R Z5379 u90 90),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2342,(R Z5788 u127 127),Z2342,Z2342⟩,⟨Z3672,(R Z6942 u80 80),Z3672,Z3672⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z5086 u84 84) u90 90),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1604 u127 127),Z5462,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2632,Z6100,Z2632,Z2632⟩,⟨Z3881,(R (R Z7244 u24 24) u88 88),Z3881,Z3881⟩⟩,⟨⟨Z623,(R Z5203 u90 90),Z623,Z623⟩,⟨Z1879,(R Z5560 u93 93),Z1879,Z1879⟩,⟨(R u121 Z2953 121),Z6424,(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨Z4334,(R (R (R Z7694 u24 24) u28 28) u88 88),Z4334,Z4334⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z5313 u90 90) u93 93),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5646 u127 127),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3351,(R Z6738 u28 28),Z3351,Z3351⟩,(R Z4925 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5016,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1363 u28 28),(R Z5395 u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2404,Z5844,Z2404,Z2404⟩,⟨Z3739,(R Z6994 u28 28),Z3739,Z3739⟩⟩,⟨⟨(R u65 Z424 65),(R Z5117 u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u65 Z1698 65),Z5492,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u116 (R (R Z2715 u84 84) u100 100) 116),Z6184,(R u116 (R (R Z2715 u84 84) u100 100) 116),(R u116 (R (R Z2715 u84 84) u100 100) 116)⟩,⟨Z4090,Z7370,Z4090,Z4090⟩⟩,⟨⟨(R u30 Z666 30),(R Z5228 u93 93),(R u30 Z666 30),(R u30 Z666 30)⟩,⟨(R u104 Z1952 104),(R Z5579 u93 93),(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R u57 Z3019 57),(R (R (R Z6494 u24 24) u28 28) u88 88),(R u57 Z3019 57),(R u57 Z3019 57)⟩,⟨(R (R Z4407 u93 93) u117 117),(R Z7747 u28 28),(R (R Z4407 u93 93) u117 117),(R (R Z4407 u93 93) u117 117)⟩⟩,⟨⟨Z926,(R (R Z5329 u90 90) u93 93),Z926,Z926⟩,⟨Z2207,(R (R Z5676 u100 100) u117 117),Z2207,Z2207⟩,⟨Z3417,(R (R Z6783 u28 28) u80 80),Z3417,Z3417⟩,(R Z4942 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5050 u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1427,(R (R Z5412 u90 90) u117 117),Z1427,Z1427⟩,⟨(R (R (R Z2475 u40 40) u46 46) u64 64),Z5968,(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R (R Z2475 u40 40) u46 46) u64 64)⟩,⟨Z3787,(R Z7074 u80 80),Z3787,Z3787⟩⟩,⟨⟨(R Z491 u90 90),(R Z5151 u84 84),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1757,(R (R Z5517 u93 93) u117 117),Z1757,Z1757⟩,⟨(R u126 Z2818 126),Z6272,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨(R Z4199 u93 93),(R Z7470 u80 80),(R Z4199 u93 93),(R Z4199 u93 93)⟩⟩,⟨⟨(R u7 Z719 7),Z5244,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u7 Z1996 7),(R Z5596 u100 100),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3071,(R Z6556 u28 28),Z3071,Z3071⟩,⟨Z4562,Z7822,Z4562,Z4562⟩⟩,⟨⟨Z1044,(R Z5345 u90 90),Z1044,Z1044⟩,⟨Z2241,Z5730,Z2241,Z2241⟩,⟨Z3501,(R (R Z6835 u24 24) u88 88),Z3501,Z3501⟩,Z4958⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4980,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u7 Z1141 7),(R Z5365 u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u76 Z2287 76),Z5774,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3642,Z6898,Z3642,Z3642⟩⟩,⟨⟨(R u7 Z306 7),(R (R (R Z5074 u84 84) u90 90) u93 93),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1554,Z5434,Z1554,Z1554⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6046,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3854,Z7167,Z3854,Z3854⟩⟩,⟨⟨(R u76 Z587 76),(R (R Z5188 u84 84) u117 117),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R Z1815 u100 100),(R Z5542 u93 93),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u116 (R u104 Z2916 104) 116),Z6374,(R u116 (R u104 Z2916 104) 116),(R u116 (R u104 Z2916 104) 116)⟩,⟨(R Z4291 u90 90),(R (R Z7584 u24 24) u88 88),(R Z4291 u90 90),(R Z4291 u90 90)⟩⟩,⟨⟨(R u1 Z821 1),(R Z5288 u117 117),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R u121 Z2123 121),Z5626,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3317,Z6714,Z3317,Z3317⟩,(R Z4908 u84 84)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5000 u100 100),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u57 Z1248 57),(R Z5383 u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u126 Z2377 126),Z5800,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3708,Z6955,Z3708,Z3708⟩⟩,⟨⟨(R u7 Z336 7),(R Z5096 u84 84),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R (R Z1653 u80 80) u88 88) u94 94),Z5467,(R (R (R Z1653 u80 80) u88 88) u94 94),(R (R (R Z1653 u80 80) u88 88) u94 94)⟩,⟨(R u116 Z2642 116),(R (R Z6126 u24 24) u88 88),(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3885,Z7269,Z3885,Z3885⟩⟩,⟨⟨Z647,(R (R Z5207 u90 90) u127 127),Z647,Z647⟩,⟨Z1895,(R Z5564 u93 93),Z1895,Z1895⟩,⟨(R u121 Z2957 121),Z6438,(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨(R Z4379 u93 93),(R (R Z7708 u24 24) u88 88),(R Z4379 u93 93),(R Z4379 u93 93)⟩⟩,⟨⟨Z877,(R Z5317 u90 90),Z877,Z877⟩,⟨Z2173,(R Z5661 u100 100),Z2173,Z2173⟩,⟨Z3357,Z6748,Z3357,Z3357⟩,Z4930⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z5022,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1372,(R (R Z5399 u90 90) u117 117),Z1372,Z1372⟩,⟨Z2420,(R Z5848 u117 117),Z2420,Z2420⟩,⟨Z3759,Z7018,Z3759,Z3759⟩⟩,⟨⟨Z440,(R (R Z5123 u84 84) u117 117),Z440,Z440⟩,⟨Z1712,(R Z5498 u127 127),Z1712,Z1712⟩,⟨Z2731,(R Z6196 u28 28),Z2731,Z2731⟩,⟨Z4114,(R (R (R Z7400 u24 24) u80 80) u88 88),Z4114,Z4114⟩⟩,⟨⟨Z696,(R Z5232 u93 93),Z696,Z696⟩,⟨Z1956,(R (R (R Z5583 u93 93) u117 117) u127 127),Z1956,Z1956⟩,⟨(R u57 Z3029 57),(R (R Z6504 u24 24) u88 88),(R u57 Z3029 57),(R u57 Z3029 57)⟩,⟨(R Z4416 u93 93),(R Z7755 u28 28),(R Z4416 u93 93),(R Z4416 u93 93)⟩⟩,⟨⟨Z943,(R (R Z5333 u90 90) u93 93),Z943,Z943⟩,⟨Z2220,(R Z5685 u100 100),Z2220,Z2220⟩,⟨Z3427,(R Z6796 u28 28),Z3427,Z3427⟩,(R Z4946 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5056 u127 127),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u30 Z1449 30),(R (R Z5416 u90 90) u127 127),(R u30 Z1449 30),(R u30 Z1449 30)⟩,⟨(R u104 Z2485 104),(R (R Z5988 u24 24) u88 88),(R u104 Z2485 104),(R u104 Z2485 104)⟩,⟨Z3806,Z7091,Z3806,Z3806⟩⟩,⟨⟨(R Z515 u12 12),(R Z5158 u84 84),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R Z1761 u100 100),(R (R Z5521 u93 93) u100 100),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2827,(R Z6300 u80 80),Z2827,Z2827⟩,⟨(R Z4239 u117 117),(R (R Z7501 u24 24) u88 88),(R Z4239 u117 117),(R Z4239 u117 117)⟩⟩,⟨⟨(R u7 Z725 7),(R Z5251 u100 100),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u104 Z2072 104),Z5601,(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z6592,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩,Z4582⟩,⟨⟨Z1050,(R Z5349 u90 90),Z1050,Z1050⟩,⟨Z2245,Z5741,Z2245,Z2245⟩,⟨Z3512,(R Z6842 u28 28),Z3512,Z3512⟩,(R Z4962 u117 117)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25646 ok25646)
