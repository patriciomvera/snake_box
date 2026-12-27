import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1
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
private def s22521 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 8412679153700431380508) (lf 155653) (lf 155653)) (node (lf 26941055082509) (lf 1130511269615927332) (lf 26941055082509) (lf 26941055082509)) (node (lf 66526426767385) (lf 7010528450110397169700) (lf 66526426767385) (lf 66526426767385)) (lf 3391829)) (node (node (lf 42333143965709) (lf 1026920777310224438) (lf 42333143965709) (lf 42333143965709)) (node (lf 65425170161703) (lf 5682227753418909384712) (lf 65425170161703) (lf 65425170161703)) (node (lf 61029942616135) (lf 882802290967740464) (lf 61029942616135) (lf 61029942616135)) (lf 10469212171)) (node (node (lf 1269787) (lf 1117018059967332424) (lf 1269787) (lf 1269787)) (node (lf 106115288670369) (lf 7010528434717234380808) (lf 106115288670369) (lf 106115288670369)) (lf 2023603) (lf 1035953267949748324)) (node (node (lf 105563922088092) (lf 1130525561388253192) (lf 105563922088092) (lf 105563922088092)) (node (lf 42336231399437) (lf 7010456384819777716246) (lf 42336231399437) (lf 42336231399437)) (lf 3162383) (lf 14227767320))) (node (node (node (lf 1335435) (lf 1035922479140782124) (lf 1335435) (lf 1335435)) (node (lf 4228259887) (lf 137999850209318) (lf 4228259887) (lf 4228259887)) (node (lf 1810525) (lf 1071946878650482724) (lf 1810525) (lf 1810525)) (lf 3506533)) (node (node (lf 81605370723245044590002182) (lf 7114162234) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 9076653869361651826838) (lf 7010438362724686807048) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 66527500755017) (lf 130854232637544) (lf 66527500755017) (lf 66527500755017)) (lf 9328754746)) (node (node (lf 1286173) (lf 1035953265466703948) (lf 1286173) (lf 1286173)) (node (lf 1613893) (lf 7231979435594699227144) (lf 1613893) (lf 1613893)) (lf 7986798647) (lf 85765799510040)) (node (node (lf 6778363941) (lf 1130525561656688652) (lf 6778363941) (lf 6778363941)) (node (lf 14295916739) (lf 8191210135125922136086) (lf 14295916739) (lf 14295916739)) (lf 3391773) (lf 774704902646890524))) (node (node (node (lf 1155205) (lf 94565114150956) (lf 1155205) (lf 1155205)) (node (lf 16040452263) (lf 1130525564072607792) (lf 16040452263) (lf 16040452263)) (node (lf 14967029918) (lf 909828290939273254) (lf 14967029918) (lf 14967029918)) (lf 3375481)) (node (node (lf 1237139) (lf 963875879145504832) (lf 1237139) (lf 1237139)) (node (lf 4362575917) (lf 6051252706886319079432) (lf 4362575917) (lf 4362575917)) (node (lf 7315742797) (lf 122052770775110) (lf 7315742797) (lf 7315742797)) (lf 125353386082376)) (node (node (lf 2214846487) (lf 117654858448982) (lf 2214846487) (lf 2214846487)) (node (lf 56630687899719) (lf 8191264170624869285896) (lf 56630687899719) (lf 56630687899719)) (lf 136905708208312) (lf 1116987273641295896)) (node (node (lf 1035923583015338118) (lf 1130534358420930582) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14832836821) (lf 8781397861293667696666) (lf 14832836821) (lf 14832836821)) (lf 3440941) (lf 864776894657544220))) (node (node (node (lf 4899151881) (lf 864791188308705334) (lf 4899151881) (lf 4899151881)) (node (lf 3959873587) (lf 1130525565414785092) (lf 3959873587) (lf 3959873587)) (node (lf 15369789635) (lf 828759099868315690) (lf 15369789635) (lf 15369789635)) (lf 3383707)) (node (node (lf 84023517438318590189256710) (lf 116553870311496) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 864796144030826654) (lf 7969732104954111623176) (lf 864796144030826654) (lf 864796144030826654)) (lf 1958125) (lf 1117009265149542484)) (node (node (lf 12819095703) (lf 138002266234954) (lf 12819095703) (lf 12819095703)) (node (lf 57729259970569) (lf 6494019602851450667020) (lf 57729259970569) (lf 57729259970569)) (lf 3219847) (lf 12885426200)) (node (node (lf 1400875) (lf 1130494776672829472) (lf 1400875) (lf 1400875)) (node (lf 1108007568621101266) (lf 882793492593016864) (lf 1108007568621101266) (lf 1108007568621101266)) (lf 3522881) (lf 85767007830044)))) (node (node (node (node (lf 548899) (lf 1116978477548650524) (lf 548899) (lf 548899)) (node (lf 97318390292621) (lf 137999715991588) (lf 97318390292621) (lf 97318390292621)) (node (lf 16711885015) (lf 7010555471708161441828) (lf 16711885015) (lf 16711885015)) (lf 3178841)) (node (node (lf 42334217805837) (lf 126456051843126) (lf 42334217805837) (lf 42334217805837)) (node (lf 11437512784544503578646) (lf 7010393326728413020168) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 108203214782563847118798918) (lf 1071953475720249392) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 94562832187403)) (node (node (lf 50029725442067) (lf 136347495776328) (lf 50029725442067) (lf 50029725442067)) (node (lf 106115221553312) (lf 765686710423339016) (lf 106115221553312) (lf 106115221553312)) (lf 1859795) (lf 15301959780)) (node (node (lf 11208532131) (lf 1130534357481406472) (lf 11208532131) (lf 11208532131)) (node (lf 12249124504285601103884) (lf 7010483406417541988374) (lf 12249124504285601103884) (lf 12249124504285601103884)) (lf 3293455) (lf 1117010363385823256))) (node (node (node (lf 1597603) (lf 864785691555921964) (lf 1597603) (lf 1597603)) (node (lf 7449468971) (lf 1130507971483648042) (lf 7449468971) (lf 7449468971)) (node (lf 6241820749) (lf 765703200816054310) (lf 6241820749) (lf 6241820749)) (lf 3391851)) (node (node (lf 1433735) (lf 117653784674362) (lf 1433735) (lf 1433735)) (node (lf 136902151184567) (lf 7969669054559328321544) (lf 136902151184567) (lf 136902151184567)) (node (lf 8121032805) (lf 972881980096708670) (lf 8121032805) (lf 8121032805)) (lf 136348770959418)) (node (node (lf 85837127663781805736280076) (lf 136347495776332) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 55531042054213) (lf 8191210127429340741640) (lf 55531042054213) (lf 55531042054213)) (lf 16712130743) (lf 954848888546885656)) (node (node (lf 15369281699) (lf 1130493676490096662) (lf 15369281699) (lf 15369281699)) (node (lf 963886882651390098) (lf 7453205266386399789082) (lf 963886882651390098) (lf 963886882651390098)) (lf 3178785) (lf 774704903854850076))) (node (node (node (lf 1613957) (lf 9150539918246993887276) (lf 1613957) (lf 1613957)) (node (lf 4362477615) (lf 16845832262) (lf 4362477615) (lf 4362477615)) (node (lf 1826977) (lf 1071957877524906022) (lf 1826977) (lf 1826977)) (lf 3473785)) (node (node (lf 10403111059) (lf 963875879145537600) (lf 10403111059) (lf 10403111059)) (node (lf 35738356244535) (lf 7010483398720960593928) (lf 35738356244535) (lf 35738356244535)) (lf 7315497005) (lf 1105992)) (node (node (lf 4228112411) (lf 14362165334) (lf 4228112411) (lf 4228112411)) (node (lf 98531217785703672605851654) (lf 999873891047030792) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1007707) (lf 12214255640)) (node (node (lf 3288653861) (lf 1130496975293464602) (lf 3288653861) (lf 3288653861)) (node (lf 1761367) (lf 792718201510559770) (lf 1761367) (lf 1761367)) (lf 3359031) (lf 85767947239452))) (node (node (node (lf 1122438) (lf 12214288438) (lf 1122438) (lf 1122438)) (node (lf 1466515) (lf 16845176902) (lf 1466515) (lf 1466515)) (node (lf 107598678076773038304280644) (lf 7969786166841337839658) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 94567328481304)) (node (node (lf 118209782210711) (lf 136347495530568) (lf 118209782210711) (lf 118209782210711)) (node (lf 864796144030826654) (lf 6272640657369000624136) (lf 864796144030826654) (lf 864796144030826654)) (lf 15973843120) (lf 1117010364392734806)) (node (node (lf 1318945) (lf 720650715021967368) (lf 1318945) (lf 1318945)) (node (lf 50033081294923) (lf 7010555458514021908492) (lf 50033081294923) (lf 50033081294923)) (lf 3318163) (lf 125351037042712)) (node (node (lf 58827831861283) (lf 1130507970812559392) (lf 58827831861283) (lf 58827831861283)) (node (lf 1108007568621101206) (lf 972865487422292000) (lf 1108007568621101206) (lf 1108007568621101206)) (lf 3211591) (lf 1116978477548503068)))) (node (node (node (node (lf 1204357) (lf 1116978477548781596) (lf 1204357) (lf 1204357)) (node (lf 792728653582860428) (lf 101166210834470) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 52233044189211) (lf 8781442902787499622436) (lf 52233044189211) (lf 52233044189211)) (lf 3162463)) (node (node (lf 81000834017453136398098442) (lf 105558217064506) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 135802505339063) (lf 7969624018563054534664) (lf 135802505339063) (lf 135802505339063)) (node (lf 1108016365720846502) (lf 107764488126532) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 1116987274916986924)) (node (node (lf 85231410240267290920763402) (lf 1035944469373550668) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 5033746499) (lf 7969786148149640167432) (lf 5033746499) (lf 5033746499)) (lf 991349) (lf 15436177510)) (node (node (lf 11476983971) (lf 1130493675819008012) (lf 11476983971) (lf 11476983971)) (node (lf 6375989319) (lf 738672809240461334) (lf 6375989319) (lf 6375989319)) (lf 3227927) (lf 1117018059967332376))) (node (node (node (lf 2483101701) (lf 94563100852268) (lf 2483101701) (lf 2483101701)) (node (lf 11879702699) (lf 1130522265135022122) (lf 11879702699) (lf 11879702699)) (node (lf 1810645) (lf 8781415882289246978086) (lf 1810645) (lf 1810645)) (lf 3244399)) (node (node (lf 2214731789) (lf 125351439925306) (lf 2214731789) (lf 2214731789)) (node (lf 34638576115739) (lf 6272586614173472079880) (lf 34638576115739) (lf 34638576115739)) (node (lf 61030211084331) (lf 909834883848290372) (lf 61030211084331) (lf 61030211084331)) (lf 105562445135936)) (node (node (lf 88521223397517) (lf 117661971955796) (lf 88521223397517) (lf 88521223397517)) (node (lf 125908377182403) (lf 7969876220142187741192) (lf 125908377182403) (lf 125908377182403)) (lf 2039929) (lf 85769020735512)) (node (node (lf 1368103) (lf 138001058545686) (lf 1368103) (lf 1368103)) (node (lf 12544308438262711230546) (lf 7969732114849716273178) (lf 12544308438262711230546) (lf 12544308438262711230546)) (lf 3227943) (lf 94568469331996))) (node (node (node (lf 188423) (lf 94565114265644) (lf 188423) (lf 188423)) (node (lf 4362477585) (lf 138004682702958) (lf 4362477585) (lf 4362477585)) (node (lf 1777825) (lf 855775195645329446) (lf 1777825) (lf 1777825)) (lf 3219847)) (node (node (lf 1745053) (lf 116561118134336) (lf 1745053) (lf 1745053)) (node (lf 35738356211743) (lf 6125057697579801018376) (lf 35738356211743) (lf 35738356211743)) (lf 1957999) (lf 117656804573260)) (node (node (lf 6375858207) (lf 868442) (lf 6375858207) (lf 6375858207)) (node (lf 48933166964805) (lf 6272586616372495335436) (lf 48933166964805) (lf 48933166964805)) (lf 761917) (lf 125351036928024)) (node (node (lf 7046832167) (lf 1130511268944838682) (lf 7046832167) (lf 7046832167)) (node (lf 52232641470535) (lf 972862188887408666) (lf 52232641470535) (lf 52232641470535)) (lf 3244351) (lf 1116978477548388380))) (node (node (node (lf 352267) (lf 12214403126) (lf 352267) (lf 352267)) (node (lf 1466533) (lf 138002266128458) (lf 1466533) (lf 1466533)) (node (lf 125909316706469) (lf 7453340383171314171946) (lf 125909316706469) (lf 125909316706469)) (lf 819740903416971292)) (node (node (lf 963870386419851398) (lf 14227767368) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 35738356260897) (lf 7231871349203642138632) (lf 35738356260897) (lf 35738356260897)) (lf 1007715) (lf 125353654517850)) (node (node (lf 10625473221738958618640) (lf 1130496974085505032) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 58829979623499) (lf 792710507210866700) (lf 58829979623499) (lf 58829979623499)) (lf 3211529) (lf 117653516156952)) (node (node (lf 783720904639398026) (lf 1130525562998865952) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 66526426882133) (lf 7010510435711887654948) (lf 66526426882133) (lf 66526426882133)) (lf 3490121) (lf 1035913683047907356)))) (node (node (node (node (lf 1204359) (lf 100067101294636) (lf 1204359) (lf 1204359)) (node (lf 1062946280693858444) (lf 137999849930790) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 50033349713947) (lf 855774096133701668) (lf 50033349713947) (lf 50033349713947)) (lf 3375461)) (node (node (lf 94568470126730) (lf 5100863546) (lf 94568470126730) (lf 94568470126730)) (node (lf 7010591510958326464662) (lf 6051207670890045292552) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1108016365720846502) (lf 12348883014) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 100064886997046)) (node (node (lf 711654513434574986) (lf 1117010363385823308) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 14161584323) (lf 882806691161735176) (lf 14161584323) (lf 14161584323)) (lf 8121147495) (lf 1138794)) (node (node (lf 15235113123) (lf 138001058463756) (lf 15235113123) (lf 15235113123)) (node (lf 5839167571) (lf 7969786155846221561878) (lf 5839167571) (lf 5839167571)) (lf 3195163) (lf 16643981336))) (node (node (node (lf 9463472261) (lf 94565114118188) (lf 9463472261) (lf 9463472261)) (node (lf 11745452199) (lf 138001058758704) (lf 11745452199) (lf 11745452199)) (node (lf 1576312102422429726) (lf 792724800862027814) (lf 1576312102422429726) (lf 1576312102422429726)) (lf 3482023)) (node (node (lf 3288604689) (lf 868410) (lf 3288604689) (lf 3288604689)) (node (lf 94905178115550791936065562) (lf 7453178234893030866952) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 109412288176133265261609002) (lf 1071964470836527172) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 9060319304)) (node (node (lf 14832345229) (lf 9150611997831264501844) (lf 14832345229) (lf 14832345229)) (node (lf 125357547602052) (lf 972852292208869384) (lf 125357547602052) (lf 125357547602052)) (lf 1693419988130267224) (lf 94562832187416)) (node (node (lf 100617059360931) (lf 1130514567211335702) (lf 100617059360931) (lf 100617059360931)) (node (lf 14564368595) (lf 7010510430214329516058) (lf 14564368595) (lf 14564368595)) (lf 3260715) (lf 819740900128636956))) (node (node (node (lf 1237127) (lf 126455380754476) (lf 1237127) (lf 1237127)) (node (lf 12953460911) (lf 1130522266477199422) (lf 12953460911) (lf 12953460911)) (node (lf 7181475939) (lf 999890383050162214) (lf 7181475939) (lf 7181475939)) (lf 3441021)) (node (node (lf 30238247673875) (lf 125357211287616) (lf 30238247673875) (lf 30238247673875)) (node (lf 11732417495893667069982) (lf 7010501413119470108680) (lf 11732417495893667069982) (lf 11732417495893667069982)) (lf 1648378493627121710) (lf 9329000524)) (node (node (lf 14966595743) (lf 136354877866086) (lf 14966595743) (lf 14966595743)) (node (lf 48933166964745) (lf 7010501415318493364236) (lf 48933166964745) (lf 48933166964745)) (lf 1941725) (lf 954868679756480536)) (node (node (lf 7046733833) (lf 1130525562596212762) (lf 7046733833) (lf 7046733833)) (node (lf 103367511432038939215052822) (lf 828753601639006240) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 3408193) (lf 8412580074508629049372))) (node (node (node (lf 1400971) (lf 8412670160794827784246) (lf 1400971) (lf 1400971)) (node (lf 34638307680295) (lf 138003608305758) (lf 34638307680295) (lf 34638307680295)) (node (lf 125909249589412) (lf 1071950177185087530) (lf 125909249589412) (lf 125909249589412)) (lf 85771235835932)) (node (node (lf 48930482233353) (lf 136347495645256) (lf 48930482233353) (lf 48930482233353)) (node (lf 1441187618913386528) (lf 747672311913824264) (lf 1441187618913386528) (lf 1441187618913386528)) (lf 111830139851395718072385586) (lf 737287)) (node (node (lf 106113677910173) (lf 1130511267736879112) (lf 106113677910173) (lf 106113677910173)) (node (lf 99740291233317385788735498) (lf 855760901994168332) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 3195149) (lf 963886874261880856)) (node (node (lf 1417261) (lf 1130496975964553252) (lf 1417261) (lf 1417261)) (node (lf 66526426882073) (lf 8191102056431446442020) (lf 66526426882073) (lf 66526426882073)) (lf 3293515) (lf 954848888949997596))))) (node (node (node (node (node (lf 548869) (lf 9150548916650155622428) (lf 548869) (lf 548869)) (node (lf 90673421238059478307651620) (lf 137999715713060) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 12691760790363645214744) (lf 7453250307880231714852) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 3424597)) (node (node (lf 42334217707533) (lf 1035927976699183158) (lf 42334217707533) (lf 42334217707533)) (node (lf 65425170161687) (lf 6051162634893771505672) (lf 65425170161687) (lf 65425170161687)) (node (lf 61029942616103) (lf 972874282441424944) (lf 61029942616103) (lf 61029942616103)) (lf 10470121500)) (node (node (lf 32437673631771) (lf 15301640264) (lf 32437673631771) (lf 32437673631771)) (node (lf 106115624272048) (lf 765686708141637640) (lf 106115624272048) (lf 106115624272048)) (lf 2056419) (lf 125353654567012)) (node (node (lf 1335331) (lf 74774643277832) (lf 1335331) (lf 1335331)) (node (lf 51132458688525) (lf 7969687076654419230742) (lf 51132458688525) (lf 51132458688525)) (lf 3211535) (lf 117653784674328))) (node (node (node (lf 1597579) (lf 94565114003500) (lf 1597579) (lf 1597579)) (node (lf 7449485359) (lf 1130534359494672422) (lf 7449485359) (lf 7449485359)) (node (lf 6241869909) (lf 6494019617145101828134) (lf 6241869909) (lf 6241869909)) (lf 3539301)) (node (node (lf 1302667) (lf 622650) (lf 1302667) (lf 1302667)) (node (lf 9076653868811560468630) (lf 7231799291609604079624) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8121032807) (lf 882809985267433534) (lf 8121032807) (lf 8121032807)) (lf 9328869434)) (node (node (lf 18143888236557) (lf 1117018059967332428) (lf 18143888236557) (lf 18143888236557)) (node (lf 55530236715075) (lf 855758700689211400) (lf 55530236715075) (lf 55530236715075)) (lf 7986667575) (lf 864776894657298456)) (node (node (lf 6778298373) (lf 1130534357749841932) (lf 6778298373) (lf 6778298373)) (node (lf 14295916691) (lf 972859988790263830) (lf 14295916691) (lf 14295916691)) (lf 3440925) (lf 774704902915325980))) (node (node (node (lf 11074117765) (lf 1116987273641558060) (lf 11074117765) (lf 11074117765)) (node (lf 16040583343) (lf 138000521297968) (lf 16040583343) (lf 16040583343)) (node (lf 1827037) (lf 972878685722574886) (lf 1827037) (lf 1827037)) (lf 3408249)) (node (node (lf 1269907) (lf 1026926274868215872) (lf 1269907) (lf 1269907)) (node (lf 4362575901) (lf 6125039683181291503624) (lf 4362575901) (lf 4362575901)) (node (lf 7315742765) (lf 130849266532422) (lf 7315742765) (lf 7315742765)) (lf 126453166161992)) (node (node (lf 4228128799) (lf 14362034262) (lf 4228128799) (lf 4228128799)) (node (lf 56630687883331) (lf 909801898499457032) (lf 56630687883331) (lf 56630687883331)) (lf 16711876792) (lf 11543085080)) (node (node (lf 1035927981061849222) (lf 1130491477735243802) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14564368581) (lf 6494019610548032061466) (lf 14564368581) (lf 14564368581)) (lf 3457325) (lf 85766739279900))) (node (node (node (lf 79791760533807327459983364) (lf 100060390441014) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 3959840787) (lf 1130534361507938372) (lf 3959840787) (lf 3959840787)) (node (lf 15369789603) (lf 7010555475006696325162) (lf 15369789603) (lf 15369789603)) (lf 85771235328007)) (node (node (lf 84023517546408279848181766) (lf 6040420424) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 105565935550638) (lf 8191093033839028895752) (lf 105565935550638) (lf 105565935550638)) (lf 16040960177) (lf 14227767307)) (node (node (lf 14966579351) (lf 1130480481410842632) (lf 14966579351) (lf 14966579351)) (node (lf 57730333745161) (lf 7453250294686092181516) (lf 57730333745161) (lf 57730333745161)) (lf 3227907) (lf 5100863512)) (node (node (lf 58827026571307) (lf 1130496975696117792) (lf 58827026571307) (lf 58827026571307)) (node (lf 999917878962176150) (lf 882793494874718240) (lf 999917878962176150) (lf 999917878962176150)) (lf 3547567) (lf 954848888547246108)))) (node (node (node (node (lf 77978150488493595035746308) (lf 10469720092) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 95119232770189) (lf 1130534359360454692) (lf 95119232770189) (lf 95119232770189)) (node (lf 16711885013) (lf 792723699068698660) (lf 16711885013) (lf 16711885013)) (lf 3359067)) (node (node (lf 80999653353768227677749252) (lf 12214681654) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 101717107957911) (lf 7231754255613330292744) (lf 101717107957911) (lf 101717107957911)) (node (lf 108203214782563847118798886) (lf 104465953243198) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 94567328858156)) (node (node (lf 50031738724379) (lf 868424) (lf 50031738724379) (lf 50031738724379)) (node (lf 1597507) (lf 828759097586614280) (lf 1597507) (lf 1597507)) (lf 1859763) (lf 1117019160754192486)) (node (node (lf 11476967587) (lf 1130485979237498892) (lf 11476967587) (lf 11476967587)) (node (lf 5302214727) (lf 720658410730946582) (lf 5302214727) (lf 5302214727)) (lf 3326223) (lf 14362001432))) (node (node (node (lf 7158066364012550996100) (lf 7822284272944942678060) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 4228243495) (lf 1130511270018580522) (lf 4228243495) (lf 4228243495)) (node (lf 6241820701) (lf 7453250308979743342630) (lf 6241820701) (lf 6241820701)) (lf 3441003)) (node (node (lf 1433759) (lf 14362001466) (lf 1433759) (lf 1433759)) (node (lf 16711688377) (lf 8191029983444245594120) (lf 16711688377) (lf 16711688377)) (node (lf 7047258185) (lf 999903577860980798) (lf 7047258185) (lf 7047258185)) (lf 1105978)) (node (node (lf 10478164998020038606860) (lf 868428) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 55531042086981) (lf 855758702970912776) (lf 55531042086981) (lf 55531042086981)) (lf 16577781975) (lf 963856087935844376)) (node (node (lf 15369347237) (lf 1130494776001740822) (lf 15369347237) (lf 15369347237)) (node (lf 1744981) (lf 6272631660065350516762) (lf 1744981) (lf 1744981)) (lf 3211553) (lf 8412490002516081475612))) (node (node (node (lf 13221798021) (lf 116559775957036) (lf 13221798021) (lf 13221798021)) (node (lf 4362477613) (lf 138002266783818) (lf 4362477613) (lf 4362477613)) (node (lf 1810649) (lf 855775193363628070) (lf 1810649) (lf 1810649)) (lf 3506553)) (node (node (lf 1286291) (lf 12885524544) (lf 1286291) (lf 1286291)) (node (lf 35738356244527) (lf 7231844327605877866504) (lf 35738356244527) (lf 35738356244527)) (lf 1941733) (lf 589835)) (node (node (lf 6375596059) (lf 15301640282) (lf 6375596059) (lf 6375596059)) (node (lf 98531217821732469624815622) (lf 1071931485487693832) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 1007675) (lf 105557411708952)) (node (node (lf 2617548809) (lf 1130500273828397082) (lf 2617548809) (lf 2617548809)) (node (lf 52232775721031) (lf 7969786158045244817434) (lf 52232775721031) (lf 52232775721031)) (lf 3359035) (lf 1026906483658801180))) (node (node (node (lf 1138699) (lf 864791188845625398) (lf 1138699) (lf 1138699)) (node (lf 12282388643) (lf 138004682096710) (lf 12282388643) (lf 12282388643)) (node (lf 107598678076773038304280612) (lf 792726999885283370) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 105557411430411)) (node (node (lf 819742003734659206) (lf 622664) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 105015575691422) (lf 6494001586253917896712) (lf 105015575691422) (lf 105015575691422)) (lf 1007735) (lf 14362402902)) (node (node (lf 35736342732825) (lf 1130491476527284232) (lf 35736342732825) (lf 35736342732825)) (node (lf 58829174317131) (lf 7231916387398939181068) (lf 58829174317131) (lf 58829174317131)) (lf 3350935) (lf 126450682888216)) (node (node (lf 90067113590792198824411146) (lf 137999447277600) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1108007568553951382) (lf 6272640672762163413028) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3227975) (lf 10469572636)))) (node (node (node (node (lf 1335429) (lf 10469851164) (lf 1335429) (lf 1335429)) (node (lf 1062946280693907620) (lf 138001058676774) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 51133398212635) (lf 101166076461092) (lf 51133398212635) (lf 51133398212635)) (lf 3277151)) (node (node (lf 774704907278172292) (lf 105559156588602) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 101717107859607) (lf 8190984947447971807240) (lf 101717107859607) (lf 101717107859607)) (node (lf 130857387704486) (lf 972885284000301124) (lf 130857387704486) (lf 130857387704486)) (lf 11543085067)) (node (node (lf 85232590831888008332066826) (lf 116555346772044) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 5570617411) (lf 792708308187611144) (lf 5570617411) (lf 5570617411)) (lf 958565) (lf 136348770959466)) (node (node (lf 12013854883) (lf 1130494775330652172) (lf 12013854883) (lf 12013854883)) (node (lf 7449731143) (lf 828753600967917590) (lf 7449731143) (lf 7449731143)) (lf 3277079) (lf 15301640216))) (node (node (node (lf 4630585349) (lf 954857684640268332) (lf 4630585349) (lf 4630585349)) (node (lf 11879702695) (lf 1130525563669954602) (lf 11879702695) (lf 11879702695)) (node (lf 1810589) (lf 828759099599880230) (lf 1810589) (lf 1810589)) (lf 3285391)) (node (node (lf 3288473613) (lf 15301640250) (lf 3288473613) (lf 3288473613)) (node (lf 34638576050203) (lf 6493947543058389352456) (lf 34638576050203) (lf 34638576050203)) (node (lf 61030076801099) (lf 8191327254005001420868) (lf 61030076801099) (lf 61030076801099)) (lf 1026926277485690944)) (node (node (lf 10537361549) (lf 1117009263874228308) (lf 10537361549) (lf 10537361549)) (node (lf 125908377182341) (lf 8191237149027105013768) (lf 125908377182341) (lf 125908377182341)) (lf 13872496543863466164312) (lf 1116978477548142616)) (node (node (lf 3691307043) (lf 1130507970141470742) (lf 3691307043) (lf 3691307043)) (node (lf 12544308436063486623812) (lf 6272640667264605274138) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 3260711) (lf 819740897981153308))) (node (node (node (lf 319495) (lf 1116987273641672748) (lf 319495) (lf 319495)) (node (lf 11215908654132681342992) (lf 1130511271360757822) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 122060556402848) (lf 882796791127900198) (lf 122060556402848) (lf 122060556402848)) (lf 3375485)) (node (node (lf 1745029) (lf 117660629778496) (lf 1745029) (lf 1745029)) (node (lf 34638576148527) (lf 6272631650169745866760) (lf 34638576148527) (lf 34638576148527)) (lf 61030076833871) (lf 9328869452)) (node (node (lf 10805829787) (lf 9150621013826612281444) (lf 10805829787) (lf 10805829787)) (node (lf 57729259987013) (lf 6493947545257412608012) (lf 57729259987013) (lf 57729259987013)) (lf 14020074998952721350716) (lf 475160)) (node (node (lf 7046750217) (lf 137999044624410) (lf 7046750217) (lf 7046750217)) (node (lf 65427317907527) (lf 6125057710773940551712) (lf 65427317907527) (lf 65427317907527)) (lf 3277119) (lf 10469457948))) (node (node (node (lf 614411) (lf 1026920777310109750) (lf 614411) (lf 614411)) (node (lf 1515685) (lf 1130534361910591562) (lf 1515685) (lf 1515685)) (node (lf 130307497435301) (lf 855777394668585002) (lf 130307497435301) (lf 130307497435301)) (lf 85771235573788)) (node (node (lf 18143619768329) (lf 117653784674376) (lf 18143619768329) (lf 18143619768329)) (node (lf 35738356162593) (lf 747672309632122888) (lf 35738356162593) (lf 35738356162593)) (lf 811091) (lf 126453166162010)) (node (node (lf 10625612834976808796176) (lf 1130500272620437512) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 58829979639883) (lf 855785093665898508) (lf 58829979639883) (lf 58829979639883)) (lf 3227913) (lf 6040420376)) (node (node (lf 95669055742090) (lf 137999447556128) (lf 95669055742090) (lf 95669055742090)) (node (lf 48934106603545) (lf 747687702794911780) (lf 48934106603545) (lf 48934106603545)) (lf 3162443) (lf 85769021128732)))) (node (node (node (node (lf 1335431) (lf 864785690750566444) (lf 1335431) (lf 1335431)) (node (lf 1433647) (lf 1130514568285077542) (lf 1433647) (lf 1433647)) (node (lf 104576584825608357357961290) (lf 7453367401470543560740) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3391845)) (node (node (lf 774704907278172292) (lf 6040387642) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 9076653869361651925158) (lf 6272568599774962565128) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 66527500755045) (lf 130854232637510) (lf 66527500755045) (lf 66527500755045)) (lf 1026920779927552054)) (node (node (lf 86871888846986) (lf 126450683035724) (lf 86871888846986) (lf 86871888846986)) (node (lf 15235326147) (lf 101164197134344) (lf 15235326147) (lf 15235326147)) (lf 8121147479) (lf 16643981323)) (node (node (lf 8338730055520019054755) (lf 1130507969470382092) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 6107603027) (lf 792716004769005590) (lf 6107603027) (lf 6107603027)) (lf 3244315) (lf 6715389547731715719196))) (node (node (node (lf 1122437) (lf 1116987273641525292) (lf 1122437) (lf 1122437)) (node (lf 12819226795) (lf 1130507971886301232) (lf 12819226795) (lf 12819226795)) (node (lf 1576312102153994270) (lf 855785095410728998) (lf 1576312102153994270) (lf 1576312102153994270)) (lf 3359091)) (node (node (lf 1204243) (lf 16643981370) (lf 1204243) (lf 1204243)) (node (lf 4362575931) (lf 7969687068957837836296) (lf 4362575931) (lf 4362575931)) (node (lf 109412288167125515646877738) (lf 111057654333510) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 5100863499)) (node (node (lf 990879889489084556) (lf 125358553464916) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1026937276495052932) (lf 999873890375745544) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 136905775325369) (lf 94563100622872)) (node (node (lf 127005875298467) (lf 1130522263792844822) (lf 127005875298467) (lf 127005875298467)) (node (lf 121510330785989) (lf 747682205236772890) (lf 121510330785989) (lf 121510330785989)) (lf 3309867) (lf 8412535038512355262492))) (node (node (node (lf 1368199) (lf 1116987273641803820) (lf 1368199) (lf 1368199)) (node (lf 12953460909) (lf 1130525565012131902) (lf 12953460909) (lf 12953460909)) (node (lf 6778806339) (lf 91266445000742) (lf 6778806339) (lf 6778806339)) (lf 3473789)) (node (node (lf 30238650343447) (lf 126456722931776) (lf 30238650343447) (lf 30238650343447)) (node (lf 11732412989545260630046) (lf 7231862342004387381256) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 1648378493358686254) (lf 136348770959436)) (node (node (lf 10671579287) (lf 137998776573974) (lf 10671579287) (lf 10671579287)) (node (lf 57729259986953) (lf 7969732107153134878732) (lf 57729259986953) (lf 57729259986953)) (lf 16779149532) (lf 963875879145439256)) (node (node (lf 7046832137) (lf 137999044902938) (lf 7046832137) (lf 7046832137)) (node (lf 119311441748119) (lf 972878685319921696) (lf 119311441748119) (lf 119311441748119)) (lf 3440961) (lf 864776897476165660))) (node (node (node (lf 1663115) (lf 116560447045686) (lf 1663115) (lf 1663115)) (node (lf 34638307680279) (lf 1130534363252768862) (lf 34638307680279) (lf 34638307680279)) (node (lf 1062975421309026468) (lf 855785096081817648) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 1026906486276390940)) (node (node (lf 1261056276323049494) (lf 737352) (lf 1261056276323049494) (lf 1261056276323049494)) (node (lf 106115691389105) (lf 8781397851398063046664) (lf 106115691389105) (lf 106115691389105)) (lf 2056439) (lf 1106010)) (node (node (lf 10805829789) (lf 137997836664840) (lf 10805829789) (lf 10805829789)) (node (lf 13624688778) (lf 909804097522712588) (lf 13624688778) (lf 13624688778)) (lf 3244301) (lf 116554273030168)) (node (node (lf 26941055131685) (lf 1130500274499485732) (lf 26941055131685) (lf 26941055131685)) (node (lf 66526426865737) (lf 747687705076613156) (lf 66526426865737) (lf 66526426865737)) (lf 3342667) (lf 954848890023739420))))) (node (node (node (node (node (lf 286739) (lf 117658213859356) (lf 286739) (lf 286739)) (node (lf 90673421238059478307651596) (lf 1130514568150859812) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14564384981) (lf 7969759141945038684196) (lf 14564384981) (lf 14564384981)) (lf 3490133)) (node (node (lf 42333143932933) (lf 12214550582) (lf 42333143932933) (lf 42333143932933)) (node (lf 65424633159703) (lf 6272523563778688778248) (lf 65424633159703) (lf 65424633159703)) (node (lf 57731273252903) (lf 96764003139632) (lf 57731273252903) (lf 57731273252903)) (lf 94561892663303)) (node (node (lf 50029859676187) (lf 1117019159478976584) (lf 50029859676187) (lf 50029859676187)) (node (lf 106115624272032) (lf 7453250292487068925960) (lf 106115624272032) (lf 106115624272032)) (lf 2056403) (lf 1117018061242564708)) (node (node (lf 2885984291) (lf 74775045931016) (lf 2885984291) (lf 2885984291)) (node (lf 59928551710733) (lf 8191048005539336503318) (lf 59928551710733) (lf 59928551710733)) (lf 3244303) (lf 1026938369496236056))) (node (node (node (lf 1335443) (lf 11543199788) (lf 1335443) (lf 1335443)) (node (lf 3154468903) (lf 1130500274902138922) (lf 3154468903) (lf 3154468903)) (node (lf 6241869901) (lf 828755801064947750) (lf 6241869901) (lf 6241869901)) (lf 3457383)) (node (node (lf 1433739) (lf 116555346772026) (lf 1433739) (lf 1433739)) (node (lf 12953526455) (lf 675614715594063880) (lf 12953526455) (lf 12953526455)) (node (lf 7047274569) (lf 882809987549134910) (lf 7047274569) (lf 7047274569)) (lf 125353654517818)) (node (node (lf 51129505521691) (lf 15301640268) (lf 51129505521691) (lf 51129505521691)) (node (lf 46734412161093) (lf 7453340364479616499720) (lf 46734412161093) (lf 46734412161093)) (lf 16712130791) (lf 85766739034136)) (node (node (lf 11611185315) (lf 1130488178931875862) (lf 11611185315) (lf 11611185315)) (node (lf 14430134467) (lf 82470351978518) (lf 14430134467) (lf 14430134467)) (lf 3490077) (lf 7822194192156302082076))) (node (node (node (lf 13221601413) (lf 11543347244) (lf 13221601413) (lf 13221601413)) (node (lf 8781505959783715651750) (lf 1130534360165761072) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1827033) (lf 999900283486847014) (lf 1827033) (lf 1827033)) (lf 3424633)) (node (node (lf 1466515) (lf 1116998268757803072) (lf 1466515) (lf 1466515)) (node (lf 4094009373) (lf 6272613635771236352008) (lf 4094009373) (lf 4094009373)) (node (lf 7315693645) (lf 999917871512141912) (lf 7315693645) (lf 7315693645)) (lf 136348770959432)) (node (node (lf 6375612447) (lf 9150611998930776129622) (lf 6375612447) (lf 6375612447)) (node (lf 56630687948871) (lf 8191327221019652587528) (lf 56630687948871) (lf 56630687948871)) (lf 2056315) (lf 100060390408216)) (node (node (lf 1035927981531652230) (lf 1130493676758532122) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 14832804037) (lf 828755800259641370) (lf 14832804037) (lf 14832804037)) (lf 3522861) (lf 85767007715356))) (node (node (node (lf 9195012228) (lf 1035927976698921014) (lf 9195012228) (lf 9195012228)) (node (lf 1499315) (lf 138002265882694) (lf 1499315) (lf 1499315)) (node (lf 15504007363) (lf 792726997603581994) (lf 15504007363) (lf 15504007363)) (lf 136348770959367)) (node (node (lf 84023517546408279781031942) (lf 126450682921032) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 105565935550622) (lf 738665112659066888) (lf 105565935550622) (lf 105565935550622)) (lf 1958065) (lf 117656804606038)) (node (node (lf 14966841503) (lf 1130485978969063432) (lf 14966841503) (lf 14966841503)) (node (lf 12101532535098123517960) (lf 7969759128750899150860) (lf 12101532535098123517960) (lf 12101532535098123517960)) (lf 3252619) (lf 117653516124184)) (node (node (lf 58827831877675) (lf 1130500274231050272) (lf 58827831877675) (lf 58827831877675)) (node (lf 9076798002144061571222) (lf 87967910117408) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3178821) (lf 85767947354140)))) (node (node (node (node (lf 1106053) (lf 125354795368476) (lf 1106053) (lf 1106053)) (node (lf 97318390243469) (lf 1130496976098770982) (lf 97318390243469) (lf 97318390243469)) (node (lf 136354006221012) (lf 7969786163542802956324) (lf 136354006221012) (lf 136354006221012)) (lf 3490139)) (node (node (lf 81000833945388945089052676) (lf 136351656640566) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 105015777091751) (lf 630578719320277000) (lf 105015777091751) (lf 105015777091751)) (node (lf 108203214755541699262988326) (lf 972881985465417790) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 1026915282369413164)) (node (node (lf 50031738740763) (lf 16643981384) (lf 50031738740763) (lf 50031738740763)) (node (lf 4765294659) (lf 7010555456314998652936) (lf 4765294659) (lf 4765294659)) (lf 1728691) (lf 15436144742)) (node (node (lf 12013838499) (lf 1130488178260787212) (lf 12013838499) (lf 12013838499)) (node (lf 6375989323) (lf 6272631657866327261206) (lf 6375989323) (lf 6375989323)) (lf 3162391) (lf 136347495645208))) (node (node (node (lf 1089541) (lf 9150449846254446313516) (lf 1089541) (lf 1089541)) (node (lf 7449468967) (lf 138000118366250) (lf 7449468967) (lf 7449468967)) (node (lf 6241755165) (lf 8191120071929467584550) (lf 6241755165) (lf 6241755165)) (lf 3457387)) (node (node (lf 95668115947654) (lf 7114276922) (lf 95668115947654) (lf 95668115947654)) (node (lf 136352328261814) (lf 675614717875765256) (lf 136352328261814) (lf 136352328261814)) (node (lf 8121032777) (lf 972885277557702724) (lf 8121032777) (lf 8121032777)) (lf 1138746)) (node (node (lf 10478164998020239958028) (lf 16643981388) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 97926090784102505085681668) (lf 882780298453483528) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 16577781943) (lf 85767946993688)) (node (node (lf 15369281669) (lf 1130496975025029142) (lf 15369281669) (lf 15369281669)) (node (lf 51132995625029) (lf 6493992588950267789338) (lf 51132995625029) (lf 51132995625029)) (lf 3244321) (lf 8486276978811053899804))) (node (node (node (lf 1105927) (lf 9150548925446248644652) (lf 1105927) (lf 1105927)) (node (lf 3288702993) (lf 138003608961118) (lf 3288702993) (lf 3288702993)) (node (lf 14832836769) (lf 7453340380972290916390) (lf 14832836769) (lf 14832836769)) (lf 3539321)) (node (node (lf 1745043) (lf 7896161332227578953792) (lf 1745043) (lf 1745043)) (node (lf 35738356244511) (lf 720650711867850760) (lf 35738356244511) (lf 35738356244511)) (lf 1941677) (lf 1138760)) (node (node (lf 4228112407) (lf 126450951569498) (lf 4228112407) (lf 4228112407)) (node (lf 98531217821735768226848774) (lf 6051225687487578062860) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 1007725) (lf 5100748824)) (node (node (lf 7046750245) (lf 138001058578458) (lf 7046750245) (lf 7046750245)) (node (lf 52232775720983) (lf 101165405372442) (lf 52232775720983) (lf 52232775720983)) (lf 3391803) (lf 1035913683047759900))) (node (node (node (lf 106507) (lf 8412580088802280210486) (lf 106507) (lf 106507)) (node (lf 12282388627) (lf 1130522267282505802) (lf 12282388627) (lf 12282388627)) (node (lf 107598678076773038304034852) (lf 101166479114282) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 125353654517784)) (node (node (lf 963857191810515078) (lf 1026937269984591944) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1581121) (lf 828753600028393480) (lf 1581121) (lf 1581121)) (lf 974947) (lf 14362001419)) (node (node (lf 35736342700049) (lf 1130493675550572552) (lf 35736342700049) (lf 35736342700049)) (node (lf 50032947060803) (lf 792710504929165324) (lf 50032947060803) (lf 50032947060803)) (lf 3514795) (lf 136347495497752)) (node (node (lf 90068884478223274941366282) (lf 1130514567882424352) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1777753) (lf 6494001601647080685604) (lf 1777753) (lf 1777753)) (lf 3260743) (lf 954848888547278876)))) (node (node (node (node (lf 1597573) (lf 136349911810076) (lf 1597573) (lf 1597573)) (node (lf 1062946280693907596) (lf 1130507971215212582) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 52232909905947) (lf 7231979450987862016036) (lf 52232909905947) (lf 52232909905947)) (lf 3318163)) (node (node (lf 85771370446980) (lf 105560230330426) (lf 85771370446980) (lf 85771370446980)) (node (lf 135802102669479) (lf 630578721601978376) (lf 135802102669479) (lf 135802102669479)) (node (lf 135255434215590) (lf 107764488405060) (lf 135255434215590) (lf 135255434215590)) (lf 11543863340)) (node (node (lf 85232590957989897477251082) (lf 1117009263874179148) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 6644359235) (lf 8781442887394336833544) (lf 6644359235) (lf 6644359235)) (lf 958549) (lf 1106026)) (node (node (lf 15235080355) (lf 1130496974353940492) (lf 15235080355) (lf 15235080355)) (node (lf 7449862223) (lf 747680006213517334) (lf 7449862223) (lf 7449862223)) (lf 3490073) (lf 15435874328))) (node (node (node (lf 2483134469) (lf 1026915279751938092) (lf 2483134469) (lf 2483134469)) (node (lf 12819243183) (lf 138000118644778) (lf 12819243183) (lf 12819243183)) (node (lf 1826911) (lf 792724798580326438) (lf 1826911) (lf 1826911)) (lf 3309935)) (node (node (lf 2214731785) (lf 126450951569466) (lf 2214731785) (lf 2214731785)) (node (lf 94905178124558541550665770) (lf 7010456377123196321800) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 61030076801067) (lf 972885278631592004) (lf 61030076801067) (lf 61030076801067)) (lf 1116998270033264704)) (node (node (lf 10805813389) (lf 14227816532) (lf 10805813389) (lf 10805813389)) (node (lf 125358554259650) (lf 882780300735184904) (lf 125358554259650) (lf 125358554259650)) (lf 1693419988264583272) (lf 10469212184)) (node (node (lf 6912663591) (lf 1130511268676403222) (lf 6912663591) (lf 6912663591)) (node (lf 12544308438262509879364) (lf 6494001596149522546714) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 3522857) (lf 7084369465202851627036))) (node (node (node (lf 581639) (lf 1026915280154820652) (lf 581639) (lf 581639)) (node (lf 106114751783085) (lf 138001460543550) (lf 106114751783085) (lf 106114751783085)) (node (lf 1859683) (lf 882796793409601574) (lf 1859683) (lf 1859683)) (lf 3391869)) (node (node (lf 116558702723204) (lf 105560230543424) (lf 116558702723204) (lf 116558702723204)) (node (lf 96111964126363120197550110) (lf 6493992579054663139336) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 61030076833839) (lf 125353386082380)) (node (node (lf 10805829783) (lf 15301689444) (lf 10805829783) (lf 10805829783)) (node (lf 40136939708425) (lf 7453205258689818394636) (lf 40136939708425) (lf 40136939708425)) (lf 2056429) (lf 105557948629016)) (node (node (lf 3288637449) (lf 1130514567479771162) (lf 3288637449) (lf 3288637449)) (node (lf 52232641372183) (lf 6272631663363885400096) (lf 52232641372183) (lf 52232641372183)) (lf 3309887) (lf 864776895194464284))) (node (node (node (lf 1155211) (lf 12214435894) (lf 1155211) (lf 1155211)) (node (lf 12349489316) (lf 138003205652568) (lf 12349489316) (lf 12349489316)) (node (lf 129757741859012) (lf 882798992432857130) (lf 129757741859012) (lf 129757741859012)) (lf 864776894657298439)) (node (node (lf 48930482233367) (lf 1026938369496236104) (lf 48930482233367) (lf 48930482233367)) (node (lf 1441187619047702576) (lf 7969741112153366380552) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 811059) (lf 9329000538)) (node (node (lf 10625612834976808763408) (lf 138001058430984) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 58829979607107) (lf 101164465848332) (lf 58829979607107) (lf 58829979607107)) (lf 3260681) (lf 136347495530520)) (node (node (lf 94569476931722) (lf 1130534359092019232) (lf 94569476931722) (lf 94569476931722)) (node (lf 66526426882121) (lf 7453232293481722200100) (lf 66526426882121) (lf 66526426882121)) (lf 3195211) (lf 1116978477548535836)))) (node (node (node (node (lf 1597575) (lf 94563100737580) (lf 1597575) (lf 1597575)) (node (lf 3288719403) (lf 1130522264866586662) (lf 3288719403) (lf 3288719403)) (node (lf 104576584825608357357895706) (lf 90166933372964) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3424613)) (node (node (lf 385041) (lf 126450682888250) (lf 385041) (lf 385041)) (node (lf 9076653869361651925142) (lf 6493929528659879837704) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 57731273498697) (lf 118759604682840) (lf 57731273498697) (lf 57731273498697)) (lf 1116992772475125814)) (node (node (lf 85772310036618) (lf 136347495645260) (lf 85772310036618) (lf 85772310036618)) (node (lf 14161633475) (lf 972878683709308936) (lf 14161633475) (lf 14161633475)) (lf 8121147447) (lf 16644137080)) (node (node (lf 1351717) (lf 137998105100300) (lf 1351717) (lf 1351717)) (node (lf 6107619411) (lf 972878684648833046) (lf 6107619411) (lf 6107619411)) (lf 3277083) (lf 774704901707366428))) (node (node (node (lf 11074084997) (lf 11543314476) (lf 11074084997) (lf 11074084997)) (node (lf 16040452267) (lf 138000521019440) (lf 16040452267) (lf 16040452267)) (node (lf 12913148743045081579550) (lf 882806693175001126) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3391859)) (node (node (lf 1812127763) (lf 105558217130048) (lf 1812127763) (lf 1812127763)) (node (lf 4094124077) (lf 8191047997842755108872) (lf 4094124077) (lf 4094124077)) (node (lf 1941613) (lf 999917870841004102) (lf 1941613) (lf 1941613)) (lf 116553870278667)) (node (node (lf 1302559) (lf 1117009263874359380) (lf 1302559) (lf 1302559)) (node (lf 125358554259588) (lf 74773770584072) (lf 125358554259588) (lf 125358554259588)) (lf 16712122584) (lf 954857684640038936)) (node (node (lf 127005875364007) (lf 1130525562327777302) (lf 127005875364007) (lf 127005875364007)) (node (lf 14832804051) (lf 7453232287984164061210) (lf 14832804051) (lf 14832804051)) (lf 3326251) (lf 8486322014807327686684))) (node (node (node (lf 1122313) (lf 11543593004) (lf 1122313) (lf 1122313)) (node (lf 105564995961004) (lf 138001460822078) (lf 105564995961004) (lf 105564995961004)) (node (lf 7181492323) (lf 972868785957175334) (lf 7181492323) (lf 7181492323)) (lf 3506557)) (node (node (lf 47832447000599) (lf 12885770304) (lf 47832447000599) (lf 47832447000599)) (node (lf 106115691372719) (lf 738665110377365512) (lf 106115691372719) (lf 106115691372719)) (lf 16040911023) (lf 963886877550231636)) (node (node (lf 12819095707) (lf 137999850315814) (lf 12819095707) (lf 12819095707)) (node (lf 57730333745221) (lf 738667311682322444) (lf 57730333745221) (lf 57730333745221)) (lf 3187075) (lf 105559156588568)) (node (node (lf 1333122666856742920) (lf 1130534358689366042) (lf 1333122666856742920) (lf 1333122666856742920)) (node (lf 122610110881943) (lf 101165808025632) (lf 122610110881943) (lf 122610110881943)) (lf 3473729) (lf 9150449837458353291292))) (node (node (node (lf 1155085) (lf 8486466144289054965814) (lf 1155085) (lf 1155085)) (node (lf 30239992635415) (lf 138004682096744) (lf 30239992635415) (lf 30239992635415)) (node (lf 129757741613220) (lf 101166881767472) (lf 129757741613220) (lf 129757741613220)) (lf 85771235967004)) (node (node (lf 10330573015638421454856) (lf 1035953265466703944) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 106115691389089) (lf 6494019600652427411464) (lf 106115691389089) (lf 106115691389089)) (lf 2023651) (lf 737291)) (node (node (lf 12953329823) (lf 1130514566271811592) (lf 12953329823) (lf 12953329823)) (node (lf 1663114) (lf 972854492306014220) (lf 1663114) (lf 1663114)) (lf 3260685) (lf 1035944469373550616)) (node (node (lf 26941055131661) (lf 138001058660388) (lf 26941055131661) (lf 26941055131661)) (node (lf 48933972287513) (lf 8781397866791225835556) (lf 48933972287513) (lf 48933972287513)) (lf 3457357) (lf 9150539909450900865052))))) (node (node (node (node (node (lf 548883) (lf 85769021243420) (lf 548883) (lf 548883)) (node (lf 97318390292645) (lf 1130525563267301412) (lf 97318390292645) (lf 97318390292645)) (node (lf 136903762043093) (lf 765702103586127908) (lf 136903762043093) (lf 136903762043093)) (lf 3359063)) (node (node (lf 42334217674757) (lf 125356540198966) (lf 42334217674757) (lf 42334217674757)) (node (lf 11437512784544503578662) (lf 6493884492663606050824) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 61029808136231) (lf 972874283515314224) (lf 61029808136231) (lf 61029808136231)) (lf 94567328596012)) (node (node (lf 32437539397651) (lf 15435874376) (lf 32437539397651) (lf 32437539397651)) (node (lf 106115624206496) (lf 8191120055436793167880) (lf 106115624206496) (lf 106115624206496)) (lf 2056371) (lf 15301640203)) (node (node (lf 2886000675) (lf 137997836943368) (lf 2886000675) (lf 2886000675)) (node (lf 51132458639373) (lf 828750302432985110) (lf 51132458639373) (lf 51132458639373)) (lf 3260687) (lf 117654858416152))) (node (node (node (lf 1597587) (lf 864785691287486508) (lf 1597587) (lf 1597587)) (node (lf 4228243499) (lf 138001058709546) (lf 4228243499) (lf 4228243499)) (node (lf 6241869853) (lf 7010528451209908797478) (lf 6241869853) (lf 6241869853)) (lf 3359083)) (node (node (lf 1302663) (lf 14227767354) (lf 1302663) (lf 1302663)) (node (lf 16711622839) (lf 7453160220494521352200) (lf 16711622839) (lf 16711622839)) (node (lf 66527500738633) (lf 104460584534078) (lf 66527500738633) (lf 66527500738633)) (lf 9329000506)) (node (node (lf 10478164998020239958042) (lf 15435874380) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 55530505183301) (lf 7969849198544423469064) (lf 55530505183301) (lf 55530505183301)) (lf 16712130775) (lf 85767007469592)) (node (node (lf 125905692565667) (lf 1130491477466808342) (lf 125905692565667) (lf 125905692565667)) (node (lf 14430134419) (lf 972859989864153110) (lf 14430134419) (lf 14430134419)) (lf 3522845) (lf 7895981168451274506268))) (node (node (node (lf 1351813) (lf 954857686116761644) (lf 1351813) (lf 1351813)) (node (lf 1450033) (lf 138001461477438) (lf 1450033) (lf 1450033)) (node (lf 14967054497) (lf 101166210678822) (lf 14967054497) (lf 14967054497)) (lf 3449251)) (node (node (lf 1728659) (lf 12885491776) (lf 1728659) (lf 1728659)) (node (lf 1564735) (lf 828750301493461000) (lf 1564735) (lf 1564735)) (lf 7315693613) (lf 589831)) (node (node (lf 2080595991) (lf 126458199326806) (lf 2080595991) (lf 2080595991)) (node (lf 98530627489893313900199942) (lf 972852293282758664) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 1007723) (lf 1026920777309929496)) (node (node (lf 8486322024707295297670) (lf 1130494776270176282) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 990910679573217476) (lf 765696606027989018) (lf 990910679573217476) (lf 990910679573217476)) (lf 3309873) (lf 963856087936090140))) (node (node (node (lf 9195012228) (lf 100062672142390) (lf 9195012228) (lf 9195012228)) (node (lf 1466531) (lf 138003608223814) (lf 1466531) (lf 1466531)) (node (lf 15504007331) (lf 7453277332776530870314) (lf 15504007331) (lf 15504007331)) (lf 94560952975371)) (node (node (lf 118209782145171) (lf 7114162248) (lf 118209782145171) (lf 118209782145171)) (node (lf 105565935485086) (lf 8781388844198808289288) (lf 105565935485086) (lf 105565935485086)) (lf 1941681) (lf 1035945571099918422)) (node (node (lf 8191210140627843104918) (lf 1130488177992351752) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1663051) (lf 765688909446594572) (lf 1663051) (lf 1663051)) (lf 3293443) (lf 6040387608)) (node (node (lf 58827831894059) (lf 138001058627616) (lf 58827831894059) (lf 58827831894059)) (node (lf 1108004270019068054) (lf 7969903254934091546656) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 3162439) (lf 1026906483658915868)))) (node (node (node (node (lf 1138821) (lf 126454307012636) (lf 1138821) (lf 1138821)) (node (lf 130304007577741) (lf 1130500274633703462) (lf 130304007577741) (lf 130304007577741)) (node (lf 52233044189267) (lf 792723701350400036) (lf 52233044189267) (lf 52233044189267)) (lf 3178845)) (node (node (lf 81000834017446539126980612) (lf 105557948629050) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 105015777091735) (lf 7453115184498247565320) (lf 105015777091735) (lf 105015777091735)) (node (lf 135255904018658) (lf 104465953521726) (lf 135255904018658) (lf 135255904018658)) (lf 94567328989228)) (node (node (lf 50031738707987) (lf 116554273030220) (lf 50031738707987) (lf 50031738707987)) (node (lf 5033730115) (lf 792708305905909768) (lf 5033730115) (lf 5033730115)) (lf 1126035161941164210) (lf 15435874315)) (node (node (lf 15235063971) (lf 1130491476795719692) (lf 15235063971) (lf 15235063971)) (node (lf 7449731147) (lf 7969732112650693017622) (lf 7449731147) (lf 7449731147)) (lf 3211543) (lf 737304))) (node (node (node (lf 872488965) (lf 105564659515436) (lf 872488965) (lf 872488965)) (node (lf 7449600047) (lf 1130514568553513002) (lf 7449600047) (lf 7449600047)) (node (lf 12839352759550854397980) (lf 765703203097755686) (lf 12839352759550854397980) (lf 12839352759550854397980)) (lf 3506539)) (node (node (lf 1140957193) (lf 737338) (lf 1140957193) (lf 1140957193)) (node (lf 34638710399003) (lf 6125012661583527231496) (lf 34638710399003) (lf 34638710399003)) (node (lf 61030211084363) (lf 107759119417412) (lf 61030211084363) (lf 61030211084363)) (lf 105557948629003)) (node (node (lf 10805813403) (lf 9150548947436481200212) (lf 10805813403) (lf 10805813403)) (node (lf 97926681115941660810297348) (lf 7453367386077380771848) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 16577650871) (lf 1026906483658555416)) (node (node (lf 1026915284114751620) (lf 1130500273559961622) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 102762974726248130400632900) (lf 738675005982015514) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 3277089) (lf 9150359765465805717532))) (node (node (node (lf 73735) (lf 117659287601196) (lf 73735) (lf 73735)) (node (lf 35737416605713) (lf 16845832296) (lf 35737416605713) (lf 35737416605713)) (node (lf 1810593) (lf 8191210143922015158310) (lf 1810593) (lf 1810593)) (lf 3187075)) (node (node (lf 1286277) (lf 9150539929242110165056) (lf 1286277) (lf 1286277)) (node (lf 35738356211759) (lf 720650714149552136) (lf 35738356211759) (lf 35738356211759)) (lf 15906676909) (lf 116557292929100)) (node (node (lf 6375596055) (lf 15435874394) (lf 6375596055) (lf 6375596055)) (node (lf 98531217821735768159698950) (lf 6125012663782550487052) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 893021) (lf 6040272920)) (node (node (lf 3288653833) (lf 1130507970409906202) (lf 3288653833) (lf 3288653833)) (node (lf 48934106488855) (lf 8191210137324945391642) (lf 48934106488855) (lf 48934106488855)) (lf 3506491) (lf 85769020981276))) (node (node (node (lf 221195) (lf 105565330604086) (lf 221195) (lf 221195)) (node (lf 1515699) (lf 1130525565817438282) (lf 1515699) (lf 1515699)) (node (lf 130307497681093) (lf 7231979454286396899370) (lf 130307497681093) (lf 130307497681093)) (lf 196619)) (node (node (lf 963870385950048390) (lf 1117009263874179144) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 35738356260913) (lf 7010510420318724866056) (lf 35738356260913) (lf 35738356260913)) (lf 974931) (lf 14362435670)) (node (node (lf 87045020344130017658339344) (lf 1130494775062216712) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 58829040083011) (lf 7969786150348663422988) (lf 58829040083011) (lf 58829040083011)) (lf 3178761) (lf 589848)) (node (node (lf 90068884532267569981440010) (lf 1130522264463933472) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 48934106603593) (lf 828753601907441700) (lf 48934106603593) (lf 48934106603593)) (lf 3342663) (lf 85767947386908)))) (node (node (node (node (lf 1138823) (lf 819749695282135084) (lf 1138823) (lf 1138823)) (node (lf 1062944631225090188) (lf 1130511269750145062) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 52232909840411) (lf 7969849213937586257956) (lf 52232909840411) (lf 52232909840411)) (lf 3514795)) (node (node (lf 94567463469188) (lf 12885426234) (lf 94567463469188) (lf 94567463469188)) (node (lf 105015642742935) (lf 5682272789415183171592) (lf 105015642742935) (lf 105015642742935)) (node (lf 135255904018598) (lf 118759604551750) (lf 135255904018598) (lf 135255904018598)) (lf 100064886734902)) (node (node (lf 85232590957989897410068490) (lf 14227767372) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 13624713411) (lf 855785093397463048) (lf 13624713411) (lf 13624713411)) (lf 2023543) (lf 868363)) (node (node (lf 12013887651) (lf 1130500272888872972) (lf 12013887651) (lf 12013887651)) (node (lf 1728595) (lf 7453250300183650320406) (lf 1728595) (lf 1728595)) (lf 3162395) (lf 868376))) (node (node (node (lf 4630618117) (lf 1035922479140896812) (lf 4630618117) (lf 4630618117)) (node (lf 16040468655) (lf 1130534359763107882) (lf 16040468655) (lf 16040468655)) (node (lf 52232909938767) (lf 7969786164642314584102) (lf 52232909938767) (lf 52232909938767)) (lf 3342703)) (node (node (lf 3288473609) (lf 15435874362) (lf 3288473609) (lf 3288473609)) (node (lf 94905178124558541550665754) (lf 693629114103578632) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 61030076604459) (lf 999906876395864132) (lf 61030076604459) (lf 61030076604459)) (lf 12885426187)) (node (node (lf 14832378013) (lf 8486529211176512684116) (lf 14832378013) (lf 14832378013)) (node (lf 116561454579844) (lf 909801896486158344) (lf 116561454579844) (lf 116561454579844)) (lf 1693419988264583256) (lf 864785690750451736)) (node (node (lf 88859811120685952352403462) (lf 137998776188950) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12544308438262711230532) (lf 828753601236353050) (lf 12544308438262711230532) (lf 12544308438262711230532)) (lf 3195179) (lf 7822239228152575868956))) (node (node (node (lf 1122439) (lf 9150611975841031946284) (lf 1122439) (lf 1122439)) (node (lf 11879702701) (lf 1130514569895690302) (lf 11879702701) (lf 11879702701)) (node (lf 6913040483) (lf 972868784883286054) (lf 6913040483) (lf 6913040483)) (lf 3416479)) (node (node (lf 1237015) (lf 12885639232) (lf 1237015) (lf 1237015)) (node (lf 11732417495893935505438) (lf 828752500516749320) (lf 11732417495893935505438) (lf 11732417495893935505438)) (lf 13503516619794991923246) (lf 125353654517836)) (node (node (lf 12819112095) (lf 136354743648356) (lf 12819112095) (lf 12819112095)) (node (lf 57730333745223) (lf 6272631652368769122316) (lf 57730333745223) (lf 57730333745223)) (lf 2056413) (lf 105558217064472)) (node (node (lf 7046832165) (lf 1130522264061280282) (lf 7046832165) (lf 7046832165)) (node (lf 103367511405016791359471638) (lf 738678306798600224) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3350935) (lf 864776896402423836))) (node (node (node (lf 1269899) (lf 954863182601158710) (lf 1269899) (lf 1269899)) (node (lf 1499191) (lf 1130534362850115672) (lf 1499191) (lf 1499191)) (node (lf 129757741858980) (lf 93465468256298) (lf 129757741858980) (lf 129757741858980)) (lf 85771235721244)) (node (node (lf 48929945346057) (lf 14362001480) (lf 48929945346057) (lf 48929945346057)) (node (lf 1441187619047702560) (lf 8191102041038283653128) (lf 1441187619047702560) (lf 1441187619047702560)) (lf 679987) (lf 136348770959450)) (node (node (lf 10625612834976674545680) (lf 1130507969201946632) (lf 10625612834976674545680) (lf 10625612834976674545680)) (node (lf 99739700883462732043010058) (lf 7231979437793722482700) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 3178765) (lf 622616)) (node (node (lf 95668988559498) (lf 1130494776941264932) (lf 95668988559498) (lf 95668988559498)) (node (lf 48934106505241) (lf 7969741127546529169444) (lf 48934106505241) (lf 48934106505241)) (lf 3260747) (lf 10469605404)))) (node (node (node (node (lf 1204363) (lf 94564040261676) (lf 1204363) (lf 1204363)) (node (lf 3288719399) (lf 1130525563401519142) (lf 3288719399) (lf 3288719399)) (node (lf 104576584816600607743361050) (lf 972867686445547556) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3457381)) (node (node (lf 647199) (lf 589882) (lf 647199) (lf 647199)) (node (lf 9076626847213796245654) (lf 828744803935240200) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 7047274597) (lf 122058139566174) (lf 7047274597) (lf 7047274597)) (lf 12214255627)) (node (node (lf 86871821664394) (lf 737356) (lf 86871821664394) (lf 86871821664394)) (node (lf 15235375299) (lf 101164197412872) (lf 15235375299) (lf 15235375299)) (lf 7986798679) (lf 774704900767711256)) (node (node (lf 6778298403) (lf 1130514566540247052) (lf 6778298403) (lf 6778298403)) (node (lf 14430150867) (lf 855766397270605846) (lf 14430150867) (lf 14430150867)) (lf 3375389) (lf 7084324429206577840156))) (node (node (node (lf 13221568645) (lf 954857684640301100) (lf 13221568645) (lf 13221568645)) (node (lf 12819226791) (lf 1130514568956166192) (lf 12819226791) (lf 12819226791)) (node (lf 14967038111) (lf 101166210400294) (lf 14967038111) (lf 14967038111)) (lf 3252619)) (node (node (lf 5570224147) (lf 954868679756546112) (lf 5570224147) (lf 5570224147)) (node (lf 4094124061) (lf 693629116385280008) (lf 4094124061) (lf 4094124061)) (node (lf 7315742821) (lf 118754235842630) (lf 7315742821) (lf 7315742821)) (lf 9328869448)) (node (node (lf 2214846491) (lf 14227947604) (lf 2214846491) (lf 2214846491)) (node (lf 47834058006599) (lf 1071931485487415304) (lf 47834058006599) (lf 47834058006599)) (lf 16712122552) (lf 1026915279751708696)) (node (node (lf 819750800901554310) (lf 137998776467478) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14295916741) (lf 8191102050933888303130) (lf 14295916741) (lf 14295916741)) (lf 3375405) (lf 100066027552796))) (node (node (node (lf 1677860873) (lf 136350985551916) (lf 1677860873) (lf 1677860873)) (node (lf 1466419) (lf 1130534361105285182) (lf 1466419) (lf 1466419)) (node (lf 15504023779) (lf 1071947978162110502) (lf 15504023779) (lf 15504023779)) (lf 3539325)) (node (node (lf 84022336846697872777953286) (lf 136352327729216) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 106115691372703) (lf 7453223270889304653832) (lf 106115691372703) (lf 106115691372703)) (lf 16040902830) (lf 1026937272333533268)) (node (node (lf 14966579355) (lf 138000521404464) (lf 14966579355) (lf 14966579355)) (node (lf 48933166948361) (lf 828753600296828940) (lf 48933166948361) (lf 48933166948361)) (lf 3195139) (lf 1026926274868150296)) (node (node (lf 1333122667527831560) (lf 1130493677161185312) (lf 1333122667527831560) (lf 1333122667527831560)) (node (lf 135804250415255) (lf 855771897110446112) (lf 135804250415255) (lf 135804250415255)) (lf 3506497) (lf 105563585773596))) (node (node (node (lf 24740957921293) (lf 117659958689846) (lf 24740957921293) (lf 24740957921293)) (node (lf 34638307581975) (lf 5534653800828964536328) (lf 34638307581975) (lf 34638307581975)) (node (lf 1892455) (lf 855780693203468336) (lf 1892455) (lf 1892455)) (lf 1116978478823964700)) (node (node (lf 1261056276323049480) (lf 125351439925320) (lf 1261056276323049480) (lf 1261056276323049480)) (node (lf 106115691323553) (lf 828755799051681800) (lf 106115691323553) (lf 106115691323553)) (lf 2023635) (lf 1138778)) (node (node (lf 12953329821) (lf 1130522262853320712) (lf 12953329821) (lf 12953329821)) (node (lf 13624688778) (lf 6125012669280108625942) (lf 13624688778) (lf 13624688778)) (lf 3293453) (lf 1117009263874179096)) (node (node (lf 24741897609229) (lf 1130507971080994852) (lf 24741897609229) (lf 24741897609229)) (node (lf 66526426865689) (lf 6494019616045590200356) (lf 66526426865689) (lf 66526426865689)) (lf 3490125) (lf 116558702215196))))))
set_option maxRecDepth 524288 in
private def p22521 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x36a6241848714d1369e0fc81fb1a3e28ba6d2c0b7016635dc4b14da39a5e271a6d0c07b06f9367e05c80b712d535960398d65139202842c185850ac215942cc85910226039420b83c9088228ca6cecd1f016e02cc4b88d4f1329366e0ae8d99818634026cbc141028e270a6cac1fb1321364e28384fb02ae34cc14f82ea9b23286c2438a649b1f19442bc4d8d938e121c4e94cd189f2154c668863a99c333844b54d2b88d613e469586188127010c0494d8b8ca216da6c4c17f0611361e2c0864f0aed36161c7839314c915ae2f780a10ad6162a6c1c5850141360605083490b0a35fe31f85ea9afb014c02a8a189af728f46bcc48706220d3a6bbc07506f935d618883d5069d35ce680823b004a07da6a8c3931479346625b8311082e0de23d4cd191a8e347c17287a91aa2289a6b8c59101bd35861ca84491465356e05d80bd1a5e27226a8c2e51a321ea411f805b00e235446ad830905c60b9c13b8297027a05940ae89b11a4e35826adcd5105ca34643d48d47047e055c6ad899884a7094c0504d5b80b607f46ad80ac9adf0f545244d5b80f61a3c25b8a4a9aa30b9468c87a91471349e01d80648f53351c68f823f00b6155c1468d3305d606fc051813d02ca057400980290306062409d837f1a4e35444f289cb132e27ec5128a41147e048c20b81ff0f5135460288d6f1ab635440fd81fd1321356e0288d5b140935be2ab813b132a27e44e489e3145e28cc1008123082e1ea2693c1610146347c69389ac9adb35a40504d6b8c7e16426b4c5910c7e16126b0c97500a2088c05b89e7139a358407980bd0b0e339406f45698ad225d268cc23f1a32062402d85c78382140c27d848e8ad3076c52742538b12094c2b485c69acf01bc03889c89acb27240a389ac9ac701d409a8d109abb193c2c64d199aba08fc02d85071a3206fa6b0c9b1149a01441ca80a09abf08fc02d828d037d35762aa823f00ea35641098013012d1676319859c9ab707540fd8d5100ca25f26a8c22900e20e3c25b885103da16dc2b08583014202e44e1841713e1349e0128d2f005205940b0837f135e26a44d289b9137a07ec25b841710a13466146827494a328044b6835514050b962aa8d271a3201d41728d51047e29441098d59832207da528cd511aa629426abc47f069d3556176816e9aa70bec14682e29aa30b945058d191446072c4c48d4f8072019a694c2ed04ee0b8a172cd191a4e0834522804305ca288c0e78d2885cb016c11f818905ca06fa6a4c135030104c6098811a9a7f073c5224d2980ce262268ccd19014634a268cc9a31a4e351c69c89f5016208d403685570aaa352451b82171a7e34a4053816502c2057453d89c113ba04ec0918d1901e6353a68cc0bd00a2343c68c8d310142089451181bf04ee037c2c785610b3204440f388129a53349c6a382351a51353e4c48d4d808e019a69fcd271a8e08d469f8d299a520b9a69fc9a31a4e351c69c89f5004a34bc4ee81231a9228dc2aa82170312288c1128053005202c468c806d02ca05841bf8a7b138229cc68780bd082e34fa6a5c6510b3135264d18d271a8e34e44fa80b11a3208d403681f9040e07dc5058025005200d469789dd0246022c2bb855d0b2e3524173816502c20dfc53d89c114e602f420b81129a93349c6948d478aaa085410c80790476350a6a2c2191a87062c0fb4d418c9e179a69fc113014234f62cc8d3b8ca2160a69cc157046a0bfc1734d279a4e294268ac0a11a2a16a208dc0770235344e689812300ea268a69bc2e305d608d41844d358a0e13ec02c805b053e3432699c15705fa0b9a698c5810aba16a40b84d2f82ba3402696c0c101d5349e6988d2f054a349c68f8a3704ba34b2698cd271a3e28dc11a8d2c9a5f349c68f8a3705c60bec696ca4503f609cc5054d279a4e34bc52882a51a1a34b41754d2f9a4e0b9c0548d2d847e08d45118a45039e07244c48a0b007a0192695c6610c75349e28284fb02ca058453d89c11a4e29aa694c2fb14a1349e1f583d5109d347e03c8d1e9a4b01ec1bf4d2380720192314c6570c51348614780ea9a3f08ec0f94d1d80ee346e097811a9a3304f409f814113ba270468bc0770192047a68ac64f0b01344e09081231346344602080929a1f0e445354d0d814e02a41754d0b9a0e282a684c05b047e341e0c481be9a0b016c11f81890381340e01f80669a0301dc08f42e5851a2942171c2e501560b8a67fc24309bd33f620385408327064c0ca850e8adb15b43254cfb8216049a678ccf10b9533e60c6802a99ef062c02181ae8b9319842e445378a2214da67ac0dd0511180e32386028c17182c330859e8b2b15b42ca4cf38cc2182a678c6610c81181e330860699df09640564ced847207c2675c40b0a7933a60088027066d339e2f68ce58c66164a671c51308da063e2a9861d0c8e19620c6c18d031e143a1d4c0c7075133862248cd88c23193c3084cdf818203521f4c3e909fe0f8a66ec44f0ab5336e221855a99b325f420b898086f701ec18b837a80cf015c0334cd78aa60bd432a86570bb133560d681a90055334e212854906e2130420dc41b0aa6182c668c6610ca5333e288853508d63336321861b8cae186a665c549084a0dc420f4cc98a22146c1fc85368747144428e853687430e841d1802a998f152c13082c905760ad2299c5110a65) (ReplayFast.packedGroup 6 0x225268ec1531a3934ee00580a11a76157a696c05902aa34b26fec58903d616ee30a85ba9a8727ec51280791a850a3e1478da69bf703041ee4df99bf22772103c18b040d0f7602c816307ba03b26fcc2b3146d37de1188a0c8bdf162c1a685d70bdd082603a820903e5361e6c380a09beb160c0504d3d8566028469e8110826302d405789e10262264a6f9ca25056628ea6f8c0791b8937be09081231b8e2662103c079040e07d26afc24109d127be0c48d5e937727bc4dd4ded856604426f5c04f015e022c0318de99b7215ea6f3c0bd01bd379615981ea9bc7016c6d64de182ba08d41734ddf82a6340400c8cd900ee141c27d8d390546377611980ac9bb701c40f54dd99b8602826ebc23304b93566160824b05f1346e6e780771ab2054c68d4dd58aaa086410b8da5846207da6acc0691ab20a946d245cd8cae17326e8c04f016a05040b780df1ad616b26d2cdcf19b201a428384fb1b360a726accdcf19b201a428384fb1ab20a7414f815d047e0b9a6accdcf00d21e5c66c80770a0e13ec2aa8dd11baa03cc6d28d59135d375666c80770a0e13ec2aa89e51b36356642882a30466356412e8273042d37460ea8dd11ba709cc4ef4dd181e609cc4d44dbf939607546df4dcf9b6637264b38dc913b515fe2dd86150afd37364e28dcb841a09726e4c1d91b7f36fc4e64dc780ea083404945db8c8a176a6e2c191047207da68ac35513a1159e2dd800b0c2a159a38ac233037d10de29a82d38aa6190c32b865480d31c5445c806900ee336442880c3023a3404090812f027a057c3cb8dbd05a6222c27d850501ba10da169c4fb0a0a262c4d389bd12ca01b4058804f05a610de1f5894885a7365444582d312a210dc68a81729b8718cc2c349ef93de269c07c896493df03dc07a896a937726ec4f780f312fd01a638a8d951ade01a44d287971b8636cc4b34dc381e627344e18301139607546dfc273138936f60538d2680d3016403489670f2e0184485456d8ada18126d6c2331a0d36ae0ea89c49b4f0bec1714d9d9b5a283a38acdbd11ba1c5438c8d9d0f2e36ac4e782fd1b4e270c0798d2712cd36ae0618d9b023a36ac09780cf13d2019407989769b3b36745234dbd91160bb41718a471b56035c4e784fb0a0a0ab46de84350f2e03744a4840907c936f603b8a5b02be030c08f46458c8e19126d8c589014136ae4e78cd91365369e6d88da59b362692300c6570c0136766cd89cc9b2f0dfc52b4d9585da35966b288b89adf22546b2c88b05922372699c17f060d345e03b8d169a4305741754d1783ea07cc01280ab1a0104c60a981309a23126c6674d0d9ac60c2266cc15b1a2d214603b885091ab01dc017899b10a3030c099811c8abb272425b89d484a3091c12887a90aba2142128c55d04a2214650981c9039e27f46a68974909f33644b342518486094417382eb0aba0a5c123830909f6141422483eb136229346b7884e84a3157468f8247027a05740b0816502ae359c18482e304ee20bc5248a4d0722092412889b1139a0f5405e8d688abb21442ae828d1b6625bc0ea827313ed157642882471b5a15741218d33140200fc68f8d671a1a0b8c17582ed02ca23544d58a0d1b56287c028821d04a633861c88a1891ab06fc009818900ce23544c381d5141128060b0828f05d515761238dad048605742ae48d583ae076c139896c90b3028c68848519b6615822b2c05902c234822b0c2731b7d157646a82ea807f365c4d2813f134d00b6123802c807b028469d85b6805b0b946d68db500a6088c2b080b90aca214442c8073014216042ae857719c200b401c803d007e351c68f8d5b039226445008381011d356e6de8d9513293386033856491ab0a9417348598aca36b43d484fb0a06126402b82e500ca003c00a8039007a351c6d4885906fe369a428c50509f60e541c98a6702ca110422283e68b6336846c245659b5a073c0e889868ac336b41728db30ac2073c4b545619b6636d411181571a660bf4052823b05c6060413b81210b6215946a3813106fa158442880b712e2259c67084b704a22352428cd671ac915866b389d5137225f405e80b70ac116c61c7839506fa1124537456585fa0b8c13b8d3304760294029822310a20dfc6d280271a5e359c05085850aca16c40e7897112f6061c24381b690a321440e7897c90a3048417e82e304ee34cc11d81571b6a014c11180731b8604c46ad84b710a235960e7896512ce02f42b04851816e259c670824d10a1158602980a11ad2160c0e783c90ac2259c220859919b2044a6adc9ad1ab636746b24dc380e604840ab80530446370405085830ac216dc6e189ad1ab604bc6b24dc380e6088c0c384b7039e07b40fe89629b8302dc05989629b4f369c5024dbf8392073c4b64dbd840207f44fc4dbb8b5a36e631f85729b6f01646964dad9b5a36d602c8db182c20a3c6964dad8f5235cc6d589ab1b6205040a78dad13c135ce035806f00e2271c506815d1ae536ae05b896f00ae36aa6d8c7a91356368c02882e51b5e088c05085810b0a15742b285a90b2236c44f0815705fa0b8c13b8d690792110450f83cd08a228726d8cdb101e625bc6d9c0571a4d36c66d1805101be09dc17182ed02e936be1c98a189b5b112450f4d6980a202846b480e49b5702dc059896f1a46264a6d1c0bb017a368a2e5c6610b95)) (q (ReplayFast.packedGroup 6 0x27e40b28e0113fd355600080ab039e072c6aa4a5182d229426aacdcd139529462ab8001027602ac0e781cb142e28146e58a3e942f028c1be41318aae05a4000813b024203cc05a80d7027a013c4e3806f017a379c2c985910c6618fc2c3859b0222044c0988d77143504c6037813d0a0e13ec20b8a1f02ca0a8c50a8d9505960dcc0504001827a02ac051815d02be054c7058e0914a200040988a15143e27847188a17141a345c0fb81f9004a00a408e837f0242286c0398d5505e6283c70d82090c66264c2be808a9aab03cc718813102de16bc319857d10a2022c4c94001814637c46f588d51c4e000246ac07100da01cc071c995017735dc51740019be22944704815302ba04f402780e31452278c05a80f311aa02842c280bb0c7e00046b848d59be208bc1108a3703c7139451240bb9c12054c6f889e301e602d40ae8a2914a204f405580a3009e16042c2864f0c7e15dc2d4859101be381c05d82ed05e60474512812104ba38d40fc808a81c738240a9815d027a028c02781e301c603cc4f389e91c46089c01780c3014204742c081210c9e15dc04581ff1ba5038e0f18a511c12057409e804f01c6000446a80df044e35b2071c1e31bd62944704815d027a02ac05380a3009e038c08e8025004e02ec1bf80df0b2618cc2c385ed0142089c0e08a5708fe35d452a41e382a6017405a8d9f015e35544f240e382a601740f18e2102ba078c71b812114a2040468d813d009e02842c38e350c66038c2e981fd03ca0b6c51d4e37844e087451d41e382ba04f402781e31aaa38d405082270452139452f4e3594a238240a985870c66386c711c851131d35560808d1b02a602d44c78d771c4627b20f1c1211be2040468d815302ba04f4027807d015e038c0fc81e303fe02842c0864f0b52375c6aa857984e60c12071c0af1bd62944704815d027a013c045857b0af218fc32885910b06038c05083d51c67089c52a4deb9be22944704815302be057409e80ab0146013c52d89f1146602d40798071044e37ac05085810b0a193c31f85770b52164470380df05da0bcc05d80011482047412e812110a207e404589a09bd737c40af8a3300e238240a989f101e6028c7198a6f06fe299c0138317072604745308a7b024200cc1aa8d77134213946f581fd148138ce1c58a6694a329440af82771c16287c7128a0703b229e2528ce091c16054c0ae813d0156028c0278a51026228544f080f319c238c450b8a0d1a2e07dc0fc80250052062c08e837f13ee048450d80731c6619442bc808b132608240ea8a0e9c67160c2d580a1059e05ba50bce0b19c2057450a81310202346c09e804f00e2089c05085850c7e17ac50b8a1b096e288c51081db09ca283a718c02f10a2264a716c04f00660d840314a179c16338470480a3009e0dfc50c830b062e0f541a38355142d29460518a511c4f0e341c88d0786fa2992528c15d1a0e29440ec8a5c94a3341c6f88a511c4d38ae1178a3694a3341c52885eb0c7e16140808d1b02a604f4027805d00e2089c05080b51b3e27947158e23896e13944fa4d0794a217ac31f858504ee054c0ae813d009e389471789ff13be01c411380b50141294613b8e090156029c7118e2d1a0e028c027805d140a0dfc501830b062e0f5452883469c5f37c471289f89c5b388c7154d578156029c0518a5706fe2954014830b07aa355c0e34e2b84ee02ac05380a3037e00a41bf81d914e138a61ea88aa9c4f076451a4e258156029c6834e2384ee388c7044d0b84ee02ac0538d0a9c4702ac053804f037e07140c4847f1aea384e50181d914d128260ea81db1411382666c8e0904ee26fc70981db135d387e05580a70146013c1bf89b700520c2c18b81c7136a11fc708c3550691383623f81c09c1333640af89bd1c1205744d98e0b135637c44d6822702a6269c05a813d009e01c405085870c66174c70689af05e60b62706ccd902be26f4704815d1366382c4d58df1135a089c0a989a7016a04f402780710142162430a86350156029c70889a90312070423f84db1c19384666c8e109c27336470589ab014e36b44d48e1183b226fa705c1011a36054c0af815d19b204f405580a3009e141c27d81b10546384470989a7136626f405a822b1c12387c70588510142262c2c0802f0c9e15dc0e589a9040e26b4061811d0242022c0f288689c3f336470981cf135d384e0a9805d1c26387c710c0b51b3e279270fce131c22040468d815302be04f4055804f039e072c4f28d431c0618cc70d4e1d872a343a709c0ab02a6072c0e98e131c22040468d815f027a013c70c8e030c66054c4f98e1b8b5e164c09e80a3009e03cc06f80bb023a04840b84e199412081c51a4e178c66174a70ac9e3040e277a709c0b513e5381e09e80a3009e03cc06f816f0176381a708c15d1c2209fc0e98a5c9c23057466c8e11039e3812708ccd902be26f4704815d136608ac0a989a7016a040468d813d0156028c0278e0b01421604327857710a2262c01780c3023a048404581f906fa345c4dc8e0f935a12dc706c4e51381382e038806d135a08244c54e09872226da703c1210239381651d827f135d355609e80ab0aaa085c4ef8d5504b9380e112818700e2161c2d980a1036e11fc26984df1a1e29ea690c2351a41380605e814700e20acc13f81111bce35ac2cd4dff9b2a) (q (ReplayFast.packedGroup 6 0xa064fc809302aa058409e804f072a2714183828114a201bc05085850c7e17ac4fe8d4313c2285450d8d73141d363617988d69a8702ac0e781cb1a8535ce179841711ad338620b8a3e94a300045284281938a00041408a51938e073c4e549c5872a27e4000813d0146013c5288d1b138e27146b3855d01420dfc2c28d8d13a60c2c18b863f13a217ac70849c58002081c0e589c494a3024c0aa828114a227840e58e1494a30e544fc813d009e01bc05085850c7e17ac14089fd0b02193c2bb809302aa000405580a319c235cc6d18417145e07cc10481f914a2267a6d1c09302aa28b400080ab0aae0824103813b1016048c0e589909ae7155c50d8a0d082e082409d89930246202a670c39513f204f4027806f0142161431f85eb050227f42c386330c26140c27d849919c2286c698c417087133861ca813d009e01bc05085810c9e15dc05580a3090e289c0f98209040e07e40e58a511321289e5178417129d27f605580a3009e0dfc014830b062e07dc5158a0d13fa28b2140c39513f204f4027806f0142161c31985d3012605540b080a306fa0a024fec4871c210a0609e88690502273452b42818a8a0acc16b88af05b622e41788417082a104425a84b11436258413cc28104f23342434c86913d127e6049815502c2266400080ab016a02dc05789c313d227c44fa89e5131e08246bb89e310d327b415984b7082e22b2049c09310d1275e05b84e5135d273620b84b712a12666049816310d326ac0e989be82f70e4c4f5413182b205944f4409382f6024c09880d70156072c0e98a5d1b26374c4f3463d8cae18f427c417b812604c406b850709f60b1c151817b10d2074c53c486982b2074c4f945d193b205644e1417b84fe0b1c06b8001086a059c0bd80010ba20f3422889d68ba310d406b84fb0a0a17420bdc2c701ae000421a8167110a21a4085817b0f7d17461f5887e812704c406b80010156028c28384fb0a0a271c4f08d9302b20a8c50a8a1f01260cfc20b8a1b06fe28641f5802907aa07dc50682b311550cfe44282c9115d024e09889e102b2287c67080ab01ae364c50a8001138e01bc09e80a3009e024c50681f703e600a40fc837f1436105c46b825b141e02dc1108252812704c44f080ab01ae364c50a8001138e0acc44b80ab01ae04c44f08d93142a089c0ac8a1f19c205e40498a0f0602284a049c001138e01bc09e80a3009e02dc12981f903fa07ec4c9809313ed06de1f588aa826304c419f81b70ba2266413b8da7142526662e88131067e06dc0b28a1f19c2368c6b98001138e03cc05a813d0156013c6f38dd10b26048c31989930b0e08240508a0d0452139451145d1867e04c40db85b3941e166e0ed8a208b1b0f0c19b41b7836e073c2bec1d3148506de0db827702ca369c526857d039627f22bec001139a01bc07980b5027a028c02782071bde289c698822501420e341be8a4a836f00040e7857d1396273417d81b68afb04f40e780f3016a013c03780bd1bce37442c98121024618cc0db85870b66072c2cd82fb1332371c4fe433f826203cc000833f0afa273c05e8dd1024216322bec13d067e15f409880f302d202ac051804f0456072c0e98dcd03e637ac05e8de71ba2164409081230c7e06dc2e8830705aa0acc4ca8dc713f137ae00089da9b9b15f419f8169036e096c183457d867e000409880f3027a02ac02789c7142a02f46f3857d1ba216444c981210c7e174442c8dcd141a089c6b6c2b305a90cfe000813101e602ac19f89c7142a15f44c98deb024221646e68a0d0566380c6b6874a9c07284c2aa827304253736104820b1b9937ae2be89930002271c07980b5027a02ac0518573056628340fb82090316373650781d513ed15f600089c700de04c407980b5027a02ac051812302de15cc2d782b30c6628342be81f303f200bc0454d6d84b621622b9c0bd00de35c4088433f82d2000407980b5027a02ac027855704fe273c03780bd1ada048409d8deb02de010418385ad0b5e082431f8633145215cc2c88587044a03840508dcd00c60cfc52a4dcd814600c44ff820d012d35b613f858c82630bb4098827705c635b413f8deb0b1b00044e780bd02d2035c0b380f3016a04f40278dcd01c2163432785a902e2028c091899b1c03010404a4deb800209dc171827f139e02f40b480d702ce03cc05a813d009e04840b885ad0c7e16440708dcd888a29641e78a549ae3166432885ab02e135b6176813104ee0b8c0798a1504930b243a9413185da03cc05a8001027a013c09881b7138e01bc6f3858d0b26193c31985770b0e35b4050824913ee076451042498002271c03782ed016a02ac1248a0f1b8e09744c981f914a300bc5284d6d8156140c27d8daf1446355624a84de836f00040db81d313b506de09e81cf01e602d4027806f1bce164c31985870b6606dc0e5859a836f06dc0e581d31c312946091808a8b7328dc1038a0a836f013c079813d1bce164c31985b90b66161c03780b50156061c11280a1036e11fc12e84df03f207b40f58e0309a60acc0b28a5e8b3704f40558d43030e089405081b71aa211fc26f8a4482630bb40b480010aae04ec0988d5500de155c0b480010276013c079813d1aaa379c0e581cf0b2218fc2cd80bd024202ac52881130222105c6b68d43148207840b28df29adb02ac1048dcb140e) (ReplayFast.packedGroup 6 0x7e42af85b71a85285e6d682730539274653189cd0126000405580a7014635841bf8a69062e27422e3c04f01e603822b9c001012637c46b38a63027a013c4e68cd10142161c31986130b0a18fc2c885810c9e16a450b8d610b8e28bc68589e31a2a36ac2b98d31146536ae05181211c01171e4e68a171ac200040498df11ace298c09e804f19a202842c186510b6e0acc2e381eb03f236aa2e3c9cd012602ac05381830b8d36ae4e68a171ac20acc00080931be2359c531813d009e334405085870c66174c0db80ab014e140c27d848f038a097413b82ed05a9365e176825c9b0b141421a84fb07d622bc455841707aa26e26b0c0931be200046abcd1b0aba27722b9c001012637c44e4813d009e15ca68ac0931be2278c00089c9027a013c2ab89950276048c6878a330ae7058c4d680f31bce15cc164816e9a1f105c4054d0b827a05540ac89ad14660f54683c417087933461138e2a94d3161431f85eb061600a402783551c1a0d22531c9cd012637c4000813d07260e444fc89dd146e0b9453d8d7714be05640b189a3056627d44e0812313e703cc2b949cd89ca06da4e1c13114b6055c4f849af9aa62932129cd53136106de0498001027a02ac02781b71396094c51d815702c205943d489e5135e290426f80f3017a11fc5218a3d06b60e441ea80e119ce0d32129c1b70146094c51e838b06fa28fa129c1b704a628f22e8c4b711710dd611382b3000e002408b837503dd094e00080931be2359c0db8a25044e04f402780a10b0e18cc2e985850c7e164400081b71396024c6f88a25056604f405580a70146013c2aa825313ca17445208163135e03cc05e80df0ae609dc0908123132e389410988588ba337c45128227056622bc16d841704ee28fc1bf8283805206fa129c4fb0a0a05540ac89af07d638a452041b78002024c6f88d67027a02ac051804f036e137c23f82830442094c0aa81590ba202842c2863f0bd617bc0ed8a79137e35d41ea8a71069e0c2c1bf45ef83b629a22e8c0a30ba2299c1c68d068ba3028c1c8838b06fa29ba129c25303b627ca141c1b7012602ac26f847f04a600046f88d67027a013c098828313c627a44f989eb13e208740b0835b0722269c05083d50bdd0a0e1298131036e024c05584df08fe00046f88d67027a013c0aa81571366271452e8a5514b60d6c1ea83910ad60d320dbc2530002024c6f88d67009e1ea44e289cd036e024c6f887a9138a094c2e882831385273e1598896938700040498df11ace1ea44e2813d009e02842c386330ba606dc16c827705ae270c0ea8e2e9387000404982b31c4a36aa2e8c001012637c46b3813d009e27d46fc815914f6343c05085870c66174c16a81d51a1506de0498df10f52271412980011ace04f4051804f139e06dc4ee89f51bf205540ac89c114f602f468780a10b061614328863f0b3217ac08b841714e60dfc535830b062e0f541a3835514c506de02780010126094c3d48df1138a273c1778d67027a028c6c28d61096212dc25a82830142161431f85eb036e270c2e889d502aa0dfc4d289d306160c5c1ea8d15068d0a0e0bd83951aad06de15988af04a600040498df11ace04f402784fb0a8a141405085830b0a161c328863f0c6616642f585d305b609dc6cb8cd102aa056414180bd0222109c13d839d036d33466f885551c4a277c10981fb10490a0e0498e1f137109ee141827b19a1365e051837d12c135866b3813d09f614144f189c91ac205540ac80a1135a28cc2c280bd0c7e164451683d507d6039416488aa9b0b359c09e8dcf1b2a09dc6c289e31ac205540ac89ad146602f46b483d51459361615988b89aaf0e4c0ac8a66939f37c46b389cd826227a44e78a5f1452296c0aa89b3017a2734140c13d050202842c2863f0bd6355c13b8a5507aa35a26a1c0931be228a40008d670146013c0188185001607b418584b71b2d27f60798de693f33614535838b14e51d2e52d8163136516ce09182f30fbd094e4fe816904a6350c0fd89f90e9605942d94d738b0202824fcc0931ae6058c50389f914991d2e0b4830704a6350c00081db0496276c52e82b30e95368e6bb8a569ae703cc4d482731361350e0498a619be22982129c0931be2094c530c1db1469094e2aa80931be2298410a8d7702d200046b3813d009e08742d9816514a2350c17989d313aa0e2c1294d43843a15540498df114c208546bb81690002359c09e804f060e294417982b304a6224c44a83731a27076c5384a61812605a46f8800104a20c1c52881db13b6282451a4a5183b62972504c2f30566206a4fec43502d216ca4fcc2931c49271671b8221145116ce049800100ba28242b48e2505260a340b34093938a16cc272809293b302dc27289e4938b024c0e781d309ca290a140c39114a9024e0498161050226664cc822d045e28524ccca230456297a140c9f9012605540b089990156028c1408a2313ea297c53d89c5146e07dc0c581cb1415271600089dd00de04f40278d0f0142160c32885b70b32028c159818703d607e46898115082e0df4539428193f2024c0b0899900020a0450f8a5b13b2271451982b313fa0e4c53349fd938a28cc0c3800113b201bc09e80a3009e02842c185850ca218fc2db85eb03de12dc537837f14ce0c2c18b84871c2229824e2c0ab014607dc0c581cb140d)))) (q (q (ReplayFast.packedGroup 6 0x17e0bc841714e61d2c51782b30d56086c70e814b00de013c13c80a100be1d4a13cc4171436061c15988b9096a12c44b08411082a052c03785450b06161c32886330b6e174c0f582db05ae0b0413c474b8d56105c1188a3f014a371442c44db8142162430a863509b51aae0bc841714e6104420a8e1d029601bc000804f131a28bc11486ab14ae0bac13b874b0142160c2c285870ca218fc31985b70b22174c4d8899a8e9702d405b874b13d91aae51782b30d5a1aac05649b193621ea24d9ca730a0613ec4d9498d882e26324d9c4991b2222da4d8c2971a720a0c4fe89ec9337000450d89b114ae266c17349b19436061c1148961029601bc2a282b303d607bc16b82db09860b0425a8278931b01e44c6499b839e292c17d8a3e931b37140fb8a1b0316072c502417982f2139452081db14f1250617d8a4c915b2894454c1cf141921a651f8859839e286a3a5cd39147d05be272816e8b2701e42b9c1f70036094a2b3c1fd1411094e03c80ac83c7361c04541799b4205e20dbc01d015905e6272841702df344c51f416783f6094209ec079047a02b2087c50309f6090c17584df052e125205dc079047a07dc014837e813b08840f140938a0613ec03c8dc5047a3552000c001021e02dc0578093139626346bb84e51ac1024e05d88af027a055c04e874b012602742b9413189ca28f205dc09d1b42299404e813d02b2105c533409d827a05640ab8155021e02bc0498df102de027405d85c70a0a13ec1f58a5b1366297c4cd83d51aee04c44a040bb8a0a13ec1f589fe813b141409e815909f605541f58157021e02bc05b80931be202ec0db8253056605e40b38417013a29020bcce291aee26820b3cd8514dd02760498df1021e02bc09e81590176055c12982b302aa06dc05e816f013a00046b380ab0622105c53d89a1096e059c5038dc702f2372a129ca5b1336105c6d141b7850635dc4c540bb9466265420b80ba82df141409e815909f605541f58157021e02dc0498df113ae05bc2728df314820f54454416f821e02dc09e8159015e13944cb8a411aee338209ec10f016e02d404989e5027a354c4f3413d821e02d4057898f1aee27b40498df113c604f44fa84b713d205bc15988ad06da22820b7c10f016a02bc4c78d7713da024c6f889e3027a27d425b80b713ca02740008d67014e141c27d89e910d20acc4f88163134e02f40b38a1713bd059e0278031030a159c0f7413d821e02d44ec410f8002043c4e9810f036e00040498df11ace04f4027816f02ce05540ab81590b26094c05085830ca216644db8a2d14aa02f415981168e970acc52a45c7856622ba2c5c58b014105be08781b70002024c6f88d67027a02ac05380a3009e059c0ab815914aa164c12980a10b0e18cc2e9816e8ac70acc2e84283937a105c4dc416f9be228b41598a67082e299416d837f04ee0a0a0b3c16702de058c0b2810f0002024c6f88d67027a27ac4db856301e635c22c9ce330ae737c45164563936e28b452a80bd1bd90a0631f856282df048408781b713d6048c4ce8dc71c25059e0b781b7012600040b38d53021e29220b7c093036e043c1298df1145a00046b3813d009e058452a82b3044e02840b785830ca216642db8111000a07ac0fc8001012637c46b3813d009e02842c386330ba606dc0558d9705ad094e2728e1d14cd05be0498df1021e28b40b08a55044e00046b3813d009e02842c386330ba6295411382b305ae27ac0b58752821f00040498df11ace04f402789cd14c6043c4ee89c913a208a40504131896e295a087c253021e22bc129810f1a2a15cc09e828102de059409889f3136505be1298d1514c6273400080931be2359c09e804f02ce0b940b780a10452164c05e89ac82df0a04129816e8503094c68a8a63139a042442c81650b2626c2129cd150ae627340498df109f614140b4815702b2270c5148a5f1a1626cc1f583d514ae12dc20b8940821f0a0468a857314c6273400080931be2359c09e804f021e094c05085c709f614141f5816719a20b92129cd150ae606dc00080931be2359c09e85830ca2166408980bd04a626ca087c2811a2a15cc53189cd0002024c6f88d67027a013c087874b0142164c2e3c165145208a452f4593812637c4000813d0146013c0b382e50452278c4d68a3307aa105c2e38a2f0b260dfc319830b062e17b41a3835514551d2e2b9813d0b02193c2d4816f086a0594098874b01e605c20b7c5850c7e16442c0864f0b5234540db8093000204f402781671aa6279c4da80f302de34a46f349b59a2a298c04980ab014e028c4de841713720dfc5348317136934562b98a63139a00040498df11ace04f402780d702c21d2c5148a5f045202842c186510bea342c68c8a569a1700040498df11ace298c09e804f0ae6273452f8a290452028405580a701460dfc534831714a50a062b989cd0002024c6f88d67009e13ec282810b020e342c0b4815502ae05644e189b307d628a452f83d50452250425b82809a1721640b289cd10b20b940b080931be213ec28283eb1362334611489ff935a28cc1ea8942936321640b081b70126354c53180011be2359c09e804f0142161431f859113ce26c42e383d514992166090857314c627340db8001012637c46b3813d009e28a452f89e90452048c050899b0b06371c42c865113fe) (ReplayFast.packedGroup 6 0xb9424c84870de602b204ec09d0006139452a82d700be28520b7c27f110902760018001013a22bc37d86ff015a0acc6fb409d89ca0272082c1231a1d027600180010a0613ec24c81050012000c2e3809c80bf140c27d805e821f17a4084c6510be9041645786fb056628b41188252816f2834104899280bf1264004c487129d000e000805f0012000c05a80b7015e05e40b781ef046a0b9c03a82fb0835000e001805f00021104082844509f614141f38db514910416001800914a9000e02f800108820f24004806f009e0414084810f05ae1ea41c98a3b05b605e41118359027e03e405085810b0a193c31f856f0bd6018c0018346821f017c0008441001213ec282844507ce043c5288a3a82130414004805f00de013c10d82d7072604241b485eb0c7e1614050813f02de11240e789e08437086c114838b00120444052824306fa295a10dc50309f6086c6aa422980be002428184fb04520d6416d82431aa90b6e2228a588453041402f800108820f24037804f045202842c2863f0bd60d1c18583111a4a21a2114c00900be04fc088824302f311244f441118a0613ec6aa410580be0004220800900de013c27d8505020a1044119844909ca0b5c4fc817904520d3405082db0222295a1a6c101027e00fc4f48297852e0baa16dc3110466016c1e48001009e161431f85eb069e11fc0e0802105b505e66f8844109f614145148111888a0bac14b83e6820b002402f806f0002013c01882d7072612c408485eb0c7e1614050813f020a11244f689e9046a06da082c00900620b5c1c9806f000212c4027805f021217ac31f858501420414086813f0bce193c2bb81010aae0d9c0bc811100fa00bc04683710f9e112409d41098726000422083c9009e0db418583111a4a3644084834c8963086c114822d13320b9c50682fb00f2106e69a80ac86db0e4c00084410792013c1a3834f06b2121c1b64369844608b4507400980be002405a8369089227aa20ac27f06eb12dc433436980be002405a80af03de01d405b816f02220acc00082db1aee05e216dc05b1bb907be224898e82f3140c27d8031093211244f689f513c212dc25a416f88922792088c44913c608244c740318a0613ec16d40099b4200240888a6500620024159836906e62282098c2f3112904461c5816f13f1002601880090222158c5324111801229ac08885ef147904461238130812709fc34b40098062089c0378149009e02842c2863f0bd6160c32882b300be10d400085450126158c4b0844107920424004834682130d642228a6c801316dc2cc806f000e0024189811103de07ac21382c50962106a049c179082a00c4113806f0292013c05085850c7e17ac2c186510b6e166402f800106ea024c1208109088105e60bc88690062089c0378149009e02842c2863f0bd6160c32885b70b32017c000837508820f241a3835b06b2111453a417982f208cc049841582de29ca049c031044e01bc0a4804f0142161431f85eb0b0619442db859900be0dd404941798a0613ec0bc8a7305b708dc6aa41798062089c0378149009e02842c2863f0bd6160c32885b70b32017c00083750126110411b810987920d1c222835914ed024e000804f08820f241a3834f06b211fc26f844514ed00c66d0805f012627e40bc822f0292017c037804f0142161431f85eb006237c45178a2d1be20c44000804f08820f241a38359082900c60bc822f0292017c355803105b608bc0a4886900de013c05085850c7e17ac0008311021211041e4834706b20db62228a1c82130c4402780a10b0a18fc2f580010b7100c603c806f009e02841188207041207cc0fb81f90306042453285830ca2157c2c0864f0aee01bc0278a03133a00c41b6410980de013c05085830ca2157c2c0864f0aee216401881cb1436264c188810890b3160c328855f0b02193c2bb806f009e28144c88311005e0426084808a8d5708bc0378149009e02842c2863f0bd628bc5068a2d0002013c18885b9890e0d3c1e4844082f3017c0498a3700f237145118d3f013b28dc03c8dc51446072c2dc4093829201bc02781791be228b404986ab0bd618fc2c2809d014105e600084e50b2622b2049c179012628b20bcc38b02f11d4e110822b141d164e11e85928d57000422083c9009e05e4188834f068e11fc1ac84df047a10562228a3082f3024c517405f9b4205e402f8a7b14de105405a80b7015e27c452089a11a72296c10486aa8e97120445a44b5890e22d2104c231041110560bc805f14de105452d84b5143e26bc3d444b580be12d4000823512820b9a20ac17900be29ec20a8df10d57158c519441582f2017c53d838f00de0524027822f0142160c32885b7143e105451984b70566061c0f7441580be287c0bc8a7b071e01bc0a4804f045e028420a84b5839e290220ac0790b0619442af85810c9e15dc02f806f009e08c410481f303ee26840fc8183005e0db613c808b06da0426084800a882308cc0db437f9432120451042ef9b3a284a16dca19039e28f20dbc07b036e0dfa16bc2e514bd09e6017808e80bf368420b86ab00be295c11f823510d1017e20b874b145e1aac10d80a902f229cc4b08411082a38740a5806f0002013c2a282b3117212c425a805f046628fc05b80a10b0e18cc2e9861305b60b5c13b82ef04f60a0c07883c90875)) (q (ReplayFast.packedGroup 6 0x5ee3a9814900de155c09d84410792060c4f089f502f6263c02980b30142161431f85eb1af227aa0c1c14900de0bcc05c82ef1326048c33a818285df052403780530306048c4d1838f014216144ce863f0622121c2f5834e80bf002c183805f1a9e00044b5884f1b19017e12280a90aae04ec693800112d6017c4c04223860e1d4c50789e5013a291402981eb1482088c029814900de265c05880a10b0a18fc2f58441079235ea122c0790aaa35140f941eb8ea60524037841711ae1e3c0b68131887202846e18612807b002c1838111048a07ac0988057007a01d4056403d8016044418381eb0aae155410a813b06fe0bbc00583070ea600f21bfc9e30b66265219fc1230fbd04c6000898912e225ac25b82b3026107ae0018df3117104460f5823d02210bbe4f08567132507ae005800103d60a064be8a2f0566353c5178a3f0aaa08544cf81fd104907be51782b3147e0c1c4f682f3112d07ae00581eb08920a0417281051a9e1124000841b13010416159800b0ea605240378555042a07bc08281fd0166207c3428823082e0dcc50f80a1030e37f20f7c001109e07bc4b142e585661124000855512e6290420b8d4d042627ec40f81ff1ac6265a140c0011b6625c20f5c00b060e07ac5068a0f13c208a6159828083d7002c1838753007a07ac15982291a9e00044b5828185e6225417288928453002c3a98307007a088e0008d4f12e507ae0008d4f12e100f6029814900de155c2aa8215027608a415981870502088c177898f03fa02cc41181eb06e600f2177c2b304460bcc44a82e586e22242140c0011b6625ca114c14900de28944ca89e3024602cc179818382e61f6c3eb85af06e637620b7c58701410566005830702b2353c2ab8555042a04ec0b782b30306088c20b89f10ace2682111c893103e0bcc0fe898e830727944cb8a410246105c3e4416f944a26544f18a3302460bcc20b87d682b300044b8897312d6213c1598222820b155410a89971342105c40f8d4d1ab5002e0058dce816f00044b78965109e05ba02fc10512c500c6000884f0b8e25c2005c05f001600046de8976801713ec02f80310a061264283800b143629cc6c882ef006229cc6c884fb0a0612642ab81551366253c159810b145e203c104813a8017017c01884fb0a0612646be806f0156028c2ab850704520a8c17281590abe0cfc0f08207041207cc0fb813b03f2060c1bf84b5143226ac4f080b713ee0c4405e8123006a02c40058281011512d613f89a9039a26fa1bfc4b506fe36a425ac8651106042c3de433f89f6140c24c833f096a28645068a21056612dc3a5455f89f6140c24c855714462704535827f14fa121443288831bf2042c104813b0f790b9602f80310156029c05182e50012089408681f685df0a8c17744b584fe12d415989ac867f0cfc1bac2b306e908a602f80310156028c0b1800905ca089411481f680bf017c16bc079046215ca004c4fb0a061264000896f131225ec427800885030a042bd4229803604360098064811f361c047405f8a0613ec02f80311b9e052452b8a1514520b5c25b849914aa08a4243810d1169017e000805f082b36cc4bb405f89f6139428184990abe373c283805f05460acc20a8a1b137229cc6c8827f10c910562af84e51b9e0acc28384fb00be0a8c6d98414896b09fc4db89c1069a12d220ac00112de259420a89888abf139428384fb00be0a8c5148a0d135a09fc19fc50309f628b424c833f1111157615986ac80bf017c2728dcf088e12c602c8d2685cb0acc2e882e514f5111e000850309f625bc4bb897d13120acc25b8499096a25ea20dc4170002171c4bb42e5882e171a02fc4e500be11244e482259466140c27d8a2d09320cfc513405f945e139451b838f141a014c0008971139201641128d6713c6017c05080b11a46265202fca37071e283402985850c7e17ac02f8441145a0f24188833f069d017e51b8a0d1466105c02f8a2c844b0b94113822514290b961728a288823378469082fb053d0df61c58a54869b0d344e04003947e289425b8a44800300046cc800286d3111c1f3400386d2000c6df436d9c6e2714512436989ca00041b68df1046636641b4436d86da00046cc800313a50db66d084e50002366427d85030932000c00089dd138e0db4243807904621c34056436d8006355a1b4c0031a3600044ee81b70ab90d3625b89ac85df0bbc4dc433f946e121c50642ef84fe2222172c22b14190b6e6a0856e8453285416b850309f6126452a84871299088e179889283df07f440f4179867e235a04ecd511489000e04e81ef000605e43d4822882f3000c0f7800100ba090c1758179051a15a20bcc1ef0446166a001c2db03de05e45308a510482016c001800105661a8c056417982f20b6e04e82528447073c0f7417983de088c0bc81cf1429088e0f78223115107be04e81ef05b61ea42be8a0e85b707bc04e80010486137c175850309f612541468a3883df02740f782538aaa13a20f7c09d000600040f74229839e0bba111c0010b2507be2c98df3115d02760018001013a016c11981ee84370284084858283df1bfc05641798006171a04ec09d046a000417382fb1a6a000c0bc81b709ca02b450d82e500f21bd425b8a0c82f3027411a800105ce0bec524809d046a000417382fb1a6a000c28184fb0062) (q (ReplayFast.packedGroup 6 0x70a0e0c05b0381071602d81c483ef01e40fb41f180f207c20f9c07903e507d603c81f481d70164075409580ea025204cc075013103be02c80ee81db0164076411980ee046208ec077023900261b3800883df01e46d241eb8a4a14f20c1c001130105e6000897e82b300044be4153800225ea098c00112f1047e0008972822300044b8410d800225ba082c00112d903c6000896a81bf00044b240b78002258a050c00112ed0276000898680cb090c056405f81f205c2029c6390b8500fe1398bf4806318542ea40098006141c27d800919b21042004c0310006002469a8d268073175c2fd4031811e00260018d39046a01cc17d828f05ce00fc05180a702ca00240298003046a0bec17380a70062348c001823505f600e412e40318062000c11a82fb05ce059469c800112de213c02f80011b9625b40e6898680bf00044b58dcf0aae04ec4b18123100d00c60048003046a0bec1738165014e028c69c828f007e01cc0188053840e082468f8da503f2004c032800112ce25ac427896d12c602f401a81230162022c08985770c9e165a018c003046a0bec173803104ba029c69180398aaa353410b4031800200c2004c003046a0bec1738165051e269414180091c1e2542004c003051e08d417d82e702ca2694141895b1a72269c12382c70aae1514104813b1316048c3eb87c90fde0aec1c2838319ad000e00180090072023a005c06d0166080401a808a8013000c68e80030002014c004800b1be20c1c0018039000225cc4b582f3000225c44b9855510a2258c10a81fd105d014e01c89768017000c004800b0073030c6de8d00801700044b7856112e50026004805b000601dc0058153023e00946ef871480170024005800900b6000c66c81010a0e13ec01c829d00a500e6004805b0006040401c805380d21c540098065001237c40294039801200e413b80091be2000c66c800112fa25ac4b2897100e6050c028822709ca26241c784b7054a375c46e81f909b218c431a86370c7e18542eb85910b1216f405081ed02da001406f4009800601dc0048153023e00946d280030012336428384fb054601dc0a9811f00220064080805f00d1023e000897480bf0194029c00112fa00c64b884b709ca2622004c00900021052004c00319b2141c27d82a31b6604040348cd9000225bc4be896b12ca014c1158073028609fc2728989071e12dc4b88d17040e08240fc896d12c602c401a808f06e22212001cdcf0012000c005c001007225da004c0090072000a004c009000637c422480308013000c6f88d670012002c52b8253147627a405c813f000225dc6f8836d04820df452a8055062202842c2863f0bd6137c23f8a5d06920d4c6818a528017002418380031be2002c51f89ed145e0bcc4e7403d831206ba005c00300120c1c005803980b6349a005cdf1000225c44b9822912d50026001805b0002140c27d823309ca002c004897680171394001823300b6000428184fb001600244be400b89ca000c119805b0a0613ec0048df1000226242b189708013123c08681c08007000c4e3800b139607444ed40038006002c50a8a3b03a22972001c0030892002c000800912fa00e400082808013002400181110016000405b803d00be02744c0803980ae01e46a6803900c902761c787530292141c27d841702f21bec15181551a4e01bc6a486f91b8204c201ec09d007902de0008989020a2912004c00b000200244be8a1b147e35340e48a048013002c17681110002017c0ac800912de287c02b84170df2348c05b400982b20bb402980b71a9e002205bc38f013a01e43a9814900de155412280a9015602dc6a68219021a07d205bc001109e26046e080a10b0e18cc2e9861305b210f413b83c901e202da0acc09d00022624082cd4d0305027603c800112e6353404e8039802600e46ea81f4813b0004033897280bf017c08882251a9e111a02fc00b000600f40888105044900f61728a248007044400587530a0e13ec183803d0006286c51f89ed00a60bcc05c822314de058c15181591371000e01e80ab0146002c183811100be10d40b1800303e60914105809d13c227940e489de813b141c27d82a302f2104c20c8545013a0bcc6b78183096612bc0f5895d135621bc13d82af112d07ae0e4886f04fe26a20c1ca230392282a04ec50709f60a8c0bc8419141e257c702886f05e2365466988748007141c27d82a3060e1d4c001809d13c2278c4fa89a704fe0dd204ec179029201bc17980b91ade0dcc1a680510142161c31985d3013a12dc506815984fe21ba04ec149144628dc13f8d6c8007000c6f98dfe80bf002c183811102b2017c50789e5013a290402981ea807b002c18381110ea605240378001007a25f450d8a3f14e627b402982f3017207bc03c82ef030616bc31985870b620282177c9ed0aae267c09d833e844727b40a4806f1c3a028446b88970b02042c327817b8b5205ca01ec00b060e044401e822300be05ec17780011a9e25aa177c0790ea60524037800105e602e41778a2312de36bc0c185af0c66161c6be80a085df02e41798079029201bc02982ef071e02842c0864f0b52060c0a4806f0172014c1c780a10b0a18fc2f5800108820f246bc897a85df014c05c82f300f2052403780011312060c2d786330b0e02841c58a6a830700e40b981210129) (ReplayFast.packedGroup 6 0x19d60da8c468ce30dbc32c46638a4a14fa32fcc6d16ea07f463e46598d5a1a54330868301061bfc08586ab00f201dc5e24657834211b232ac0a50c9f00840df454188121502323c4cb0ab5020e041836f0d2918ce21684270da5104e03a8079099e193a1b7c07500f2096c329436b899a156a041c0830d590bc61c784da84ff0bc46d840838c7e1984041827304fe029401081bf03f201e45f5836b17fe0744603436b80ee01e45d580a5004206fc17d86330cbd09fe0528021037e07e403c836b0b3609fc57481d9185d09fe052807500f2072c32b8a9b150a0bec3198b01158a09fc091867086d701e403b8bb3039a2f1a043c4a90e11020e04182ab0e3a19840f2808686032de40ff8c18810f108415e854b0a2219f432386d90992022415784130255020e0fc8685001e020c180806706d60dbc36a80870ca90dbe0528021037e01e403b8bb31786073c558436b801e019c18080a5004206fc03c836b04e60dbc32b8ae903aa308a32bc1cb03922bf21b7c0a5004206fc03c867486d70bf418081f900ea0acc0d980870d8106ce0ff81fb16d1021e2ad800f0042132c0d740838c7e198434282730df2196437980a5004206fc03d807500d601e42ad84cb0c8e195c0d08bff0d2e300c5ab8beb17aa2e3410f86710cc619dc1b5836f0106021c0a080bd036634ea37cc6590de6029401081bf00f20bec2ad84cb0cae068432fc65f0d2e19c232bc0a5004206fc32b869a8de7079432346598de607940fc8075001e008403b855b09961b6433e81af0cb21c0a379c07500f201dc5a88273175608042cb8bc28dab01d403b81ff03f62d4a360cb5903fa302235cc45908d51aae0f287188d2f01d403c8b5702462f52342c0a5014601ec17580028cb302240d08b4c8caf09cc6d9807b00f2195c17d84cb0dae1bc432c87028caf0c1c163807500ee195c0f2867d0db2191c0448655169e072c540465784c20af415a85cf06fa132c33d86f1057a01e403b8427021604ac32b86548ceb2ffc56981cf17d5191e323867c8cc301d403b843302fe04ea32fcc01171a09fc5f545238a4633d232ec39907e60ec232dc01f001e035232cc1e506e231c45cb827f1855195e1008bc28cab01d403c8077169a2eac0fe8bac8ca7133410a465184f60d9c234464f8356085a323c10b0de9150629385408c7f007c05180ea8ba7174c129463b851e0eba31cc239032207021ddc637031208942968233035e0974265845f08ea0bfc132855b0a1e0a741dd813719bd18de11983788c6b065c0cc850e86f306240e0410f87160c441a7810f06f118ce180825c8c630e3c1888487069d18b60ed8c468c4f057408c462582ae02b230fc0270bfa0e8406a461d999a12d230bc05907d1185630a86b906521b5230ac32b064a1b02309c41706ed08d611a825c8c1f01e411d80ac8c1b08fc0df4605809600aa2ffc18503fe376a2fec4650bf714b428745f5846a0baa2f9c589061117c622b846a8bdf115c69545eb8862156a2f3c431078d0cf6294853e866b0cd400a833c8bc714f427e8476870b142c23d428f870a0a3a2e1c4bf0b8513ce300861b08d213cc1d745e18a5e0faa2edc52f053912ee13d83750975175e0bf83048bab0df414745d38c060ec22e8c32108d1171e23184610055171612b80ac8b6f108c2db42f78bb60bda169c2d30a65170e03980710b73116425d45b78736107a2dac045012916ce2da81470b6516d62da8b81029e2f3a2dac14d029205445c245b3829605245d045b180a20f5429a8ce701c90b566ae8576806308841798db100620b522bec08b0afa05c22d7c15b01d516a603882271a79083e10780968b4f099413a45a580c637a404645a182c603aa2cdc00f00cd08de11b825c8b3302ac0c0459789ce156a2c9c4e719b9164626682168b1308d40b280ac80cb0594032458781aa031413a4585861a0d1a2c1c04b066d16060b0805900c915f66c785aa8af7151419d4573827202522b4c0290671159e0c681ae8ac709dc6b4456184e62b7a2afc1611b6d154e20d82ae8a8b0c6c18c850e854303b4297829a85330a6428082a08a7301c46f24535871a35d213cc06d04f113e6000884e89b31ea46ce4063809e018a25dc547097512e62a384b8883b152420e41ed80e207b2089c06f0225045e0378116869701541a5434980aa0d22045c06d01150d1e02a8346869f01541a7411580de0452072c05101c9038602880e086ef01cc1bb408d80da0232048c06d01210ece28a83b2876f14541db43b58a2a0ed21d8c51507610de60398378896b144429a42b58a960ad220fc549083d0ae62a582b8856f152c15b44b38a2214e21d7c515075d11b6289846c88d3144c234446b8a2611aa257c6470c390a0e32b8282888f195c2d0443d8c9e35ca217c64f0be5106e2f185e08833178c2e244158bc616d2209c5e30b4d104630b860c870b185c30243838c2e17fa1bfc6170be10df630b85a486eb18e431643738c7218921b6c6390bf90d9e31c861e848b1984122434d8cc2189a19fc5d70c6d0bc630a863485df18cc30942e58c6616ba157c65f0aa50a3e32e8552850719542a942818ca6154a13dc65b0aa5094e32c8552848b18ec27c42298c1e10ba112c05b0e29088e2938cfc841301e4676409b80ea026a04bc075012d06fe02d81be838f016c0e341c380b6))))) (q (q (q (ReplayFast.packedGroup 6 0x18ea279c32b09e514de0d08cce84f710a413d44a1868212841fa85370c920dcc24446e588ae146468846c98a5a0a7a360c41b1ab119d62cc825c8c77145431d40438086026a30ac043012917861238212851f0a3c1db45b9831e11aa25dc2c90975003600686c88203040409d45b1897e16e22d7c52707c106660cc818b08ed16a6141857d8c8612ca2b1c525091d14e61d3850e8a6b0e9c07385e089770bdc1d1436d8c8614ca13fc5130a8e12fc22c84ba84f310b41b6422d816215f20a4c1490b5106ce0d986c0843f128c33a405f816a017a0a7c14f0b61057e15f86e48297185442741178296045a0acc4bf0de50466113853881bf015429a40bb82be0462054c15501d9029e0b0827e80b303242d74057815e09e200ec06f00e627544e98071139237c44e380bb13ba140c27d88ac80370474013811b1a4a05740014019803602a40fb8019014e34046b3805900ae037c6e480bd02a60074692815907161ea402d810d043e08b40c184410792051c0018d931b3e158c1754573808215ca456c48709321c3a449c189037d17c624f81a1098e17c243ac233038921660c481c28fdf108c21584290fdd1ca6394872507f61cca3edc51f0a3625623bdc77b084e1ca23e4c52d0f4b117c24747a3920e0c9c493403b8076337a374c7a30f560cac3d246e782be046a372c42719f51b7628785450da3119c015420983220822026c7c9039e01322c6c4cd04b913e612e831588660daa145c0c1051603aa189c4c508d10a16225855a84fb053c1ea80e0830f363c045404d8396302a006c8750b1a0c5402b800d009a1144566404d80ae01342288aca809b015c2288353159d003643a858d00ae003413e8b1a801b22b443a8315050a015c225800d167a015c0a981450ab602a402b804d0036139c26684e10fb62c3c0f88b3f166e087c58183950906061a006c3150b1a21d42258285115a016c27c8313080a0034457848507aa1b9c2708492801b0c5443a844b050a08b442c814500b2015c5568a9501620032189c8ad10ea163402b827306260d4c0e68ada8627163443a8057166a0c5422584f909960c4a27cc2850ab608b621a80a700b2015c00e80190a0a13ec06f8d251a020fac1ea84f90dc9003603683150b1a21d414283d50da20e4445683ed00ae01344c18985013a00342ad86dd080a1ba411684e116951b7602b8b35086a1034449827308f20c4a368c0570812102c59a86dd064a1b42457c05900ae2a8c1a98aac915b21d42c6805b00ae2bcc578835315f121d602d88af115a0d8462d83151282112c43a400d803200341e0843301a925064568361115e073c2738c84915b1634457805b18a6074c45648b58c9212ca457c35b06aa22b6000858d062a016c62a844b039e165c640458d862a0074006858c9153079466348958ada12ca449c0591107142427e83ea90d321a458d835f192121a61ac835116310c5618a8019001a10cc30b46eb8a3614da30bc43101a90c5602c8869062a0d6c1ac8ba7050a0c541ea843511050c5614284350c2e016c02c831518ae1bac5ca431590d2016418a8ba306c62e9218ac285062a10d430b889319061bae1e686ea9127073c434c285086a016402b886916722aa41ea88838c2e1baa434c05710d2201c4418357013a156a441c05702a6156a434c05710d221961ab835d1659213e4278cad06c632ba427c35f06c232fa30ac35506b60d6465a4315862a165a142c2850c2a21941aa83591106213c2218cb291071854432828506b20d6c1aa80010ab6201c65a4865850a185443280010886224c65f8361110632b2449c61506c60d7c1428865088600046578883900e156a43ac0010ab5219665e83631981213e00e800d078a0cda30ac2850c2a213c02b886511060d5c1ae88751659220e4328869109e21d64038cda90d3015c433cb3d06a22cd2432c84f0886015c59c855b168e201c1a98b3090b30034428c36b012d213e05380590a0a13ec1f384408f53015c18a811e8dbf07f41008ad28d9f07fc57e461580ae2cec5a2835716910a1602b801d001a0a142228b3b16920d4c2c68b3282cf059c088431580b6015c00e8d25001300240ac43138c2a1b3c19386de850b0a141aa8361088a3302142c44500b61ea41ad8285078632da142ccb7003a003419b427d963e0d4c58c422d890e08b46c18d7f069e001c18a83131ad20a1413e8533048a1902411c459097e11aa40fc45f08ed203e28484fd07cd135e26b8af8892f115c2344493892e13f42494807803a003426583388437086c1bb47db803a34923ebc4cb08e9195e263865681b7096c18440d981b6036469d42a98a520aa429f43af899e156a1ccc399075d1f265f981d5186907260e481cb16211ef61cf83e68f5331640e98cc08b7b2c7407a8a9e89af07245894385899e06ac1c28274867f117c24a4297861a0d441a3427f847e0a5a126c193037d045e20b811683db04cc08d40e5829a03920c3c073096e061c12681ed0b7a0cfc26b424d849a09fc26b475385ee12ca3a5cd9902751c6607682a28e2b016c0e080210159182e30581288e1b0e7c37cc52f0a1d129e26284a68de70ca436ac45908d1129e19384a708d10db6162836c8d5b156409d8041012d1aae22f847487070e0c310436d8992022413d836d07111a5e022809a8d2b2bb461e8355187d) (ReplayFast.packedGroup 6 0x16ac6c785ad1b7235fc0b48d03009918c60118338809b10c41e184530aaa165c18381650612201c02484cb09c2183c19c8023015a08fc22083c9009a09cc31886cf0dbf00bc04546cf80fa26bc36f89aa809b0674005804d0d9d26ae572835918391b7e1ab83630dbe2c3a4b9c0bd01c11b360ba80d10e49168605e8112809b018c0e5804d06b230da053c43102d20f0c2298d03014e030415285a0814f029c36646318d9e18c456f46cf806a002c367808a8c632b44573863115b91b362188972814f0dec00180a71b6a00241844175886205a41e1845302421b9c0ba8d0302460adc3668597061226ac4e38ab6935726ac1ac827313b126ae5e489ab039e27bc5dd46cd824205a42188d0302460adc36649d995762f2c0ea8bb0938f271c1ac8357157d271e55d835b17a126ae55b8baf03aa2f2215bc01b1b9105d60b48431056e15540ba86cd8b2e0c1a0bac0cd056e10c41e18d03100e05a409182ed0c4e1b340ba876e8d9b114c2b283090d9a1622313c1210c4d126e1e78402856f10c40b483c308a6048c0908d030dce37242ad4175856e05d2031c02f00c50ade07c80f5152d05d60588abb170600bc0a080f3138e05d211cc261056d06460c88239037d032606489aa891b126c24649d7899a084a375c0c101dd15b62b686ea93a7119424a49c38a1a14041f24375854a169a1b3c45906ce0dd44e1846a8b53144421682c30b51274602589a2890f121c2418c9881230c441c5805500e6051c2c58df50072362c6c783771bb6042c04849cf8326070a14bc391052d27361c58311068d16961af83810b49017e0a2805e9397032405d43b181e62e3a05fc0bf07610a1e1308286938f36ec031418f831e0c4a4e2c42b05a5270e1bf819d03c2084a4e0c4cd04b613a2204c52708110dfe25f837e8dab12fc36a41a7899e069a054c0c10151187e014861e81b3014406c42f180e60bc2018c1430061095612a80ac937f109412949bd809233a406a4409881214f217bc2f7096926360a58b31131a2d1a4dcc0e707cd26de6628cbd06b62d1229cc26d0a712506230833108e9230621189408af334e40014199918215e40d58198834f118c0d38476911b223446f42179b42000a0ccc4cb042e066410c49658a5e259212bcc1f168e072c62e4219842e086412b81f6936704ec06589b2936b09942fe420383ca080a2bcc4cb0af2230439e8da1136a000c11a8d4d134b047c4d280b6936b132c39e850308ed26ce03b802a9363132c23b49a380f6268a4d7c9af18d22dbc0ff8c0c935f26bc0fd820116c926be5ad81fd180926b608f800302ce0412118c0a504b907ce11881f29357056c07649a9809611d24d3c0ab04b915e646084cb086605fc2bc49a59a3e09440fe81108af3156c28189a50af211ea0c5c18b03e915e609d8d9b0af1269600c813b00ee265c0618d9b0092000c4d1c31700552686265899d88ee11f42308049066d266e12d8218933308ec0fb41679a3e059a4cbc029004a34bc4c9cd2500050c7618e8d24931f0a7c14d816101d91b0637c85390d81256e160895a931708fc0e048c19182263c03a88bb801a262a446c8bb05922232460c4cb118211ec231898f00ea260600680cf1301264628885a88df3099437c42a185420a624c7c4cb1182118423a498d86a62ce24c5c0cb19a92626296826d0a1d261e26581ab103d261625189069183230402245398a5e14e24c1c47708c2118c4c0c0cb0055251e1338269005509b6135826c808b011404b43df87be0f6c287426d84da00aa460c1ab118123365cd83d519092306068804509960cdc230847690672c7c63e81cf188d1d66024833704ca151239ec4330ab5031606280c70a1d0fce1f98c3303a62c2a39cc51b0a32251a1f9c1d103b62bb21f7c73907e60ff41f7875a8e73233445f83f70eb10fce3aa83f311810fee39e83fb07fe1ce239ec83308021cf2497c92f07f60ffc3b7492f91e210043c04779925e26041fd84010ef1260649788f107fe1d92497c3f107ea23c23c4c92f13021e22498c93113021dbc1f7878a93030ff41f988f6926323c449883f70f0124be497877f07ee23ba3c4c76d07de1e224bfc3e70b420f82253c459094d1246296849092f70cac4bd497d855a09d24bdc32911d1197632e8cc892f333bc18449298a8e109449446d188ca1b42457c8af005525de0258339005206ba4bac52b0db9197632186010cb914de22c84bf0a6d22d645a846a8aef12fc4ba4537895214da1d2c3a508ca1ea2217c42f0aed22d61b388b48d73068435c84b292eb14cc35ccccd0d710d96255806106ca195a4b9c597061125c6194891692df14a44b6c2a70a7d1886023803c86ff116425c43658c420dfc1b2496b8a8a0ce24b3c24104991b061d28cd4855f1b041574965874a143a4b1c3250c7511e622f847892c314b424a495f8996207a4aec4cb08f925360098029066d17ee22f85fa912b151c4a643b3912a0eca1f1cd2d07c5256e12582f483e308c40f84929850233cc665485b90b61304261884490b72174264892a9087216c26084c31085216e42d84c9125125362a489509283152431d4927863e11d22d7c39f080e16ba457c52d08ce143a169c51105a522b66668532909f0c5c3d5c04906711aae26586aa8f5314ac28746f3897e130c3d5461d897e187436a463b8736)) (q (ReplayFast.packedGroup 6 0x108431989b30cf2109433b40d9895219ea059c00109521b5a049c07500f21642043c0a50146008c0498181010e132c17389930e79029e25486b2810f021c00040938ce20dd4010836f001e06bc049836f00f601d400780670996156c00182ff1349024e00f800f026e185a040c2ab0cc501ae1538685014a16342ad40398a02142c2474001807200044b781090102005c05180a5014e074c04982e900f601e403b806b176630ac61384170d461ac4164869880d7020400b80a3014a029c0e980930c7e01dc17485b3009e01ec03a806b01662ef45dd8b4f16fe2ee41c6835b015e0f54113856b139902ce04080a501460ba40e98017014e01ec2ae8c4d1896105c1ad86be8127029405182e900f201dc6168c4f0aba2efa040c2a90ce100fe0e981db03b22fb2000c0010cc200fa000c6b5007e1c4c01c81db03a6013c052807b00ea01ac03c802101221aa4000825d0d2207946118c6718ca2d8463181c106b60e2c18880af059a0b2c23f8d808003000405284f90101024605280a305cd020603a80790ca500fe354867f0e2600e40ec81db03a60004052800f00f2008415f803f038206fc04087c909a2024c1b786910986079410185bf0b960d3425c84f506ea0a9415a8c61058e0242049c413014a01e412e869103ca2ffc1398c6081031c1425586c4807f19fc01c8081016600fc049807904e62faa01fc07b007d02ce1398bf2812700e403a807701262d3c08586f681270c441c584b703d2079c027806b00ee02bc0178093178213945da40938206041c69d4081809e01ec03a806b00f201dc6208b5f176e30fc61280af005e040c083838b0622079c0f48d3a8073029403c80210072020404981c112de1c4c38586a908261a440f284df016502f635181e50de902ce0598483090230a2059cc79090a30c2049c039010202cc123859b014a01e426586ab12be0c840ce809304ba0aa413287130d221aa426181e5040604442e0855b0bf6180c21083bd072e0ed437040b38b36104c03c896f0e261aa434881e515fa092c35a82a515fd02461dd8304810302040488093882600e2048c0a50ce20972040c081014a028c33882e0810b1a6c0428a8303f62a1a042c1fd03fe2b52040c03900f601d4035807900ee02042cd80930cca1a7438986b50c7e1aa408782c9156a2c045448b25161a2a840f381e503d202cc1c58311028e02f4048816f1a760dc42ce80850225024e01c859b01261c4405284df0042071c06c8700812702942658092821f01e403b8b030d862ada06cc48501b1024e22f8525092a224c40f408180ea01e432c84cf042900e62cd80810072024c4b7870a81c32bbc0e68ad88127127c38440818072024c04080d9814a00840e380a300f201dc5748aaf05d615745774081890a1c4201cc0a5014600e4040852d05d5020601c80a501460bac4b6871c80ff0e7c20283e680ab048c0b840398126015403d807500d6008c007807900ee1c7444d863f01c203642d98081152e29fc54d8aab154e105c1c8831100720ddc1c08339154500e61138417056617e42fb80390b7616742c58117022a01fc00281188213028c20484408103226c331863f01c211fc03a807900ee02045498abd160e0acc11381090bd2362c2ff827315c5042603d8b4106220e2c011800f069e0d241e78353136e2ccc06fc3c30675020623f807b0046003c03c807707220f540408ab9160a0acc11380df069e0c34597833b0b5e1bba06fc07b00f22c1403a8a8f0bd2362c2ff8560810311fc03a807701be17a46a5810901022a0415980bd022d042606f85ed05de0f541c8814d00f201dc6838ab0810311fc06f8d7f0722053402a806b00ee089c0408d8301662acc32a84e50925038623f807b00ea01ac03c807715122c9455a8b0101b22a840408b2881b31494222853c8103051c05e831107160f5420b814f01be043c2f485ed1a960424672811702260ddc07081e703d2020404280d8913714944b6469b950a2b4c1008afc81271a6c049871c8d870acc59140938a4a14fc1538083014a00840df8af300ee2adc03c8b030146007c07582e1154a2c8c15980928d371b0c456849f1136029401081c115e606d4153869a915b127c382489b8a7e0294010852909be071c380cb3f09062bca361c70109561b0a44cc50104e911b62a384c1085a0a0a1c4c8ad0da90e0e2628389070611b2403cd410c110b6e16d89cc8d9f05fc22942f78a3a0bda366c4dd09d1178629682a283c30aec1648cc705ea07842f0464f847e0932101c2bd040515a600985688b7b00a40df45ab844a378c29cc26704e913de29c802a850f06d414344d789ee135c57244f789ee073c0e58c0e89ef2fec0ea8c388763013c028805515490d5e4c9831700050c4e218840500920f1a176c1e511320dc444d4177864e0c4a0bac4f707ad02b628a842b0505029e32780ac809b16f407c80f31739002e005804d014e10c41e18d030761002e02680a70786340c1ab800b02ea05dc0ea81d7155905d60b4817384e60c22005c0b11a060f0c053804d02ea0bb40a080f301ea05cc58e85ab04e6363c005817686af0d5c07c80f317310d5e1ab8a9c876305a44dd859682ef05dc07c83b086af03d4588417795c203d454c404d9a061b3402684310786156c0bc815306ae0272026c6cd06f60bb40ba80b102ee) (q (ReplayFast.packedGroup 6 0xfe43b7418591de25ec480408b865622fa01ac03503fe0614045857f023112460dd8490865b0c34196452187f21482319c597007d17a61cd843c8adb127c24b454984e600fa1f3c2a30a1a0f9a1f8c549137d0e661f8856d08560e620c7c4c508ae063a1ccc3f10731142e0ea8af4883310644a984ab12091066252849f120100e628585010a0e143424a8967007108ee11d81f68407106410144f78a5e0f9c40785050a1a259427b4187830e17a21d4c3bf075118c62628ce28c5b10dc2a588b6886f144421b43cd879a1782312c8e512220ca4490422b84561f4a30fccb918ea12dc6584617885a10a43f144879942121c623415582c2055418289a6843b01c410e8d828c270f2c1e68b9e82ef127422b81768c0b003c31840e9887e03a2108c1c10c7208cc10846038b5a35ac2f0422b84561f7a2ffc39f0bcd13ce164823884570b243df42278456089c61241f78a02141c28681f6827f146c4a14055827e015214bc4c509e501ae155806a8407130c10141c78a32071a128c1cf0c59082e1058cf68487351c4d24063815e018a0dbc25b13ad055e29589d2827b0f2c14b4135899a266a05ec135093100660ab8243036e00641da800114e201dc4ed844914f2105c69c8a4300ea155409e821504a202f451a45f98046187a2fbc4cd0431128628d84a0806302e401845f38ef21e22058c04719f1015605880548bc3051c4b945d583fa1b7a26dc15d0c1d05460a884da851708fc0e24223880e0a2c11145d385921702290c0dd01f50a1e2908286833706ec0cd45c184c2148a2dfc0c101d916ce2f985d689e710a4279443d8a2a10f22d7c4330d9d16760d08a828b3710ac32e42a1854203aa2c8c5130a2a23b206fc04901bd0f8e1f184528b1b0f9c060897e86ef0a7414f823f06ed162e04e8105039a04322bdcbd9172603cc576456b854e169a145c39f078e012419c802706360c5c1f083e702c61594075828b00061c322b0c2650d8103f62a582610c790146028804f01f905060a081708abb138c2ad428f851e1e7c15d879c851f0b0415e87c0804b145414740138026009406a44f9819e032c36844f5809215ea201c39107960d1c403840289e30b24463438d871a184a129c25309e211a226bc265136a22ba25cc4c5098225521dec5c703560ef20afc2bf0baa057a24cc04101291236254890288d7251c4c9850e882b133435641cb804a00440d7410f821e317c61081cb1695043e0878afb03b22ff21f2cbf903a62b8a1d9c2c902d60bda189c4f1199d0776023837481af05ac3a9406580ca0c4c4a58519129e1474442851b1286145c27682650f1e07741ba88d709520ecc405816b058609d406b829307ca12cc325864d0b2a106c07f82f903aa091c45a84bd09d10f9628d89430a2e0f9206bc26501ae1784163875307cb0ffc03f893481af099437f86fb01ae039c07d83ed07fe24d41cf85e701a61264281897481f712cc07d85950c950ece27780d1126a0ffc1d9832b123d077e25481a1098e092c23588b50c46106c20a8d5901f2077a0eec519129e0c4c249878f129612a40ce81b112a2208c311841503ba018447d43138a32253c28b87a482b3323c63682b31799019603284ad11f5019628e888504ca1bfc28c894f0a36250c37d851709ba2544246878f00ca24d41ff84b30c86186c18983e51296056447d43e584ca117c360895e8627254447d815912961aac681809c80cb10141cf83130bce033436e8357140201941f2448d91f61e3c6d98061163d0eee1328375054a0c0c182829b008e0eea21ec42b0ba508061008b7116ba07ec5b3438b815607020f3c25b0605016e02d838a809b01340f343bd899e11ea1dac2430c4908061008c6b03fe303a100c20103fa301a1c5c18906990dde0c981c083ef18d40fb43698286088421e434f80e2089c6c1434d8a8a1812188c16301d908f611e84de85d30da41f542e784ea0b8602380d4859b076c0ea8c1e8597236c45b82c911110ad644388d9059222ca13fc82f04932064164882483d31d24124876083cf2f6c56380f7170d071e22b848c81d303a429783e4829f001c1a3414d829a304c62381cb163d05360a681d3039a2b5a0a6cbef03b22bb209bc3f31065043e0e681d315cd04260848bd303a62b02084c1d9039a2b0a01fc4d7021e00fc08484d7021e00fc56a411790f6229c16488d0822b22ac43f82c911a5043e26b81d703b20734575410983a22b42083c8c705860aec3e141038a96227a06cc4c5106102ce16082c30f41029e2608928810f0e7c3d4401780a60812000c001001e021c03a8021002e008c21989b280f70e8c6788cc68003021c081810700f6000406c80b30cf219cc33d86770cfa079415e837104fd0006000836f014d02ce06c80b3021e1bc435281090e05043e254800081b30004254868c80f7041c00080b301b2021c00084a900f601dc37886a50cda1c0c085816b06e22ea2084c1e50211041e32d84cb0826041c08786828227132c2f5410f80f601dc08788450d1e1a1c1b8810b13aa17aa087c07b00ea043c0898089022a1a9c1b8899f0bd5045603b810b1b9e17aa089c6a103ca1b62087c07900ee0424350810b139217aa084c07b00ea01e403b808916c62d441b8810b0d4d041e03a80790cf21b4c3458089017a26542f54103802e01d4011800f0042) (ReplayFast.packedGroup 6 0x5de01c83b31165014601c84ad0a66190c32085c90c961654326841b01ba1444161846d0a8e18a42e6861b104612fc1918283084e01ec3a785c3058605ac06b82f900a20b44167821b04fd05d6161816b01ae0be402882d1059e093c0fd85b105e20dfa06ec7df095a00e42998643071e002c01c85330c86173406e871f11521c8206ec6f3007214cc32086070b92190c30d83ab01ba05dc25140dd89ba11742a385cd0a220a0c03d87c706820374250817507b20f5c26982d1081e10e43088228871f17343d688a90f99086e12781fb0b620dfc1c7821a89471cbc40087d90ba61f2a1dec0cd01a60ef20d3c413099e25040d34469815e11a220cc4a30831124605785d4862713ac18940fd81d203f21d4c46709210c6618c83a88433155410c42538a26094a0afc54b02bd088e293822287670aec1d942e784ca0b9a234c0370b490c4e2a6831286d302e41b443bd88260ef222dc8bb0cc10c8e191845b08d11b3e39182c50e6d1b3643082bf0f690eb620083ac8d8b0b0c15d87ce8d8713342f546c1996e33041aa8b488d7f329c59583551949170601c87971026222c46e83b31171148e20083f50f0a18743c344f381a625aa1d6c3f50eb50ae617c82f509e607a2122c51108b218741d68244824b049415c44f382d608aa25dc427086d10f621e842b08461ee221ec877084e1eda169c2d309de14743a4887b087a1efa0bac0dd02ea148a03dc07b09e60b2425d81250f4e170438f46b5927e229c46888a910951ace10680968d6311842cf46ad884e243a354c6a90ff610a43f946a9885610b448946a7855a291a350c6a110f112b628c84ac857b0af43d682bf10410af616282bd0f991a8e013801501a91a2e1cf858c8ccb0554182816507d5198613a80cf0cc9194e32987ff08521fda329c42b085a245a26ec2c10f6105461ca815085c30b8413a44c989ba124a170c1cb05c100e601c8660895b146c28e887c842b0854109448d891a20c42608838891b130c26488e681b3036441a84c311fd0e6619882670b3d03f621f80fc82af325c1ad8b1c807300e424684cb1282257c000868a807312b4478848d095a1aac1908199007223dc1cc87ea80730e8424684cb12be06a435186ab1a06117c000852b02ae00e43298d25074e143c08680090d4b074408f46a39bc61b340df407b83ca01ea350c42311011a7606083108bff18e42ff40c5818a035234dc39f08be1be226bc33109ad1a66182858908a517fe0e082330425160e000865289af117c19985fe87431234265800109ae25041d081a7834e167a235c427085a246a1d0c48d0332026426b866109962504000852d0d56257c22f804b1a0612543e481bb09ca0e842ff824308d503a61cf840501d1135e26b848d0356268424644d7891a066433080010a5a1aac4af804b0b06009c18c83170d2e0cfc26b8d4d0006090c2bc8d53046a197616f865c8b07117c2c1468f8216000a30ac52f1371160e26587d70b0611da10ac61504291a2e06686528d0b194c2308560876b27041da81e68cc312b44c245b386e22f9a147c28f0b660afc162881a895300a400a81ae894712a425684a28c47099415283750c420a6a30bc6210c1716fc14f410b8012090a053c10b014d17fe1d086728bf301042fb45cf802a17e22cfc0d30b3d16ce161828e891b12b424645a388da0fc43fc4435880223da08ec29b086a0a7a061c0c30239167e066802a8aff06ec4b0443585be03b220ec0c1053d02b616180ac87c7030c06a42ed968e095c1668225190d0b1e34586850fc908e6311861711c104ae005890c81fb0e7c21880fc824f0c84083c4050bfd03f620283e2801721c408386610c16227c13085b30fd610c407e83ed024e0b1c2bf88f7073e1a3c2ff83e311f610d421383570016167c67985cb083a0ae41b5883d05da242a093c3ed0b661fac44f857f024e23da07ec5b30fd6240c44f851d025603f434785ff11f6109c00585a30c8a1a6207ec90311ee23ec07e889e8257227c481840511ee23ec07ec51d0a220e7434d80fd08b2242a093c68f0bfe08e447d85cf084e0df4005c127001604aa34dc6430d3312a429941078cc221c408389030fd6147408188eb098a10b425484368d1f042c47d4367897e0d9a330c0d110e2182e28e889f120623c4130876f07fe1444081890b0952116429986430c7a0e6c47d45b3913e0afc3f545af82fe19842d985ae89e3182c435860b09e2223a305c89f059221c2251c4a311f9107e305841e8d1b042c665468b884e10b44714683877203343414685884a1f82341c6790a1d19f6480876907f223d233dc8f90ece0fe447944f78a3610da006c00d09ed02c600680b0876b00341da44db801a136a2d9c00d0b650ef600683bc8cf3003436844f9801a13e2235c00d08d5135e00684d6869b00341a64677801a2742339c00d1311171e00685c684ab003412a4671801a260a336c00d1345158600685608ccb00344a3426d801a09b232ec00d12f1196e00686dc8bf300342fc460f801a183a2e2c00d0b89162600685888cab00346774653801a3352015c00d00550e8600683a08c7f0b0c0b582f8816702cc3ea82c5104d18d619587e08c4710ac21487e086db0a5c1b6457d87fe15f206cc4c701b110f61ff843c8be3147421b42038be2068412582030c4515f614b857c8aff)))) (q (q (ReplayFast.packedGroup 6 0x5cc026836d0bce13fc28281fb07750db60b9862104a70a2412943459a0a18dc18143239b8e343217bc3c50c8d0bc60d482dd8662167a0b9c173034a096c26681e713320852093c869024d0b5616a8483090a326a16acc3f09023122026cdb300990b4e17684ab0072215a167c1350ae60daa026c2d3066a0134167840d0be60dd415c82d3809a2682168cbe9168e03cc5d342cf85560b2644c853e84c308943068306839309840e48ae1039e3032130cc370a162fda11dc0490189087e02486a3067506de024833a82e706dc0f3823b04e901366a68273009a087c13082670be605cc26582e1066a0b220b9c04d043e098413381728593099415c4261881a0aac29f844d09f6140432382e0843f01342668297055610340b9c5f302f23372026c273008e09c40b9826101b60c1406a82e1003e0b2468482890a8601342f989bd0d56263410f42c98cba0c1210fc76b0eda087c3a242b9931a04aa14bc36f07690a2627382851b420022133c2ab0a85093e6f18d09060508ae127861f06aa08aa130c6eb04ca05da12fc2650a5a0a6c16f82650a5a182a129c4510611090e1218302849f2d0c58484b7169509260a58866848b1d041fb884c81070a94041422b998632ec25b8c7683f70dd413282df0c2d05ee155837504ca14a416e82df06f2182a093c127192505de13a804719bd04b61928278824f2c741aa8c9681ff034c34140fb8b8e09b438640e581ba247c21387f681bb1094216880a817f11ac3f840578aa2015c35687ec815b17f433c8672811712d432186450c36094a03dc4c31321015e26085a280a30c9c045400b80161e5c02884011216002e005874900a21004438800b80ae002c28e803900f612d4326841b0e8607a44ad407b8ec2015e01c80ad00a2015c1ff807b114d02b602883ff11a2015e005851d0a8e00e4288805701a2037405f84b50c86191407280ad0be1039626184c10e7503760688057001614742a380390e6e1c8c36784c309761d7206bc51101ae0fd43b883f10f05035e3b183f10ecd02fe16182c10e3d02b6056846d084e1dca056c72d07e21c9a02bc00b0a3a151c02880390802123406880b3058e10da005c531017e002c15680dc8017015c00580bf01ae1cd405684bf0f2502b628e8039096a190c2a380ad0f01035e005876080af14c4072800b0a3a00e425a86430c36015c08383210daa1e4a02bc057001602fc28e8051007214c406b82c301f61e141fa867c81f7151c29884bf086e109c33d83f50f05015e005851d00721d7c02b800b00a20eb43aa400b801601441ff840111e1002e298800b01cb06ac20983bd073225f2005c0510802002a06bc72b07ea1c9205fc0bf0a620c540f482e30d4d02fe05f803900a201ec1ff80d1114d02fe3b0805101a20ffc468407b8a3a12d432085c905760984164828901ea0bda02bc1270c390146028888b00f6015c02886c50b8101ee01c8531055a01ec01c80510a3a14cc321864d0836015c05f80d101ae039442a895b059222c2072c29710822284164895a81af211c4ad82c9114902fe0288531055a0c546b282e3148d01ee265807a80af2374028c0510e9200e407284b30c9a106c05f80570496256c31f822a80af00e40288057017e03940bb879b04fe035a05fc05700a2039405f84c30982205a05fc1990a8e00e40688819058202fc350899081cb014443740bf89861ae202bc531055a05ec06e803900a205ec12281fb0966192c2ca86430c02111c0fc8547049210f44c884bf09821eec43c816b01ae166c07d80ff025a02fc07282d500ad09262668531055a0b42122c051007205ec2a38531055a133406e886d097e0b4421e86cd05a505ee01c8531055a133403d417586d205ea028c0390a3a14cc326841b0a620ab4028817501ba091412782c304921d0c12582b884930b0c28e85330c9a106c0b580d71ab20922127c0390a3a14cc32185cd049e22a43e9424f81ba1ec2122c0390a3a14cc32186010a620ab4028817501ba1f7c122824f0986151c14780390a3a2714468424f904e20ac21583b7064a20a2122c531055a014426582d081bb104c0d5838504ea0e6406e41758332014206ec0130bf2161a028c051007214c415682e3056a323a03dca4f0e79014628e8547007212fc122824f01ba0e8c1c485770c8601440d086e9015a16a441f4051848a093c01c851d01ba15dc14783a30c82172432185cd0a8e12fc2f883890642041c03d864d0836192c2ca86290c36002c02884a708fe1f143a681751039037612782450a3a00e429986430c36208c191851d0a66190c30d86d50642208c2a384bf051e097c08385cd0a222644236875701ba224212fc1a10f3d093e26682450a3a14c415680390a66190c30d8823033a09d428382670bee01042f58586848b12fc28e85470a6200e41a283a30aee19040ce897d04be0bc412280d1049d09161b68245059e17c21a2c51d007214cc17886430c36208c0688323834220ac1b6882885e300e4298851d099a14cc321861b104606744be85070e790b462f58db3011d0b3e15d82c11039093e1d186430b9a1ad2114c52b073e10142c6421b8826133c067867083f70b0c15d87b282ef0b0c160879a824b1174269834509110376130882911920794092852080a3002c01c84ad0a66190c06e85cd00a205dc39f88a90ea1) (q (ReplayFast.packedGroup 6 0xdd401c80d7073e03a41f6861501ca349411440e586660cc407d80a301c908a60018235135903a61cf82491a060ccc1988375080a03a430a817901f60396118822881af225439c885b051e039421b84b5058e191406b40e581ca216c147899084a7232c0b58776849f245404488488493002400541cd87ca07640e68af68487092c631423f814608a6052871500ce00fa0ffc1950b8e02940e041e786e224f20eec1a100fd06be0e188590a7106162b681850c31063e195818e831709d40d2859e831336cc12b40f397ae2e440798ae4830b1724143415f884e057a0c1c92d085a2052043c0870309015e35487ef0c86191402b417f88aa174206bc40101ad05f6276807e82f7115c24540b7912e0afc3ef4083810620b404180b682bb2424474837111f105360a680f901ea2a820a6cac901ee2e22095c3c3043d03ae07586be81fb1f8c31a87e681d703ac590835b194503ae1b083531645036e1808c72818b31bc60a81ff16ed02de16187ae810f021c49c83250652248a043c32706522452041c2c505821f7203fc5130b7100b63bd842b08461cb2004cdb3005a020c004837503ba05fc2198d890bae0b7c359874a809b0f6c14f4009810600b4026817f0b5e3624043850704ea378c03f8008810f020c016815d1b11020e0168083018a021c0168083009a150405b4087805a020c04380c584b6079c24c8d46810f00b4041850704ea13ec282804d0646090c04383050cca34da043cd2d05d1020e016804d01b60dd40418309010e14bc13281ab018a0b9c0bb83a705d103162798106810f00b40418303009a036c297826503ba0dd4075829f031203f44c5845f010e031207ec0db06ea0134297802d04ca03ac310829e81d701341ba852f04ca07740bb839f020e1c340c68471035d020e02680db0a5e09941ba802d01d60bfc0be80830776041c0d584f281d7036c016804d060a0b7c09580838a5e09940ee837505ce03140bb801f053e18dc22f82550105036e01680db061203f407584cd19b903ae01680db06120534696804d12ee041c07582e0829b00b406d83091a5a013413a80eb8a1a140417440db84b6196406d817d0ca9036e06d802d060a17d4016804d04b619640a680eb1bc610fc12983e881d705dc0aa826901d5036e026802d04b60c1412c827501b614342808155087e08a412989c2829b10142188698825710c42cb40b78a0e09d419182430a0e09d40c58111064602dc15b812b1a7203c4091809d074220443d781e50fa104ae283827509f6176c14d86230006039c0c486370cee1aaa041c26505c101fe2ab84fb0a0a11146bb83eb00b204ea016c14d00fe020c15582a5009a03446d0800305f6047c17e80f1033204ac19a813102f613ec282844503060514016858107d505ee0bc835102a5053603f814d02bb10cc2cb414d80fe066403f809b00fe05ec1428d3302fe0a9420a815d05d608fc2a4407f80fe0bec10b814c848b054c0988353013908ae1e189bc845308cc126414d80fe05340fdc44b0b2d05360fd807f054a01342cb855904e6053423b41fb80fe05ec19a83c50b2d05ee15582a5029604aa03fc27300fd052e4c6814b10ca092207ec4cb19b901fe0bd804d00fe10144de895c80ff0134152817b0996053423d89bd099603f42f58db709f601fa0bdc1fb02f6004c152845104c200fa0fdc17b066a0aac15281fb026205e404e835d025507ee0bd801305560a9416781fb060e02f409581f5045207141008363010907161fd81c4845326bc16941fb82f6004c152860d007d071642483fd0e8105ee0268107054a08a42b48173838600fa0a6c50909fa163209ac02706750476265847a81b70dd4175404d9b66013204dc0d10669013602680d1009a066419a809b009a036c15586631b12175c12c817b038a0a2206dc04d01a2103204dc04d0136099c06885f301b604740cc898d0256099c2f9862104be07ea08ec04d04ce03442f9819906ea0ae204dc04d04ce03442f98199054a0ae2026cdb3023a09cc0b9804d0786026c0268173077e047413780d30862033404182ab054a16d41bd813505e20a5c3238597025604d401f819103860b3401c8363010a091204dc11d009a034c21882a5055605e42f5836b013605e43238597045605340c88039135e20ec2558856845705e42708597092610640a64173823a09cc08e808305560a94026817304560fb421885e709fe1414284855b02560fb4270848f08320922115c04d023a020c0b982ab054a04ac1158499026908ae026811d05560bdc0418173049e034c04d82a51b420bc42ad84e108a2165c18383451a3e106411543458926064411580390956255a115c2010456217217bc11d009a0a94041817305560ae2127c431009905ce127817285e326b417d8002859b0c8432d86970a2e148c12282cd0f221ccc3ba81a1085a02241c142cd80c20fdc48c8803128a02242ce429785ee15a2127c4cb08c611ea0b9c4cb0d6211ea0a6cc87059a2d1a08ecdb30239036e14b80da823b04741ba82750a0e14042868173029907ee20c8c9c82e716ac3278302823b05cc08e8659009a07ec178897683f70474127804d086207ec2f385050b2e04da0fdc11d049e094a08ec04d086205cc066811d12ee191c19885830139047602680cd04ca10c40fd86470d5613ec1a2811c83f7) (ReplayFast.packedGroup 6 0xf6c02c80c100ba00bc1e4852f00ee30fc5098275031a011c342834d0ace30f434a81f9030e1612002c2650009001e6bf8584800b00145af805d02d215ec05a81250abe01640558bb702462edc61d827117de00d40fb8c24800b01740b480f91886052c62281450af6030405a804f008205340b0815b176e0994375809502be30fc1e4806f1876010403a8a13024204e4002819700560c2c00383471afe360c110822f18661574624400794261a5418a8044800b30fc0378c25044e05241a78db1000e00146bf85bb02320d1c0fc80450d290536132812482370484091811b176d02ee05d8bb6829737ec2bd413584a230ca092cdb70af5042e001810b13de023a088c1ab1339043e10b855a821b26bc42f408d9266247419288f880d30c3c1c0838d085e0232033c12316e9005600a806700d2043400a8027005219b4122410d822a000a034c01500ce023c00a80670052052c0868069026a043a034c01500ce00a4092814b021a140c27d814d1b4e07bc050811102a613c41598495090a096c03481e5106d0536092801500ce1a920a5c555044a357c0df41358a0613ec0d88494824b0054033809c822b0024171410f90c606d444e41098356035a07fc0ff09a223dc3ed84191206242c48684b50a6e192441e84cd09ca0d9a07fc8f70fb6106448389031216243422b84bf096a333c29b86430c9219340ce819f034620f41b9841b024a36cc08e809d01fe13542668109031217ac20641098ede099413a8009120e115c28988c70d961b1c08181b1052a18e42ff81c70426227c0c98343048e0aec1cb82f505f218f40a1816d04c634ea07fc17b0362043a07bc2a7002503d64b780130a7d03a625a8519120d03861d0890c81b734941bd892681ab14bc1f340c5874205f2049c0f501ee2b3a042c0e106a60d84566406b8a2a09ea028cd5d1a820f541c8814f04f9004e00482ad00a21494009850305c6000c2b18495048216f469240218042306463f81d5165500860428b0d03b23022009c009055a014413980130a4a36cc010806b0e7a13842b1408583ae076c56c406b8a1213e4052824c8043002424a84f9012600fa009cdb304e6014400482ad00260084007801f014a03540df81eb078201ac01f401384e609bc00482ad00a2149406280db01fe004c04240e197c20d6c5654013802604ac1f68db300120a1426684e10926183407581e9056a045c13f832906c9036e139822b08f102160098db300120b8c278844b050a165c24c84cd107a07d404240c580120ab40f58051801201446d982e3014203a40a94093812608c2028c2731b66002415680510a76031406d405181b6059c02883c50ad20382028c14b00a103862cb817281b7059c6d98051066a002417180eb0596045c08a82b506820ca424e8cae816736cc0a5405180a20c540598051002636cc1b581670896240c4988907093e0bb2059c6c300a301440b3809b00a2059c10f83c50ad2070c681863280a3002415680b30a76059c6d9883d00a2033c39e800901b6064443a828b012e13c4042c201010a06cc0ed8c6281b7002401f820f09e20b8c0f980db01c2074c0ec8bf081fb240c0ff88ea818b0ee41e089cf0c65014641e8ceb0132004c0e180091b6600fc27882e30ede07c406280fd0cea04240b58051118502ce05980d1001220f40678db3026a064443a828b09e205fc04b81b304860fba09ac0b3086636cc31940b382ce036400482ad0dd636cc41e81a50472004c0e185910166040c01f8135134e110411a84f102fe063c309814d0ec9069629e84ff0bcd04d60b4859904ba072415783ee8023004409a410982122f7a0c7c1cd195505fe004814b05c613c46548c1703b22c9a0b3c4cb0e7a059c1158009055a132c13985e282cf09cc4ae415f987e0e4462240e7808e06a40738560820b06ac2d340cb819603340bf85a681cf142428184610a5e09b4073802a814f029c08240b78a5a02da065c2650196057c0d285a681970994065816682ff263c6828379053a02ac07640cb84ca169c06780cb007a263a0b3c01302bf057c4c5841d131d057e14e829b071616fa09fc5130852063a08fc1ff12e1037628985ee816f1b24060898e80a3014445e40a782ce047a045c4c703b9015e06b8057124a022c05380d700ae14444068793129622cc0b5815e814f035c25c408b8012035c46c805780ae095405b805680cb041c0bf870c80af019402b80090a221fdc451825302be247a032c4bf1256015e124805701ba13141d0808b0642041c288889500ca10dc277851b027e22ac053894880cb1f4c402854b09ed015e12484c50742144444a805709de0194329808b05020cac67988a70ffe1a3449f425585860aec3e940b7801202da045c511011613b42758650847f02241b88b7a824b147c09240fb88ce03ea114c427083d054611781508437003c11f417d862605f421b41ff86560c9c47840e781ce0dda0cdc0a90622114a08ec11d07f20fd43b7411d886a1e2a02bc511096a015c21b40fb84d6066a074c11509e20d0416540d781d2086c06b40e981ae133c07480130bee16d423e40e9834e035e0cc80d681cb171c4d840d781ae24bc124837501ae00e444a828f0ca6216c4c840d792be035c083824906ea035c06980cd023a099427e85c703fe028c048871881af257c1248d030662))) (q (ReplayFast.packedGroup 6 0xe1c05f402784ca032a00fc01f004e062c0e540638492243202fc3af0445017605a80b91625016620c8d4d01390156047856500050136168809300990146000807500f201dc0ac865f0d0d013e22b849f0115013655680f91715011614588750605010e0d58274802b021400a403781ce117c2b040239b4e008a019c4670afd00be060819a805b0a9c2048012804b01342b3402399fe136200cca8b06a62a3200acbe517c60d54567400f801e006401180150862102c2294015804625bc265802d004a013c19b80150046102407b802f0a8500b6011840900a1009601184090996014423a4023806e066401180d700720424021809d004a00b4017892f16f900b601180d7006e00e40cc8109008600940d6800f003209cc016402f89960a12016c00900722c7c5ee8c9f028a0a3c01683e3008900b601788950fd6018401c802d0e5208b403d8730804b027408940238332002401b8019099600940d3809900660ab4171888d00462dca012c183112a00240888083108601641f6805500ba017c499808d0049017e421808300be1db43bf83251181017e421808300be233c4778849049605ac030863f12d2154a02fc843010617a202ec91d0bd2245202cc89501b6026402c805f00c601743ba88e907fa2452031c78d12660ff447c405f8e661fa41fe87fc80bb01740e2808900be1dfc28a812c80bf01841fe81e7151d01763b6883b121223140b5808906e22d5202cc8430106060c44a805500b21db447c890911d223140b585b280b3210c44a805900ba17a448e405d8a2a2254192863b04f2214a02cc77f049e0184548405583061fa440487f512c61ff2027c9a908ed01165e6806717b900de6a68d0312b9008e40a885f011224b2007c443001e3684265844102ca000c2ad400f8996003c2818cda801f003c01181990132368426584771a9a042c66d4023887e17140cc84cb08860152007c4131b42016420480090332132c118800f008a13a2007c0750046003c3558037009e0cdc34d800a80b3028c2204055821e183c10a40198996036c00c404f80021a4433f87130db608fc37b40198996337402780190af213a2028c4fd01e9013e265844f021d011605284de80830b54243403b836a001201bc6ab12be340c0854033806615ac38e8033019a034c0724035934e0b5a019c2730996353404785ea806306bc002402b805600c45a581d5184100c60ed81d715cd00ae6448b1503b23042003c4310669001661f802b187a00d46218007000a0d4401983ab08620f1c063803117260f3c24d86091aba01442f080bb188900c60198431005600d41e380c7020e0eac61e830d18860d440028403006100ce003849916be00d46218005006e2e4c1e7803302be11245ec803b0dce2eda01dc60300a900de01a8c43005630f41a88007000a00ec57680630ade350409e8c450892058c4e58bd902360162019c007006a310c0158c3d06a200141e785850bda33942f080c3176d00ae01a8c43000e001461f85b516be0dec6208d0315da00cc0154035806a30f4003822a806b36cc5768c3f000a0d543b74007800e01045af4007808a2edc01b8bd9006a2bb40038c3d0866284c0278c430786191c19a404f80ee02bc0908005187e0d6403185710aea363c172817100be050c6228c3b09b6162461284911865011601b807d0866040201bc03515da001c61e8121025e2edc01b8b9301520f24002845106f6310c620802b187d00de0028147089211446228c43079a163c6a585a1082e0dec6204035800e340c61e4007806a02bc0034035806e310c0228b931b6604840028aed08a22f6401a8140808b00dc6218121000a03041ee8c4509622bb42288bd9028a05c401ac0350b5900de09080371726013c0228059976e0fb4002835f08d2018c620857505ca01545ec84491a5a02a4297831d07c1013e01b8cd9172501162588aec806f00dc1e78c3e806f0fb42d78121008a17b401b8c3e808b04840028ce505ca17840a08bb7025e2f6201bc30d06a200dc002813d06960d1c622847f013e0e4c2248c4917b208b40fc8237186607f411e8c248083284c020857310a100ce1e48032806b36e47168c4680670f2c1e78c450d3a2e4a018c311188900ae1ac82db00c500160188c49188e00ac5af8db315da02bc027806d000a2f6416a81371a7230ec0a88449188900c66d98aed09ca04d2015c005017a2f62002c005000f36cc5764005800a01740b480f91886052c622857b187e057c0158007006a05dc1d583c3187a1a54019816118762edc0378145018202d40278275033a00c46e38155040e2d7c0fc82270246078a018c30d006601bc0a280b5009e01745088c3304420da46c185e51afe0fcc196832f068e0d2426283c907a20f4c07780dd04ee0ac4018403582c202ac0af8c45028a02d40278275024230ec5db806f02d210cc2eb813b1b9630cc1798174800f00ac02e816901f2310c0a5815f000a31140a2857b018202d40278a13024a03b429783c907b60f7c01a8b5f00ea01042e38075187e284c13a818d0416159c106834d184a30cc61e8695000e087201aca13018203b41ef83db0a5e2edc62280b5005e048c5db8275006a0004623403594260634058834d063e30f40348c40805701740b480f91886052c0af80050af6030405a815b054207b45af86270192) (q (ReplayFast.packedGroup 6 0x4438800f1206144c25f8283050217642e5849f00fe067400488c703c2227a001c00f002a240c0018103003620f200ac47f000221c40da80010012108400880311b66156c01184f10141004600885550ab20daa008c009118e20f448580111206227c00382030032241a008c5590aaa191a006c009118e0aec44f400b8012000400540078002018a001c009118d00060018d4d033a0004081800912de001c00681ab1206005404e86c3058e004446287e911d2021c16186308023000447580010ede001c001800d0356240c00a8d4d013a1b0c0048011058e06742be84c5117e0b0c06240118fc615f43f0400d801e25bc000876f0012240c486883d121611640ef88c6800f0004001896f033200340088d4d0e7a0c5425480d912060674004890d0dca005c11884e3000e0ea44c0401784e604da00ac00112de0382008c4fb0a06125402c400d92de000c6a680010022066400183150c41000e0018015062a000c00680150ad600040048103001e1b0c481841900ae23144ac87e911d223bc161813e801b00540018315001900566d9856b00020046070809c801b000c4c382651b6615ac00085cf0d8606dc02b8d2502ba021c5978cb103b2306a001c56b0002000c27e852f0a5a26c407f4003801a002400082651b6600fc4d38235054616fc016858b0ad607cc00180fb074a260402b890c800700041328db30b1615ac48683a101ae03a448180d90c86186c03280fd000500362b58001121a00246eb800101ae240c6d983a10b4e0a4c3b78209107a08040d08d6301e5001e00089068007195c24b88368003000400182a7001a001c6d98273088a0a1422884e70022007427080150d82017413b803f00560a4c14683b101d6005c0a28395045e05bc70b82ef05b210ec17988cc802314b4003800d00060a142228273054e13840198493091e0a4c2328883081a03442cf80570e3900360008db302a604c4006835102f1003600182a70012111422880f1001a103413980d100ae00a2006c4fb0a0a14d41f58da100a9001e00080b28007003c0008003024e001c068800d067a1032006c5a7008e00040018127011e0c542978265007a0092003c5a70002000c093808f08960a140238265001e13841b582e1007a010408380b7004d000e6a685a68003000c0048d03002214b4000800705260cfa003c45f0a5a099404785fb04ca151408283bf0476116c048823100a10006008852d1a060994019800d011e151400f8001000d003600880030526124c4b0831b1a061394006803e80531e6446f816b1029007e64c8b1f01be00e2008c96f001e106404d8d03013a000c00782650256087c1e2802f0c0a15a42978006801b012c19c40078a8a167c27a40038022340c132800d0a5a00cc001809d0a8a001c681800900920cdc06883c30b3e01e403a80a304620604100804d0cd1001e2a289870f55000e0068033002209940008003130e0124003821f019a0efc2da82190159001e4c3809a80070004006852d0022001c6818265003e0344067833709f20c5c2a289610006354c053401f8002012400680111a060994004895f003e087c06683bf04ba213c4d680ac803f06f4264400d801a0f0c0068007054e340c00e809d054e10342978758801b004400382a71a060994004801f01220a441468029129a00342f98179006a035c4d8846f0f32337400e804c806b340c0bc84f4801b01240064029806a1ef401440358012024402480cd0b8e0c6c3d5402981a216d4681837b0d1e0c64287401f8022001c1538265003e0a8c06a84fb09fa00a468180350be626c420c8256806b03441e280350b2e086a01acd0305ba106402b8799009a164c01f4029805226c43d5401f800e099414a801f038206544a683bf06ae143a00fc639000e0a540248011054e0994052823303720d5c00685451302167c2da81b70be6084406b810c802309cc003c2650012001c29686c9053a024413a833d037614b4681808f04ca016c00f8011006e17cc20681571939007e13284d7003d001e1328035053a0a6444c804b000e003c01e403584ca00d413a403986b2327201ac2651a0a340c0048007046a04da003cd03011e010c26680070ab500b6118803e803b003c20c401b8582013a00bc717002e00e400e85c30c5612bc36a83210c8a12cc08e862f082201bc039810700350076007870680371bf42db86e2802f00ec35b801700361a4a00bc017058601bc03680710496007401682050a9e04a41be85df1ab1007600e8016805b014c2ee8d58802f005c340401b802e00ec037807300da1bf434086b70586006c371839b0059006e38d80170d0200ec35b82c30dfa006c037807300da10c402f86ed073a00b6114801d82d619ba00cc02d0cc5005e38d8017062a00744cb88d51332085a00bc07300da01c400b801d1a2e038a00bc03b002e034439e833508e6102407b82c8802f034439e84bd086636cc01a8133002e00642cb804480330064030866b0496199a00cc06d00322a52022c06d16d62a1c1aa8b6c802f01b403881030d5e1a2435e86bb0582092c00b806a806b36cc037806d00e201145a88a81041200d45a781cf16a5011606780968037006c00e403b8e360aac04082a9008a1c3c01d869e804f009c27d833d12b21ce41d080d10bd61b0c4bb8099097a0af464a8b750c5a) (ReplayFast.packedGroup 4 0x16005c001800f000200140118025002a009c00884c50309000e00b8db30002003c016800700120034001801d1669001e007802d003e006c00980071949004e00d801f1b66000400981b50041004e016801f1b6600043a38873003a004c59040178002005c00f8db3003200ac007801d005200b43d18b208033000400b801f1b66003c0168019164200743ca4019802600ba001c003003100460018010805f000c312400580060012016c003066900ae001877c8053000c49b40278006245a012c00310f5008e001893a802b229c001c01500050086628887510b2008200fc00102290066002800700450026004801e80170064005402380120ad200bc0090595003600481e8800b002408b4003801a000c00480011b6607a400e800f056a005c58f4003801200041718001004600146a6808f03f62c5c646800319150016011800b18f6006442c800503a2323a011c2c90015007e24f82b4802b007c005c00100120b8c00a800b055a36cc00e8b16803f101c00085270d15000e1ac8002803b0184001401b894a000a00bc4ab0005002e0058798802b002c4464013864a000a008c11f000500360008012800f0ca4001c00d000e198c001400d800e03dc20480068007241c006890b08ba000c00a80110206))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22521 : (runProg 6 (evenMask 217) (s22521,get4 s22521 0) p22521).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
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
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4509 := (m.poolC true [35, 62] [2] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 15] [57] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 51] [57] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 51] [60] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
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
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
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
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h20 h28 h63 h64 h74 h76 h84 h90 h93 h94 h99 h104 h109 h112 h116 h117 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u40 := (R u104 Z2030 104)
  have u103 := (R u120 (R u112 (R u104 Z2064 104) 112) 120)
  have u102 := (R u120 (R u112 (R u104 Z2070 104) 112) 120)
  have u100 := (R u120 (R u112 (R u104 Z2073 104) 112) 120)
  have u72 := (R u120 (R u112 (R u104 Z2076 104) 112) 120)
  have u48 := (R u112 Z2454 112)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u128 := (R u126 (R u120 (R u112 Z3304 112) 120) 126)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have good : Claims4 f s22521 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z5023,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1088,Z6372,Z1088,Z1088⟩,⟨Z2262,Z7503,Z2262,Z2262⟩,Z3708⟩,⟨⟨Z262,(R Z5482 u109 109),Z262,Z262⟩,⟨Z1359,Z6715,Z1359,Z1359⟩,⟨Z2619,(R Z7710 u116 116),Z2619,Z2619⟩,(R (R Z4119 u63 63) u127 127)⟩,⟨⟨Z599,(R Z5696 u100 100),Z599,Z599⟩,⟨Z1649,Z6820,Z1649,Z1649⟩,(R u121 Z2957 121),Z4676⟩,⟨⟨(R (R Z805 u72 72) u76 76),Z6020,(R (R Z805 u72 72) u76 76),(R (R Z805 u72 72) u76 76)⟩,⟨Z1931,Z7179,Z1931,Z1931⟩,Z3382,(R (R (R Z4867 u63 63) u76 76) u127 127)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z5230 u93 93),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u7 Z1137 7),(R Z6444 u116 116),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2348,(R Z7566 u116 116),Z2348,Z2348⟩,Z3782⟩,⟨⟨(R u7 Z317 7),(R (R (R Z5538 u93 93) u102 102) u117 117),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1392,Z6755,Z1392,Z1392⟩,⟨Z2674,(R (R Z7768 u28 28) u116 116),Z2674,Z2674⟩,(R (R Z4380 u93 93) u102 102)⟩,⟨⟨Z652,(R Z5738 u102 102),Z652,Z652⟩,⟨Z1712,Z6848,Z1712,Z1712⟩,(R u57 Z3033 57),(R (R Z4737 u76 76) u93 93)⟩,⟨⟨(R u20 Z877 20),Z6092,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R u121 Z2117 121),Z7262,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3452,(R Z4925 u100 100)⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),(R (R Z5264 u102 102) u117 117),(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R u71 Z1174 71),Z6524,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R (R Z2453 u103 103) u109 109) u127 127),(R Z7591 u28 28),(R (R (R Z2453 u103 103) u109 109) u127 127),(R (R (R Z2453 u103 103) u109 109) u127 127)⟩,Z3858⟩,⟨⟨(R u74 (R u65 Z415 65) 74),(R Z5589 u100 100),(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,⟨(R u62 Z1515 62),Z6779,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u62 Z2780 62),(R (R Z7830 u99 99) u116 116),(R u62 Z2780 62),(R u62 Z2780 62)⟩,(R Z4490 u100 100)⟩,⟨⟨(R u7 Z710 7),(R (R Z5792 u109 109) u117 117),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1773,Z6871,Z1773,Z1773⟩,(R (R Z3120 u122 122) u128 128),(R Z4782 u76 76)⟩,⟨⟨(R Z966 u84 84),Z6232,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u74 Z2175 74),Z7331,(R u74 Z2175 74),(R u74 Z2175 74)⟩,Z3530,(R Z4966 u93 93)⟩⟩,⟨⟨⟨(R u20 Z161 20),(R Z5418 u93 93),(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R u57 Z1248 57),Z6620,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2541 121),(R Z7633 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3881⟩,⟨⟨Z515,(R (R Z5653 u100 100) u102 102),Z515,Z515⟩,⟨(R Z1600 u93 93),Z6802,(R Z1600 u93 93),(R Z1600 u93 93)⟩,(R u120 (R u104 Z2907 104) 120),Z4584⟩,⟨⟨(R u71 Z748 71),Z5930,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1834,Z6971,Z1834,Z1834⟩,Z3320,(R (R (R Z4837 u63 63) u76 76) u127 127)⟩,⟨⟨Z1023,Z6300,Z1023,Z1023⟩,⟨(R Z2236 u99 99),(R Z7461 u99 99),(R Z2236 u99 99),(R Z2236 u99 99)⟩,Z3619,(R (R Z4991 u100 100) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z5034 u109 109),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1105,(R Z6396 u116 116),Z1105,Z1105⟩,⟨(R u112 Z2274 112),Z7513,(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3725⟩,⟨⟨Z267,(R (R Z5502 u63 63) u127 127),Z267,Z267⟩,⟨(R Z1364 u28 28),Z6722,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2634,(R Z7732 u116 116),Z2634,Z2634⟩,(R Z4207 u100 100)⟩,⟨⟨Z606,(R (R Z5703 u100 100) u117 117),Z606,Z606⟩,⟨(R (R Z1658 u94 94) u128 128),(R Z6827 u116 116),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,(R u121 Z2961 121),(R (R Z4692 u63 63) u127 127)⟩,⟨⟨(R u65 Z840 65),Z6028,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1950 u40 40),Z7193,(R Z1950 u40 40),(R Z1950 u40 40)⟩,Z3388,(R Z4874 u76 76)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5236 u102 102),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u7 Z1145 7),Z6460,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u62 Z2365 62),(R Z7571 u99 99),(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3803⟩,⟨⟨(R u71 Z328 71),(R (R Z5551 u93 93) u109 109),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1427,Z6760,Z1427,Z1427⟩,⟨(R u20 Z2681 20),(R Z7792 u116 116),(R u20 Z2681 20),(R u20 Z2681 20)⟩,(R Z4416 u93 93)⟩,⟨⟨Z676,(R (R Z5748 u102 102) u117 117),Z676,Z676⟩,⟨Z1726,Z6853,Z1726,Z1726⟩,(R u121 Z3048 121),(R Z4741 u76 76)⟩,⟨⟨(R u90 Z899 90),Z6180,(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R Z2131 u109 109),Z7301,(R Z2131 u109 109),(R Z2131 u109 109)⟩,Z3469,(R Z4929 u109 109)⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z5275,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R u20 Z1187 20),(R (R Z6544 u28 28) u99 99),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨(R u112 (R u104 Z2489 104) 112),(R Z7596 u28 28),(R u112 (R u104 Z2489 104) 112),(R u112 (R u104 Z2489 104) 112)⟩,Z3862⟩,⟨⟨(R u65 Z424 65),(R Z5599 u102 102),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1554,Z6784,Z1554,Z1554⟩,(R u62 Z2792 62),(R (R (R Z4510 u63 63) u100 100) u127 127)⟩,⟨⟨(R u7 Z719 7),(R (R (R Z5813 u63 63) u117 117) u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1788,(R Z6881 u116 116),Z1788,Z1788⟩,(R u62 (R u57 Z3130 57) 62),(R (R (R Z4812 u63 63) u76 76) u127 127)⟩,⟨⟨(R u20 Z971 20),Z6248,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z2189,(R Z7346 u99 99),Z2189,Z2189⟩,Z3572,(R (R Z4971 u93 93) u109 109)⟩⟩,⟨⟨⟨(R (R (R (R Z192 u72 72) u76 76) u84 84) u100 100),(R (R (R Z5430 u63 63) u93 93) u127 127),(R (R (R (R Z192 u72 72) u76 76) u84 84) u100 100),(R (R (R (R Z192 u72 72) u76 76) u84 84) u100 100)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R (R Z6648 u99 99) u116 116),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2581,Z7639,Z2581,Z2581⟩,(R Z3984 u76 76)⟩,⟨⟨Z538,(R (R Z5661 u100 100) u102 102),Z538,Z538⟩,⟨(R Z1604 u127 127),Z6806,(R Z1604 u127 127),(R Z1604 u127 127)⟩,(R (R u120 (R Z2926 u116 116) 120) u128 128),Z4614⟩,⟨⟨Z758,Z5969,Z758,Z758⟩,⟨Z1873,Z6983,Z1873,Z1873⟩,Z3326,(R (R Z4843 u76 76) u100 100)⟩,⟨⟨Z1041,Z6316,Z1041,Z1041⟩,⟨(R Z2240 u99 99),(R Z7484 u116 116),(R Z2240 u99 99),(R Z2240 u99 99)⟩,Z3644,(R Z5000 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5052 u117 117),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1123 u94 94),(R Z6411 u28 28),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2299,Z7521,Z2299,Z2299⟩,Z3750⟩,⟨⟨Z271,(R (R Z5510 u93 93) u102 102),Z271,Z271⟩,⟨Z1374,Z6727,Z1374,Z1374⟩,⟨(R Z2661 u116 116),(R (R Z7741 u28 28) u99 99),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z4248⟩,⟨⟨Z620,(R Z5712 u102 102),Z620,Z620⟩,⟨(R u1 Z1672 1),Z6835,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u62 (R u57 Z2966 57) 62),(R (R Z4708 u63 63) u127 127)⟩,⟨⟨(R u65 Z849 65),Z6048,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u7 Z1995 7),(R Z7213 u116 116),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3425,(R Z4892 u76 76)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5247 u100 100) u102 102),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u71 Z1158 71),Z6480,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u126 (R u112 Z2386 112) 126),Z7577,(R u126 (R u112 Z2386 112) 126),(R u126 (R u112 Z2386 112) 126)⟩,Z3821⟩,⟨⟨(R u7 Z336 7),(R (R Z5573 u93 93) u117 117),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1459,Z6767,Z1459,Z1459⟩,⟨Z2723,(R Z7806 u116 116),Z2723,Z2723⟩,(R Z4440 u109 109)⟩,⟨⟨Z680,(R (R Z5760 u63 63) u127 127),Z680,Z680⟩,⟨Z1746,Z6859,Z1746,Z1746⟩,Z3071,(R (R Z4747 u76 76) u117 117)⟩,⟨⟨Z917,(R Z6196 u28 28),Z917,Z917⟩,⟨(R Z2159 u10 10),Z7316,(R Z2159 u10 10),(R Z2159 u10 10)⟩,Z3501,(R (R Z4936 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5288 u109 109) u117 117),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u20 Z1199 20),(R Z6568 u28 28),(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨(R u112 (R u104 Z2498 104) 112),(R Z7603 u116 116),(R u112 (R u104 Z2498 104) 112),(R u112 (R u104 Z2498 104) 112)⟩,Z3868⟩,⟨⟨(R u90 (R u74 Z485 74) 90),(R (R Z5616 u63 63) u127 127),(R u90 (R u74 Z485 74) 90),(R u90 (R u74 Z485 74) 90)⟩,⟨Z1559,Z6793,Z1559,Z1559⟩,Z2825,(R Z4518 u102 102)⟩,⟨⟨(R u7 Z725 7),(R (R (R (R Z5834 u63 63) u109 109) u117 117) u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1820,Z6920,Z1820,Z1820⟩,(R u62 Z3193 62),(R (R Z4820 u76 76) u93 93)⟩,⟨⟨(R u20 Z977 20),Z6264,(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z2200,(R Z7393 u116 116),Z2200,Z2200⟩,Z3609,(R Z4977 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z5453 u63 63) u100 100) u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u90 (R u74 Z1322 74) 90),(R Z6668 u116 116),(R u90 (R u74 Z1322 74) 90),(R u90 (R u74 Z1322 74) 90)⟩,⟨Z2596,Z7654,Z2596,Z2596⟩,Z4064⟩,⟨⟨(R Z544 u76 76),(R (R (R Z5671 u63 63) u100 100) u127 127),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨Z1609,Z6810,Z1609,Z1609⟩,(R u57 Z2942 57),(R Z4628 u109 109)⟩,⟨⟨(R Z780 u48 48),Z5984,(R Z780 u48 48),(R Z780 u48 48)⟩,⟨Z1879,(R Z6990 u116 116),Z1879,Z1879⟩,Z3352,(R (R Z4850 u76 76) u102 102)⟩,⟨⟨(R Z1072 u117 117),Z6340,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z2245,Z7492,Z2245,Z2245⟩,Z3658,(R Z5007 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5221 u63 63) u127 127),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1128 u94 94),(R Z6424 u99 99),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2313,(R Z7537 u116 116),Z2313,Z2313⟩,Z3775⟩,⟨⟨(R (R Z297 u72 72) u102 102),(R (R (R Z5521 u93 93) u100 100) u102 102),(R (R Z297 u72 72) u102 102),(R (R Z297 u72 72) u102 102)⟩,⟨Z1388,Z6750,Z1388,Z1388⟩,⟨(R Z2665 u99 99),(R (R (R Z7752 u28 28) u99 99) u116 116),(R Z2665 u99 99),(R Z2665 u99 99)⟩,(R Z4340 u109 109)⟩,⟨⟨(R Z646 u93 93),(R Z5723 u102 102),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u65 Z1694 65),(R Z6840 u28 28),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u57 Z3020 57),(R (R (R Z4720 u63 63) u117 117) u127 127)⟩,⟨⟨(R u65 Z856 65),(R Z6064 u28 28),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u57 Z2086 57),Z7244,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3443,(R (R (R Z4903 u63 63) u76 76) u127 127)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5254 u100 100) u117 117),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u71 Z1167 71),(R Z6496 u28 28),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2425 u48 48) u63 63),(R Z7586 u116 116),(R (R Z2425 u48 48) u63 63),(R (R Z2425 u48 48) u63 63)⟩,Z3830⟩,⟨⟨(R u7 Z342 7),(R (R (R (R Z5583 u63 63) u93 93) u117 117) u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1472,Z6773,Z1472,Z1472⟩,⟨Z2741,(R Z7817 u116 116),Z2741,Z2741⟩,(R (R Z4470 u100 100) u102 102)⟩,⟨⟨(R u74 Z696 74),Z5777,(R u74 Z696 74),(R u74 Z696 74)⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z6865 u99 99),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,(R (R Z3097 u28 28) u64 64),(R (R Z4772 u76 76) u100 100)⟩,⟨⟨Z954,Z6212,Z954,Z954⟩,⟨(R u74 Z2166 74),Z7323,(R u74 Z2166 74),(R u74 Z2166 74)⟩,Z3522,(R Z4958 u109 109)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z5306 u63 63) u127 127),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u120 Z1217 120),Z6588,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u57 Z2512 57),(R Z7615 u99 99),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3876⟩,⟨⟨Z496,(R (R Z5642 u63 63) u127 127),Z496,Z496⟩,⟨(R Z1578 u63 63),Z6797,(R Z1578 u63 63),(R Z1578 u63 63)⟩,(R (R Z2849 u56 56) u63 63),(R (R Z4540 u102 102) u117 117)⟩,⟨⟨(R u71 Z740 71),(R (R Z5868 u63 63) u127 127),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1827,Z6950,Z1827,Z1827⟩,(R u126 Z3207 126),(R Z4828 u76 76)⟩,⟨⟨(R u20 Z986 20),Z6284,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z2214,(R Z7413 u28 28),Z2214,Z2214⟩,Z3615,Z4985⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z5467,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1352,(R Z6704 u116 116),Z1352,Z1352⟩,⟨(R (R Z2610 u116 116) u122 122),(R Z7672 u99 99),(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,(R Z4092 u109 109)⟩,⟨⟨Z564,(R (R Z5685 u100 100) u109 109),Z564,Z564⟩,⟨(R (R Z1632 u28 28) u64 64),(R Z6816 u116 116),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,(R u57 Z2948 57),(R (R (R Z4645 u63 63) u109 109) u127 127)⟩,⟨⟨Z787,Z6000,Z787,Z787⟩,⟨Z1897,(R Z7007 u116 116),Z1897,Z1897⟩,Z3373,(R Z4859 u76 76)⟩,⟨⟨Z1076,Z6356,Z1076,Z1076⟩,⟨Z2252,Z7498,Z2252,Z2252⟩,Z3668,(R Z5013 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z5027,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1098,(R Z6376 u99 99),Z1098,Z1098⟩,⟨(R Z2264 u48 48),Z7506,(R Z2264 u48 48),(R Z2264 u48 48)⟩,Z3710⟩,⟨⟨Z263,(R Z5483 u109 109),Z263,Z263⟩,⟨Z1360,Z6717,Z1360,Z1360⟩,⟨Z2620,(R Z7714 u99 99),Z2620,Z2620⟩,(R (R Z4120 u63 63) u127 127)⟩,⟨⟨Z602,(R (R (R Z5697 u63 63) u100 100) u127 127),Z602,Z602⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z6822 u99 99),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,(R u121 Z2958 121),(R Z4680 u117 117)⟩,⟨⟨Z811,(R Z6021 u116 116),Z811,Z811⟩,⟨Z1933,Z7184,Z1933,Z1933⟩,Z3384,(R (R Z4868 u76 76) u109 109)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z5231 u93 93) u117 117),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u7 Z1139 7),Z6448,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u62 Z2354 62),Z7567,(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3783⟩,⟨⟨(R u71 Z324 71),(R (R (R (R Z5541 u63 63) u93 93) u102 102) u127 127),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1393,Z6756,Z1393,Z1393⟩,⟨(R u20 Z2675 20),(R Z7769 u99 99),(R u20 Z2675 20),(R u20 Z2675 20)⟩,(R (R Z4392 u93 93) u109 109)⟩,⟨⟨Z654,(R Z5741 u102 102),Z654,Z654⟩,⟨Z1715,(R Z6849 u99 99),Z1715,Z1715⟩,(R u57 Z3034 57),(R Z4738 u76 76)⟩,⟨⟨(R u20 Z880 20),Z6100,(R u20 Z880 20),(R u20 Z880 20)⟩,⟨(R u121 Z2119 121),(R Z7274 u99 99),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3454,(R Z4926 u102 102)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5266 u102 102),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u71 Z1175 71),(R Z6528 u116 116),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u112 (R u104 Z2482 104) 112),(R Z7593 u28 28),(R u112 (R u104 Z2482 104) 112),(R u112 (R u104 Z2482 104) 112)⟩,Z3859⟩,⟨⟨(R u74 (R u65 Z418 65) 74),(R Z5592 u100 100),(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,⟨(R u62 Z1516 62),Z6780,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R u62 Z2781 62),(R (R Z7832 u99 99) u116 116),(R u62 Z2781 62),(R u62 Z2781 62)⟩,(R Z4496 u100 100)⟩,⟨⟨(R u7 Z713 7),(R (R (R Z5795 u63 63) u109 109) u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1779,(R Z6872 u116 116),Z1779,Z1779⟩,(R (R (R Z3123 u116 116) u122 122) u128 128),(R (R (R Z4783 u63 63) u76 76) u127 127)⟩,⟨⟨(R Z967 u84 84),Z6236,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u74 Z2177 74),Z7332,(R u74 Z2177 74),(R u74 Z2177 74)⟩,Z3531,(R (R Z4967 u93 93) u100 100)⟩⟩,⟨⟨⟨Z163,(R (R Z5419 u93 93) u100 100),Z163,Z163⟩,⟨(R u57 Z1254 57),Z6628,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u121 Z2542 121),Z7634,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3898⟩,⟨⟨Z518,(R (R (R Z5655 u100 100) u102 102) u109 109),Z518,Z518⟩,⟨(R (R Z1601 u93 93) u127 127),Z6803,(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,(R u120 Z2908 120),(R (R Z4587 u63 63) u127 127)⟩,⟨⟨(R u71 Z749 71),Z5956,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1838,Z6976,Z1838,Z1838⟩,Z3321,(R (R (R Z4838 u76 76) u100 100) u102 102)⟩,⟨⟨Z1027,Z6304,Z1027,Z1027⟩,⟨(R Z2237 u99 99),(R Z7466 u116 116),(R Z2237 u99 99),(R Z2237 u99 99)⟩,Z3620,(R Z4992 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z5035 u63 63) u109 109) u127 127),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1108,Z6400,Z1108,Z1108⟩,⟨(R u112 Z2280 112),(R Z7515 u99 99),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3733⟩,⟨⟨Z268,(R (R (R Z5505 u63 63) u117 117) u127 127),Z268,Z268⟩,⟨Z1370,Z6723,Z1370,Z1370⟩,⟨Z2635,(R (R Z7734 u28 28) u99 99),Z2635,Z2635⟩,(R Z4224 u109 109)⟩,⟨⟨Z609,(R (R (R (R Z5704 u63 63) u100 100) u117 117) u127 127),Z609,Z609⟩,⟨Z1659,(R Z6829 u28 28),Z1659,Z1659⟩,(R u121 Z2962 121),Z4704⟩,⟨⟨(R u65 Z843 65),Z6036,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u7 Z1990 7),(R Z7200 u116 116),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3390,(R (R (R Z4875 u63 63) u76 76) u127 127)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z5237,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u7 Z1146 7),Z6464,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u62 Z2367 62),Z7572,(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3805⟩,⟨⟨(R u71 Z330 71),(R (R (R Z5558 u63 63) u93 93) u127 127),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u90 Z1433 90),Z6761,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u20 Z2682 20),(R Z7794 u116 116),(R u20 Z2682 20),(R u20 Z2682 20)⟩,(R (R (R Z4418 u63 63) u93 93) u127 127)⟩,⟨⟨(R Z677 u10 10),(R (R (R (R Z5749 u63 63) u102 102) u117 117) u127 127),(R Z677 u10 10),(R Z677 u10 10)⟩,⟨Z1729,(R Z6854 u116 116),Z1729,Z1729⟩,(R u121 Z3058 121),(R Z4742 u76 76)⟩,⟨⟨(R u90 Z908 90),Z6184,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z2136,Z7308,Z2136,Z2136⟩,Z3470,Z4931⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5276 u63 63) u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u20 Z1193 20),(R Z6548 u28 28),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R u112 (R u104 Z2491 104) 112),(R Z7598 u99 99),(R u112 (R u104 Z2491 104) 112),(R u112 (R u104 Z2491 104) 112)⟩,Z3863⟩,⟨⟨(R u90 (R u74 Z472 74) 90),(R (R (R Z5607 u63 63) u102 102) u127 127),(R u90 (R u74 Z472 74) 90),(R u90 (R u74 Z472 74) 90)⟩,⟨Z1555,Z6785,Z1555,Z1555⟩,(R u126 (R u120 Z2809 120) 126),(R (R (R Z4511 u63 63) u100 100) u127 127)⟩,⟨⟨(R u7 Z720 7),(R (R (R Z5827 u63 63) u109 109) u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1789,(R Z6883 u116 116),Z1789,Z1789⟩,(R u62 (R u57 Z3131 57) 62),(R (R Z4813 u76 76) u93 93)⟩,⟨⟨(R u20 Z973 20),Z6252,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z2194,Z7349,Z2194,Z2194⟩,Z3589,(R Z4973 u93 93)⟩⟩,⟨⟨⟨Z194,(R Z5431 u100 100),Z194,Z194⟩,⟨(R u121 Z1276 121),(R Z6652 u99 99),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2582,(R Z7641 u116 116),Z2582,Z2582⟩,(R Z3999 u76 76)⟩,⟨⟨(R Z540 u76 76),(R (R (R (R Z5662 u63 63) u100 100) u102 102) u127 127),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R (R Z1605 u93 93) u127 127),Z6807,(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,(R u57 Z2938 57),(R (R Z4618 u63 63) u127 127)⟩,⟨⟨Z770,Z5972,Z770,Z770⟩,⟨Z1874,Z6984,Z1874,Z1874⟩,Z3328,(R (R Z4844 u76 76) u100 100)⟩,⟨⟨Z1044,(R Z6324 u99 99),Z1044,Z1044⟩,⟨(R Z2241 u99 99),Z7489,(R Z2241 u99 99),(R Z2241 u99 99)⟩,Z3645,(R (R (R Z5001 u63 63) u100 100) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z5053 u63 63) u117 117) u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1124 u94 94),(R Z6412 u28 28),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2304,(R (R Z7529 u28 28) u116 116),Z2304,Z2304⟩,Z3754⟩,⟨⟨(R Z294 u72 72),(R (R Z5513 u93 93) u109 109),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1375,Z6728,Z1375,Z1375⟩,⟨(R (R Z2662 u99 99) u116 116),(R Z7744 u28 28),(R (R Z2662 u99 99) u116 116),(R (R Z2662 u99 99) u116 116)⟩,(R (R Z4251 u63 63) u127 127)⟩,⟨⟨Z621,(R (R Z5713 u102 102) u117 117),Z621,Z621⟩,⟨(R u1 Z1674 1),(R Z6837 u116 116),(R u1 Z1674 1),(R u1 Z1674 1)⟩,(R u62 (R u57 Z2970 57) 62),(R Z4716 u117 117)⟩,⟨⟨(R u65 Z851 65),Z6052,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u7 Z1996 7),(R Z7217 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3427,(R (R (R Z4893 u63 63) u76 76) u127 127)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5248 u100 100),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u71 Z1161 71),Z6484,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u126 (R u112 Z2390 112) 126),(R Z7578 u28 28),(R u126 (R u112 Z2390 112) 126),(R u126 (R u112 Z2390 112) 126)⟩,Z3823⟩,⟨⟨(R u7 Z337 7),(R (R (R Z5576 u63 63) u93 93) u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1461,Z6768,Z1461,Z1461⟩,⟨Z2731,Z7812,Z2731,Z2731⟩,Z4448⟩,⟨⟨(R u74 Z683 74),(R Z5766 u109 109),(R u74 Z683 74),(R u74 Z683 74)⟩,⟨Z1758,Z6860,Z1758,Z1758⟩,(R Z3092 u64 64),(R Z4749 u76 76)⟩,⟨⟨(R u20 Z919 20),Z6200,(R u20 Z919 20),(R u20 Z919 20)⟩,⟨(R Z2160 u10 10),Z7320,(R Z2160 u10 10),(R Z2160 u10 10)⟩,Z3503,(R Z4952 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5290 u109 109),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1206 u56 56),Z6572,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R (R u112 Z2503 112) u128 128),(R Z7605 u99 99),(R (R u112 Z2503 112) u128 128),(R (R u112 Z2503 112) u128 128)⟩,Z3873⟩,⟨⟨(R u90 (R u74 Z486 74) 90),(R (R Z5624 u63 63) u127 127),(R u90 (R u74 Z486 74) 90),(R u90 (R u74 Z486 74) 90)⟩,⟨Z1564,Z6794,Z1564,Z1564⟩,Z2837,(R (R Z4524 u102 102) u109 109)⟩,⟨⟨(R u71 Z733 71),Z5855,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1821,Z6921,Z1821,Z1821⟩,(R (R u62 Z3194 62) u64 64),(R (R (R (R Z4825 u63 63) u76 76) u93 93) u127 127)⟩,⟨⟨(R u20 Z980 20),(R Z6268 u99 99),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z2206,Z7398,Z2206,Z2206⟩,Z3610,(R (R (R Z4978 u63 63) u93 93) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5458 u102 102),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u90 (R u74 Z1328 74) 90),Z6672,(R u90 (R u74 Z1328 74) 90),(R u90 (R u74 Z1328 74) 90)⟩,⟨Z2605,(R Z7658 u116 116),Z2605,Z2605⟩,(R Z4068 u93 93)⟩,⟨⟨Z551,(R (R Z5672 u100 100) u109 109),Z551,Z551⟩,⟨Z1614,(R Z6811 u99 99),Z1614,Z1614⟩,(R u57 Z2945 57),(R Z4632 u109 109)⟩,⟨⟨(R Z782 u48 48),Z5988,(R Z782 u48 48),(R Z782 u48 48)⟩,⟨Z1885,(R Z6992 u28 28),Z1885,Z1885⟩,Z3353,(R (R (R Z4851 u76 76) u102 102) u109 109)⟩,⟨⟨(R (R Z1073 u93 93) u117 117),(R Z6344 u116 116),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z2246,(R Z7494 u99 99),Z2246,Z2246⟩,Z3661,(R (R Z5008 u102 102) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5222 u93 93),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1129,Z6428,Z1129,Z1129⟩,⟨Z2316,Z7540,Z2316,Z2316⟩,Z3776⟩,⟨⟨(R Z298 u102 102),(R (R (R Z5524 u93 93) u100 100) u109 109),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1389,Z6752,Z1389,Z1389⟩,⟨Z2668,(R (R Z7753 u28 28) u99 99),Z2668,Z2668⟩,Z4348⟩,⟨⟨(R (R Z649 u93 93) u109 109),(R (R Z5727 u102 102) u109 109),(R (R Z649 u93 93) u109 109),(R (R Z649 u93 93) u109 109)⟩,⟨(R u65 Z1695 65),(R (R Z6841 u28 28) u99 99),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u57 Z3021 57),(R (R Z4731 u63 63) u127 127)⟩,⟨⟨Z859,Z6068,Z859,Z859⟩,⟨(R u57 Z2089 57),(R Z7246 u116 116),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3445,Z4922⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R Z5256 u100 100),(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R u71 Z1169 71),Z6500,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z2426 u48 48) u63 63),(R Z7588 u28 28),(R (R Z2426 u48 48) u63 63),(R (R Z2426 u48 48) u63 63)⟩,Z3833⟩,⟨⟨Z387,(R (R (R Z5586 u63 63) u93 93) u127 127),Z387,Z387⟩,⟨(R u62 Z1504 62),Z6775,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2744,(R (R Z7821 u99 99) u116 116),Z2744,Z2744⟩,(R (R Z4471 u100 100) u102 102)⟩,⟨⟨(R Z702 u94 94),(R (R Z5778 u63 63) u127 127),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R Z1762 u100 100),(R Z6866 u99 99),(R Z1762 u100 100),(R Z1762 u100 100)⟩,Z3107,(R (R Z4773 u76 76) u102 102)⟩,⟨⟨Z958,Z6220,Z958,Z958⟩,⟨Z2167,(R Z7325 u99 99),Z2167,Z2167⟩,Z3524,Z4960⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5308 u117 117),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u120 Z1223 120),Z6592,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u57 Z2515 57),(R (R Z7616 u99 99) u116 116),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3877⟩,⟨⟨Z499,(R (R Z5646 u63 63) u127 127),Z499,Z499⟩,⟨(R Z1579 u63 63),Z6798,(R Z1579 u63 63),(R Z1579 u63 63)⟩,(R (R Z2850 u56 56) u63 63),(R Z4548 u102 102)⟩,⟨⟨(R u71 Z742 71),Z5886,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1828,Z6955,Z1828,Z1828⟩,(R (R u126 (R (R Z3210 u94 94) u122 122) 126) u128 128),(R Z4829 u76 76)⟩,⟨⟨(R u20 Z989 20),(R Z6288 u116 116),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨Z2219,(R Z7449 u28 28),Z2219,Z2219⟩,Z3616,(R Z4987 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z5472 u63 63) u127 127),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1353,Z6708,Z1353,Z1353⟩,⟨(R Z2611 u122 122),(R Z7688 u28 28),(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z4100⟩,⟨⟨(R (R Z569 u10 10) u28 28),(R (R (R (R Z5686 u63 63) u100 100) u109 109) u127 127),(R (R Z569 u10 10) u28 28),(R (R Z569 u10 10) u28 28)⟩,⟨Z1637,Z6817,Z1637,Z1637⟩,(R u121 Z2954 121),(R (R (R Z4646 u63 63) u109 109) u127 127)⟩,⟨⟨(R u112 Z788 112),(R Z6004 u99 99),(R u112 Z788 112),(R u112 Z788 112)⟩,⟨(R (R (R Z1919 u102 102) u103 103) u109 109),(R Z7025 u116 116),(R (R (R Z1919 u102 102) u103 103) u109 109),(R (R (R Z1919 u102 102) u103 103) u109 109)⟩,Z3375,(R (R Z4860 u76 76) u109 109)⟩,⟨⟨Z1077,Z6360,Z1077,Z1077⟩,⟨Z2256,(R Z7499 u116 116),Z2256,Z2256⟩,Z3670,(R Z5017 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5028 u63 63) u127 127),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1100,Z6380,Z1100,Z1100⟩,⟨(R u112 Z2269 112),Z7508,(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3713⟩,⟨⟨Z265,(R (R (R Z5487 u63 63) u109 109) u127 127),Z265,Z265⟩,⟨Z1361,Z6719,Z1361,Z1361⟩,⟨Z2623,(R (R Z7716 u99 99) u116 116),Z2623,Z2623⟩,(R Z4197 u93 93)⟩,⟨⟨Z603,(R Z5700 u100 100),Z603,Z603⟩,⟨(R (R Z1655 u94 94) u128 128),Z6823,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,(R u121 Z2959 121),Z4688⟩,⟨⟨(R u1 Z817 1),(R Z6023 u116 116),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1934,Z7185,Z1934,Z1934⟩,Z3385,(R Z4870 u76 76)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z5234 u63 63) u93 93) u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u7 Z1141 7),Z6452,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u62 Z2356 62),(R Z7568 u28 28),(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3789⟩,⟨⟨(R u71 Z325 71),(R (R Z5547 u93 93) u117 117),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u90 Z1421 90),(R Z6757 u99 99),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u20 Z2676 20),(R Z7774 u116 116),(R u20 Z2676 20),(R u20 Z2676 20)⟩,(R Z4400 u93 93)⟩,⟨⟨Z656,(R (R (R Z5742 u63 63) u102 102) u127 127),Z656,Z656⟩,⟨Z1723,Z6850,Z1723,Z1723⟩,(R u121 Z3046 121),(R (R Z4739 u76 76) u100 100)⟩,⟨⟨(R u90 Z895 90),Z6172,(R u90 Z895 90),(R u90 Z895 90)⟩,⟨(R u121 Z2123 121),(R (R Z7276 u99 99) u116 116),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3456,Z4927⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z5267 u63 63) u102 102) u127 127),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1177,Z6532,Z1177,Z1177⟩,⟨(R u112 (R u104 Z2485 104) 112),(R Z7594 u28 28),(R u112 (R u104 Z2485 104) 112),(R u112 (R u104 Z2485 104) 112)⟩,Z3860⟩,⟨⟨(R u74 (R u65 Z421 65) 74),(R Z5596 u100 100),(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,⟨(R u62 Z1520 62),Z6781,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u62 Z2789 62),(R Z7849 u116 116),(R u62 Z2789 62),(R u62 Z2789 62)⟩,(R Z4508 u100 100)⟩,⟨⟨(R u7 Z714 7),Z5805,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1782,Z6878,Z1782,Z1782⟩,Z3124,(R (R Z4801 u76 76) u100 100)⟩,⟨⟨(R Z968 u84 84),Z6240,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u74 Z2180 74),(R Z7333 u28 28),(R u74 Z2180 74),(R u74 Z2180 74)⟩,Z3534,(R (R Z4968 u93 93) u102 102)⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),(R Z5426 u93 93),(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z6632 u99 99),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R u121 Z2547 121),(R Z7636 u99 99),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3966⟩,⟨⟨Z519,(R (R Z5658 u100 100) u102 102),Z519,Z519⟩,⟨(R (R Z1602 u93 93) u127 127),(R Z6804 u116 116),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,(R u120 (R u104 Z2914 104) 120),(R Z4590 u109 109)⟩,⟨⟨(R u71 Z751 71),Z5964,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1844 u40 40),Z6978,(R Z1844 u40 40),(R Z1844 u40 40)⟩,Z3322,(R (R Z4840 u76 76) u100 100)⟩,⟨⟨Z1032,Z6308,Z1032,Z1032⟩,⟨Z2238,(R (R Z7472 u99 99) u116 116),Z2238,Z2238⟩,Z3632,(R (R Z4994 u100 100) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5046 u63 63) u127 127),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1114,Z6404,Z1114,Z1114⟩,⟨(R (R Z2292 u76 76) u100 100),Z7518,(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,Z3739⟩,⟨⟨Z269,(R (R Z5508 u63 63) u127 127),Z269,Z269⟩,⟨Z1372,(R Z6724 u99 99),Z1372,Z1372⟩,⟨Z2637,(R Z7737 u28 28),Z2637,Z2637⟩,Z4232⟩,⟨⟨Z615,(R (R (R Z5707 u63 63) u100 100) u127 127),Z615,Z615⟩,⟨(R u1 Z1663 1),Z6830,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u121 Z2963 121),(R (R Z4706 u63 63) u127 127)⟩,⟨⟨(R u65 Z845 65),Z6040,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u7 Z1992 7),Z7203,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3422,(R (R Z4881 u76 76) u109 109)⟩⟩,⟨⟨⟨Z35,Z5245,Z35,Z35⟩,⟨(R u7 Z1148 7),(R Z6468 u99 99),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u62 Z2368 62),Z7575,(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3806⟩,⟨⟨(R (R (R u71 Z333 71) u72 72) u103 103),(R (R (R Z5562 u93 93) u109 109) u117 117),(R (R (R u71 Z333 71) u72 72) u103 103),(R (R (R u71 Z333 71) u72 72) u103 103)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z6762 u116 116),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u20 Z2686 20),(R Z7799 u99 99),(R u20 Z2686 20),(R u20 Z2686 20)⟩,(R (R (R Z4420 u63 63) u93 93) u127 127)⟩,⟨⟨(R Z678 u10 10),(R (R (R Z5752 u63 63) u102 102) u127 127),(R Z678 u10 10),(R Z678 u10 10)⟩,⟨Z1734,(R Z6856 u99 99),Z1734,Z1734⟩,(R u121 Z3059 121),(R (R Z4743 u76 76) u109 109)⟩,⟨⟨(R u90 Z910 90),Z6188,(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z2141,Z7309,Z2141,Z2141⟩,Z3471,Z4932⟩⟩,⟨⟨⟨Z88,Z5283,Z88,Z88⟩,⟨(R u20 Z1194 20),(R Z6560 u28 28),(R u20 Z1194 20),(R u20 Z1194 20)⟩,⟨(R u112 Z2493 112),Z7599,(R u112 Z2493 112),(R u112 Z2493 112)⟩,Z3864⟩,⟨⟨(R u90 (R u74 Z476 74) 90),Z5608,(R u90 (R u74 Z476 74) 90),(R u90 (R u74 Z476 74) 90)⟩,⟨Z1556,(R Z6786 u99 99),Z1556,Z1556⟩,(R u126 (R u120 Z2813 120) 126),(R (R (R Z4512 u63 63) u100 100) u127 127)⟩,⟨⟨(R u7 Z722 7),(R (R Z5828 u109 109) u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1790,Z6918,Z1790,Z1790⟩,(R u62 Z3181 62),(R (R (R Z4815 u76 76) u93 93) u102 102)⟩,⟨⟨(R u20 Z974 20),(R Z6256 u28 28),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z2196,(R (R Z7360 u28 28) u116 116),Z2196,Z2196⟩,Z3591,(R Z4974 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5437,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u121 Z1277 121),Z6660,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2586,(R (R Z7650 u28 28) u116 116),Z2586,Z2586⟩,(R Z4028 u76 76)⟩,⟨⟨(R Z541 u76 76),(R Z5666 u100 100),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1606,(R Z6808 u28 28),Z1606,Z1606⟩,(R u57 Z2939 57),(R (R Z4619 u63 63) u127 127)⟩,⟨⟨Z775,Z5976,Z775,Z775⟩,⟨Z1876,(R Z6985 u99 99),Z1876,Z1876⟩,Z3337,(R (R Z4847 u76 76) u100 100)⟩,⟨⟨Z1046,Z6328,Z1046,Z1046⟩,⟨Z2242,Z7490,Z2242,Z2242⟩,Z3647,(R Z5002 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5056 u63 63) u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1126 u94 94),Z6416,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2308,Z7531,Z2308,Z2308⟩,Z3756⟩,⟨⟨(R (R Z295 u72 72) u102 102),(R (R Z5517 u93 93) u117 117),(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨Z1376,(R Z6729 u116 116),Z1376,Z1376⟩,⟨(R (R Z2663 u99 99) u116 116),(R (R Z7746 u28 28) u116 116),(R (R Z2663 u99 99) u116 116),(R (R Z2663 u99 99) u116 116)⟩,(R (R Z4252 u63 63) u127 127)⟩,⟨⟨Z623,(R Z5715 u102 102),Z623,Z623⟩,⟨(R u1 Z1675 1),Z6838,(R u1 Z1675 1),(R u1 Z1675 1)⟩,(R u62 (R u57 Z2971 57) 62),(R (R (R Z4718 u63 63) u117 117) u127 127)⟩,⟨⟨(R u65 Z853 65),Z6056,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u7 Z1997 7),(R Z7220 u99 99),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3437,(R (R (R Z4897 u63 63) u76 76) u127 127)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5252 u100 100),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u71 Z1163 71),(R Z6488 u116 116),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2401,(R Z7581 u99 99),Z2401,Z2401⟩,Z3824⟩,⟨⟨(R u7 Z339 7),(R (R Z5577 u93 93) u117 117),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1469,Z6770,Z1469,Z1469⟩,⟨Z2732,(R Z7813 u116 116),Z2732,Z2732⟩,Z4464⟩,⟨⟨(R u74 Z689 74),(R (R (R Z5767 u63 63) u109 109) u127 127),(R u74 Z689 74),(R u74 Z689 74)⟩,⟨(R (R Z1759 u100 100) u102 102),(R Z6861 u116 116),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,(R (R Z3093 u28 28) u64 64),(R (R (R Z4750 u63 63) u76 76) u127 127)⟩,⟨⟨(R u20 Z926 20),Z6204,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R Z2161 u10 10),Z7321,(R Z2161 u10 10),(R Z2161 u10 10)⟩,Z3515,Z4953⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5299 u117 117),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1210,(R Z6576 u99 99),Z1210,Z1210⟩,⟨Z2507,(R Z7610 u116 116),Z2507,Z2507⟩,Z3874⟩,⟨⟨(R (R u74 Z488 74) u76 76),(R (R Z5628 u109 109) u117 117),(R (R u74 Z488 74) u76 76),(R (R u74 Z488 74) u76 76)⟩,⟨Z1574,Z6795,Z1574,Z1574⟩,Z2838,(R Z4530 u102 102)⟩,⟨⟨(R u71 Z736 71),(R (R (R Z5859 u63 63) u117 117) u127 127),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1822,Z6940,Z1822,Z1822⟩,(R u126 Z3197 126),(R (R Z4826 u76 76) u100 100)⟩,⟨⟨(R u20 Z982 20),Z6272,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z2207,Z7399,Z2207,Z2207⟩,Z3611,(R Z4979 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z5463 u63 63) u102 102) u127 127),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R Z6696 u116 116),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨(R (R Z2607 u116 116) u122 122),(R Z7665 u116 116),(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,Z4069⟩,⟨⟨Z553,(R Z5674 u100 100),Z553,Z553⟩,⟨(R (R Z1628 u28 28) u64 64),Z6814,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,(R u57 Z2946 57),(R (R Z4636 u109 109) u117 117)⟩,⟨⟨(R Z783 u48 48),(R Z5992 u28 28),(R Z783 u48 48),(R Z783 u48 48)⟩,⟨Z1888,(R (R Z6999 u28 28) u116 116),Z1888,Z1888⟩,Z3355,(R (R Z4857 u76 76) u102 102)⟩,⟨⟨(R (R Z1074 u93 93) u117 117),Z6348,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z2250,Z7495,Z2250,Z2250⟩,Z3663,(R Z5010 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5224 u93 93) u102 102),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u7 Z1132 7),Z6436,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2319,(R (R Z7550 u99 99) u116 116),Z2319,Z2319⟩,Z3778⟩,⟨⟨(R u7 Z305 7),(R (R Z5527 u93 93) u100 100),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1390,Z6753,Z1390,Z1390⟩,⟨Z2669,(R (R Z7764 u28 28) u116 116),Z2669,Z2669⟩,Z4364⟩,⟨⟨(R (R Z650 u93 93) u109 109),(R (R Z5730 u102 102) u109 109),(R (R Z650 u93 93) u109 109),(R (R Z650 u93 93) u109 109)⟩,⟨(R u65 Z1703 65),(R Z6844 u28 28),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u57 Z3022 57),(R (R Z4732 u63 63) u127 127)⟩,⟨⟨Z864,(R Z6076 u99 99),Z864,Z864⟩,⟨(R u57 Z2095 57),(R Z7253 u28 28),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3446,(R Z4923 u93 93)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z5257 u63 63) u100 100) u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u71 Z1171 71),(R Z6508 u99 99),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2427 u63 63),(R Z7589 u28 28),(R Z2427 u63 63),(R Z2427 u63 63)⟩,Z3835⟩,⟨⟨(R u1 Z398 1),(R (R Z5587 u100 100) u102 102),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u62 Z1509 62),Z6776,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2772,(R Z7827 u99 99),Z2772,Z2772⟩,(R Z4475 u100 100)⟩,⟨⟨Z705,(R Z5784 u117 117),Z705,Z705⟩,⟨(R (R Z1764 u100 100) u102 102),(R (R Z6867 u99 99) u116 116),(R (R Z1764 u100 100) u102 102),(R (R Z1764 u100 100) u102 102)⟩,(R (R (R Z3118 u116 116) u122 122) u128 128),(R Z4774 u76 76)⟩,⟨⟨Z961,Z6224,Z961,Z961⟩,⟨(R u74 Z2169 74),Z7326,(R u74 Z2169 74),(R u74 Z2169 74)⟩,Z3525,Z4961⟩⟩,⟨⟨⟨Z141,(R (R (R Z5309 u63 63) u117 117) u127 127),Z141,Z141⟩,⟨(R (R Z1229 u72 72) u84 84),(R Z6596 u116 116),(R (R Z1229 u72 72) u84 84),(R (R Z1229 u72 72) u84 84)⟩,⟨(R u57 Z2518 57),(R Z7628 u116 116),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3878⟩,⟨⟨Z503,(R (R (R Z5649 u63 63) u117 117) u127 127),Z503,Z503⟩,⟨Z1584,(R Z6799 u99 99),Z1584,Z1584⟩,(R u120 Z2858 120),Z4554⟩,⟨⟨(R u71 Z745 71),Z5902,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1832,(R Z6957 u116 116),Z1832,Z1832⟩,Z3318,(R (R Z4830 u76 76) u109 109)⟩,⟨⟨(R (R u20 Z994 20) u28 28),Z6292,(R (R u20 Z994 20) u28 28),(R (R u20 Z994 20) u28 28)⟩,⟨Z2222,(R (R Z7451 u28 28) u116 116),Z2222,Z2222⟩,Z3617,Z4989⟩⟩,⟨⟨⟨Z247,Z5476,Z247,Z247⟩,⟨Z1355,(R Z6712 u116 116),Z1355,Z1355⟩,⟨(R (R Z2612 u116 116) u122 122),(R (R Z7695 u28 28) u116 116),(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩,(R Z4108 u117 117)⟩,⟨⟨(R Z571 u28 28),(R Z5693 u100 100),(R Z571 u28 28),(R Z571 u28 28)⟩,⟨Z1638,Z6818,Z1638,Z1638⟩,(R u121 Z2955 121),(R (R (R Z4647 u63 63) u109 109) u127 127)⟩,⟨⟨(R u112 Z794 112),Z6008,(R u112 Z794 112),(R u112 Z794 112)⟩,⟨(R (R (R (R Z1921 u102 102) u103 103) u109 109) u117 117),(R Z7032 u116 116),(R (R (R (R Z1921 u102 102) u103 103) u109 109) u117 117),(R (R (R (R Z1921 u102 102) u103 103) u109 109) u117 117)⟩,Z3376,(R Z4863 u76 76)⟩,⟨⟨Z1079,(R Z6364 u28 28),Z1079,Z1079⟩,⟨Z2257,Z7500,Z2257,Z2257⟩,Z3675,Z5019⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5032 u109 109) u117 117),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1103,Z6392,Z1103,Z1103⟩,⟨Z2271,(R Z7510 u116 116),Z2271,Z2271⟩,Z3716⟩,⟨⟨Z266,(R (R Z5498 u63 63) u127 127),Z266,Z266⟩,⟨(R Z1363 u28 28),Z6720,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2632,(R Z7728 u116 116),Z2632,Z2632⟩,(R Z4200 u93 93)⟩,⟨⟨Z605,(R (R (R Z5701 u63 63) u100 100) u127 127),Z605,Z605⟩,⟨(R (R Z1656 u94 94) u128 128),Z6826,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,(R u121 Z2960 121),(R (R Z4691 u63 63) u127 127)⟩,⟨⟨(R u1 Z823 1),(R Z6024 u116 116),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1942,(R Z7192 u28 28),Z1942,Z1942⟩,Z3386,(R (R Z4872 u76 76) u117 117)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5235 u100 100),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u7 Z1143 7),(R Z6456 u28 28),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u62 Z2358 62),Z7569,(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3801⟩,⟨⟨(R u71 Z327 71),(R (R (R Z5550 u63 63) u93 93) u127 127),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u90 Z1424 90),Z6758,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2680,(R (R Z7780 u99 99) u116 116),Z2680,Z2680⟩,(R (R Z4408 u93 93) u117 117)⟩,⟨⟨(R Z675 u10 10),(R (R (R Z5746 u63 63) u102 102) u127 127),(R Z675 u10 10),(R Z675 u10 10)⟩,⟨Z1724,Z6852,Z1724,Z1724⟩,(R u121 Z3047 121),(R (R Z4740 u76 76) u102 102)⟩,⟨⟨Z897,Z6176,Z897,Z897⟩,⟨(R u121 Z2125 121),(R Z7288 u116 116),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3458,Z4928⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),(R Z5273 u117 117),(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨Z1182,(R Z6536 u28 28),Z1182,Z1182⟩,⟨(R u112 Z2487 112),(R (R Z7595 u28 28) u116 116),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3861⟩,⟨⟨(R u74 (R u65 Z422 65) 74),(R (R (R Z5597 u63 63) u100 100) u127 127),(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,⟨Z1553,(R Z6783 u28 28),Z1553,Z1553⟩,(R u62 Z2790 62),(R (R (R Z4509 u63 63) u100 100) u127 127)⟩,⟨⟨(R u7 Z716 7),(R (R Z5810 u63 63) u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1787,(R Z6879 u116 116),Z1787,Z1787⟩,(R u62 (R u57 Z3129 57) 62),(R Z4807 u76 76)⟩,⟨⟨Z969,Z6244,Z969,Z969⟩,⟨(R Z2183 u122 122),(R Z7341 u116 116),(R Z2183 u122 122),(R Z2183 u122 122)⟩,Z3550,(R Z4970 u93 93)⟩⟩,⟨⟨⟨(R (R (R Z189 u72 72) u76 76) u100 100),(R (R Z5427 u93 93) u117 117),(R (R (R Z189 u72 72) u76 76) u100 100),(R (R (R Z189 u72 72) u76 76) u100 100)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z6644 u99 99),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R u121 Z2548 121),Z7637,(R u121 Z2548 121),(R u121 Z2548 121)⟩,(R Z3983 u76 76)⟩,⟨⟨Z535,(R (R (R Z5659 u100 100) u102 102) u117 117),Z535,Z535⟩,⟨(R (R Z1603 u93 93) u127 127),Z6805,(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,(R u120 (R u104 Z2920 104) 120),Z4602⟩,⟨⟨Z754,Z5968,Z754,Z754⟩,⟨Z1871,(R Z6980 u116 116),Z1871,Z1871⟩,Z3325,(R (R (R Z4841 u76 76) u100 100) u109 109)⟩,⟨⟨Z1038,(R Z6312 u28 28),Z1038,Z1038⟩,⟨(R Z2239 u99 99),Z7475,(R Z2239 u99 99),(R Z2239 u99 99)⟩,Z3642,(R Z4996 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5050 u63 63) u127 127),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1118,Z6408,Z1118,Z1118⟩,⟨Z2296,(R Z7520 u116 116),Z2296,Z2296⟩,Z3742⟩,⟨⟨Z270,(R (R Z5509 u93 93) u100 100),Z270,Z270⟩,⟨Z1373,Z6725,Z1373,Z1373⟩,⟨(R (R Z2660 u99 99) u116 116),(R (R Z7739 u28 28) u116 116),(R (R Z2660 u99 99) u116 116),(R (R Z2660 u99 99) u116 116)⟩,(R Z4240 u117 117)⟩,⟨⟨Z618,(R (R Z5709 u102 102) u109 109),Z618,Z618⟩,⟨(R u1 Z1666 1),(R Z6832 u99 99),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R (R u121 Z2964 121) u122 122),(R (R Z4707 u63 63) u127 127)⟩,⟨⟨(R u65 Z847 65),Z6044,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u7 Z1993 7),Z7211,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3424,(R (R (R (R Z4882 u63 63) u76 76) u109 109) u127 127)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5246 u63 63) u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u7 Z1149 7),Z6472,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2370 u48 48),(R Z7576 u116 116),(R Z2370 u48 48),(R Z2370 u48 48)⟩,Z3808⟩,⟨⟨(R u7 Z335 7),(R (R (R (R Z5565 u63 63) u93 93) u109 109) u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1450,Z6766,Z1450,Z1450⟩,⟨Z2722,(R (R Z7801 u99 99) u116 116),Z2722,Z2722⟩,(R Z4423 u100 100)⟩,⟨⟨(R u74 Z679 74),Z5759,(R u74 Z679 74),(R u74 Z679 74)⟩,⟨Z1736,Z6857,Z1736,Z1736⟩,(R u121 Z3060 121),(R Z4745 u76 76)⟩,⟨⟨(R Z913 u84 84),Z6192,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z2157,(R Z7313 u99 99),Z2157,Z2157⟩,Z3472,Z4935⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z5284 u63 63) u127 127),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1196,(R (R Z6564 u28 28) u116 116),Z1196,Z1196⟩,⟨(R u112 (R u104 Z2495 104) 112),Z7602,(R u112 (R u104 Z2495 104) 112),(R u112 (R u104 Z2495 104) 112)⟩,Z3866⟩,⟨⟨(R u90 (R u74 Z483 74) 90),Z5615,(R u90 (R u74 Z483 74) 90),(R u90 (R u74 Z483 74) 90)⟩,⟨Z1558,(R Z6791 u116 116),Z1558,Z1558⟩,(R u126 Z2816 126),(R Z4514 u102 102)⟩,⟨⟨(R u7 Z723 7),(R (R (R Z5831 u63 63) u109 109) u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1791,Z6919,Z1791,Z1791⟩,(R u62 Z3191 62),(R (R (R Z4818 u76 76) u93 93) u109 109)⟩,⟨⟨(R u20 Z976 20),Z6260,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z2198,Z7367,Z2198,Z2198⟩,Z3595,(R (R Z4975 u93 93) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5442 u63 63) u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u90 (R u74 Z1317 74) 90),Z6664,(R u90 (R u74 Z1317 74) 90),(R u90 (R u74 Z1317 74) 90)⟩,⟨Z2592,Z7652,Z2592,Z2592⟩,(R (R (R Z4047 u63 63) u76 76) u127 127)⟩,⟨⟨(R Z543 u76 76),(R Z5670 u100 100),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1608,Z6809,Z1608,Z1608⟩,(R u57 Z2940 57),(R (R Z4620 u63 63) u127 127)⟩,⟨⟨Z779,Z5980,Z779,Z779⟩,⟨Z1877,Z6988,Z1877,Z1877⟩,Z3351,(R (R (R (R Z4848 u63 63) u76 76) u100 100) u127 127)⟩,⟨⟨Z1049,Z6336,Z1049,Z1049⟩,⟨Z2244,(R Z7491 u28 28),Z2244,Z2244⟩,Z3651,(R (R Z5004 u102 102) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5211 u102 102),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1127 u94 94),Z6420,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2310,Z7535,Z2310,Z2310⟩,Z3763⟩,⟨⟨(R (R Z296 u72 72) u102 102),(R (R (R Z5520 u63 63) u93 93) u127 127),(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨Z1384,Z6748,Z1384,Z1384⟩,⟨(R (R Z2664 u99 99) u116 116),(R (R Z7750 u28 28) u99 99),(R (R Z2664 u99 99) u116 116),(R (R Z2664 u99 99) u116 116)⟩,(R Z4316 u93 93)⟩,⟨⟨Z625,(R (R (R Z5716 u63 63) u102 102) u127 127),Z625,Z625⟩,⟨(R u65 Z1692 65),(R Z6839 u28 28),(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z3018,(R (R (R Z4719 u63 63) u117 117) u127 127)⟩,⟨⟨(R u65 Z854 65),Z6060,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z2083,Z7232,Z2083,Z2083⟩,Z3441,(R (R (R (R Z4900 u63 63) u76 76) u117 117) u127 127)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5253 u100 100),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u71 Z1165 71),Z6492,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2412,Z7584,Z2412,Z2412⟩,Z3825⟩,⟨⟨(R u7 Z340 7),(R (R (R Z5580 u63 63) u93 93) u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1470,(R Z6772 u99 99),Z1470,Z1470⟩,⟨Z2735,(R Z7815 u116 116),Z2735,Z2735⟩,(R (R Z4467 u63 63) u127 127)⟩,⟨⟨(R u74 Z691 74),Z5774,(R u74 Z691 74),(R u74 Z691 74)⟩,⟨(R (R Z1760 u100 100) u102 102),(R Z6863 u99 99),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,(R (R Z3094 u28 28) u64 64),(R Z4771 u76 76)⟩,⟨⟨Z943,(R Z6208 u99 99),Z943,Z943⟩,⟨(R Z2162 u10 10),(R Z7322 u28 28),(R Z2162 u10 10),(R Z2162 u10 10)⟩,Z3519,Z4956⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z5301,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u120 Z1212 120),Z6580,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u57 Z2509 57),(R Z7614 u99 99),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3875⟩,⟨⟨Z493,(R (R (R Z5631 u63 63) u109 109) u127 127),Z493,Z493⟩,⟨(R Z1577 u63 63),(R Z6796 u28 28),(R Z1577 u63 63),(R Z1577 u63 63)⟩,(R Z2848 u56 56),(R Z4532 u102 102)⟩,⟨⟨(R u71 Z739 71),(R (R Z5862 u63 63) u127 127),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1826,Z6947,Z1826,Z1826⟩,(R u126 Z3198 126),(R (R Z4827 u76 76) u102 102)⟩,⟨⟨(R u20 Z983 20),Z6280,(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z2213,(R Z7409 u116 116),Z2213,Z2213⟩,Z3613,(R Z4983 u109 109)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5465 u109 109),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1341,Z6700,Z1341,Z1341⟩,⟨(R (R Z2608 u116 116) u122 122),(R (R Z7671 u99 99) u116 116),(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩,(R Z4080 u102 102)⟩,⟨⟨Z555,(R (R (R Z5679 u63 63) u100 100) u127 127),Z555,Z555⟩,⟨(R (R Z1629 u28 28) u64 64),Z6815,(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,(R u57 Z2947 57),(R Z4644 u109 109)⟩,⟨⟨(R Z784 u48 48),Z5996,(R Z784 u48 48),(R Z784 u48 48)⟩,⟨Z1893,Z7001,Z1893,Z1893⟩,Z3372,(R (R (R (R Z4858 u63 63) u76 76) u102 102) u127 127)⟩,⟨⟨(R (R Z1075 u93 93) u117 117),Z6352,(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z2251,Z7497,Z2251,Z2251⟩,Z3666,(R (R (R Z5011 u63 63) u102 102) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5227 u93 93) u109 109),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u7 Z1135 7),Z6440,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2320,(R Z7562 u116 116),Z2320,Z2320⟩,Z3780⟩,⟨⟨(R u7 Z315 7),(R (R (R (R Z5531 u63 63) u93 93) u100 100) u127 127),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1391,(R Z6754 u28 28),Z1391,Z1391⟩,⟨(R u20 Z2670 20),(R (R Z7766 u28 28) u116 116),(R u20 Z2670 20),(R u20 Z2670 20)⟩,(R (R Z4367 u63 63) u127 127)⟩,⟨⟨(R (R Z651 u93 93) u109 109),(R (R (R (R Z5731 u63 63) u102 102) u109 109) u127 127),(R (R Z651 u93 93) u109 109),(R (R Z651 u93 93) u109 109)⟩,⟨(R u65 Z1704 65),(R (R Z6846 u28 28) u116 116),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u57 Z3032 57),(R Z4734 u76 76)⟩,⟨⟨(R u20 Z868 20),Z6080,(R u20 Z868 20),(R u20 Z868 20)⟩,⟨(R u121 Z2112 121),(R Z7258 u99 99),(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3451,Z4924⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5258 u102 102),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u71 Z1172 71),Z6512,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u112 Z2434 112),(R (R Z7590 u28 28) u99 99),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3854⟩,⟨⟨(R u1 Z402 1),(R Z5588 u100 100),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u62 Z1510 62),(R Z6777 u116 116),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u62 Z2777 62),(R (R Z7828 u99 99) u116 116),(R u62 Z2777 62),(R u62 Z2777 62)⟩,(R (R Z4484 u100 100) u109 109)⟩,⟨⟨(R u7 Z707 7),(R (R (R Z5785 u63 63) u117 117) u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1770,(R Z6868 u99 99),Z1770,Z1770⟩,(R (R (R Z3119 u116 116) u122 122) u128 128),(R Z4778 u76 76)⟩,⟨⟨(R Z964 u84 84),(R Z6228 u116 116),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u74 Z2171 74),Z7329,(R u74 Z2171 74),(R u74 Z2171 74)⟩,Z3527,(R (R Z4965 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u20 Z158 20),(R (R Z5312 u63 63) u127 127),(R u20 Z158 20),(R u20 Z158 20)⟩,⟨Z1235,Z6600,Z1235,Z1235⟩,⟨(R u121 Z2535 121),(R Z7632 u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3879⟩,⟨⟨Z514,(R (R Z5652 u63 63) u127 127),Z514,Z514⟩,⟨Z1585,Z6800,Z1585,Z1585⟩,(R (R (R Z2877 u103 103) u117 117) u127 127),Z4566⟩,⟨⟨(R u71 Z746 71),Z5910,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1833,(R Z6961 u28 28),Z1833,Z1833⟩,Z3319,(R Z4832 u76 76)⟩,⟨⟨(R (R u20 Z996 20) u28 28),Z6296,(R (R u20 Z996 20) u28 28),(R (R u20 Z996 20) u28 28)⟩,⟨Z2225,(R Z7459 u116 116),Z2225,Z2225⟩,Z3618,(R (R Z4990 u63 63) u127 127)⟩⟩,⟨⟨⟨Z261,(R (R Z5480 u63 63) u127 127),Z261,Z261⟩,⟨Z1358,Z6714,Z1358,Z1358⟩,⟨Z2613,(R Z7703 u116 116),Z2613,Z2613⟩,Z4116⟩,⟨⟨(R (R Z572 u10 10) u28 28),(R (R Z5694 u100 100) u117 117),(R (R Z572 u10 10) u28 28),(R (R Z572 u10 10) u28 28)⟩,⟨Z1640,(R Z6819 u28 28),Z1640,Z1640⟩,(R u121 Z2956 121),(R (R (R Z4648 u63 63) u109 109) u127 127)⟩,⟨⟨(R u112 Z800 112),Z6016,(R u112 Z800 112),(R u112 Z800 112)⟩,⟨(R (R (R Z1923 u103 103) u109 109) u117 117),Z7175,(R (R (R Z1923 u103 103) u109 109) u117 117),(R (R (R Z1923 u103 103) u109 109) u117 117)⟩,Z3378,(R Z4866 u76 76)⟩,⟨⟨Z1082,Z6368,Z1082,Z1082⟩,⟨Z2258,Z7501,Z2258,Z2258⟩,Z3677,(R (R Z5020 u63 63) u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22521 ok22521)
