import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1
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
private def s16563 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 100063075008566) (lf 90117) (lf 90117)) (lf 16040468655) (lf 61029942616103) (lf 1026906486276390940)) (node (node (lf 42334217805837) (lf 6493929528659879837704) (lf 42334217805837) (lf 42334217805837)) (lf 105015911309487) (lf 811059) (lf 125353654517844)) (node (node (lf 18143619768329) (lf 891813891356016662) (lf 18143619768329) (lf 18143619768329)) (lf 12175202411205714526218) (lf 3211543) (lf 7527109337371195686940)) (node (lf 35736342732817) (lf 1827015) (lf 3318163) (lf 126457528238156))) (node (node (node (lf 1204359) (lf 1026922976333430842) (lf 1204359) (lf 1204359)) (lf 3959873587) (lf 16040960227) (lf 1106016)) (node (node (lf 1433739) (lf 5682263784414951669772) (lf 1433739) (lf 1433739)) (lf 106115691323553) (lf 974951) (lf 10469212184)) (node (node (lf 120409073868947) (lf 1044923081459793952) (lf 120409073868947) (lf 120409073868947)) (lf 100344827939107644646129676) (lf 3162407) (lf 85768350105628)) (node (lf 1315075282931302404) (lf 6510321755) (lf 3441009) (lf 917600))) (node (node (node (lf 4630683653) (lf 105560633245760) (lf 4630683653) (lf 4630683653)) (lf 1396180759362289702) (lf 7315693613) (lf 918828891312324652)) (node (node (lf 3288604689) (lf 6272586616372495335436) (lf 3288604689) (lf 3288604689)) (lf 8338874188302428700867) (lf 17181802716) (lf 100063074762776)) (node (node (lf 86322065875085) (lf 7674728328156437577760) (lf 86322065875085) (lf 86322065875085)) (lf 7449862223) (lf 3375425) (lf 125355869110316)) (node (lf 102815948431523) (lf 6510338127) (lf 3375485) (lf 837764095133827116))) (node (node (node (lf 1122313) (lf 125351037239380) (lf 1122313) (lf 1122313)) (lf 1414162721943142426) (lf 131407076245678) (lf 102260219002891)) (node (node (lf 46731190542357) (lf 6125039689778361270292) (lf 46731190542357) (lf 46731190542357)) (lf 1892551) (lf 3227913) (lf 10469965852)) (node (node (lf 6375596055) (lf 999900283486847014) (lf 6375596055) (lf 6375596055)) (lf 12396716465226540220432) (lf 3244363) (lf 12483035194)) (node (lf 130304007577741) (lf 1892579) (lf 1105944) (lf 94565516967980)))) (node (node (node (node (lf 155659) (lf 1026920778115612726) (lf 155659) (lf 155659)) (lf 12819226791) (lf 9076870068535266394310) (lf 12214919222)) (node (node (lf 95118293049477) (lf 828750301493461000) (lf 95118293049477) (lf 95118293049477)) (lf 864796144299327646) (lf 2023635) (lf 9329115220)) (node (node (lf 1269787) (lf 936853186164686870) (lf 1269787) (lf 1269787)) (lf 13758980291) (lf 3490073) (lf 8412553052910864777244)) (node (lf 87046200935750735069642768) (lf 1108007568218308758) (lf 3490145) (lf 786516))) (node (node (node (lf 1335443) (lf 981886980865081402) (lf 1335443) (lf 1335443)) (lf 1466515) (lf 16040681643) (lf 15436144742)) (node (node (lf 1695879) (lf 6272559594774731063308) (lf 1695879) (lf 1695879)) (lf 141300197695665) (lf 16577781943) (lf 12885426200)) (node (node (lf 8043618171440365453450) (lf 7305658338692754096160) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 8707854109071898132676) (lf 3326247) (lf 981870487116922908)) (node (lf 10846928735012479320070) (lf 6510321749) (lf 3391859) (lf 15301804132))) (node (node (node (lf 10000375941) (lf 1026932871938080844) (lf 10000375941) (lf 10000375941)) (lf 105015777091751) (lf 1941677) (lf 94567328907308)) (node (node (lf 1543675923) (lf 6272613637970259607564) (lf 1543675923) (lf 1543675923)) (lf 13758931139) (lf 2105536) (lf 981890277923356696)) (node (node (lf 121506840682637) (lf 8560226086891635212320) (lf 121506840682637) (lf 121506840682637)) (lf 16040730831) (lf 3522881) (lf 102266795671606)) (node (lf 12550758563) (lf 122610177917086) (lf 3473789) (lf 864785692092792876))) (node (node (node (lf 1188963496369373188) (lf 125352379449428) (lf 1188963496369373188) (lf 1188963496369373188)) (lf 104466155389082) (lf 62129856716849) (lf 981896874993221639)) (node (node (lf 10537312389) (lf 7305631310497920057364) (lf 10537312389) (lf 10537312389)) (lf 1630345) (lf 3195149) (lf 774704903452196892)) (node (node (lf 14966595743) (lf 127556101013608) (lf 14966595743) (lf 14966595743)) (lf 1728595) (lf 3178833) (lf 12483231802)) (node (lf 129753983303820) (lf 1859747) (lf 102263641554968) (lf 94566053969964)))) (node (node (node (node (lf 548883) (lf 864793389479493690) (lf 548883) (lf 548883)) (lf 62126769446957) (lf 62129454243941) (lf 12483387450)) (node (node (lf 918820095354028164) (lf 8560009900915381501960) (lf 918820095354028164) (lf 918820095354028164)) (lf 1581121) (lf 1728691) (lf 125353654517856)) (node (node (lf 85232590957989897410068490) (lf 765696601867190298) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (lf 8043708269824413548682) (lf 3277083) (lf 8043645193033766928412)) (node (lf 2617548835) (lf 12765570287955625000986) (lf 3457381) (lf 983124))) (node (node (node (lf 872488965) (lf 918839882737614912) (lf 872488965) (lf 872488965)) (lf 12550824099) (lf 130857723052202) (lf 917515)) (node (node (lf 927837191354269830) (lf 7231790286609372577804) (lf 927837191354269830) (lf 927837191354269830)) (lf 1153027620231119024) (lf 206716307161204) (lf 15301640216)) (node (node (lf 18143888236557) (lf 8560081971703559094304) (lf 18143888236557) (lf 18143888236557)) (lf 5436465227) (lf 3309873) (lf 85769423945756)) (node (lf 819750800901554310) (lf 6241820701) (lf 3408249) (lf 819749695819005996))) (node (node (node (lf 73735) (lf 981896876469731404) (lf 73735) (lf 73735)) (lf 9076653869361651826838) (lf 1957999) (lf 94567329103916)) (node (node (lf 10403094675) (lf 828753600296828940) (lf 10403094675) (lf 10403094675)) (lf 1630279) (lf 3252619) (lf 102265050841116)) (node (node (lf 990878240020267148) (lf 104465416192036) (lf 990878240020267148) (lf 990878240020267148)) (lf 14966972615) (lf 3162439) (lf 12214599734)) (node (lf 26941055131661) (lf 1585320401457348640) (lf 3383707) (lf 918828888426643500))) (node (node (node (lf 221195) (lf 8486529214475047567450) (lf 221195) (lf 221195)) (lf 4094124061) (lf 13577312605488510992464) (lf 112156629106699)) (node (node (lf 10256524826167014998022) (lf 936853186030469140) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 1613961) (lf 3211535) (lf 774704905868115996)) (node (node (lf 12819095703) (lf 1071984267011932264) (lf 12819095703) (lf 12819095703)) (lf 1728659) (lf 3391829) (lf 12885688384)) (node (lf 3288719399) (lf 107598678076773038304280644) (lf 10470088732) (lf 7527136373262611120182)))) (node (node (node (node (lf 1138821) (lf 8486421110491804434490) (lf 1138821) (lf 1138821)) (lf 106114751783085) (lf 1621357445551800420) (lf 688139)) (node (node (lf 647185) (lf 999900281473581064) (lf 647185) (lf 647185)) (lf 1441187618913386528) (lf 958549) (lf 126452897808486)) (node (node (lf 120407060603027) (lf 747685501624156192) (lf 120407060603027) (lf 120407060603027)) (lf 42336231399437) (lf 3244321) (lf 918820092333621276)) (node (lf 12013854883) (lf 999920078253867162) (lf 3285391) (lf 14630649946))) (node (node (node (lf 1409392645) (lf 918839884616663104) (lf 1409392645) (lf 1409392645)) (lf 12349489300) (lf 7584194661) (lf 1138808)) (node (node (lf 5435957261) (lf 8191020978444014092300) (lf 5435957261) (lf 5435957261)) (lf 5033730115) (lf 1711431637323710524) (lf 94564442800152)) (node (node (lf 85837127663781805736280084) (lf 999900283084193824) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 5302214727) (lf 3391803) (lf 112161729380396)) (node (lf 8486322024707295297670) (lf 14832738461) (lf 3506553) (lf 7084387488397454164012))) (node (node (node (lf 1122439) (lf 1026932872743518284) (lf 1122439) (lf 1122439)) (lf 1531963) (lf 7449927727) (lf 100064887046198)) (node (node (lf 12013723795) (lf 6493929535256949604372) (lf 12013723795) (lf 12013723795)) (lf 12027736546106338197510) (lf 3547567) (lf 119857237147676)) (node (node (lf 2214846487) (lf 882806693175001126) (lf 2214846487) (lf 2214846487)) (lf 62128917192781) (lf 3293511) (lf 105565599039546)) (node (lf 90673421238059478307651620) (lf 15504023779) (lf 3539327) (lf 94564443127852))) (node (node (node (lf 1269899) (lf 5460866824533992112136) (lf 1269899) (lf 1269899)) (lf 11658630518499585654812) (lf 958515) (lf 112159515148364)) (node (node (lf 12282224791) (lf 7305631311597431685142) (lf 12282224791) (lf 12282224791)) (lf 15638077577) (lf 3195157) (lf 819740899725983772)) (node (lf 53328528793625) (lf 12544308438262509879364) (lf 3539285) (lf 13690896460)) (node (lf 7449468967) (lf 129757943210210) (lf 819740903416971292) (lf 8486421108292781178934))))) (node (node (node (node (node (lf 155653) (lf 981884781841825846) (lf 155653) (lf 155653)) (lf 11745452199) (lf 57731273252903) (lf 11543830572)) (node (node (lf 80999653353768227677749252) (lf 828744803935240200) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (lf 105015911309471) (lf 679987) (lf 126452897726548)) (node (node (lf 18143619751945) (lf 999900282413105174) (lf 18143619751945) (lf 18143619751945)) (lf 120410416455883) (lf 3227927) (lf 837755298235498524)) (node (lf 53330676293661) (lf 2023647) (lf 3375457) (lf 13691125836))) (node (node (node (lf 1335431) (lf 1035930175722389562) (lf 1335431) (lf 1335431)) (lf 1499315) (lf 15906660555) (lf 1138784)) (node (node (lf 1695883) (lf 5903624713299868942348) (lf 1695883) (lf 1695883)) (lf 141300197744817) (lf 974903) (lf 981870486713761816)) (node (node (lf 6862900449933387776138) (lf 6494001599448057430048) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 114912724082829) (lf 3211559) (lf 1026906483659014172)) (node (lf 1315106069256880132) (lf 6241869909) (lf 3457393) (lf 983136))) (node (node (node (lf 4630814725) (lf 1026926275673751616) (lf 4630814725) (lf 4630814725)) (lf 1396180759362289686) (lf 7315497005) (lf 94567328809004)) (node (node (lf 5436088337) (lf 6493947545257412608012) (lf 5436088337) (lf 5436088337)) (lf 1613893) (lf 210014640652382) (lf 981886979388424216)) (node (node (lf 121506572230805) (lf 7674737335355692335136) (lf 121506572230805) (lf 121506572230805)) (lf 14027448523) (lf 3408193) (lf 126455380754476)) (node (lf 11611234467) (lf 6510338079) (lf 3391869) (lf 8412553061706957799468))) (node (node (node (lf 9739988966106397196292) (lf 126450683084884) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 105015911211163) (lf 62129856946225) (lf 981886979388424203)) (node (node (lf 10182728842672787832836) (lf 6272613642368306118676) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 1630405) (lf 3260681) (lf 6862963500321660567580)) (node (node (lf 10805829787) (lf 1044936279760633894) (lf 10805829787) (lf 10805829787)) (lf 12396716473473078771728) (lf 3391821) (lf 125356808634426)) (node (lf 96768634470540) (lf 15504007363) (lf 1138712) (lf 94566053838892)))) (node (node (node (node (lf 286731) (lf 7527136375461634375738) (lf 286731) (lf 286731)) (lf 16040452263) (lf 9076843046387410583718) (lf 12214951990)) (node (node (lf 112710479093893) (lf 7231844327605877866504) (lf 112710479093893) (lf 112710479093893)) (lf 864796144299262110) (lf 2023603) (lf 119856096346202)) (node (node (lf 50031738724379) (lf 6272613645666841002010) (lf 50031738724379) (lf 50031738724379)) (lf 14698520779) (lf 3162395) (lf 837755300114546716)) (node (lf 105563922088092) (lf 1794139) (lf 3514795) (lf 15301640276))) (node (node (node (lf 1597587) (lf 1026922976333529146) (lf 1597587) (lf 1597587)) (lf 12550856883) (lf 15235375275) (lf 15435874315)) (node (node (lf 1433759) (lf 6493920523659648335884) (lf 1433759) (lf 1433759)) (lf 141300197695649) (lf 2023607) (lf 13690830872)) (node (node (lf 8043618172539877081226) (lf 7674593220167616217120) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 8707854109071898132620) (lf 3195179) (lf 8412697168098940895260)) (node (lf 10847144907794593103878) (lf 6510321741) (lf 3506547) (lf 15435956326))) (node (node (node (lf 13221601413) (lf 1035940071327039564) (lf 13221601413) (lf 13221601413)) (lf 7010591510958326464662) (lf 15906676941) (lf 1026915279751708683)) (node (node (lf 1812111379) (lf 855771899526119436) (lf 1812111379) (lf 1812111379)) (lf 15369609413) (lf 3187075) (lf 119853210615832)) (node (node (lf 720662262378037388) (lf 8781587015776552484896) (lf 720662262378037388) (lf 720662262378037388)) (lf 13893198023) (lf 3547567) (lf 112162400469046)) (node (lf 6862972516324592599178) (lf 53332690051105) (lf 3506557) (lf 8043645201829859950636))) (node (node (node (lf 1188963496839159814) (lf 8053981268) (lf 1188963496839159814) (lf 1188963496839159814)) (lf 102816283967642) (lf 62129722695761) (lf 981896874993221643)) (node (node (lf 85771907383428) (lf 7674566191972782178324) (lf 85771907383428) (lf 85771907383428)) (lf 1712325) (lf 3244301) (lf 8043555121041219354652)) (node (node (lf 10671579287) (lf 936856486981271620) (lf 10671579287) (lf 10671579287)) (lf 6107603027) (lf 3244369) (lf 112163071557696)) (node (lf 129754184654988) (lf 1876069) (lf 9060384792) (lf 7084387493895012302902)))) (node (node (node (node (lf 548899) (lf 8412580091001303466042) (lf 548899) (lf 548899)) (lf 11215908654132681342992) (lf 66527500755045) (lf 12886007872)) (node (node (lf 918828891447050372) (lf 828753600028393480) (lf 918828891447050372) (lf 918828891447050372)) (lf 175926223011888) (lf 135255098540210) (lf 9329115232)) (node (node (lf 102815008792731) (lf 792718200034066458) (lf 102815008792731) (lf 102815008792731)) (lf 1679437) (lf 3293467) (lf 864776896805077020)) (node (lf 2885984291) (lf 12765561280206010400794) (lf 3506533) (lf 14630518874))) (node (node (node (lf 1409359877) (lf 8043699256020504772672) (lf 1409359877) (lf 1409359877)) (lf 12550824083) (lf 129757540335786) (lf 1138800)) (node (node (lf 1140957193) (lf 7305577262904345001996) (lf 1140957193) (lf 1140957193)) (lf 1153027620231119008) (lf 893021) (lf 917528)) (node (node (lf 51129505521691) (lf 8781442900588476366880) (lf 51129505521691) (lf 51129505521691)) (lf 5436465223) (lf 3359031) (lf 1026906484464451612)) (node (lf 1035923583015338118) (lf 6241755165) (lf 3424633) (lf 8043600165833586163756))) (node (node (node (lf 188423) (lf 1026932871938179148) (lf 188423) (lf 188423)) (lf 9076653868811560468630) (lf 7584211047) (lf 918834388870463542)) (node (node (lf 12013707411) (lf 855780695619272716) (lf 12013707411) (lf 12013707411)) (lf 1468216364241534982) (lf 3318163) (lf 105563585773596)) (node (node (lf 990879889489035404) (lf 828755801064947750) (lf 990879889489035404) (lf 990879889489035404)) (lf 16040714439) (lf 3211591) (lf 125356540198966)) (node (lf 24741897609229) (lf 1585320401323032608) (lf 3408255) (lf 8412634126500250615852))) (node (node (node (lf 352267) (lf 1026940569324912730) (lf 352267) (lf 352267)) (lf 4362575917) (lf 13577312605488510992432) (lf 112159514951756)) (node (node (lf 10256632912558071889926) (lf 7674755343157132083220) (lf 10256632912558071889926) (lf 10256632912558071889926)) (lf 15637979273) (lf 3244303) (lf 6863008536317934354460)) (node (lf 14966841503) (lf 14698569923) (lf 3424597) (lf 125357211287616)) (node (lf 7449485359) (lf 107598678076773038304280612) (lf 10470121500) (lf 864791191529979958)))) (node (node (node (node (lf 1204357) (lf 918836586081779770) (lf 1204357) (lf 1204357)) (lf 11879694508) (lf 1621361844068098150) (lf 1138772)) (node (node (lf 647199) (lf 1044936277747367944) (lf 647199) (lf 647199)) (lf 106115691389105) (lf 991351) (lf 126452897874022)) (node (node (lf 120409073885339) (lf 882793492458536992) (lf 120409073885339) (lf 120409073885339)) (lf 59928820162629) (lf 3277089) (lf 8412634117704157593628)) (node (lf 12013887651) (lf 999920078253801626) (lf 3309935) (lf 14630715482))) (node (node (node (lf 2483134469) (lf 981890278326222912) (lf 2483134469) (lf 2483134469)) (lf 1458324) (lf 7584194637) (lf 819749699509993516)) (node (node (lf 2214731785) (lf 8559955859918876213260) (lf 2214731785) (lf 2214731785)) (lf 5033746499) (lf 2105581) (lf 1026915279751708696)) (node (node (lf 85837127663780156267462668) (lf 1044936279357980704) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 6375989323) (lf 3522875) (lf 11543412780)) (node (lf 1400875) (lf 1826911) (lf 3539321) (lf 7527109346167288709164))) (node (node (node (lf 1237127) (lf 1026940568519524436) (lf 1237127) (lf 1237127)) (lf 1414163272303001642) (lf 13503521126143398363182) (lf 1026920779927552054)) (node (node (lf 12013756563) (lf 828744804740546580) (lf 12013756563) (lf 12013756563)) (lf 1630403) (lf 3383707) (lf 10469769244)) (node (node (lf 6375612447) (lf 891813892429758502) (lf 6375612447) (lf 6375612447)) (lf 62127843418129) (lf 3342663) (lf 112162668904506)) (node (lf 90673421238059478307651596) (lf 1876195) (lf 9059893259) (lf 94566053740588))) (node (node (node (lf 1400971) (lf 5903624711100845686792) (lf 1400971) (lf 1400971)) (lf 106115691405495) (lf 974947) (lf 119856096297044)) (node (node (lf 819742003734659206) (lf 8781370837496880168982) (lf 819742003734659206) (lf 819742003734659206)) (lf 1908873) (lf 3227925) (lf 8412535038512355262492)) (node (lf 53330676293663) (lf 12544308438262509879316) (lf 3359067) (lf 119860458373196)) (node (lf 11879702699) (lf 129757741859012) (lf 918820095219302428) (lf 918834387058524214))))) (node (node (node (node (node (lf 286725) (lf 1026920777310273590) (lf 286725) (lf 286725)) (lf 12819226795) (lf 61029808136231) (lf 11543085067)) (node (node (lf 81000833945388945089052676) (lf 855766401699463176) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (lf 7084410014100092207262) (lf 13651122103079349665842) (lf 7516880907)) (node (node (lf 1261025489527685140) (lf 1044936278686892054) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 13893214411) (lf 3277079) (lf 8043618171436002656284)) (node (lf 53330676293657) (lf 1826967) (lf 3408225) (lf 13691191372))) (node (node (node (lf 1204363) (lf 102262098264122) (lf 1204363) (lf 1204363)) (lf 1532083) (lf 15906463915) (lf 15301640203)) (node (node (lf 1302663) (lf 666609713080860684) (lf 1302663) (lf 1302663)) (lf 141300197744801) (lf 7986798647) (lf 11543085080)) (node (node (lf 8043492070650799079562) (lf 828753601639006240) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 112713566560397) (lf 3227943) (lf 1035913683047972892)) (node (lf 1315106069726666756) (lf 6241869901) (lf 3482023) (lf 126459138850916))) (node (node (node (lf 9463472261) (lf 981896874993287244) (lf 9463472261) (lf 9463472261)) (lf 11437512780695877238806) (lf 1941733) (lf 981879282806915083)) (node (node (lf 5436219409) (lf 855768600991186956) (lf 5436219409) (lf 5436219409)) (lf 55531042086981) (lf 25636552814) (lf 1035930175722176536)) (node (node (lf 88521223348365) (lf 8560181050895361425440) (lf 88521223348365) (lf 88521223348365)) (lf 14027448519) (lf 3440961) (lf 11543642156)) (node (lf 12550774955) (lf 14967070927) (lf 3416479) (lf 837764096207568940))) (node (node (node (lf 9739988966106397196292) (lf 8053850196) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 104466155454634) (lf 62129856913489) (lf 1026922976333217803)) (node (node (lf 10182981046450943836164) (lf 828750302298767380) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 1712327) (lf 3293449) (lf 7084324429206577840156)) (node (node (lf 10805829783) (lf 1071957877524906022) (lf 10805829783) (lf 10805829783)) (lf 14027448525) (lf 3457357) (lf 126456320278586)) (node (lf 129754184655018) (lf 15504007331) (lf 100064618266648) (lf 1026915280557473836)))) (node (node (node (node (lf 548875) (lf 864793388674187322) (lf 548875) (lf 548875)) (lf 16040583343) (lf 9076870067985174806694) (lf 12483354682)) (node (node (lf 112711552835717) (lf 7305631303900850290696) (lf 112711552835717) (lf 112711552835717)) (lf 864796144030826654) (lf 1859795) (lf 1026940568519524363)) (node (node (lf 85231410240267290920763402) (lf 855771900465643546) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 14698537163) (lf 3195163) (lf 7527136358968959959068)) (node (lf 10805821596) (lf 52232909840411) (lf 3391845) (lf 15435874388))) (node (node (node (lf 1597603) (lf 102262098362426) (lf 1597603) (lf 1597603)) (lf 12282388643) (lf 130857723248842) (lf 917511)) (node (node (lf 1695903) (lf 828743704692031500) (lf 1695903) (lf 1695903)) (lf 141300197630113) (lf 1693419988264583272) (lf 688152)) (node (node (lf 1286173) (lf 8560036935707285307424) (lf 1286173) (lf 1286173)) (lf 8707854107422429315212) (lf 3391789) (lf 1026906483659112476)) (node (lf 10847144912192639614982) (lf 6510321693) (lf 3252619) (lf 15436021862))) (node (node (node (lf 13221666949) (lf 112157702914124) (lf 13221666949) (lf 13221666949)) (lf 9076653869361651925142) (lf 15906676909) (lf 1026915282369413164)) (node (node (lf 1812127763) (lf 7674566187574735667212) (lf 1812127763) (lf 1812127763)) (lf 13758931077) (lf 3195139) (lf 125351842578456)) (node (node (lf 990879889489084564) (lf 8781695102167609573408) (lf 990879889489084564) (lf 990879889489084564)) (lf 14966972619) (lf 3178821) (lf 12214501430)) (node (lf 1417261) (lf 53332689952801) (lf 3539325) (lf 8412580083304722071596))) (node (node (node (lf 9195012228) (lf 1026940568519573594) (lf 9195012228) (lf 9195012228)) (lf 4362575931) (lf 62129722695729) (lf 981896878281670732)) (node (node (lf 1237015) (lf 8560009907512451268628) (lf 1237015) (lf 1237015)) (lf 14027366537) (lf 3326221) (lf 774704904257503260)) (node (node (lf 12819095707) (lf 1044943977549987910) (lf 12819095707) (lf 12819095707)) (lf 1794259) (lf 3342673) (lf 12885590080)) (node (lf 1433647) (lf 57731139018789) (lf 126452897726488) (lf 7527109351664846848054)))) (node (node (node (node (lf 77978150488493595035746308) (lf 918836584202731578) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 11216124826914795126800) (lf 66528037642343) (lf 12885426187)) (node (node (lf 253969) (lf 104465953783816) (lf 253969) (lf 253969)) (lf 175926223011872) (lf 991349) (lf 125351842578443)) (node (node (lf 120407194837147) (lf 828753601236353050) (lf 120407194837147) (lf 120407194837147)) (lf 44535388921925) (lf 3391773) (lf 8412580074508629049372)) (node (lf 2886000675) (lf 122610245001371) (lf 3309929) (lf 125358956118106))) (node (node (node (lf 2483101701) (lf 918839883542921280) (lf 2483101701) (lf 2483101701)) (lf 12416606357) (lf 130857051963562) (lf 1106040)) (node (node (lf 2214731789) (lf 7453151215494289850380) (lf 2214731789) (lf 2214731789)) (lf 1153027620231053472) (lf 892989) (lf 983064)) (node (node (lf 15944730714125) (lf 104465953980448) (lf 15944730714125) (lf 15944730714125)) (lf 6376005711) (lf 3522871) (lf 102266124582956)) (node (lf 1035927981061849222) (lf 14832853197) (lf 3449251) (lf 819749696624312364))) (node (node (node (lf 319495) (lf 1035940071327137868) (lf 319495) (lf 319495)) (lf 12953526455) (lf 7584211023) (lf 100064886947894)) (node (node (lf 14161191059) (lf 882806691430170636) (lf 14161191059) (lf 14161191059)) (lf 12027736546106338197510) (lf 3482023) (lf 112160655638556)) (node (node (lf 1302559) (lf 828759099599880230) (lf 1302559) (lf 1302559)) (lf 16040845519) (lf 3227975) (lf 12214730806)) (node (lf 33538393350181) (lf 1859683) (lf 3441023) (lf 918828889500385324))) (node (node (node (lf 614411) (lf 125351842578528) (lf 614411) (lf 614411)) (lf 4362575901) (lf 13577312604388730732592) (lf 1026932874555457612)) (node (node (lf 10256632915856606773254) (lf 6125039690877872898070) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 1908945) (lf 3260687) (lf 7084369465202851627036)) (node (lf 1318945) (lf 14698569875) (lf 3473749) (lf 12885819456)) (node (lf 3154468903) (lf 107598678076771388835266596) (lf 774704900767711243) (lf 918834385179476022)))) (node (node (node (node (lf 1335429) (lf 981886979388637242) (lf 1335429) (lf 1335429)) (lf 105564995961004) (lf 15638257893) (lf 14630838362)) (node (node (lf 81605370723245044590002182) (lf 1071957875511640072) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (lf 106115691389089) (lf 8121147495) (lf 126453166309478)) (node (node (lf 120407194820755) (lf 891800691847495712) (lf 120407194820755) (lf 120407194820755)) (lf 44535388872717) (lf 3178789) (lf 8486421093999130017820)) (node (lf 15235113123) (lf 990912328639266970) (lf 3342703) (lf 15301640288))) (node (node (node (lf 4630618117) (lf 8412697187890150195264) (lf 4630618117) (lf 4630618117)) (lf 1507476) (lf 7584194605) (lf 837764092583575563)) (node (node (lf 3288473609) (lf 8781316788803793485836) (lf 3288473609) (lf 3288473609)) (lf 13624713411) (lf 2105565) (lf 1035922479140667416)) (node (node (lf 88521223397525) (lf 1071957877122252832) (lf 88521223397525) (lf 88521223397525)) (lf 6375989319) (lf 3309885) (lf 119858310889516)) (node (lf 10994466657705893576714) (lf 53332690034767) (lf 3187075) (lf 837764094328520748))) (node (node (node (lf 1368199) (lf 119854284357716) (lf 1368199) (lf 1368199)) (lf 1414163272303001626) (lf 16040911055) (lf 100064618807350)) (node (node (lf 14161240211) (lf 6272586620770541846548) (lf 14161240211) (lf 14161240211)) (lf 1695943) (lf 3178761) (lf 125354795368476)) (node (node (lf 2080595991) (lf 909828290939273254) (lf 2080595991) (lf 2080595991)) (lf 62128917192721) (lf 3162443) (lf 12482936890)) (node (lf 97318390292621) (lf 15369789635) (lf 1105931) (lf 981879283209945132))) (node (node (node (lf 1663115) (lf 6493920521460625080328) (lf 1663115) (lf 1663115)) (lf 106115691405487) (lf 974931) (lf 9328918612)) (node (node (lf 18143619768341) (lf 828753600967917590) (lf 18143619768341) (lf 18143619768341)) (lf 1044949476048404616) (lf 3277077) (lf 819740901605031964)) (node (lf 35736342732825) (lf 102762974726246480931749908) (lf 3391835) (lf 13690994764)) (node (lf 11879702695) (lf 1892455) (lf 85771235786780) (lf 981884780365381686))))) (node (node (node (node (node (lf 548869) (lf 100063075106870) (lf 548869) (lf 548869)) (lf 16040452267) (lf 131407277777063) (lf 11543863340)) (node (node (lf 81000834017446539126980612) (lf 6125039683181291503624) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 864796144299327662) (lf 2023651) (lf 9060679764)) (node (node (lf 1261025489527668744) (lf 1071957876451164182) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 120410282221763) (lf 3326231) (lf 837755299040804892)) (node (lf 53330676293649) (lf 1630359) (lf 3440993) (lf 14630469716))) (node (node (node (lf 1597579) (lf 8412697184591615311930) (lf 1597579) (lf 1597579)) (lf 1466531) (lf 16040878251) (lf 15301959780)) (node (node (lf 1433735) (lf 6124985642184786214924) (lf 1433735) (lf 1433735)) (lf 106115288670369) (lf 2023655) (lf 12482723864)) (node (node (lf 8043618172539944263818) (lf 7231871362397781671968) (lf 8043618172539944263818) (lf 8043618172539944263818)) (lf 130305886822541) (lf 3309863) (lf 85769423847452)) (node (lf 1368103) (lf 6241869853) (lf 3359091) (lf 15301738596))) (node (node (node (lf 10000343173) (lf 112156629172300) (lf 10000343173) (lf 10000343173)) (lf 101717107957927) (lf 1941709) (lf 981879286095626284)) (node (node (lf 1204243) (lf 6125039685380314759180) (lf 1204243) (lf 1204243)) (lf 11953940561512599404548) (lf 25636552798) (lf 102262098051096)) (node (node (lf 121506840682645) (lf 7674755349754201849888) (lf 121506840682645) (lf 121506840682645)) (lf 14966989007) (lf 3506497) (lf 11543707692)) (node (lf 12550791339) (lf 14967070879) (lf 3441021) (lf 7527136367765052981292))) (node (node (node (lf 1188959098322862084) (lf 125351842578516) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 104466155454618) (lf 62129856913457) (lf 112159514853452)) (node (node (lf 10537312403) (lf 855771900062990356) (lf 10537312403) (lf 10537312403)) (lf 14027382921) (lf 3326217) (lf 7527046286976412385308)) (node (node (lf 12819112095) (lf 108864403341382) (lf 12819112095) (lf 12819112095)) (lf 14027440332) (lf 3490125) (lf 12483166266)) (node (lf 1062946280693907596) (lf 1859779) (lf 100064886702104) (lf 1026915281094344748)))) (node (node (node (node (lf 286739) (lf 8043645209526441345082) (lf 286739) (lf 286739)) (lf 1450033) (lf 1908841) (lf 12482723851)) (node (node (lf 112711552966797) (lf 7674566185375712411656) (lf 112711552966797) (lf 112711552966797)) (lf 860289795624386718) (lf 1859763) (lf 119856096542810)) (node (node (lf 85232590831888008332066826) (lf 7674566195271317061658) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 14698504387) (lf 3244315) (lf 864776895999770652)) (node (lf 12886220958) (lf 12765570287955625001034) (lf 3424613) (lf 917588))) (node (node (node (lf 7158066364012550996100) (lf 1026922977138868282) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 12282388627) (lf 130857723248810) (lf 1106032)) (node (node (lf 1695919) (lf 855765302456254476) (lf 1695919) (lf 1695919)) (lf 869299194036617376) (lf 1693419988264583272) (lf 786456)) (node (node (lf 18143888236565) (lf 7674638256163890004000) (lf 18143888236565) (lf 18143888236565)) (lf 8707854109071898083468) (lf 3178801) (lf 1035913683048071196)) (node (lf 127005875298467) (lf 6241820749) (lf 3375481) (lf 983152))) (node (node (node (lf 1105927) (lf 8486484170782192386124) (lf 1105927) (lf 1105927)) (lf 9076626847213796245654) (lf 15906480301) (lf 94565516541963)) (node (node (lf 10134659219) (lf 104463000174604) (lf 10134659219) (lf 10134659219)) (lf 1026932878448541828) (lf 3227907) (lf 94568469331996)) (node (node (lf 990879889489084556) (lf 101166210138148) (lf 990879889489084556) (lf 990879889489084556)) (lf 16040714443) (lf 3195205) (lf 119858981978166)) (node (lf 26941055131685) (lf 1585320401457348688) (lf 3359103) (lf 864785693971841068))) (node (node (node (lf 106507) (lf 119854821277786) (lf 106507) (lf 106507)) (lf 4094124077) (lf 62129454063665) (lf 112156629106695)) (node (node (lf 84022336846697872777953286) (lf 828753600833699860) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 1908933) (lf 3162383) (lf 8412490002516081475612)) (node (node (lf 14966579355) (lf 1071965575314260038) (lf 14966579355) (lf 14966579355)) (lf 1728707) (lf 3375445) (lf 119859653066816)) (node (lf 3288719403) (lf 59930162274341) (lf 9060679704) (lf 837769591886659638)))) (node (node (node (node (lf 1106053) (lf 8043699252721969889338) (lf 1106053) (lf 1106053)) (lf 11216124835161333678096) (lf 66528037642341) (lf 1106004)) (node (node (lf 385041) (lf 891813890416492552) (lf 385041) (lf 385041)) (lf 175926222913568) (lf 958565) (lf 125353654681700)) (node (node (lf 102814874558611) (lf 6494019610548032061466) (lf 102814874558611) (lf 102814874558611)) (lf 44535388921869) (lf 3178785) (lf 918820091528314908)) (node (lf 11476983971) (lf 999920078253867210) (lf 3162479) (lf 126458467762266))) (node (node (node (lf 4630585349) (lf 8486421113790339317824) (lf 4630585349) (lf 4630585349)) (lf 1507506) (lf 1941613) (lf 983051)) (node (node (lf 3288473613) (lf 7674512144379207122956) (lf 3288473613) (lf 3288473613)) (lf 4765294659) (lf 761917) (lf 981879282806915096)) (node (node (lf 18143888187405) (lf 891813892027105312) (lf 18143888187405) (lf 18143888187405)) (lf 7449747535) (lf 3359035) (lf 105564659515436)) (node (lf 1035927981531652230) (lf 14832853149) (lf 3473785) (lf 819749697698054188))) (node (node (node (lf 581639) (lf 112157703012428) (lf 581639) (lf 581639)) (lf 12886417590) (lf 7584210991) (lf 981884783653765174)) (node (node (lf 10403111059) (lf 909828289194442764) (lf 10403111059) (lf 10403111059)) (lf 1468229558850871302) (lf 3514795) (lf 10469670940)) (node (node (lf 2214846491) (lf 104465954029606) (lf 2214846491) (lf 2214846491)) (lf 1712209) (lf 3260743) (lf 12214796342)) (node (lf 26941055082509) (lf 6913040483) (lf 3506559) (lf 981879282807242796))) (node (node (node (lf 1155211) (lf 125352379547748) (lf 1155211) (lf 1155211)) (lf 4094009373) (lf 974965) (lf 112157702848519)) (node (node (lf 12282159251) (lf 828750302432985110) (lf 12282159251) (lf 12282159251)) (lf 1712265) (lf 3293455) (lf 7527091322972686172188)) (node (lf 35736342749213) (lf 46734814781461) (lf 3490133) (lf 12885884992)) (node (lf 7449468971) (lf 1062977070778040516) (lf 774704907143184412) (lf 8043699250522946633782)))) (node (node (node (node (lf 1138823) (lf 102261024522298) (lf 1138823) (lf 1138823)) (lf 12886352046) (lf 15638249700) (lf 14630871130)) (node (node (lf 1302667) (lf 5534689831825006821388) (lf 1302667) (lf 1302667)) (lf 141300197744825) (lf 8121147447) (lf 9329115248)) (node (node (lf 120409073901723) (lf 936836688792289312) (lf 120409073901723) (lf 120409073901723)) (lf 100344827939109294114947140) (lf 3195173) (lf 918820093407363100)) (node (lf 1017911383730471075) (lf 1810525) (lf 3375473) (lf 15435874400))) (node (node (node (lf 2483200005) (lf 981890279399964736) (lf 2483200005) (lf 2483200005)) (lf 1499191) (lf 7315693645) (lf 918828887084204043)) (node (node (lf 5435957257) (lf 693631310845132812) (lf 5435957257) (lf 5435957257)) (lf 13624729795) (lf 1941725) (lf 94565516541976)) (node (node (lf 88521223397517) (lf 7305793446681575456800) (lf 88521223397517) (lf 88521223397517)) (lf 7449731143) (lf 3350935) (lf 11543511084)) (node (lf 11745468587) (lf 6510338139) (lf 3219847) (lf 8043618180232095678508))) (node (node (node (lf 1630343) (lf 119854821228628) (lf 1630343) (lf 1630343)) (lf 1414163272302936090) (lf 16040911023) (lf 918836583665713163)) (node (node (lf 1220629) (lf 855768601528057876) (lf 1220629) (lf 1220629)) (lf 15503843527) (lf 3211529) (lf 10469900316)) (node (node (lf 6375596059) (lf 936849888703545382) (lf 6375596059) (lf 6375596059)) (lf 12396644407632502292496) (lf 3195211) (lf 119859250413626)) (node (lf 130303739125901) (lf 15369789603) (lf 9060679691) (lf 981879284283686956))) (node (node (node (lf 1155085) (lf 828743704423596040) (lf 1155085) (lf 1155085)) (lf 106115691405471) (lf 811091) (lf 125351037141003)) (node (node (lf 13745439023113) (lf 104465953898518) (lf 13745439023113) (lf 13745439023113)) (lf 1663051) (lf 3162391) (lf 7084387479601361141788)) (node (lf 53328528777241) (lf 12544308438262509764628) (lf 3440987) (lf 125358016593996)) (node (lf 12819243183) (lf 61029942616135) (lf 85771235885084) (lf 1026920777310175286))))))
set_option maxRecDepth 524288 in
private def p16563 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x11941ff845a944705ac07d49e781a2058c09e8122824f11144f340dd8246049c06e839693fb0fa44fe4a05828a01245024a2182ca063a50fc2ad0981287615484c0939327240d64a1b844608da50cc05b02e202c250bc031063a01944edc9db0109285622384329427111c4c44a1187b60fda507c2a114112836115826a94170a6c504c1ff043d281e13f80b0932f05cc4cb4a0581d6034c11b4a0388c228061f0843293ef0adc169453f88b614a629f852893db0d542e64997841a265a4f3c3db086527264e482d693c7032c07149dd863a02124dcc9870b55173610684608a1f03c4287810e8b97089413540d981b203ea2e4c2b705b1171e22481e48b8b05c406745c1887216422dfc4470981036606c823880d7138403545bd8972152414a4251841a0a32125c24b091609422dac0551371134603a84d085ab015c16a45ad817e0d7a2d2c33513c5167603789dc8b37017c4fb459782b227b2043c06f010d134e0fa84d280cf0144033406980a201a2032c05100c90fd624b83f4821b01c408641a980aa06a2087c071021d04460388110860301d418042d380ae0b4a16cc05705b10b5e02b82d6835b01540d641ab80aa06aa07ac05301e903c602980f081e7014c079408580de021218fc359063d0dfe24c837e86fb12641be437b89320dea1bcc49906f10fc624b83f0808f016c023458f8b6a163a2c8c5c50b81158e2e285628a5b171429645158b8a145200ac5ad002913ee2d684fa8b1716f44f3455d8b7a165a2a5c5bd0ab915262a585488a77152c29d45898b1616222bbc58b0aed159e2c585668acb16942b245818b4a164229fc53f0b3915b629f856c84f3160413c45998b02166a2cac5810b29146e2cc851a899b16fc266454f8b7e153a28fc5bf0a3d12e62e684b88b87172c25c45c18b8612e22d5c5c1097114f62e484b8899f171c25c44858b56121213cc53d04f100562678014899b133400a40ef819a014c07749ff82ae27fa4e9c05d13a50c4603e8310812701dc04941b180ba06c20dcc05d037106d602e81b4836701740d941b780ba06da0e5c07b0395261603d898481f7016c07d409180ee0242092c0790249048e03c8122825301e409440cf80b6033a4ffc071019604bc08649fd87ce00ba4fdc05b02ca03ea036c04500b601b24fcc1690319142e1e484ef86da0e7205bc44903cd020e2de850a807701bc05b81d70076020a1a3c07902de0d1a04ec09d08d213bc2de852f042d13d627a809c932b01144ca49f7868a02c21a3c3470161008e011801d00d913f6071859909f927d623483609383154426e455f8b7e157a2aac09d138203c2279c09d09de13cc2de85ad09ba1554032800705a527ce04e84ef09e616f42d684dd0aaa0b4c003806693e301740fe80b0810f00c404344d1817a0ce426849c5866201444e249ef813a13cc270806693db014408080f093d702ac10d49e989c215aa268c05109a1279e277809c937326e40d545a98b8a16a4242406380a2018a035c05100d5018e01a806293cb014401b806493c70f341b149e18156087a287c5030a1d156e29f855a89e313c404e49df8a8a0a624eec0510166020c03289db89c213aa4ecc1ff051515f624a857c93af09b414945398b8a14e24eac059008d13b62b6853f09d915162d9854493a707f40d844af895e274625c85b10b8a170a4e7c2e1071112c624a84b089af135c2bb45d193420f422bec49b095d15062e2857c8a6f26f429b85d10a8116ce2da85b289ef13dc04e44b189620dac1d185b106f615c62e28570938f05b414743f388260fca4dec22104b914ae1a480b0837b06f404e89bd0a5514962d6852489c316b427049878ba214da2e7c0ad051d13a62df84e88b47168c10a45a7890a12e44c385a68a4f14842634523892a26d4290c4b9130e173a269c07300aa06544e381bd0a4616fc29544cb80aa271a16ac5210a4e132c26984dd0ab20b524e6c4f30139134604e84ef09e6132c26884dd0aaa0b5616a8066939716b42aa49c98a4e16042ac49c7832a06aa4e2c2bb05b1011e023806c938701f41a180b08a0716b428149c18a0616b4279453189a614c216ac00705a913fe2de84fe8a23166428840ef82ba03ba4dfc5bd0a4114362df850c8aa316f42a849bd8b7e13c2093c079024d033e06780fa89f316fc27c49bb89a6149a4dcc527013a134c27b42138426168e04e852f0b7a13ba26ac4d50b450a2624d84c512fa12b2095c07902550a1e14480ab050d14d6056828a89b3136429a44d789ae16e24dbc3ad02fe0f422a0c5410529136e2d784db0b9e26d624d84c69367088c11c49b18b12135c2a38294935f128c26345338ba214ca4d6c3cf135715c42e285849353125425845738b6a15ca284c4d70a1115ee2e8857a934f111c1da830b0651269626184710b9e17442cf49a3879e26862d985b50b0d267e2518240933b155c282c5990a09266e11282369333028c054802e932f0d54058499580b201b24c9c0cf01d52646153821e931f15442de8568931b0804230498b89720a4c2e185c50a8526261dc84c0930f17442e04985832e072a1f9c495095e0fcc2d8858d8b8a16324c1c3a10721260624a849b081610342078451095e25fe262897d8b5e25ee2e885ce92f312544bbc49f096125d6110897384da096a18fc43b07560c7a256c4950959) (ReplayFast.packedGroup 6 0xed418183c48a1f0574066812f01fa143a27bc4f708b516860c2858f949615f2252c5b10b1a0fc2242c49d09590fd6255849286ef11fc1bb83f48127053c0a6804901250fde185832c824f0f6409342cf87420efc1c7402780fa01ec5004025841e11ca00fc58f0b410066308801f0ca209bc349860b04421a2424c83a90032009434f843d004d049e20e83f6804f01f403d844708660f541f085a7094a1a72012c07d00f20da41b58a370d1d00660518367004a007c349869f0cf21a2403e8027003201ec1ac81270d2e0b3c162896a853b01f403c83b70735078e54383d0803f078c00f8025053a17fc05180a100fa01ec242866d0ce5121633e807d00f6049c3488077004e00641898081090913664bd84c4890b0b3c16288d4853b19f432c8221093e125414e84bf073e0ee41db86730d160dac03e807b024e10cc34883d5058a1214195c57706f10a7633e8659093e01dc03c815101be13bc258868a803f078c2f38025053a17e400f839f07520e84277867a803f007c0ba826f092a01f403b84d90b120f4c1ab89790b62164421b84430cea052e1dc832a803f09bc05180a1013e007c03b8079029628e406f8667088627444bb45f9804a0a742fe83a904de125403e807b024e188c300429d84de125432d85f90caa0ea42e185770b120ea403b8079053a05d40a7814b076e181a14ec3a900fa01dc1e983d1077618ec1dc83b70ca6195c1b5829d06f118ee1d4807d00ee01e40a8839b0c0f037c48586568bcf179c32a81e30bce12541d6826f0c0e188e22089128c37118421a460780fa01ec09386808bcf0eb40f1826f092a01f403d85e7093e26a42d885af0b2225ec21b85fb0861179e32d89d101c2179a2fdc451098917de2c885f38b6215f22d4c07d00f6049a26cc26f092a16e42e189790cb5078e012863b0c8613642fb83b104e2088424f849500fa01ec4d485b10b2210dc0f186410be617ec2d445f380fa01e41b4836b146e191a26cc49f0c9213641b585f3076e191a26cc3a900fa01dc03c89a90b6216e42b8858909b20dec1bc817501be0f4c0a883b90c820a7618e831511ad009614e80250c0d17ce03e807906d20dac1ce864683c701f403d81e289b301dc03c814f02960edc06f890b0c8d078e21f81270c99009605b82a70536078c2f9802509b117ee1ea8432816f01dc03d80b6853b0a7430844f78b3213da14ec6390c360a742f9809f004a0634464429d8142073410d85fb097a028404f829d11b9187e52084ce853b01dc14e88cf03a6073c46945fb8c72186c31181cd0142086c277807d00f6028c050861f0bf619b622388ca8bf717ec085866c8c47230431188c3117d230605081cd00ee01ec03c88c11222075c10d8916918701dc03c81d3039e230a467c8cf03a2254246ec28f0569232603d88dd119204c409a88e29193237403b807b115204bc464461f8c3e17cc03b807b00f2042c04088bf1186073c4604623839a299a30dc0a104de028c04f801f00ee01e44868667077228e40a882ab01be130421b861b0c4627461d489d0921b09bc24a8443121a280e26785b314a1274624a85c3099e15dc5264977892a1954489c9d112ed24361d783ab0cf9199e13784950ca619cc4bb85b30cea133c1d486668ceb01f403d84410ce9242e1b5837a804b009400c80ea917f01dc03d8079117e24440e8891283c701dc03d807903c607a415384bf029d237603b807b00f22304485813711b9239e05180a100fa01ec465ca030861148629084c48ceb049c33a48c5891e08ea319c4170c65136603b8079118a1362121c49f0485231655088e7026a232a26cc8c51219090e12189a909b216ea551c5770b7225e232dc07d00f6110432d4391877e0e42277c07d00f213ba32dc1270cb5135e26b837a94cf028410d48df94ce0de2257c495095d231646f813711892a860978131115d2a7e10181970365067602580928337066c0ce8492953b01d419d858a834306440d04a9b8942131254cc16701612a5e0b480b0952b07ec10d4a9384e60a52529c36d14a52a4618b831511612a3e139821113152a362398a8b89aa16da514ca2905a528c61998a3105ad2a260188317010904360ae80cd02192a1e2c485c2950b01ec10280b09507111c2174a818192033445044cd899a137a2aac0530aa929fe19f83ff05b129f6234821683c307840494a7b84f608ac1324a7992f229de4be84c694eb0ee4047815294e707fc1474a7192f6130a381c70304ea2032537c3d10baf16242eb4a6d86da0e62535c0d1024529a6102828c84bf09b412f4a678aee170a532c3bf07420f42531c5710b1a0fc423f837894c30ebc162832094bf089411d4a5d89560e2252dc1c504d529661dd839894af0ed4185839694ab0edc529c11b073115fe2bb85b9135115ce1b5857f0ae60dea528c49b13510a2e102828a949f16142c38571149b16cc1bd847d135128fe1d18a3e9497151414a41db8422076a524c1c5085d291e0e28264948b0714521c22504c929062d989a8947f0dac1c949c7840a098c4e34a3d80aa15644e589bb139a002c0d54a3b80ee02c251cc3b9016201dc0a74a37876a0e7251ac04b012128ce16c8a319382019a517c037017a019a516c3e1085928ae01b82d9145327040324045808a02424fdc0d713f50f161e2836d072d289e227832c944b)) (q (ReplayFast.packedGroup 6 0x10e18a8042964f0ce415d82d2964b0a9426040f582c203d246cc10302022362591c3db085d2c861f08a4892071244133489987561642323c9030c8e226258fc2ff085913ce1d584f29187114446145d18752174226dc3bf09b52a2e54584ac963b03fc07e8890849f017402d848f090e093a44bc893080a225a58dc0bd01760a5a266c4cd00cd135e26b84ac963308841204b018456291a558ca49038a2ac2524c449149104e613a81388c170ccc3054a3183e628c22cbc0fd0b2d2b861db8b00944f023c5134a29876e2b821fbc44707ed281e1db8a068ca7125c329400980a600222cbc15915f9000e080860b0a0a165c00880031451164e24b8592962f0f3c2eb84c6962b086405844cf874a133a589c183075a0f42588c3bf135d2bb6217898508190cb603b807d065908be1178aec95c70edc5714881820603f44404b0f8a1a137a571cae3073a0f140b780b0881712a4205412b82c604aa586c02f022e2af2569c4ab15a52c2e2a2829686e3129c1b84b0980f201ec1354b0782e6099a582c3a907a52c0e1dd8a6c9603039c08c8150940f046450343f586da0fd205cc03d01712bfe112823895fb03240784573874215ca57dc4950bed2be6136829495ef09b44de4af584460fd2579c26f13792bc608a839895df00cc0324aed89560dc2575c0e7005d2ba61138229005d08be116822f005d2b9e10581b292ef126c4bb48c38936230a347c0550d1d2b961dd867c91af235c11e414b811e052a000c057000103e607c8a5c81a7034c06a8492944f0ee45134ae3876e0e5a503c375073109f613e8a0695c3046c1ce41d783ae167256fc3a3075e1fda56ec257046d2396253849307c70f8c4724adb8236099a56cc3a90f0d2b5e1b783e3155d13b6276835e8aef15dc4674a6f88261e7a2cfc2571335136626c859e92ff29bc26348c186b2230242dc3a90742216a1b2c365016125de4bf89a885b712644bb42c186de0b6c1604ad584221dba569c36f09252b461df88c98936232232dc1850cb52b3e074823a959b26b44674acb935e1fd2564c24904c929a61358a6904cd12165438a8b09092b1e1ab83bb079d2b1610581b088130b8420449a3934626a2561c47d11bd0e461b5839090df0ea41d1886e95830ea41bf4abf9572099242fc3a110bd187e24a861e957b099c134807b15712aee03c807b04d12ae61188233005d190e32184c4956f2a342be4a8788a61054238444b88962a1a1c9c1090725078e0bf81e2956b03ec1c44139875a04e2559c441094925de13989769563123c13245d18ba226a2501c49514052abe25384928bab0efc2ea89b48b2711042c8432b8656164a553c2c514c50fce1eb849d07e525de0c288c091a70b0c46948df8932237a423c49d154d1c861db89768b8708ac13d82668acf0da41bd43218102170c2b383208e2f2abc423871707561c82423c3ad0766211a557c3af07520ec438c483190620ecc3874aad830616f2555c20f03c92aa653185f286ef0ddc1bc4aa7882612b2204c4a708112a961b7802e93bf277c4d44aa18946131254dc37d0aef15dc2c94a67882a29f453385d4890b10542424a878596049a53cc453082a0a22126c24d01af05ac06b812488e7105c23945738ae629e253ec4a108a6130a53cc36b059d0dc61b8849294ef0384258457f8afe0dfa4d0c9a10af929c616583fa865f0b341974a6b949625e2533c5b30af9294e0c188c083f707ec10f4a4d8b6212b209cc1830271290606285a29473128c53c44a588261292305c0bf0c1528c60628a7c944b02fc51849dd867e28921fbc3b507ed068601a81a0817302e44ee4a178172285a2d2c0c30b4928061db8a0092a306644a8499184022642328c1030ca128ce1db8a529447035c51140878166021a4c2c203130928ae20286009403046c1cd497782360e64248826a92d7081c05844f386b20f3a000c4f3000200345144951848e06d249cc43907e1245e1ed844507f1244e05e860092231244127490d844a099a300c6590c011c0e381826d04e21c3a2cec0310b39242e0b78a6a91cb0f94017467d893619f2471c26b051d010e02183ed058d237622383e7061210b246dc43f07e1129624e83d7094a12b246bc257044608ea46ac13f0121234e1b48378919f0e8c1b583789197100c31448c994ee26a2461c4c312fa26a2460ca8707a522fe0ac80c10aa9220e14c83d30b12151a43fc16101e11a7e11f82568d3b017c02e84a70815157e2af83008d2f017c02d848d090e0e22349c45315351a46248848b07111a3e05e81f10b16155426e800300c91a2e0ca85b4899707d4265468989b615f2340c3a3121519f62568a710b5d00262ab89cb0a0a273400480f08cf70f641fc4679814a063a33ac0ff11d119ce28f81a28cdb126c2614667861610b232dc3a907a1196600980051465195e01b8065058e153c26f464980b6016432445278742149a32ac4dd0aa20b4a329c43903c5193615b8a2a8c931924326887f0ca3016c02c80fd1105193602d864900b22222324c6490202040c46d464991ca03fc47b4647820224e2321c2930a921762320c3b7098118ee02f805b00b2240444b8623820224da308c05d00b6088c127460b89c6155c169800700c9181e0f885b48c030b540d545ff891a12440cf45fd832207e40d545f9864a179e15e83108b4f) (ReplayFast.packedGroup 6 0xbdc45b400b801622cc17d88bb083622ac23281550086228c17888b107f615744e588b90ad60a9c1b088b48017002c17d88bb068a22dc23282df0f55002e00588a700c706640d8400b801622e4457834105f622ec2d480431146015422d88ab03fe0852005c2fb117616a403180550016026c457859b0355002e17d88bb09ca22ac4dd85310015139617d88bb0b520154272453f869e080410a43fb86661722179c53f0bf9073e02188a306660d5445c82fb079a0d8c45d40679166229c4528067117a14a420d82f310f1019e10781cf00ce21e21edc3db07f5282617a88ba93f711240f549dd82b62a7220cc419115516d620285b48d1727b445c41b1915e082434581b0938b0d441a588b9071a22d24c8c8bd115b0834457464d9142057c1c288b88abb22cc2ae83ff05e5157645982b706660b644e5856b0b4a119417942a780fa01541a682a709cb139410a42a780fa0d3415388bd1462228c45988b100aa21e42ae840513e2229a2aec33302aa1572153c8b31162080432682a71145193602a834d0402085443c833302aa22b41fe855d8c9a04042ae48ad93da22ba2acc2010a55106645784191411002600482d280c701540f6821480ab018c02a4319870222ca02ac87900aa05b617488b282ab02fc06188ac80ab26444e288b716de228c06183330ab2229c02a8155115e05b4450807113ba0c644e689cb05ad0c664ee89c5116e2dbc45188af02e622e41e683330186000c43c8559114e07e40fa88bd11520bc416b88b1139615ac1af8429063127764e288b716de228c19980c3000621e42ac88a708060bca4e2c06305ee21e2031c8af02da059c45180bb02e622e40b8889f1502271443f850509c6018a4e2c16702e2228c080889e80c7018c45249bb818202f4456c8a3008621e22acc5591159264644f8171115d14c619f83410a6222ca456c0ab0c0f06640d84559915a092445742b986620ae4180404385f622ec17b88b705d222944598043145514c61c088b889cb07fc45742f385f622ea10ac0590161008e0118ae6839f06440f8833300ae03141aa834f117222d403a81cf1146056c1e686070b16100c2b488bb06660d7c1798a90839f01d41998057039e15644e589bb139a06a40b0815f047e227c4fd88a0839f0aec17d82d9080622ea033c8ab018a00d403384dd0aa2073c45385290429073e45580c5006a019c272853109ba15444c883fd039e085645e834f164e22d20e7c8ab018a07cc2348a9f042a073c4544991938a22d41a789dd1179165601a8b7288330a6c4564199833208ea153c21f054e22b2021c2b706660b4c1f682b70aa6153c02188b50ab216545a08991069e22ac2378b7108312dce05f806696e30ffc45e8403114e082c02e85a901622dbe0b388ae932322b44c88b41917a106c4558a31915a0a9c46b4363818a11bc1b14a2b85e222c24eec33f05ad1a2e12488ac8b3301cc345455d870a227a294c0c503f228aa22dc0c102b6002a0d5c1ab115214fc26541ab86a205cc02c8a848017119c20081f108b6002c0d5445b83e2015427b41ab88b614a40d5441b8aba28c41ff81f30666106c16c85590b32277220dc46903e603142ae821504e60ffc1998057001a0b5c2ac89cb0b2a16642b589cd08362d04594836307860eac291455d83e614bc2ae89dc91c70834471459b8b52119423388b7115607fc2cd4af1876e2bc2479c3b906510c665b788f3063222da5b7c31d062a22d21b0c31506c1220e13a83ad1105294e13a8a528aab15540048b6d80220b4a5b5c26b02da09925b3c4430b212d965b38b6491c7123c21388e296d30ea41d686d696cf2d9c0c2817f0da52d9e3b8817d0db52d9635786a903061a82460c3c909de02c2319c3ab118116a62d486328c73152457c46338c4e18cc31c4a8f889e262249ac43d151d23fe49a810111fd283603d80791419294e1d68a528c37028c050807d00f6186a098c13103112af64e582d88b9701ec03c85ca90fb00ac1b98a3710fa0e5a090c02f02422af25b1c1c516c302440f44b5f84ee0eb42c84473887211ca5aec20d085d2d6e064887e96b3065c20640f3819203ca4e0c9c1164d01a64e0806896af02fc4f2409d818a02725aac44916a70f842174aab84da25d414981bb1555242e51b890b072d298e5318a4c96a309cc1494b4f841200b40d8467b889a19ea5a6c0df11ad08be117802e96970c2c5004b0782de2c1a5a4c3bf0cd9096e110825a934b104422984a1134928ae19f8a2a968f02cc0334b4589320ec42c84b43947a1ea43d784110f592a2e5458474947b28f43d384150f4928f620984170f5503c606680f08337066c0e545e7869a0e542f340dd82da098c06e48d987160492440c03100c921f60b7812284272364440887c813b07cc04e420380e607bc0e78212832f065c10181b08b6b28f416c800d002616d25a0c43d08b52c8e1a08337079d09162228b2280a7014c02a8244967f0c2c51b41b7841606da206c4a705c210321b0c33106c12cf61d88b3b81c20dfa59cca2307110c461a68310966f09d414a4b35861e0e5a4d9c25513652cce13885908bef125413883b30bed2cc612a8a1a965f0c8c1b34b2d8b0a174c1e78465098525b6202840112d9244e0f88912965726ac1bc4b29818a27d24f7c05113dd2c3e01980cb025e02ec0878b0f00c9))) (q (q (ReplayFast.packedGroup 6 0x600086130046029402f805d00b601642ed818f0bca23dc49b89251112127c4bc85d10b760cf40b085490d1e0a5a000c6130046061c0bd85e512f216c42d7857112f614cc00080df15fe17a413681ef1191000601185e50752029c052805f00b20dec241828d135e2a841e0899f112a07e4000896683e3056c0c4402383e223240114433844a2b6a0f8c3bb03e2017c02e805b091229720f8c0590cf2016c05380a50865008e33c864901be016c02c863b00ba0ff430980a7014a1a1c31083a9030a23dc444855507760cf40b0869700462bd421940238bbe0da41bd85790a920a5c58d81f10045155602d80590c8e196c1c185830c2225ec4d7865c88670a3427243f9867e123452b4251839209aa103c1c514b609a4247822b02e60944524419b885a10cc103819a801b0f7c1fc40098aaa00340044869892e1264434422f95a608ba450c37506e600ba44fc2750b791bfe37f845a82ab05541a78a48910711241f481c3085d22064d38ac714ad21f64bc897d154121e64b8896d12c521be051830d07360e744cb848d086901a64fb803700d1219621f8738898f12841df84c688eb125c21c8b3284bb14e42a0825d0906260a1dec35908e907be110897914d6090c2d885bb01fa056c06485970a7215242818975137a0a4c28c807303de04bc28780c1117e0ef40c4485f903610fc41746ff88be28b2372c3ad15590b6622982d88dc7060c57c468b8d1624bc233894a8d1711bc23289328ccf1dfc21c87828cab042452c402980520e7205ac1570169149621f85248c9b06142a241b782ae06da183c30710f918e621c89a4866f0cdc5944601862a0ae22fec33313ed14fe03e853e8b9302cc44045b580622d1a2cdc343165d12e62228a108723125425c435387460e42098c42d08660d4c4b540b5816a04c2078c15d01e1122624489108b330eac1628a628abb26844db454595f21514528438f879e0e3c1ab82ff11e5156624e89a88a63060c441452f877e2c5a27ec4fd09e90b6621d82d8833f06bc0cf4529951a12b2292c3af154d135e07084d688c7118c14944f181c20412272c8ff1129136649e890702022272268cae3061a02c41e3c3c715e1132e185890b06ea03ac026804907ed116e219842d040e118220dc4d908e1007e229801e837b01cc0de441987b22aba203c1c9033d0ff649288fd0202224a1edc44507b50f561ea847b0bf610ba1fdc14b091a2cfa1e5ca0314a223242dd83cb0c71000e1998002836f040c5874129880e06da091c1230dca09b4371412384e609bc37f4029824604a40b78396803b007401480ea87c703a407383e28133154c26f82d3013201921b0cb73066619521a8c14f0092053206ac0d515490496068812481230124048433f888e199a0e5c02d0396081c46e4321882e0a2218cc2710c3d0b7e22481c503d10b661ac847085a303a452f42b195d208ea153c2c511b5085e0be858e842b09d41368704840301f41a68a96839f12ec158416382c6063200fc43908220f5c238801f07e106c60fa8598835709dc221832083532bcc0848a59119100962248b5503ca1144012416d84e6164a0aac449038a10ca0a5c30b14290446437885f10c9019e227814a80c7083454c405588c20d3c2194043860a003e2238a2c8017002c02181551165002e0d588a900ce010c459805f0832018c45381f1001621e44dd805100aa003c4e68075116a0d2c088400f835622a402188b300be01540078111950a22ba007c525001621e402884191376019c03188a703e2010c459834b116a01d4278850d06a222e454e852f02da22dc1a988bd08d2085c14880af035622a402a88af051a0a2c11f825904c606a4450800f138a04420d5c0670832018c45381f1001621e44dd805100e62734005887902da22dc27081991162010c17188b2833300dc5b9416d80860b944594155870e0e0444f81611171019e02188b300be015429888bd00ce22e419a833b116e22d445689c280cf0c64021c0430136019a021c043116e002c43c84191376018c45381f10c02100c50440678832018c45381f11376019c45e833f0b69019e02188b70832018c45381f1001621e4504840309a222d421488a9099626fc26e8a2f05d622c2021c2d10832018c45381f1001621e44dd80550a52019c19988bd0c020ff402188a900f6081c058805b113e05542ee802282ab0554457404380c6229c0058879083207c419989bb0c020ff429488bd05a2019c457820d0086055444f8a1900f219320aac1610d15010e03188a700e60ccc0058879083207c44dd802380a227ca005c02307fa002c0aa88aa8017066401183fd02da22cc00588bd05f622ec2d4805900aa0ccc0d8820b01620d3c0e788b50ad60aec55e402382da22cc17d88bb0046229c201800b117a16a402188a300b201540d581b111561564100853f116e02c445a833306aa0aec45c82d9131e16920d8c16d001622f417d88bb0b52016402a81b101620d2403388b68363002c4c841ab82da22cc17d88bb0046229c2018155115611bc0cc415582da22cc00588bd05f622ec2d480431146016402a8559040214fc45b80b1116a05541998355057622e416c83cd139615ac1af82f11521008e0058023117905b600588bd06a60bec45d85a900b2015445680b080170bec45d800b07fe05b2005c00b0333) (ReplayFast.packedGroup 6 0x95c4b4438b88ba117c0584365875a12ba1a3c46d08d614c20a8c3ad0306125413a839114a615242378298802f005c0a8401d803a08ea195c12514bd000600088a0845f000411742db800221ba098c00102610b5600084d08563000415842018002080206ac00101a90ace00088e4855f00041f140638002018a090c00102410a8e00088c08537000455f428f80022c5213ec0010a55093e0008b0c8473000413e421d80022ba2109c00106c907be0008ab88383000451d41ad8002265a0d4c001068d02c600080b0805f000401741a1809e29220ccc33506bd064620b84b7058a04ac23d847d065624e20bcc8df08fa187a0a3c3af058a008c23d847d0656236a095c5251499041e0478a2702a20bfc1c940e587c22bb206ec44f011e07a2054c5250be5029e04e8263167d02961aa850a813b111c185814b08620f844f6405f94ae2d2c24683b50616052c06e839a80bb037c52f405b8002228459a802e80b3280432084250e41013e00089fc80430b44010403593620f4a010c0010e4229540e088a0802f04ac0a94007800203a4575400180ba17840cc80350002016c02c8007002e0a8c272401780020294159899b14e5001e31a81990c12127c02780df0c4225e430b84b10c3a008400b80eb076e16c42b883a906f60da429c80350002001c50e860d03521124301405d8c4218d40cc8609093e013c06f80a502ea06340a3813d0c2e12c42e88b030c39013e31a85e1006a00043108617009e0a6c02e848b047501760cc860912f2127c02f805b00ba02741dd838906da064204ec05b00b2174408180fd110901764bc85b10ae20ea402f805b06f60da41c483bb1471013e3108635006a178430b800100ba016c32481750542092c304849f020d00d63108635006a0d5c00082f5009e0954304849f0c2e0ea44d183bb01c9013e01a86210c6a17841ab861707520664304849f12f216c42dc89a30ae216241dd83d30ca20dec2588369014d00d631a803505de000405485e104aa18244bc85b90b1216bc4bd85b10ae2127c2ee82c30c420a4402d8059009e185c1d4837f01be03941dd85d1079e130c0bc809c81cb1a5c34e81a0815300d416186210c6a06642f086170c120ea44bc85b10b7215c42c4837f01be194411c83d10776039201ac63500b2017c01a82fc814f03940cc8001014e02940108017047203ac30e83b714aa29b414789e7055d00d60cc840f00be016c01a836d01520eec1c484a7034318a453c862e8333000412a81ee815328e430440358c4202a405283c90d2e00d42be81918c3a16bc4bd8b110c110276591809d042505ee21f84ce820f17441dd80e5047103d6282860a81cb017c02d8690806b000402e805b04aa05ea003c001044a046c514826b08661094002c29f098100062f0821d05aa184c31a8599014a18840c7818500020d5c17a800501be001c1e98587149e16cc2ac8682800f0ea430b400580b2001c01a83d307521a0c2018004806b161c2d988cb0af9001e02f80590cea2232002cb1d11d9000600086130c420614052818f043a166402f8059000a223444582ef11962242002c0010c2618840c280a5031e0b540d6812d0152017c07f80050a3a147c2a8808309be16d400388eb128625044668b270282251c48785f902ba03341c5400780be2dcc0038035123a00de19982d2800b0b5407f80010c2618840c280a5031e087401b80e5002600140c88361123d039610e8621014a063c309818500020b5407f803701ca247c19980f51236100c177892081eb18d42cc89c9049e1a0a072c21d0c4202940c78613030a000416a80ff006e18d42cc80350342068c2208ab3144a1a0c1d482da806f18d42cc861300be24fc1778945123a064401a81a1034609cc220841313a21a0a000c6130c420614052818f043a18d402f805905860bf4207857d0b761524000888d1286066426f851f123a2a4c0d040018c2618d4000805900be0b0c17e840f0afa16e42c485090c420614052818f05aa06b40968037111e041c06480410bfa154c2ab850501ca196c34f80f481cb13e40724037806e0adc309863500b2017c16182fd081e15f42dd85490b721624310818506c20f4c25b8294843b184c052805f00ba0164310818f030a24a4443821d125610444938037056e0d82208c0a5031e017402c888700be24a431a82ef125a246401a8595144a0d8426f8413002619ca10ec0a5031e017402c888700be24a431a859905ea0bac4968927006e0adc10e84df0a9e02a41b38313058e104c2088698843b02940c7805d05d6249c02c8887035a02a405385b5145e231c49183670b36289c10e438b8716043a16ac6130bb6017402d82d5014a063c47a42d58b3218a430982d50bb7061431042d5814a017c02d82d5031e23e216ac0a5080a063c2cc80a9014e016c23088fa835b18d431085f10c26060c13a8599035a0b5424e8a4b13510b562f680e10d0506b631085f1075a184c0c182750042005c07580a50316017c02e805910f623844748617149e2c4c1e9833d017e176c48982d50cb2277c24f81ac8bb7060c13a84030b1d166631a800100be017412b84a90b070f844c0455588921302208c41708221a6a244c08f089e07aa04ac09500c9093e5518ac0804710fc2cc4001804617ac01185ef0c4200040f7c05b00ba093c0bdc48915e9)) (q (ReplayFast.packedGroup 6 0xcae1358b6b065517ae3b3875d0ec61d842f5875a8d77218c09588548d3b173c21d88528c2f1d1413786168ccf199c3b9447b88f61d243b1849f004514de13685368ccf1dac3b881470ed9008e3ae876100461d6a201c4030cce1e9a18cc6bb0e2e12bc18c869d0e3e1c9c0a387328d3315f457d85b104e21a6437b85250df51b36416870b0aba1b1a35dc82d103620bc0a388248d3f1b7436d86d7028e1b5230bc7ab0f42185c3c7467b84da09d436846678876199a20ec41d0cf51a7641682710e611a6e21e84390e811a663ff86f908ea200234bc48d08591a3e16583da8bdf10fc21c87fa880710fc33341b5888a06d4201800c8397072c3a284430f0515662f783a707621e1a25cc79d0efa1e24537812a8843103c25c41cb887a10ec39c419b894e0b842ac4125838a049200bc23b088e0ee4248848b091e08a40e5819b01160c2c00b405588420152343c30905920b0216fc22514be296c0a082de8bf317e402482de8b9f21d421f88568823173c03d804f082200ba341c10515f519e622087b68ceb19d421c84410f890f2657b83c912e919d63e1843d105d196e1d4882a88c3118432d46558caa10f422088428cab1f3c21c87cc88130f8420443f9877611441fc4649858a2a6c1534613877628ca308c6550fd210e43f3442187d21082230c64908721aea210c04f084201ec2e74421809e109c21080a108c1183630986108bd7105c0a343c58c1a17aa0e5c225043a072c24783c5043919ce1dd8a66897b186c117446187ce173c4cc8460878b0c2450a42ad861a0f120d5c2c5035509fe089827e829f12f4156814e8203226c49d81011209197632e843d087610e43e9465d8cba1f9422188588cbb10fc22087d484ff09fc486465b8c921afa32ac43d088221da328c48b0922273a324c43d08821b32323c26f13722bca31dc22901f518d63c483bf0f0d18ce013836f87c20dc41b7802e8807065c09482448803172c00c43ff87fe1004201896e87ff256c1ff896480ab01542e7462f8b9e263402a83e71331173e217843100fa013a0e9c94f11a2074c4a9421b815e173c10d81ce8acf037c11a8566801700cc018800a8b9f02bc2e745ef8db20e8c36b43a595be0e9214ec29d0bdd0fc62c6857107e211fc1be41078d02233c06f81068bbb177442d83a310d904e65898655027104961358b6b024918a610e823683f712240fd80dc8c4304ac355461d902a0d6440f421784ea085a30bc49d0c05184e13682730f7518463e3826f1015183613a82730dd10a7613a826d0de506862e581a080430a7401040038176000a183c3b5060d182624a8868871f0e841c744cd80a21332265c3b5099506ae1d981aa8c070ea425742d586da0b52090cabb024117e62248b628be70ed4485429b95760a6a2f8c5f10f9209bc40645f184e609b43de45ef8fd609c437a45ed8e2609c440845eb8f9209dc38745e98bd21c3413b87c68bd309cc13a86e68bcb179440582710e19179613a826d0e010ace277836d056517863ff83a91009177e10889d68bbb216c43045db8dae09dc39d44d189a21b4413b87348aff12dc2bf41078586041a2cac5950e1209d440945998d0229944ff83528acf159c249459584da09c438a452b894e273a261c1050ea90a365218b6b0519047e08f84c30736124458344c3823e0e72113c227098511ee3b184130ec911be237847b10a5130e2618722899f133c29587148b0f139436982730d9d15661e3836d140e2ad22a9c237047a03a410e454f800e08ea2a2c83107620ebc386422787620ebc38d401d844e007228ec51d16d21e22298c451169114ae13b87cc8a4f126c26243a58ffa0e943fa451d87620ea436d44e584ee09d439b411d8002047451b44d184e209bc36741b184da06c20d9ca9f03650416082840f122d06ce0d981fd03c90eae3d083a90f1d0a0e14183a907561de2141c2830f11133e13982750ddd102e21f88988247048c205827104ee1ee2261c3b3109111ee1d78860878f0db41e340d1805203441ce428387520ebc3be428185020a0c05844338776230a205c2750245054624d83a1077e268a082cb43166212ac0a8841708161e843ba86df05c21acc3c78183075a03845278b130776126c0708a7713521e642dc836d0a1204141c4440b82a2105c3d087750f1e126c0a884170d6606142e883bb0c9a0efc3b38a330f310936115827b049a170a1a3c767084a1d12082c0ed020905463ce8b43068e054417088670866210c20589b2886711ec366440b844616a420780e9055e10cc0d7840a88f7061424d864d0ba220bc1dd83bf146621ca1a3c1510b52088c51e83470ee626cc06f82af09361e2c1d483f50f2a0efc340857116590d1e3588185068d11be1d583a91091119e21d8632868f25dc5288467161505463ce87a70dba0d1c12a8150868f266c23741518ee60d1c0a8446f96621e7436e87730ec6060c2a2415182a21dca236c275168910ce06a8aae86df0dbc15941a1844a0b4452d81170341097608d8225086600840b98a68821709c458883bf021609742e9446b84ee164a212c26f0b251046187842c87f70efc29343e3899226220d8c221093621f44bc8a6b0b6216bc2dd8a3902b614e429985490682096c12089d7018206c21e8c539137a096c1e4c10903760fea1c9c3e11505041e1dc81068723) (ReplayFast.packedGroup 6 0x884138813305aa00042be85af12f6186c12e80cd0ebe2d241df84530aba1b12158c09d044209c409982d500020ac4247823b024a1d82158c09d044209c416a82b1034e0a22158c61b0ec2097611282b084431b6c09982d500020b642be421d9692069e2288b5916a90346144822108a2069c120400186160ed4277805f060e0bf410e8001091a034411d4001829609740e1800085fb023416683f685ab02742be85b305aa0bf413b827106320d6c2ea83e109361efc11286b7094e1f5c249836900b50d6e2be809d05aa0bf413b83190b5e25ec39e8b49077e157435e84530d7d0c6624d87dd0d7229dc3ec42fd8afa1b6c16cc5b30baa1b6216ac133013a12dc2be85b90b120b6413b82d50e7d0b662be85b90b120b5436d42cf969214d416742b1948e055411c409d8a3a2bec21c809d02421e842be85af12f62c443cc4261893620a43858825077e1a041a9812f0ba1048657d843904c1027657d84390266048416c805f15f610e43b382b1044d017e0e28a45013a017a16cc1330afa16e42c4880705ab0afc01582b0857f0db412e42b18616123424785f30475048657d84390afa16c42c98744805712341f383e9110200ac1668120855b0ab41d083a70dd90ab63ee83ad0dd5042e085876684c3200c37e8807077e1574360425d867e295c2288ae4844f15f42d885390512096c22881bb150508660e28b2108be0a320e5c72504e2208a029c23100a504ce10c8133095e089c0e58105004609742fc859515f5097608284cf15f5072e01184af0266089c0e58023095e04cc2fc85951405072e2cf81ca843312bc20141818bb22a82099c1330302008c10c4133830204cc082802304ba17e405483c484bb02a43814243858a0df20c0c1810daa04cc0c08023020a1dac2c7817d0d5508662f485f90bc904ce09980230432167c33d4219804604cc369827109ca17e43ac41e5837625ca099c1810266105c3c14133830207943a5849f00461dac25685bb0a9216c429c86d515f62cdc099859f137a1d6a0f2c1810e96127c011876b095a12bc21b865d0b7615242d885390bf22aac3ad4181887e060420b8413004608640f2877484330ecc36f41e58dbe18c4316817683031c5c21f8afa82ef125444f898b02ee060416a852303e60d0427b419f8872173a0b0c2c507bd054e06f83f080a70fa4203401b8036014a08ec3e5033d029e2e5825c80b70ec426b405984da0f2a029c09f02390126377805a8057029c02f4023895e0ab402c802308a20a22011c02308922cc425788830092058410c805303d22d5403b8089005618ba029c883166212bc0b089d3041e0b7c224857d0b6214e40dd81dd05b2054c02986e50afa16dc26a847308a616bc4bd849b0d760ef44278b110ff1014e24d805282a70edc5708a1f02a603a42084161910611244fd80b703ca265404481970056013c017842d057a0afc2cd82fd081a107a015c02b01ce0ac2029c78f02561e0a024c0230892014c5b081e9085e01244624053895e008c23788831662274c10785f90376014a066c829077e1b32029c57d0b6214e416c85af0a6616dc26a849b0e2e0c642398a8b08ae1154229840908ea1a641108a3904860984029816100e203341ad84f50a22043c1df86e50e5d0d6e1ad835d0e31102624d8a8b0c3a1b9438b849b02561022237c0230bf211242be85b10a722cc424d84af03ca06ec16c84af0e2e0c642f584750d3d110e24d8829104a1c2c53b86c6881315f42d8849b0a52114c40c84750e390b6625a85ef0872096c42f405980b212bc156ca510b5e25ec5a1840f093617ec2044059966212bc02c877e82a30eec0cd4059895e008c02c857d0b5e25ec2db84d50892100c3ce82ad05b20ef41ac820f150e05440f28871094e0b840cb858285b320245888872855b11241db84ef055901662fc84af08060164159c4af0ec50abe257877e80b317dc36e4023966212bc011865d053e016420b878309361e3c20b83af058a187c2bf826f01be297c3b34059893612bc0118059053e1974237861f14a209bc13b879d0ec61b7452f84db01ce1e541db82b2853f1d0420b8744804701642588283095e100424d857d08860a7c2d885b904de0b642c480231336297c157847b0ef21e243c784f3077628cc31a447b8ae20a0c23d44b185060164257878b0e82110c13782770ec612c436e42b3844a0b4415944b18afa16c42b884011336297c157847b894e159a16cc57d0b62126c38b844308d6176c09586d4853f1ce4054873a834f069c2064059895e2d0c24d84af097212c432e82830afa16dc26a85b1092a19cc5af84250d3e11ec4cd8a5f01be01643bc878d05b21e3a02cc2250afa16c42928ad100b21dec14f8ada8ce71ce4095873a896312bc2be85b709aa1e943bf82d90f4d01662be85b10a4a12c43c1877b0f0219cc02c46ef80f201f41cd453588a22c7a1efc4950b2216c456184ac849702bc29a422d94f6170c54f80d70495067e116819e85ab125424d8520855b0f1c1db82ad05aa0a3c0df81e487bb123c1ee83df0a9d1ba654f8ac8895f0f6c17789168397072c26887170dd1110e24d857d095e16c4221859310c9072e38b84d1122e103c0e58afa88871d04221877e8dd3197450146e78e7e0ea439d46e587c2103236bc2750dc917e62fc8a5e8da30c1405846cf844a)))) (q (q (q (ReplayFast.packedGroup 6 0xadc163854d0aa217f2023c0611126011c47e80fd13aa23ba023c0611126011c17d8962808f011c0308893046e0ac617b895e846f030c0b5838705e20e144ad895912c208b42fe83cd139615ac1b185a506be2554232831512ca14fc4ae404780c2224c02382f112b22454477812f070a258417b82e912be08b406183cd056205c64ca88d0808f0184023889280c3018411b40cd856e0b4c2ad84e70b690186030817507fa03340b88956819b088c06642bf870e23f2158c31d09da02e214fc2e912b5072e1c0895a83630bc4449410b8702042c4ad41a98662257208cc35f131e17f2088c9150bce2572085c385000623f2081c4e10b6903762a58600819f0e1447e40cd924a224c1fe8103019e23ba006c00d1589029e24b84390b550086053802107760b2200cc51d0032022e1418067888e0f8a00cc2830d1e2cc40e580070bc214740d88067039a029400c80cd0a3a022c0d840cd8a3a06c405282bf0595022e22881190116042a033c2c116620a0c373851d05820e7c088830b00ce13bc0df8349089e190406e844f06161bfc033808f0912053c0d480cc81bb109c06e41bf8616113c19f8431091a06fc1588b3e82230b0428e82830dce0a7c08880070bb90b2e32d8820840f046c0e282068593041434442c185821b9a08cc11906ea2cfa160c51d03f60a0a015c44903d6171c044802a857f128c25b84c507a2174a158c3b900ce06a41cb429f853e01f41658a26853f11341ee8a70840f081c390421d82fe0872106c3a10a5d068625183fa8037006c523820d03410a760848536853712d4231887c851b0e54188428782fe0eb41e9427b84aa266a0eac27b04aa075213cc05f0995002e005806484c3015c03a83391399079624081e507a909762d885af0a8225ec167424f86620c542d6424d89fe154419e8b6d10fd08ce0df81e8845b256c19e8960844f041414441f588fa2caa0dec68b129225342348930832b06540fa81bc84430efc4d68680843b29944d5868084330b0c1c74215879e175c53e4131869604c20f3c4970815075611684a90499072e3d183a90f2106c60d8878907461e4a0d8c3a115b1022e166808b07ed04e61da8138834f0e2c541404985920122015c1c30055064603d807703cd058621c83af02c10606248822e8297111c18482c911e5042e027833e81db0ee4045832e81a3001c22383e3000102de0df821e814b042c24680a48093111c1dc832d144e0c242a94007800e008a013c2c506ee2b02003c00714a216c400084170f420fac5a183e10b520eac0138347014a2b443cc402b876e281c0244007804600041dc8007011e16fc0138079029e02da013c05b077216fc01580270aa5016e18482c907ce0b02015c0e701d2052c02786870aa5009e1558a74800f10040008027005609fc00380ed000202942be80d100b61e8426d879880b7016c3cf84530511016e220849b15a2180c3cb83f308a6016a003c3e707d2001c52f40d188821e3c3c684a5090a299c1618357134e18d2015c02700560f8406883e1088e15f42d7897b0b6200040c0842504de0ea4113875083031d8417084a701ca114433e8b490776066c3af40d18e9a1d7413782268057009c220802b030215f42d880d1084a0ea453c879e81a3110424d87650ec20fcc229860300b70754294402b8882060453c878c804f15f42dc8589004e1cec39f800107522b4439e802b0149009e223857d0b7216242d7853312f616c42a0857100020a44096802703220f8402d81a701a21ed417084a701ca114433e8b490776066c3d940d187c2126c06841a789361f041d48603155209e416185130b321efc1b68880832306442598439068d06460c08a790e85009e3ec87b114720efc01387d68303185c3b34161832205820bbc447060a0d24479414b889e0ee450e8488824312ec15a40ed871603b208fc3050471045617c832882170c2c51440ed888e2a0c21681c70da102961dc830b067e2d2c08d811f01490336223830b067e03341c5845a819b0ee418581150735016e1f584b50cea089c02d400f801e093a04eca2301f608cc133405b887219e2013c28907f21a22000c13307d6000402d84170826130c5a187750c5a18c436f8275004e1e641d3817708820a7c0d88767044a0862013c27507d62d0c1f084170986009c04e878f0ba61d9c1d8805f0b260a7a02dc0010b3e000407683e10266111c2be85b10b5e15044bd8121099213041cf810b0296033438185ed00b609c4407836b059d052e2be85b10a8215c457d8227087209843d0412181da0f8415f81328217000414e812081db00042cf800107d6107c1438390819b0a7413a826d042a2c44383409d87920cfc29d84510301016e3888b110de9009e55083f9135d006e0e2828c801f072414d400182660fac00085a9082e126c26186df16861e841f083ad135216c4235829f001e09740858798801f0f8402f82fd06160c1c007814b038600bc00d838a800315f42d7897b0b6215c4099809d05aa000411082710562009c24783e10476037c09284430ebe2d2434084530395009e158809d044209c409982d50002111c2be85af12f60b64013825d019a0874223802704ba09c425a81a70afa16e428485b709aa126c33e847107760f34253881d00b6194407684f10d85016e249836900b61b0a16cc2b1013a) (ReplayFast.packedGroup 6 0x249403a803b10fe25840b482f1112600cc032818d007a1372004c0090022257c1e6800312ba00ec01b895b0016256404182e9112500de01b800b12b100de001895d05760024008895f079a030c19d831506be15ac4e580368017004400588d10012257c1e680c302b600ec178806b0a3215ac0228188802300240ad800312ba004c477803b00a22564020801105ee0b94449895b0176019427082608023025c00988ef00a22564020800312ba00ec00888fd05ee224c1c3808712b500460288959002623bc004859700c2224c00988ef0192000c4ae833b00760b9c008895a80c31414271808480a3018448a807900c605ac03b800312ba002400988ef0076014401980bb00ca13742a889dd03da02c41a28b2712b5018e00988ef007623f41768893006602ec03284dd09fe165a030c0090006257400988ef071a06dc03b4045825a01a451a400980122582005c01311de04dc01840098702256c001895d002623bc1c28b27013623f2001c00911a2002c492801311de04dc018800312b2010401d806106260202004c0450646257c0058925001225841e6833501860c4c031856906bd00260e5800b124a0114191895f002623bc00189590076002448a80710196055c09780b50166024403e81ed016205cc4ab40b58666015c061804109f900260598091008a0c8c4af833300162494061807d007605bc05881ed070a23f40ac800881670114191895f00062564199800b124a030c1898961079a0462048c0450646257c199800b124a030c189801311de00ec1a6830312c202440ad83cd03120d7c096812f0ad2245412680d711f90116030895f001624940018959002623bc0228381070a256c47e833313ee026e4ce8596808b002c492806112be030c0018959007625840ad83cd01220624096804511262d5c03184dc8123018c28b400b801623442cd895f0006256401d806309ba2d5c048889280c7000c4ac855109fe17f44ad838100c62582048c1710017004c477800b05ee00c4096813502c62452005c07f0006256401d88930166002c1c0896100c6141427189e48017224c0018959002623bc01d895b001613742a884ff13ee026c1168afd019d004643f85070ab627da001c01100062342043c9c100c900e64f18914806300e41788031112600ec2ce4031839a01fc0188a9503a500e64af8959017213ac27d89cb0076004c477803901c6004c47780c911fa0e1c2fe895a80c7004c477803b070e2d6c47e40319126253c01d81d712a900461928a3500fa0332001c2bd00fa00ec17182f105d60bbc4ad889312be258c05f85c9066601ac26e856b0aa20b4c16b801107fe000c1a788fd070a25840188063124900c600988ef026e0f34018406380c6255a001c03b0c161414199807d000603c443f8925122a255c4b08201051a06b40ff831312ca27d44aa40858176004c477803300760192041cb5713d2093a03bc2ed112501a6189832503520d7a018c0b30076172401884e312c2146c0f8403d82ba00ec27f80830b1603bc08681ed047e09641428956802700ec05e808512b201a4009812d00ee0c4c19188d1007a020604385c90166276a03bc0bd00c201a2009c069017a004c1918090802701dc00982f50179004e4b188d10076172426f851f016602144ac803d129e1a841f681a503460204009865680d325740428959017a00ec17b82e51126256c19c8068810b0bac05e4031818600ec01885c909be138c274851b010a2a2405a8313022101ae449803b00d502f64af80bd00ee031c4ac8925018600ec5ab84e70ada03ac07a810b12c20f340cc40f586260c7404888d081d700ec063895916ae138c28d8925018604b450b88d1028224540ab8189079a042c4b040c7924a00ec06388fd070a25841e686ae818f0b8c4ad82f10006224a05ec95f007602f44ac804d05e20b8c177889312b603f44fc80eb1326258406388fd01ea21fa07ec9630b52257c44980bf007604b40a288d10b92137c2748a8912ba033615e8552817b01dc01d8b5709ba154427f85fd12b60e1c47e80f1122a04f40b1407793aa224a030c34306cd011e4e085c8807701dc4688061112600ec4af8047124a02f44fc82e505d6256c11680cd12b102f601d895f05d62564172895b056e0bd44b1812d00ee234403088930b6a01dc4688061112600c4059803b12be137426f855109d229fc042896506260d241b3408785ee224a03bc047124a040c0a288ef00c2224c07f88fd144201dc150895680ef00ec4af8047124a040c0a288ef00c2224c172895b05d6256415b82f512c603fc47e8385045a04fc48a815f02ca00cc03880cb00ee255405e84cd13de19640f6827d07fd0186158803b808e249407e806112b60ccc02b803b008e24940a2813f029223bc48a8087112603fc47e8165031e057c0c68959056e00cc1b0415f82be0e144b0418d8522224c05f818d164a255a0c6c04b064e253c0ce81e103be25541018952810f265401d40618076265401d8047124a018450288ee80c3224c07f82be8077021c081812d11a201844ac82f1112600c44aa8b7309be13a401d894e8207011c49280fd831a059c4ab406180c2021e0238925141e255a030c061112625544688103063a13ac2b0856b010e0cdc0e8896512a610a415c895c80c323444a782fb12c60fb414f831d007a)) (q (ReplayFast.packedGroup 6 0x11b2059c52d010e01bc039864b00ae1a5204bc637010e125404b80b3075e02d4257864b04e62d9a05ac07500e215040598a3f062614e404382910c6e01c403984af02661a34103825f0cc902ce257867e812f158c04b8618813726a424d86368133011431b409780ea01bc21f8a6081232cc400340878c2a021c0484095898a1a4c2288b550c55024631b8007095e1892043cb310c29012e0be8038807f015c01a403184be197a013c97509a62c62010c26d0eb9004e0008007010a004c21f80210032132402e857d15f616c42d7826d12f6009c3c4826d0e76112400d86410fde2c4440e4027887e0b140a3804b0ec10086003876d0026001c00c80211082105c0b04021887e0b14252849b000e051c20b8a510b6216bc2c6857112f614cc013837909061fcc01083c1135d0086262824103f20bca009c00701a200041f58013106a1fc452885af12f626bc58883bb1066066c41b84130ccd004e01f80850032004c003800101a21ce4010884b0fea104c42385b10d1214e41dd83bf108a0edc1038a6d102a042457b402181a200040038a510b5e25ec01087f90062131c3fb403194a216ec2a482070fda23244eb83bb041e00aa010ca510b5e25ec00080d1000e2c44010826d0062081c40c8a79103500c600d8816804321f452885af12f626bc1e183bb0b7216245918b110b7615242d880d1000201b40188293041e07cc015866b0cd2168a009c0d1010a1ce41f0803f01a2000422480210872213452880131192054442840218042006402e8afa804300fc00380d100020174010401b844a006a010c44907c215f42d7897b00420efc0098aca804309b404387ed00421fda043c9af15420eec228819b1642205a01fc0d1010a0fac3e88019010e00fc42b841706422bec228826d16421d82043c0d1010a1f44337867110aa104c4238689051216ec1a0845308b2152404384b50526163c060815b0b45021e209800115f609b416f8760810b02445988091010a021c13986d30122021c13984c9020a0fac5098666810f04140434091800e0fac01a841701a2024413986668123105c043c01908822bea042c12d0002110413b810515f604b41d68b3116ca1dc402285bb0a922a4a041c28f03d50206153847f00c501fe01a8b65037901de13685bc80db125c2e0406b887e0ebc1628153047500e635a8019006a12bc35884390072105c57d40398d5a00e435a84af0d62017620b8034807312bc35886b50936188435a84af0d62034401c86a504e609bc354827b0d4d00e635a84af0d6203442f180390d4e09b413886a90d420954024c0490aa500e635a84af0d6200e435481fb04ea1a82025c05d07e100d63d780350eea012c00384af0f4d012e01a8b310ee900d63d08291099200d43aa8223008a16e42c4804b0d660614326876714ca1e641b683f50c82108c5144033961200ca006c129001901a6070821c80cb11241194063875e090a02bc27300ad010e22e8042802f297c00b4061848e1ba202bc43d03b501461d786488097012c3594035806a1aca025c7af0dbe126c3c783b114ee012c52887990b6215c459d84af0f4e11ac162874504f21e0a025c6df095e1e9c00081051366085c3ba40358f1e128c24c86310c5a1e8400c818512fe0eec1df879906da012c02886df01c21b5c13a8b37167600d42a18547063614542c481390f0501461db8a3314da0a743b3404b894625fc1e183c10ade15e42b8897b0a921614550829715260f4c0f98a40808f0a9c1628576808b04142be40118ae2150400840418182065201fc19f0d3900f60e4811c8077114c20a8ab6807309ec003403787fe21e2019c23904c900c60c38b05018a0a6200ac2c30841004e1b5825c80171a6c20184390f16002c2598a510b6215c42a08011002a16c42b8808f09660fdc46981bf0866295a008c36b020d002e00580130022126c00a843914ee1b7200ac4390f29004e21c878a801710e4008800b0f15004621c86b0801712cc0088a510b6215c41bd847d0015004621c8010801726a42d88571087212cc00582c306fe004607086dc80170da44d485b90b1210e4259800b01c22204396400b935210e42dc85890b62145425984b5167e0fdc440810900fe04ec3964009912e2272001c00b11260024001895d00760b94171895f12b22d5c06e84dc80170ba4004c00b05ee224c00988ef00660044096800312ba256c15d8009124a00ec023809911a213e409f803880170044096803111a2257c0058037017e005201bc00312ba256c593855b09ce0044096803111a2002c00988ef00762bbc00ac06d112500460058011001224940b2801301b100460048925001605940c580131365002e4ad800312ba0aec19c800b0022000c4ae895b11fa002c15d8339002623bc064805700ea00ec07980f1047e24544ab894f007e0c042b080150326271c4a940118abe1402005c01311de23f4001895d12b60ce401d800b12be00444ac82f7112601044fb85570ab61414273809515f9004647e800b05d6257a005c313000625740048925062e0c544688959009628d40ce88d5025a052448a800b017e06c2005c15d002623bc064895b00122494001895d00161404281850d04c2043c0f6838d12c205a40e0835512ca07cc0fb895503ba254a005c15d002623bc064800312ba256c19c80570012) (ReplayFast.packedGroup 6 0x1c01a869b00be02d4298803a8017001c0008015095e189c36e87630f16126c4d485b1003600d4005826d04de1dcc3a0801100e600ea005c0190015006e0008007080601640118772802b000400a82710565005601a80010042006400a800b8016280a00ac01b0032005421d844b0039005657d801502f1006e000801b095e1e9200dc007093a10541b2843b00360072010c4af0f15007600082ae80371a3c005401381760112003c001095e1e72000c05d004a00840008013000e00740e6802709361fec33b8839095a16c42d785bb05121a2429c85330a920d0400d881b15ee2c6457c897513ae055c0204027804a007401080070ed600840008013000e006c2be85bb0a9216bc29985b10a7210e401280210002004c00e84950d120eec01387ed04da275c2c8820f00560e92013c025003a29e424d8013039a009c3ad402580420004009800700360084003802500ba126c25685b1058a0ebc21f8b4d07e10096012805d0042001c3b6826d092a15f42d785bb0b6625ec2a4817b052600ec1078001002626d41dd802a804b1d7402e80a88043041401080a9004a0084009844911ce00a400e875a8053004c22480450b62150400e822b038a296c084822708a210c417f8a3f0076020c09940259662008402285b10ae21634082805b002611244738021008a16bc4bd85b709aa041400e802909660e8c01d80570a8a20e404b8837004a01940e1866d08a228b418782230a9d01961dd8013008a16dc26a8105004a02dc0154057802601142dd85490b5e25ec00e89b513ae0eec107802b026500a602285b1003a015c136806d0cee011411385bb0a92275c0f985af12f626d41a08013039a2be4060815b0051015e12c80450b62004c41c809700da20dc2f284a907c2088c567805680b72d340404021804200743bc402180b600840098a0d00dd00860328b3100421db2032c0450b62079c3c4405b8266007600980d100b600745988064803b113c47380bf00390196009803f01a2004c22788e700b601ac042802f01ee01c425583eb083e088c032808f0366094c12580b902e6059c2e689e101f20b9403f406b802603440358b31010b0234032c9fb00ca087a035c01301a2088c22788e709520f8402bc49300ae0dba008c3a1002100b61cb803a8027024400c8013020a0fac016806b010a19542d08460810b01ac21c80850fc101ae009810515f600b601685f1017a01142d88223020a01ac3068067024500b62c388d70b9602f411180e901ce030c016802f07ce08ba016c5cb005a003c12480528187286c05ec25713360174068860d015217c205cc9d90516171a05acab1038a112408f8430811309dc0f1408382360edc0e2820704d20b6c11c4073811e113c1e385a7010500ce0e3803280e312340c0400d888a003405a406f8892071404481e8807712bc01a8795018600ec0378ad50f3601c420b849b095a16c42d7853912f614cc3b7874f15421a4c2288027017900ee3cd8795082e1e6c3ca849b087214a425684510b761524039803b0172275c05ec75f16421e5a05cc0710f36126c06880c3106604ac3b6407381861dbc3cd849b095a16ec2a4807280e302f43cd80450b761524061807100de1dbc039cb510e7901c6061879b020a01142d8807303f6031c22480730f3601142d7897b0b6215c429c858d020a088c11d82df01be031405c81e500e224e2063c851044601ac42e40c581861e6c3b680a91065030e3cd8091017902fe24483b90aaa154c15481fa80eb11442298074817712542d885af0b7616444bd854908c6149a037c06f0f3101ce3cd84af00e600043ca4073895e02fc02285bb0a9201cc413872b10da1b8c598883c80e702ec14880450b76152405f80c500e62be40618760818b1c14394864d0d45030e02285bb0a921b8c3af40bb8176030c00c8682818710e4598883e817f089405f812514bd02fe05e8001008a16c429681d501761b3c0dd80bf018612cc15681d915aa1e62061c0bd000201142d880bb00da164c3ef40bf817a000402285b10ae2075408280bb0ede297c06f855915f605b41f7837f0fad02f62578794817712bc3ca879b0176266c00086d904ea09dc05d8255007e1f2a05dc6d904e21d7a05cc8170102207205ac19716a502ce108864281130224580822b0502296c0aa8117009d026e1b583bf0432233a03dc07b00fa285204cc23104a1025e2298226812b0efc31c40298052168a043c1cf13d627c203acb530f5901ce039817f02fa20ea039c6c903061b2a038c77b058a1e1a037cad50e79015e0d781c30bfd00fe1128a47038a171c505899a805318dc01485b1013500a6043807100e614e4014825f0c1d00a601f8087052200a400d8056805300a404c40578c6e12bc0008624807f14b4043806f00e600d402b86048063111c1828177085900a631b80870052025c2d7897b007e14e403880730936097c33081c5012a1a12014c097007e12bc03a80710a8228fc29c8087052218dc0398029026619ac1038030805301d40388541147e14e4043863700e600a4346825f01a2198c11581c505be0caa014c05f016600a424884cb047500a618583b5167e00a42f980db047502ce043829103f500fe2578619016614b4043806f00e600fc03a80710a8228fc29c808700e618fc322825f0c7a029432785f50872))) (q (q (ReplayFast.packedGroup 5 0x894007402f8cba00041eb86090a7a160400a82a70045004e01082770081003e5b588d904d5002e0dd80588013126400a4003800e1114001400780061a3c00480150746000c01a802b00460d64017400385a2172c112800700062b7401e836e800f000c11285cb14be266c56e80e700c2013c02984bc8007004c1dc84470006239c0898117000e08940078213001603b41318054800f004c1dc84470006044c0034013808600c4009802300a20052009c00100ae008c023878900260d6404a4051844a0f84253849300be0da456b80010b96089452f854f01be026403181090ade15ec1a9802a808f000402b8b4307ae011a021c01500ca0dac25f822500022b3c52f80df02860264319805716860f5c0288022806f114c02b403180e201bc04c82251612153a017c3bf159a0854161808280230b7c010400980e20042001c5c305be00bc04c88e7098201ac0048073029a0d440498043037208941338005008600e42e28003090e00c434782ef05e22d0c08040038072171406a804300ae02b424988e305ba000c01b82f1022901ce2608009015a170c1528267013a1244245848f010210b41aa8388801302b42e182df060a0d2c1a68093054a099c04e8690800713640018009080a188c480406b91ce00bc13f80b080230194008807d013e028405182a300fd0046032802f002201d403f807b06aa1a5a017c1c704d609a42478b5c80230194037809900e605341a881ef005e09ac008806b00f610ac1c180d280e70194039807f02d2142a039c065016208040b38903007501be037807300f5020e093805680ff01c4032807e810302b40518130805b0eec016404d94be01341ed403b873200ea03fc39b007501ee1ce803a80eb0c3401d4073861e00ea038c11b007501be1b9803a80d70dd401d4065876e00ea02fc36d0075003600681b480bb0e8c110405b850e26ac59e400180021ea202cc00100e9015e00087ac808b0004308404180021b82019c0010de100ae00087a2805300043ed402780021f8a012c0010ed1008e0008784804300043a3401d80021dda00dc0010ead00560008790802700044354011940e00ea007c0af0065001e1f0807b0086001c058400b888e03b40a5800e800f0f8403d80ab038e069a000c4af002204cc00580010076184c464400194a216e42c4800100221dfc00383bf09e600d2008c007000229442d885b90ae215042c480110dba111c009803b01361e2a009c00100221b74052800a8023000452885b10022002c003849516be1d04568805f0075004652880010b7615240088773006a12cc25a80010536004c3a940118b5e25ec00086270016) (ReplayFast.packedGroup 4 0x8ec248848f12a210bc29584bb07760ad40ba80030032001401a8021005609bc3294003804a000c002c0350026001401180090036128c0058001083a245c02b802b081e114c1ac841a801700ac00a800500460b1401a828306b2002c01c837f00ba016c2ba857100be01042b2858500ca0c7c27982ff0059002e00a800500460b1401a8359003e015c00482830072129c170801b09460384020820d0016017c03283bb005100265988006800b002401f800f000e001428e8b310036009401a801304e200ca007c041000b113c0038a8f011e0ee4002804900f2053c0c8400b879e07d458b4005800a0aac154800e800f00540038041003a004c236854304ea012c14a400780ce0a0c00e80070022004c00a80390932009403b81850055001e00e8035000e1114304808b1269001e0038067006a009413980130bbe150c29c82830b2211dc23c80b3001625ca019c4a3006200dc2904031894616ac290898708a2096c0dd839280532ce401d4013806a004c21d8022802710e43478000801f04840f540038006004c010800f006a10f402b80370942147400a802789321482007c225004e0f6420c837100be003c1128445009a07243194027808a182411284a707c2124c02f8039004e00ac28e8041077e022401c4027806600a40348026801f)) (q (ReplayFast.packedGroup 3 0x39c07480df0006096401a8007000a1004005804f08a2114c02b82e1094e1b940728985086a0bfc00682350926017c00a857300550036200821b0c522d3c0434009847a001c4d9800b08a200d422980570dca0024303400b8036128c0064009801202bc0558007000a26cc2008003006a006400980170476123c11480fb0022002c102836700420054015801b004609bc24c864706b2119c0d089090a1e23c2008c45108be015c007c4a1001b000c00c80050026008400a826f004d002e0018019000a09142068057168600bc1378020801302ac00389b3047618ec00381fd041226cc0068001041600140018259130a) (q (ReplayFast.packedGroup 1 0x261c03685d30c12002c02b8013154200c412d845103760f8421a82ff0c12000400480050042005402081ab0045002e01a8453001d00260038b310012) (ReplayFast.packedGroup 0 0xe2cc400d803500060964002800909a200642578001014e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16563 : (runProg 6 (evenMask 217) (s16563,get4 s16563 0) p16563).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1.H2 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4521 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4525 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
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
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h31 h63 h64 h72 h76 h82 h84 h90 h94 h100 h107 h108 h117 h120 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u36 := (R u100 Z1818 100)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u106 := (R u108 (R u107 (R u100 Z2270 100) 107) 108)
  have u112 := (R u108 (R u107 (R u100 Z2273 100) 107) 108)
  have u124 := (R u108 (R u107 (R u100 Z2276 100) 107) 108)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s16563 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5470 u106 106) u120 120),(R u1 Z4 1),(R u1 Z4 1)⟩,(R u71 Z1165 71),Z2620,Z4100⟩,⟨⟨Z267,Z6753,Z267,Z267⟩,Z1590,(R u57 Z2946 57),(R Z4568 u106 106)⟩,⟨⟨Z551,(R Z7250 u28 28),Z551,Z551⟩,(R Z1894 u53 53),Z3424,Z4968⟩,⟨Z772,(R u108 (R u107 Z2220 107) 108),Z3756,(R (R Z5143 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z5545 u106 106),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u57 Z1248 57),(R u117 Z2746 117),(R (R (R Z4162 u20 20) u84 84) u112 112)⟩,⟨⟨(R u71 Z325 71),Z6885,(R u71 Z325 71),(R u71 Z325 71)⟩,Z1640,(R u63 (R u57 Z3029 57) 63),(R (R (R Z4733 u20 20) u76 76) u84 84)⟩,⟨⟨Z644,(R Z7409 u82 82),Z644,Z644⟩,Z1949,Z3498,(R (R Z5014 u106 106) u112 112)⟩,⟨(R (R Z885 u20 20) u26 26),(R u62 Z2351 62),Z3828,(R (R (R (R Z5175 u20 20) u84 84) u112 112) u120 120)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5635 u112 112) u120 120),(R u1 Z44 1),(R u1 Z44 1)⟩,(R (R Z1363 u28 28) u31 31),(R u62 Z2790 62),Z4212⟩,⟨⟨(R u7 Z342 7),Z6920,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1706,(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),(R (R Z4810 u76 76) u120 120)⟩,⟨⟨Z683,Z7463,Z683,Z683⟩,(R u7 Z1997 7),Z3614,(R (R Z5067 u20 20) u84 84)⟩,⟨Z1054,(R u63 Z2409 63),Z3873,(R Z5228 u112 112)⟩⟩,⟨⟨⟨Z141,(R (R Z5768 u106 106) u112 112),Z141,Z141⟩,(R (R Z1473 u31 31) u61 61),(R (R Z2876 u120 120) u127 127),(R Z4383 u106 106)⟩,⟨⟨Z453,Z7069,Z453,Z453⟩,(R u107 (R u100 Z1799 100) 107),Z3353,(R (R (R Z4919 u20 20) u84 84) u124 124)⟩,⟨⟨(R u7 Z723 7),(R Z7594 u28 28),(R u7 Z723 7),(R u7 Z723 7)⟩,(R Z2053 u36 36),Z3665,(R (R (R Z5108 u20 20) u84 84) u112 112)⟩,⟨Z1118,(R u121 (R u117 Z2544 117) 121),(R (R (R Z3978 u20 20) u76 76) u84 84),(R (R Z5295 u112 112) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z5496 u120 120),(R u1 Z12 1),(R u1 Z12 1)⟩,(R u71 Z1172 71),Z2660,(R (R Z4130 u20 20) u84 84)⟩,⟨⟨Z290,(R Z6783 u28 28),Z290,Z290⟩,(R Z1602 u127 127),(R u121 Z2956 121),(R (R Z4584 u106 106) u124 124)⟩,⟨⟨Z599,(R Z7260 u31 31),Z599,Z599⟩,(R u117 Z1903 117),Z3437,Z4973⟩,⟨Z780,(R u107 Z2241 107),Z3762,(R (R (R (R Z5150 u20 20) u84 84) u106 106) u112 112)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5563 u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u121 (R u90 Z1271 90) 121),(R u117 Z2761 117),(R (R Z4170 u20 20) u84 84)⟩,⟨⟨(R u71 Z329 71),Z6889,(R u71 Z329 71),(R u71 Z329 71)⟩,Z1650,(R u121 Z3059 121),(R (R (R Z4755 u20 20) u76 76) u84 84)⟩,⟨⟨Z650,Z7416,Z650,Z650⟩,Z1971,Z3506,(R Z5029 u112 112)⟩,⟨(R Z938 u20 20),(R u62 Z2360 62),Z3835,(R (R (R Z5181 u20 20) u84 84) u124 124)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5711 u106 106),(R u65 Z66 65),(R u65 Z66 65)⟩,Z1372,(R u126 (R u117 Z2807 117) 126),(R Z4228 u112 112)⟩,⟨⟨(R u1 Z389 1),Z6934,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u100 Z1739 100),(R (R (R (R Z3315 u112 112) u120 120) u124 124) u127 127),(R Z4830 u76 76)⟩,⟨⟨Z693,Z7481,Z693,Z693⟩,(R u71 Z2013 71),Z3619,(R (R Z5088 u20 20) u84 84)⟩,⟨(R u117 Z1067 117),(R (R Z2451 u112 112) u127 127),Z3877,(R Z5237 u106 106)⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R (R Z5777 u106 106) u124 124),(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,(R (R Z1497 u94 94) u125 125),Z2888,Z4521⟩,⟨⟨(R u90 Z483 90),Z7075,(R u90 Z483 90),(R u90 Z483 90)⟩,(R u108 (R u100 Z1853 100) 108),Z3373,(R Z4927 u106 106)⟩,⟨⟨(R u71 Z740 71),(R (R Z7739 u28 28) u31 31),(R u71 Z740 71),(R u71 Z740 71)⟩,Z2083,Z3689,(R (R (R Z5113 u20 20) u84 84) u124 124)⟩,⟨(R (R Z1127 u82 82) u94 94),(R u121 (R u117 Z2551 117) 121),(R Z3994 u76 76),(R (R Z5310 u120 120) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z5514 u112 112),(R u1 Z16 1),(R u1 Z16 1)⟩,Z1197,Z2667,(R (R Z4136 u20 20) u84 84)⟩,⟨⟨(R Z295 u72 72),Z6791,(R Z295 u72 72),(R Z295 u72 72)⟩,Z1606,(R u121 Z2963 121),(R Z4652 u112 112)⟩,⟨⟨Z625,(R Z7308 u82 82),Z625,Z625⟩,Z1919,Z3446,Z4983⟩,⟨(R u1 Z814 1),(R Z2318 u61 61),Z3780,(R (R (R (R Z5155 u20 20) u84 84) u106 106) u124 124)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5598 u106 106),(R u1 Z36 1),(R u1 Z36 1)⟩,(R u121 Z1279 121),(R (R u117 Z2769 117) u125 125),(R (R (R Z4179 u20 20) u84 84) u120 120)⟩,⟨⟨(R (R u71 Z333 71) u72 72),Z6893,(R (R u71 Z333 71) u72 72),(R (R u71 Z333 71) u72 72)⟩,(R Z1654 u94 94),(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z4762 u20 20) u76 76) u84 84)⟩,⟨⟨Z654,Z7442,Z654,Z654⟩,(R u7 Z1981 7),Z3550,(R (R Z5039 u112 112) u120 120)⟩,⟨(R Z964 u84 84),(R u62 Z2367 62),Z3859,(R Z5212 u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5729 u120 120),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1392,Z2825,(R Z4248 u124 124)⟩,⟨⟨(R u65 Z418 65),(R Z6961 u28 28),(R u65 Z418 65),(R u65 Z418 65)⟩,Z1765,Z3322,(R (R Z4907 u20 20) u84 84)⟩,⟨⟨(R Z703 u94 94),(R (R Z7513 u31 31) u82 82),(R Z703 u94 94),(R Z703 u94 94)⟩,(R u71 Z2021 71),Z3642,(R (R (R Z5095 u20 20) u84 84) u112 112)⟩,⟨Z1079,(R (R Z2477 u44 44) u64 64),Z3881,(R Z5261 u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5823,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R u62 Z1510 62),(R Z2899 u64 64),(R Z4527 u112 112)⟩,⟨⟨(R Z515 u43 43),(R Z7140 u31 31),(R Z515 u43 43),(R Z515 u43 43)⟩,(R u108 (R u100 Z1859 100) 108),Z3384,(R Z4935 u124 124)⟩,⟨⟨(R u71 Z748 71),(R Z7768 u28 28),(R u71 Z748 71),(R u71 Z748 71)⟩,(R u121 (R u107 Z2125 107) 121),Z3708,(R (R (R Z5120 u20 20) u84 84) u112 112)⟩,⟨(R u7 Z1135 7),Z2581,(R (R Z4050 u20 20) u84 84),Z5432⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5537,(R u65 Z20 65),(R u65 Z20 65)⟩,Z1210,(R (R Z2689 u20 20) u36 36),(R (R (R Z4151 u20 20) u84 84) u106 106)⟩,⟨⟨(R u7 Z306 7),(R Z6845 u28 28),(R u7 Z306 7),(R u7 Z306 7)⟩,(R (R Z1632 u28 28) u64 64),(R u62 (R u57 Z2971 57) 62),(R Z4698 u120 120)⟩,⟨⟨Z632,(R Z7398 u82 82),Z632,Z632⟩,Z1931,Z3471,(R Z5005 u112 112)⟩,⟨(R u65 Z851 65),(R Z2344 u125 125),Z3823,(R (R (R Z5169 u20 20) u84 84) u120 120)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5605 u120 120),(R u1 Z40 1),(R u1 Z40 1)⟩,(R (R (R u90 Z1337 90) u94 94) u122 122),(R u62 Z2783 62),(R (R (R Z4184 u20 20) u84 84) u124 124)⟩,⟨⟨(R u7 Z338 7),Z6898,(R u7 Z338 7),(R u7 Z338 7)⟩,(R u1 Z1666 1),(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R Z4777 u76 76) u112 112)⟩,⟨⟨Z675,(R Z7450 u28 28),Z675,Z675⟩,(R u7 Z1990 7),Z3591,(R (R Z5062 u20 20) u84 84)⟩,⟨Z969,(R u126 Z2394 126),Z3863,Z5222⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5740 u120 120),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1447,(R u63 Z2843 63),(R Z4344 u112 112)⟩,⟨⟨(R u65 Z427 65),Z7042,(R u65 Z427 65),(R u65 Z427 65)⟩,(R Z1791 u43 43),Z3339,(R (R Z4913 u20 20) u84 84)⟩,⟨⟨(R u7 Z710 7),(R Z7589 u28 28),(R u7 Z710 7),(R u7 Z710 7)⟩,Z2044,Z3649,(R (R Z5102 u20 20) u84 84)⟩,⟨Z1098,(R u121 Z2535 121),Z3886,(R (R Z5270 u106 106) u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z6713,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,(R Z1521 u26 26),(R u57 Z2937 57),(R Z4548 u124 124)⟩,⟨⟨(R u107 Z538 107),Z7195,(R u107 Z538 107),(R u107 Z538 107)⟩,(R u100 Z1863 100),Z3413,(R Z4956 u106 106)⟩,⟨Z765,(R Z2157 u44 44),Z3715,(R (R (R Z5138 u20 20) u84 84) u106 106)⟩,⟨(R u7 Z1148 7),(R (R Z2608 u82 82) u122 122),Z4064,Z5459⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5485 u120 120),(R u1 Z5 1),(R u1 Z5 1)⟩,(R u71 Z1167 71),Z2623,(R (R Z4122 u20 20) u84 84)⟩,⟨⟨Z268,(R Z6754 u28 28),Z268,Z268⟩,Z1591,(R u57 Z2947 57),(R Z4570 u106 106)⟩,⟨⟨Z557,(R Z7254 u28 28),Z557,Z557⟩,Z1899,Z3425,(R Z4969 u106 106)⟩,⟨Z774,(R u108 (R u107 Z2221 107) 108),Z3758,(R (R (R Z5145 u20 20) u84 84) u120 120)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z5546 u106 106),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u121 (R u90 Z1265 90) 121),(R u117 Z2751 117),(R (R (R Z4164 u20 20) u84 84) u112 112)⟩,⟨⟨(R u71 Z326 71),Z6886,(R u71 Z326 71),(R u71 Z326 71)⟩,Z1641,(R u63 (R u57 Z3031 57) 63),(R Z4743 u76 76)⟩,⟨⟨Z646,Z7412,Z646,Z646⟩,Z1954,Z3500,(R Z5015 u106 106)⟩,⟨(R (R Z888 u20 20) u26 26),(R u62 Z2354 62),Z3829,(R (R (R (R Z5176 u20 20) u84 84) u112 112) u124 124)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5640 u120 120),(R u1 Z45 1),(R u1 Z45 1)⟩,(R (R Z1364 u28 28) u31 31),(R u62 Z2792 62),(R Z4216 u106 106)⟩,⟨⟨(R u7 Z343 7),Z6921,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1712,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z4818 u76 76)⟩,⟨⟨Z685,Z7469,Z685,Z685⟩,(R u71 Z2007 71),Z3615,(R (R Z5068 u20 20) u84 84)⟩,⟨(R u117 Z1056 117),(R u63 Z2411 63),Z3874,Z5229⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z5769 u106 106) u112 112),(R Z162 u20 20),(R Z162 u20 20)⟩,Z1487,Z2882,Z4391⟩,⟨⟨(R Z461 u26 26),Z7070,(R Z461 u26 26),(R Z461 u26 26)⟩,(R u108 (R u100 Z1846 100) 108),Z3355,Z4923⟩,⟨⟨(R u71 Z733 71),(R Z7595 u28 28),(R u71 Z733 71),(R u71 Z733 71)⟩,(R Z2055 u36 36),Z3672,(R (R Z5109 u20 20) u84 84)⟩,⟨(R (R Z1123 u82 82) u94 94),(R u121 Z2547 121),(R (R (R Z3980 u20 20) u76 76) u84 84),(R (R Z5296 u112 112) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z5510,(R u1 Z13 1),(R u1 Z13 1)⟩,(R u71 Z1174 71),Z2663,(R (R Z4132 u20 20) u84 84)⟩,⟨⟨Z291,Z6785,Z291,Z291⟩,(R Z1603 u127 127),(R u121 Z2957 121),(R Z4624 u112 112)⟩,⟨⟨Z609,Z7295,Z609,Z609⟩,(R u117 Z1905 117),Z3441,(R Z4976 u120 120)⟩,⟨(R (R Z805 u72 72) u76 76),Z2295,Z3763,(R (R (R Z5151 u20 20) u84 84) u106 106)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5566 u112 112),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u121 Z1274 121),(R u117 Z2764 117),(R (R Z4171 u20 20) u84 84)⟩,⟨⟨(R u71 Z330 71),Z6890,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1651,(R u121 (R u107 Z3060 107) 121),(R (R (R Z4757 u20 20) u76 76) u84 84)⟩,⟨⟨Z651,Z7418,Z651,Z651⟩,Z1974,Z3519,Z5030⟩,⟨(R Z940 u20 20),(R u62 Z2362 62),Z3840,(R (R (R Z5184 u20 20) u84 84) u120 120)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5712 u106 106),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1388,(R u126 Z2815 126),Z4231⟩,⟨⟨(R u1 Z392 1),(R Z6937 u31 31),(R u1 Z392 1),(R u1 Z392 1)⟩,(R u100 Z1750 100),Z3318,(R (R Z4876 u76 76) u112 112)⟩,⟨⟨(R Z699 u94 94),Z7482,(R Z699 u94 94),(R Z699 u94 94)⟩,(R u71 Z2016 71),Z3620,(R (R Z5091 u20 20) u84 84)⟩,⟨Z1070,Z2458,Z3878,Z5239⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),(R (R (R Z5786 u106 106) u120 120) u124 124),(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,(R (R Z1498 u94 94) u125 125),Z2890,Z4523⟩,⟨⟨(R (R Z488 u76 76) u106 106),Z7077,(R (R Z488 u76 76) u106 106),(R (R Z488 u76 76) u106 106)⟩,(R u108 (R u100 Z1855 100) 108),Z3375,Z4929⟩,⟨⟨(R u71 Z742 71),(R Z7743 u28 28),(R u71 Z742 71),(R u71 Z742 71)⟩,(R u57 Z2089 57),Z3691,(R (R Z5116 u20 20) u84 84)⟩,⟨(R (R Z1128 u82 82) u94 94),Z2560,(R (R Z4010 u76 76) u106 106),Z5418⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5515,(R u1 Z17 1),(R u1 Z17 1)⟩,(R Z1203 u20 20),Z2668,(R (R Z4138 u20 20) u84 84)⟩,⟨⟨(R Z296 u72 72),(R Z6808 u28 28),(R Z296 u72 72),(R Z296 u72 72)⟩,(R (R (R Z1628 u28 28) u31 31) u64 64),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R Z4668 u112 112) u124 124)⟩,⟨⟨Z628,(R Z7309 u82 82),Z628,Z628⟩,Z1924,Z3447,(R Z4984 u112 112)⟩,⟨(R u1 Z817 1),(R Z2320 u61 61),Z3782,(R (R (R Z5165 u20 20) u84 84) u112 112)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5600,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u121 Z1280 121),(R (R u117 Z2770 117) u125 125),(R (R (R Z4180 u20 20) u84 84) u120 120)⟩,⟨⟨(R u7 Z335 7),Z6894,(R u7 Z335 7),(R u7 Z335 7)⟩,(R Z1655 u94 94),(R u62 Z3191 62),(R (R (R (R Z4765 u20 20) u76 76) u84 84) u120 120)⟩,⟨⟨Z656,Z7443,Z656,Z656⟩,(R u7 Z1984 7),Z3572,(R Z5044 u120 120)⟩,⟨(R Z966 u84 84),(R u62 Z2368 62),Z3860,Z5214⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5732 u112 112),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1393,(R u63 Z2830 63),Z4328⟩,⟨⟨(R u65 Z421 65),(R Z6983 u31 31),(R u65 Z421 65),(R u65 Z421 65)⟩,(R (R Z1787 u36 36) u43 43),Z3326,(R (R Z4908 u20 20) u84 84)⟩,⟨⟨(R Z704 u94 94),(R Z7568 u28 28),(R Z704 u94 94),(R Z704 u94 94)⟩,(R u71 Z2022 71),Z3644,(R (R Z5096 u20 20) u84 84)⟩,⟨Z1082,(R (R Z2480 u44 44) u64 64),Z3882,Z5262⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5825 u120 120),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R u62 Z1515 62),(R Z2900 u64 64),(R Z4528 u112 112)⟩,⟨⟨(R Z517 u43 43),Z7158,(R Z517 u43 43),(R Z517 u43 43)⟩,(R u100 Z1860 100),Z3385,Z4952⟩,⟨(R u71 Z751 71),(R u121 Z2126 121),Z3710,(R (R Z5121 u20 20) u84 84)⟩,⟨(R u7 Z1139 7),Z2582,(R (R Z4052 u20 20) u84 84),(R Z5440 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5539 u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R (R Z1231 u72 72) u84 84) u120 120),(R (R Z2691 u20 20) u36 36),(R (R (R Z4152 u20 20) u84 84) u106 106)⟩,⟨⟨(R u7 Z315 7),(R Z6846 u28 28),(R u7 Z315 7),(R u7 Z315 7)⟩,Z1637,(R u63 (R u57 Z3019 57) 63),(R Z4702 u124 124)⟩,⟨⟨Z635,(R Z7403 u82 82),Z635,Z635⟩,Z1936,Z3472,Z5006⟩,⟨(R u65 Z854 65),(R Z2345 u125 125),Z3824,(R (R (R Z5170 u20 20) u84 84) u124 124)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5625 u112 112),(R u1 Z41 1),(R u1 Z41 1)⟩,(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122),(R u62 Z2786 62),Z4196⟩,⟨⟨(R u7 Z339 7),Z6899,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u1 Z1672 1),(R u126 Z3201 126),(R Z4778 u76 76)⟩,⟨⟨Z677,(R Z7451 u28 28),Z677,Z677⟩,(R u7 Z1992 7),Z3596,(R (R (R Z5063 u20 20) u84 84) u106 106)⟩,⟨Z1023,Z2401,Z3864,Z5224⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5762 u106 106),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R (R Z1469 u31 31) u61 61),(R Z2848 u53 53),Z4348⟩,⟨⟨(R u65 Z430 65),(R Z7043 u28 28),(R u65 Z430 65),(R u65 Z430 65)⟩,(R u107 (R u100 Z1793 100) 107),Z3341,(R (R (R Z4914 u20 20) u84 84) u112 112)⟩,⟨⟨(R u7 Z714 7),(R Z7590 u28 28),(R u7 Z714 7),(R u7 Z714 7)⟩,Z2046,Z3651,(R (R Z5104 u20 20) u84 84)⟩,⟨Z1100,(R u121 (R u117 Z2538 117) 121),(R Z3895 u76 76),(R (R Z5275 u106 106) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z6733,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,Z1580,(R u57 Z2939 57),(R Z4560 u106 106)⟩,⟨⟨(R Z540 u76 76),Z7201,(R Z540 u76 76),(R Z540 u76 76)⟩,(R u108 (R u100 Z1864 100) 108),Z3415,Z4960⟩,⟨Z768,(R Z2159 u44 44),Z3733,(R (R Z5140 u20 20) u84 84)⟩,⟨(R u71 Z1158 71),(R (R Z2611 u82 82) u122 122),Z4080,(R Z5461 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5488 u112 112),(R u1 Z6 1),(R u1 Z6 1)⟩,(R u71 Z1169 71),Z2632,(R (R Z4123 u20 20) u84 84)⟩,⟨⟨Z269,(R Z6755 u31 31),Z269,Z269⟩,Z1600,(R (R u57 Z2948 57) u61 61),(R (R Z4579 u106 106) u120 120)⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R Z7255 u28 28),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,(R u117 Z1900 117),Z3427,Z4971⟩,⟨Z777,(R u108 (R u107 Z2222 107) 108),Z3759,(R (R (R Z5146 u20 20) u84 84) u124 124)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z5548 u106 106) u120 120),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u121 (R u90 Z1268 90) 121),(R u117 Z2755 117),(R (R Z4167 u20 20) u84 84)⟩,⟨⟨(R u71 Z327 71),(R Z6887 u82 82),(R u71 Z327 71),(R u71 Z327 71)⟩,Z1642,(R u57 Z3033 57),(R (R (R Z4751 u20 20) u76 76) u84 84)⟩,⟨⟨Z647,(R Z7413 u28 28),Z647,Z647⟩,Z1957,Z3501,(R Z5016 u106 106)⟩,⟨(R (R Z890 u20 20) u26 26),(R u62 Z2356 62),Z3830,(R (R Z5178 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5709 u106 106),(R u65 Z62 65),(R u65 Z62 65)⟩,(R Z1365 u28 28),(R u126 (R u117 Z2803 117) 126),Z4223⟩,⟨⟨(R u7 Z344 7),(R Z6923 u31 31),(R u7 Z344 7),(R u7 Z344 7)⟩,Z1729,(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R Z4821 u76 76)⟩,⟨⟨Z689,Z7472,Z689,Z689⟩,(R u71 Z2010 71),Z3616,(R (R (R Z5070 u20 20) u84 84) u120 120)⟩,⟨(R u117 Z1058 117),(R u107 Z2438 107),Z3875,(R Z5232 u120 120)⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R (R Z5772 u106 106) u112 112) u124 124),(R Z163 u36 36),(R Z163 u36 36)⟩,(R (R Z1495 u94 94) u125 125),Z2884,Z4399⟩,⟨⟨(R Z465 u26 26),(R Z7072 u28 28),(R Z465 u26 26),(R Z465 u26 26)⟩,(R u108 (R u100 Z1849 100) 108),Z3357,Z4924⟩,⟨⟨(R u71 Z736 71),(R Z7596 u28 28),(R u71 Z736 71),(R u71 Z736 71)⟩,(R u100 Z2057 100),Z3675,(R (R Z5110 u20 20) u84 84)⟩,⟨(R (R Z1124 u82 82) u94 94),(R u121 Z2548 121),(R Z3990 u76 76),(R Z5300 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z5511 u106 106),(R u1 Z14 1),(R u1 Z14 1)⟩,(R u71 Z1175 71),Z2665,(R (R Z4134 u20 20) u84 84)⟩,⟨⟨Z292,Z6786,Z292,Z292⟩,(R Z1604 u127 127),(R u121 Z2961 121),Z4627⟩,⟨⟨Z620,(R Z7298 u31 31),Z620,Z620⟩,(R u117 Z1911 117),Z3443,Z4980⟩,⟨(R (R (R Z806 u72 72) u76 76) u112 112),Z2310,Z3776,(R (R (R Z5152 u20 20) u84 84) u106 106)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z5569 u112 112) u120 120),(R u65 Z33 65),(R u65 Z33 65)⟩,(R u121 Z1276 121),(R (R u117 Z2766 117) u125 125),(R (R (R Z4177 u20 20) u84 84) u120 120)⟩,⟨⟨(R u71 Z331 71),(R Z6891 u28 28),(R u71 Z331 71),(R u71 Z331 71)⟩,Z1652,(R (R Z3092 u44 44) u64 64),(R (R (R (R Z4758 u20 20) u76 76) u84 84) u106 106)⟩,⟨⟨Z652,Z7421,Z652,Z652⟩,Z1975,Z3528,(R Z5036 u112 112)⟩,⟨(R Z941 u20 20),(R u62 Z2364 62),Z3854,(R (R (R Z5185 u20 20) u84 84) u124 124)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5714 u106 106) u120 120),(R u65 Z70 65),(R u65 Z70 65)⟩,Z1390,(R u126 Z2816 126),Z4232⟩,⟨⟨(R u1 Z398 1),Z6941,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u100 Z1751 100),Z3319,(R (R Z4891 u76 76) u120 120)⟩,⟨⟨(R Z701 u94 94),Z7488,(R Z701 u94 94),(R Z701 u94 94)⟩,(R u71 Z2018 71),Z3632,(R (R (R Z5092 u20 20) u84 84) u106 106)⟩,⟨Z1076,Z2463,Z3879,Z5241⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),(R Z5817 u112 112),(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,(R u62 Z1504 62),Z2891,Z4524⟩,⟨⟨Z493,Z7080,Z493,Z493⟩,(R u100 Z1857 100),Z3380,(R Z4930 u112 112)⟩,⟨⟨(R u71 Z745 71),(R Z7752 u28 28),(R u71 Z745 71),(R u71 Z745 71)⟩,(R u121 (R u107 Z2121 107) 121),Z3696,(R (R (R Z5117 u20 20) u84 84) u106 106)⟩,⟨Z1129,Z2576,(R Z4030 u76 76),Z5420⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5532 u106 106),(R u1 Z18 1),(R u1 Z18 1)⟩,(R Z1205 u20 20),Z2671,(R (R Z4139 u20 20) u84 84)⟩,⟨⟨(R u7 Z304 7),(R (R Z6839 u28 28) u31 31),(R u7 Z304 7),(R u7 Z304 7)⟩,(R (R (R Z1629 u28 28) u31 31) u64 64),(R u62 (R u57 Z2966 57) 62),(R Z4683 u120 120)⟩,⟨⟨Z629,(R Z7322 u28 28),Z629,Z629⟩,Z1925,Z3452,Z4985⟩,⟨(R u1 Z823 1),Z2336,Z3799,(R (R Z5166 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5601 u112 112),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u90 Z1317 90),(R (R u117 Z2771 117) u125 125),(R (R (R Z4182 u20 20) u84 84) u124 124)⟩,⟨⟨(R u7 Z336 7),Z6895,(R u7 Z336 7),(R u7 Z336 7)⟩,(R Z1656 u94 94),(R u62 Z3192 62),(R (R (R (R Z4766 u20 20) u76 76) u84 84) u124 124)⟩,⟨⟨Z657,(R (R Z7444 u28 28) u31 31),Z657,Z657⟩,(R u7 Z1986 7),Z3579,(R (R Z5059 u20 20) u84 84)⟩,⟨(R Z967 u84 84),(R u126 Z2382 126),Z3861,(R Z5215 u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5733 u112 112),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u90 Z1421 90),(R u63 Z2833 63),(R Z4332 u106 106)⟩,⟨⟨(R u65 Z422 65),(R Z6993 u28 28),(R u65 Z422 65),(R u65 Z422 65)⟩,(R Z1788 u36 36),Z3335,(R (R Z4910 u20 20) u84 84)⟩,⟨⟨Z705,(R Z7578 u28 28),Z705,Z705⟩,(R u71 Z2023 71),Z3645,(R (R (R Z5099 u20 20) u84 84) u120 120)⟩,⟨Z1087,Z2507,Z3883,(R Z5265 u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5840 u112 112) u120 120),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R u62 Z1516 62),(R Z2904 u64 64),Z4532⟩,⟨⟨(R Z519 u43 43),Z7189,(R Z519 u43 43),(R Z519 u43 43)⟩,(R u108 (R u100 Z1861 100) 108),Z3386,Z4953⟩,⟨Z758,(R u121 Z2128 121),Z3712,(R (R (R Z5124 u20 20) u84 84) u120 120)⟩,⟨(R u7 Z1141 7),Z2585,Z4055,(R Z5454 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5543 u106 106),(R u65 Z22 65),(R u65 Z22 65)⟩,(R (R Z1232 u72 72) u120 120),(R u100 Z2695 100),(R (R Z4158 u20 20) u84 84)⟩,⟨⟨(R u7 Z317 7),(R Z6847 u28 28),(R u7 Z317 7),(R u7 Z317 7)⟩,Z1638,(R u57 Z3020 57),(R Z4704 u124 124)⟩,⟨⟨Z638,(R Z7404 u82 82),Z638,Z638⟩,Z1937,Z3488,Z5007⟩,⟨(R u65 Z856 65),(R Z2346 u125 125),Z3825,(R (R (R Z5172 u20 20) u84 84) u112 112)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5626,(R u1 Z42 1),(R u1 Z42 1)⟩,(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122),(R u62 Z2787 62),Z4199⟩,⟨⟨(R u7 Z340 7),Z6900,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u65 Z1692 65),(R u126 Z3202 126),(R Z4779 u76 76)⟩,⟨⟨Z679,(R Z7452 u28 28),Z679,Z679⟩,(R u7 Z1995 7),Z3603,(R (R Z5065 u20 20) u84 84)⟩,⟨(R Z1046 u53 53),Z2403,Z3866,(R Z5225 u106 106)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z5765 u106 106) u120 120),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R (R Z1470 u31 31) u61 61),(R u117 Z2863 117),(R Z4362 u124 124)⟩,⟨⟨(R u65 Z431 65),Z7056,(R u65 Z431 65),(R u65 Z431 65)⟩,(R u107 (R u100 Z1796 100) 107),Z3351,(R (R Z4915 u20 20) u84 84)⟩,⟨⟨(R u7 Z716 7),(R Z7591 u28 28),(R u7 Z716 7),(R u7 Z716 7)⟩,Z2050,Z3661,(R (R (R Z5105 u20 20) u84 84) u106 106)⟩,⟨Z1105,(R u121 Z2541 121),(R (R Z3903 u20 20) u84 84),(R Z5285 u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z6737,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,Z1581,(R u57 Z2940 57),(R (R Z4564 u106 106) u112 112)⟩,⟨⟨Z547,(R Z7217 u28 28),Z547,Z547⟩,(R u100 Z1867 100),Z3417,(R Z4963 u120 120)⟩,⟨Z770,Z2161,Z3735,(R (R (R Z5141 u20 20) u84 84) u112 112)⟩,⟨(R u71 Z1161 71),Z2613,(R Z4084 u106 106),(R Z5465 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5491 u112 112) u120 120),(R u1 Z7 1),(R u1 Z7 1)⟩,(R u71 Z1171 71),Z2646,(R (R Z4124 u20 20) u84 84)⟩,⟨⟨Z270,Z6780,Z270,Z270⟩,(R Z1601 u127 127),(R u121 Z2955 121),(R (R Z4582 u106 106) u124 124)⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R Z7256 u28 28),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,Z1902,Z3430,(R Z4972 u112 112)⟩,⟨Z778,(R u108 (R u107 Z2224 107) 108),Z3760,(R (R (R Z5149 u20 20) u84 84) u106 106)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z5560,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u121 (R u90 Z1270 90) 121),(R u117 Z2758 117),(R (R Z4168 u20 20) u84 84)⟩,⟨⟨(R u71 Z328 71),Z6888,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1649,(R u121 (R u107 Z3058 107) 121),(R (R (R Z4754 u20 20) u76 76) u84 84)⟩,⟨⟨Z649,Z7415,Z649,Z649⟩,Z1969,Z3505,(R (R Z5018 u106 106) u120 120)⟩,⟨Z917,(R u62 Z2358 62),Z3833,(R (R (R Z5180 u20 20) u84 84) u120 120)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5710 u106 106) u112 112),(R u65 Z63 65),(R u65 Z63 65)⟩,Z1369,(R u126 (R u117 Z2806 117) 126),Z4224⟩,⟨⟨Z387,Z6933,Z387,Z387⟩,(R Z1735 u36 36),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R (R Z4823 u76 76) u120 120)⟩,⟨⟨Z691,Z7474,Z691,Z691⟩,(R u71 Z2012 71),Z3618,(R (R (R Z5071 u20 20) u84 84) u124 124)⟩,⟨(R u117 Z1064 117),(R u107 Z2440 107),Z3876,Z5236⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R (R Z5776 u106 106) u120 120),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,(R (R Z1496 u94 94) u125 125),Z2885,(R Z4516 u106 106)⟩,⟨⟨(R u90 Z472 90),(R Z7073 u31 31),(R u90 Z472 90),(R u90 Z472 90)⟩,(R u100 Z1851 100),Z3359,Z4926⟩,⟨⟨(R u71 Z739 71),(R (R Z7734 u28 28) u31 31),(R u71 Z739 71),(R u71 Z739 71)⟩,(R (R (R Z2080 u72 72) u112 112) u120 120),Z3677,(R (R (R Z5112 u20 20) u84 84) u120 120)⟩,⟨(R Z1126 u94 94),(R u121 (R u117 Z2550 117) 121),(R Z3992 u76 76),(R Z5301 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z5513,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1182,Z2666,(R (R Z4135 u20 20) u84 84)⟩,⟨⟨Z293,Z6788,Z293,Z293⟩,(R Z1605 u127 127),(R u121 Z2962 121),(R Z4644 u124 124)⟩,⟨⟨Z621,Z7302,Z621,Z621⟩,(R u117 Z1914 117),Z3445,(R Z4981 u106 106)⟩,⟨(R (R (R Z809 u72 72) u76 76) u112 112),(R Z2316 u61 61),Z3778,(R (R (R (R Z5154 u20 20) u84 84) u106 106) u120 120)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5574 u120 120),(R u65 Z34 65),(R u65 Z34 65)⟩,(R u121 Z1277 121),(R (R u117 Z2767 117) u125 125),(R (R (R Z4178 u20 20) u84 84) u120 120)⟩,⟨⟨(R u71 Z332 71),(R Z6892 u31 31),(R u71 Z332 71),(R u71 Z332 71)⟩,(R Z1653 u94 94),(R (R Z3093 u28 28) u64 64),(R (R (R (R Z4761 u20 20) u76 76) u84 84) u112 112)⟩,⟨⟨Z653,Z7439,Z653,Z653⟩,Z1976,Z3545,(R Z5037 u112 112)⟩,⟨Z958,(R u62 Z2365 62),Z3858,(R (R (R (R Z5190 u20 20) u84 84) u120 120) u124 124)⟩⟩,⟨⟨⟨Z88,Z5727,Z88,Z88⟩,Z1391,(R u126 Z2818 126),(R Z4243 u120 120)⟩,⟨⟨(R u65 Z415 65),(R (R Z6950 u31 31) u82 82),(R u65 Z415 65),(R u65 Z415 65)⟩,(R Z1763 u106 106),Z3321,(R (R Z4904 u20 20) u84 84)⟩,⟨⟨(R Z702 u94 94),(R (R Z7491 u28 28) u82 82),(R Z702 u94 94),(R Z702 u94 94)⟩,(R u71 Z2019 71),Z3633,(R (R Z5094 u20 20) u84 84)⟩,⟨Z1077,(R (R Z2475 u44 44) u64 64),Z3880,(R Z5244 u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5821 u112 112) u124 124),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,(R u62 Z1509 62),Z2897,(R Z4525 u112 112)⟩,⟨⟨Z514,(R Z7097 u28 28),Z514,Z514⟩,(R u108 (R u100 Z1858 100) 108),Z3382,Z4931⟩,⟨⟨(R u71 Z746 71),(R Z7753 u28 28),(R u71 Z746 71),(R u71 Z746 71)⟩,(R u121 (R u107 Z2123 107) 121),Z3707,(R (R Z5119 u20 20) u84 84)⟩,⟨(R u7 Z1132 7),Z2579,(R (R Z4042 u76 76) u124 124),(R Z5421 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5534,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z1207 u20 20),Z2677,(R (R (R Z4150 u20 20) u84 84) u106 106)⟩,⟨⟨(R u7 Z305 7),(R Z6841 u28 28),(R u7 Z305 7),(R u7 Z305 7)⟩,(R (R (R Z1631 u28 28) u31 31) u64 64),(R u62 (R u57 Z2970 57) 62),(R Z4688 u124 124)⟩,⟨⟨Z631,Z7332,Z631,Z631⟩,Z1928,Z3469,(R Z5002 u106 106)⟩,⟨(R u65 Z849 65),(R Z2342 u125 125),Z3818,(R (R Z5167 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5603,(R u1 Z39 1),(R u1 Z39 1)⟩,(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122),Z2772,(R (R (R Z4183 u20 20) u84 84) u124 124)⟩,⟨⟨(R u7 Z337 7),Z6896,(R u7 Z337 7),(R u7 Z337 7)⟩,(R u1 Z1663 1),(R u62 Z3193 62),(R Z4776 u76 76)⟩,⟨⟨Z663,(R Z7446 u28 28),Z663,Z663⟩,(R u7 Z1987 7),Z3589,(R (R Z5060 u20 20) u84 84)⟩,⟨(R Z968 u84 84),(R u126 Z2384 126),Z3862,(R Z5219 u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z5735 u112 112) u120 120),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R (R (R Z1445 u76 76) u84 84) u124 124),(R u63 Z2834 63),Z4340⟩,⟨⟨(R u65 Z424 65),(R Z6995 u28 28),(R u65 Z424 65),(R u65 Z424 65)⟩,(R (R Z1790 u36 36) u43 43),Z3337,(R (R (R Z4911 u20 20) u84 84) u106 106)⟩,⟨⟨(R u7 Z707 7),(R (R Z7588 u28 28) u31 31),(R u7 Z707 7),(R u7 Z707 7)⟩,Z2030,Z3647,(R (R (R Z5100 u20 20) u84 84) u124 124)⟩,⟨Z1088,(R u57 Z2509 57),Z3885,(R Z5269 u106 106)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5860 u120 120) u124 124),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,(R u62 Z1520 62),(R u57 Z2933 57),(R Z4541 u120 120)⟩,⟨⟨(R u107 Z535 107),(R Z7192 u28 28),(R u107 Z535 107),(R u107 Z535 107)⟩,(R u108 (R u100 Z1862 100) 108),Z3388,Z4955⟩,⟨Z761,Z2145,Z3713,(R (R (R Z5125 u20 20) u84 84) u124 124)⟩,⟨(R u7 Z1145 7),(R Z2607 u122 122),Z4056,Z5456⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5544 u106 106) u112 112),(R u65 Z24 65),(R u65 Z24 65)⟩,(R (R (R Z1233 u72 72) u84 84) u120 120),(R (R (R Z2714 u84 84) u120 120) u124 124),(R (R Z4160 u20 20) u84 84)⟩,⟨⟨(R u71 Z324 71),Z6884,(R u71 Z324 71),(R u71 Z324 71)⟩,Z1639,(R u57 Z3022 57),(R (R Z4724 u120 120) u124 124)⟩,⟨⟨Z641,(R Z7406 u82 82),Z641,Z641⟩,Z1945,Z3489,(R Z5009 u120 120)⟩,⟨(R Z859 u82 82),Z2348,Z3826,(R (R (R Z5173 u20 20) u84 84) u112 112)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5629 u120 120),(R u1 Z43 1),(R u1 Z43 1)⟩,Z1341,(R u62 Z2789 62),Z4211⟩,⟨⟨(R u7 Z341 7),(R Z6918 u82 82),(R u7 Z341 7),(R u7 Z341 7)⟩,(R u65 Z1698 65),(R u126 Z3207 126),(R (R Z4781 u76 76) u120 120)⟩,⟨⟨Z680,Z7461,Z680,Z680⟩,(R u7 Z1996 7),Z3613,(R (R (R Z5066 u20 20) u84 84) u112 112)⟩,⟨(R u117 Z1053 117),(R u63 Z2404 63),Z3868,Z5227⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z5766 u106 106) u124 124),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R (R Z1471 u31 31) u61 61),(R u117 Z2864 117),Z4379⟩,⟨⟨Z440,(R Z7059 u31 31),Z440,Z440⟩,(R u100 Z1797 100),Z3352,(R (R (R Z4918 u20 20) u84 84) u120 120)⟩,⟨⟨(R u7 Z720 7),(R Z7592 u28 28),(R u7 Z720 7),(R u7 Z720 7)⟩,(R Z2052 u36 36),Z3663,(R (R Z5107 u20 20) u84 84)⟩,⟨Z1112,(R u121 Z2542 121),(R Z3967 u124 124),(R Z5289 u120 120)⟩⟩,⟨⟨⟨Z247,(R Z6738 u28 28),Z247,Z247⟩,Z1582,(R u57 Z2945 57),(R Z4567 u106 106)⟩,⟨⟨Z548,(R (R Z7248 u28 28) u31 31),Z548,Z548⟩,Z1871,Z3422,Z4966⟩,⟨Z771,(R Z2162 u44 44),Z3737,(R (R Z5142 u20 20) u84 84)⟩,⟨(R u71 Z1163 71),Z2619,(R Z4096 u112 112),(R Z5467 u106 106)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16563 ok16563)
