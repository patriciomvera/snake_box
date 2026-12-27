import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s34419 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3539291) (lf 90117) (lf 90117)) (node (lf 15369281699) (lf 864785696924631084) (lf 15369281699) (lf 15369281699)) (node (lf 1695823) (lf 1117019159478976570) (lf 1695823) (lf 1695823)) (node (lf 16040960227) (lf 7969885229540465754124) (lf 16040960227) (lf 16040960227))) (node (node (lf 1138699) (lf 94568469331979) (lf 1138699) (lf 1138699)) (node (lf 3288719399) (lf 1026943870812586080) (lf 3288719399) (lf 3288719399)) (node (lf 48934106488855) (lf 9150548947436481200212) (lf 48934106488855) (lf 48934106488855)) (node (lf 1859795) (lf 6494019610548032061466) (lf 1859795) (lf 1859795))) (node (node (lf 1812127763) (lf 864791188308672523) (lf 1812127763) (lf 1812127763)) (node (lf 11437512780695877238806) (lf 1117019159478976552) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 122610245066907) (lf 666607513789169672) (lf 122610245066907) (lf 122610245066907)) (node (lf 3162371) (lf 7969885242734605287460) (lf 3162371) (lf 3162371))) (node (node (lf 10404224882845061103626) (lf 126450682888203) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 14161600707) (lf 8412580088802280210486) (lf 14161600707) (lf 14161600707)) (node (lf 6913024035) (lf 1044957168468213768) (lf 6913024035) (lf 6913024035)) (node (lf 3195179) (lf 891820491110137924) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1597573) (lf 3457383) (lf 1597573) (lf 1597573)) (node (lf 819750800901554310) (lf 1008906382558887990) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 16040845519) (lf 9150539929242110165056) (lf 16040845519) (lf 16040845519)) (node (lf 7315693613) (lf 7969786154746709934100) (lf 7315693613) (lf 7315693613))) (node (node (lf 774698310208405636) (lf 123155772399712) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 35737416622121) (lf 981884780365135912) (lf 35737416622121) (lf 35737416622121)) (node (lf 122609976631495) (lf 8855419057754612645974) (lf 122609976631495) (lf 122609976631495)) (node (lf 7986798647) (lf 891802890870751264) (lf 7986798647) (lf 7986798647))) (node (node (lf 1220755) (lf 1080963975456096310) (lf 1220755) (lf 1220755)) (node (lf 9076626847213796245654) (lf 7822284272944942678060) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14832853205) (lf 7305586267904576503816) (lf 14832853205) (lf 14832853205)) (node (lf 3227913) (lf 999903582021730342) (lf 3227913) (lf 3227913))) (node (node (lf 990878240020267148) (lf 1008923970718318603) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 125908377182341) (lf 8265105215404137693238) (lf 125908377182341) (lf 125908377182341)) (node (lf 128108474425509) (lf 8781316788803793485836) (lf 128108474425509) (lf 128108474425509)) (node (lf 3391803) (lf 1044957172494745668) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1409392645) (lf 3252619) (lf 1409392645) (lf 1409392645)) (node (lf 11611234467) (lf 963875883843240000) (lf 11611234467) (lf 11611234467)) (node (lf 14295916691) (lf 9150620994035402981440) (lf 14295916691) (lf 14295916691)) (node (lf 16040911055) (lf 882787994900365334) (lf 16040911055) (lf 16040911055))) (node (node (lf 1302673) (lf 105557411561483) (lf 1302673) (lf 1302673)) (node (lf 132504104607917) (lf 1116998268757737512) (lf 132504104607917) (lf 132504104607917)) (node (lf 66526426882133) (lf 8855464095949909688410) (lf 66526426882133) (lf 66526426882133)) (node (lf 141303956299961) (lf 118760007204896) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 47832446984211) (lf 125353654517818) (lf 47832446984211) (lf 47832446984211)) (node (lf 1414162721943142426) (lf 8412670155297269645356) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 105784551419033653416149022) (lf 855775197792616456) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3195157) (lf 999900284157935664) (lf 3195157) (lf 3195157))) (node (node (lf 53330676293663) (lf 1035951066443415563) (lf 53330676293663) (lf 53330676293663)) (node (lf 127008023109831) (lf 954868679756480570) (lf 127008023109831) (lf 127008023109831)) (node (lf 13208400242012120989734) (lf 8781343810401557757964) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 3260743))) (node (node (node (lf 73735) (lf 3539325) (lf 73735) (lf 73735)) (node (lf 90673421238059478307602444) (lf 1008922875233304660) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 102762974726248130400518164) (lf 1026940568519524424) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1153054011731837104) (lf 972881983183716374) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 139277) (lf 864785690750451723) (lf 139277) (lf 139277)) (node (lf 12282388627) (lf 1008923970718318632) (lf 12282388627) (lf 12282388627)) (node (lf 136904298930389) (lf 909811794976522266) (lf 136904298930389) (lf 136904298930389)) (node (lf 1711431637323710524) (lf 130857453862944) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 14563860629) (lf 1008911876090232843) (lf 14563860629) (lf 14563860629)) (node (lf 106115691389105) (lf 9150593961442522431532) (lf 106115691389105) (lf 106115691389105)) (node (lf 6510338137) (lf 127555697967112) (lf 6510338137) (lf 6510338137)) (node (lf 3244321) (lf 122058542874718) (lf 3244321) (lf 3244321))) (node (node (lf 11476967587) (lf 1117019160754192486) (lf 11476967587) (lf 11476967587)) (node (lf 12101460469257547055112) (lf 1117009263874179130) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 9076870068535266394310) (lf 7305703363693911605260) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3391829)))) (node (node (node (node (lf 155655) (lf 3277151) (lf 155655) (lf 155655)) (node (lf 15369281669) (lf 981879287236476972) (lf 15369281669) (lf 15369281669)) (node (lf 909391) (lf 981890277923422272) (lf 909391) (lf 909391)) (node (lf 16040681643) (lf 1044953870201716748) (lf 16040681643) (lf 16040681643))) (node (node (lf 614411) (lf 10469457931) (lf 614411) (lf 614411)) (node (lf 7449468967) (lf 1080989265364385892) (lf 7449468967) (lf 7449468967)) (node (lf 65427317907479) (lf 8855419056655101018196) (lf 65427317907479) (lf 65427317907479)) (node (lf 991349) (lf 8191120065332397817882) (lf 991349) (lf 991349))) (node (node (lf 12013707411) (lf 954863185889493046) (lf 12013707411) (lf 12013707411)) (node (lf 105015777091751) (lf 8043600165833586163756) (lf 105015777091751) (lf 105015777091751)) (node (lf 999920078253867162) (lf 855765302187819016) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3227907) (lf 855780697364103206) (lf 3227907) (lf 3227907))) (node (node (lf 120407060603027) (lf 136348770959432) (lf 120407060603027) (lf 120407060603027)) (node (lf 8338874188302428700867) (lf 981884780365283382) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15369789603) (lf 6051198665889813790732) (lf 15369789603) (lf 15369789603)) (node (lf 3326251) (lf 972886383914582086) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1204363) (lf 3285391) (lf 1204363) (lf 1204363)) (node (lf 8486322024707295297670) (lf 105563585773626) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 925769) (lf 8855401031261475225664) (lf 925769) (lf 925769)) (node (lf 1941677) (lf 882809990501924884) (lf 1941677) (lf 1941677))) (node (node (lf 253969) (lf 125354795688036) (lf 253969) (lf 253969)) (node (lf 62125695672361) (lf 105557411708968) (lf 62125695672361) (lf 62125695672361)) (node (lf 122609976533143) (lf 8855446079352376918102) (lf 122609976533143) (lf 122609976533143)) (node (lf 16712130743) (lf 127554489204768) (lf 16712130743) (lf 16712130743))) (node (node (lf 14295408787) (lf 9060286522) (lf 14295408787) (lf 14295408787)) (node (lf 1515703) (lf 8412580083304722071596) (lf 1515703) (lf 1515703)) (node (lf 14832803997) (lf 7231817306008113594376) (lf 14832803997) (lf 14832803997)) (node (lf 3178765) (lf 1044943976341749798) (lf 3178765) (lf 3178765))) (node (node (lf 2214846487) (lf 1035945571368353878) (lf 2214846487) (lf 2214846487)) (node (lf 1026937276495052932) (lf 8412697182392592056374) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 128108474179749) (lf 855766401967898636) (lf 128108474179749) (lf 128108474179749)) (node (lf 3522875) (lf 8191327257303536304202) (lf 3522875) (lf 3522875)))) (node (node (node (lf 4630683653) (lf 3449251) (lf 4630683653) (lf 4630683653)) (node (lf 26941055131685) (lf 1035933477881299008) (lf 26941055131685) (lf 26941055131685)) (node (lf 14698569923) (lf 1008922871206674504) (lf 14698569923) (lf 14698569923)) (node (lf 7584210993) (lf 828759098526138390) (lf 7584210993) (lf 7584210993))) (node (node (lf 1433739) (lf 123151745089547) (lf 1433739) (lf 1433739)) (node (lf 1080969475564880044) (lf 123151745351720) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 53332287332425) (lf 9150666044325327929434) (lf 53332287332425) (lf 53332287332425)) (node (lf 141303956185273) (lf 891820483057057824) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 10256777044238822162438) (lf 131950724382778) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 106115691372719) (lf 8265105209906579554348) (lf 106115691372719) (lf 106115691372719)) (node (lf 122610245099727) (lf 7231889363602151653384) (lf 122610245099727) (lf 122610245099727)) (node (lf 3211543) (lf 972881984928546864) (lf 3211543) (lf 3211543))) (node (node (lf 10625756967207516225552) (lf 1117015861950873696) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 1035945575865442438) (lf 1116998268757737530) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 135805726957799) (lf 999876089398689804) (lf 135805726957799) (lf 135805726957799)) (lf 3490121))) (node (node (node (lf 1122439) (lf 3441023) (lf 1122439) (lf 1122439)) (node (lf 130303739125925) (lf 1117009266290393172) (lf 130303739125925) (lf 130303739125925)) (node (lf 119311307415701) (lf 1035951066443415624) (lf 119311307415701) (lf 119311307415701)) (node (lf 958547) (lf 7305793441184017317910) (lf 958547) (lf 958547))) (node (node (lf 3288604689) (lf 954857688331354156) (lf 3288604689) (lf 3288604689)) (node (lf 12416491669) (lf 1008926169741606952) (lf 12416491669) (lf 12416491669)) (node (lf 1117015867454570708) (lf 101166881873968) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 17181802716) (lf 7969741127546529169444) (lf 17181802716) (lf 17181802716))) (node (node (lf 12416360585) (lf 116557292929096) (lf 12416360585) (lf 12416360585)) (node (lf 1153027620231119024) (lf 9150666019036560490540) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 6510321697) (lf 972881982244192264) (lf 6510321697) (lf 6510321697)) (node (lf 3195173) (lf 909834889216999492) (lf 3195173) (lf 3195173))) (node (node (lf 12013854883) (lf 10469457960) (lf 12013854883) (lf 12013854883)) (node (lf 14698537163) (lf 1117010363385823290) (lf 14698537163) (lf 14698537163)) (node (lf 9076870068535266164902) (lf 891813890684928012) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3359063)))) (node (node (node (node (lf 286739) (lf 3375461) (lf 286739) (lf 286739)) (node (lf 56627600613411) (lf 1080958479038808108) (lf 56627600613411) (lf 56627600613411)) (node (lf 6375989319) (lf 1080969471201968192) (lf 6375989319) (lf 6375989319)) (node (lf 130857723052202) (lf 882786895388737556) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 1663115) (lf 10470121544) (lf 1663115) (lf 1663115)) (node (lf 16040468655) (lf 94561892663336) (lf 16040468655) (lf 16040468655)) (node (lf 103367511405016791359471638) (lf 8855446078252865290324) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 991351) (lf 8191147086930162090010) (lf 991351) (lf 991351))) (node (node (lf 14161207443) (lf 1008906381149601846) (lf 14161207443) (lf 14161207443)) (node (lf 105015642841239) (lf 9150404810258172526636) (lf 105015642841239) (lf 105015642841239)) (node (lf 1810525) (lf 8191020976244990836744) (lf 1810525) (lf 1810525)) (node (lf 3350935) (lf 882806693175001126) (lf 3350935) (lf 3350935))) (node (node (lf 981870491076804746) (lf 1026937272333533268) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 5704851525) (lf 1080963973643829302) (lf 5704851525) (lf 5704851525)) (node (lf 1859779) (lf 828743704692031500) (lf 1859779) (lf 1859779)) (node (lf 3522861) (lf 127557845893208) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1597587) (lf 3408241) (lf 1597587) (lf 1597587)) (node (lf 26940786647049) (lf 119857237147706) (lf 26940786647049) (lf 26940786647049)) (node (lf 1728595) (lf 8486484164185122619456) (lf 1728595) (lf 1728595)) (node (lf 1957999) (lf 999903580813770772) (lf 1957999) (lf 1957999))) (node (node (lf 253963) (lf 131951865233419) (lf 253963) (lf 253963)) (node (lf 62126769446929) (lf 131948912001064) (lf 62126769446929) (lf 62126769446929)) (node (lf 8191327264458147414166) (lf 8855473100950141190230) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1117028512710705334) (lf 972874282441244704) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 1220741) (lf 116557561364538) (lf 1220741) (lf 1220741)) (node (lf 1581241) (lf 963864884029227052) (lf 1581241) (lf 1581241)) (node (lf 6510338139) (lf 891787497707929608) (lf 6510338139) (lf 6510338139)) (node (lf 3326221) (lf 7305703380186586021930) (lf 3326221) (lf 3326221))) (node (node (lf 6375596055) (lf 1008926169741606923) (lf 6375596055) (lf 6375596055)) (node (lf 47834058006599) (lf 8412724203990356328502) (lf 47834058006599) (lf 47834058006599)) (node (lf 1044961022799544484) (lf 8781325796003048243212) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 3440961))) (node (node (node (lf 13221568645) (lf 3187075) (lf 13221568645) (lf 13221568645)) (node (lf 33538124898317) (lf 117658213859400) (lf 33538124898317) (lf 33538124898317)) (node (lf 51133264076869) (lf 1117009263874179144) (lf 51133264076869) (lf 51133264076869)) (node (lf 141303419363561) (lf 7969786155846221561878) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1695879) (lf 131950724382760) (lf 1695879) (lf 1695879)) (node (lf 1080969475564863632) (lf 136347495497768) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 12691792317210438565960) (lf 9150666047623862812768) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 1153058410315186360) (lf 1071964470836232224) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 14429642899) (lf 105562176553024) (lf 14429642899) (lf 14429642899)) (node (lf 105565935550622) (lf 9150548925446248644652) (lf 105565935550622) (lf 105565935550622)) (node (lf 1008928926708973726) (lf 7305703361494888349704) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3326231) (lf 7969885249331675054128) (lf 3326231) (lf 3326231))) (node (node (lf 2617548835) (lf 1035953267949748324) (lf 2617548835) (lf 2617548835)) (node (lf 40136939708425) (lf 123151745351738) (lf 40136939708425) (lf 40136939708425)) (node (lf 135805324288167) (lf 7453232280287582666764) (lf 135805324288167) (lf 135805324288167)) (lf 3440973))) (node (node (node (lf 1122313) (lf 10470088715) (lf 1122313) (lf 1122313)) (node (lf 130303739076749) (lf 1035945572509204566) (lf 130303739076749) (lf 130303739076749)) (node (lf 972894631594852500) (lf 1080989262411497544) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 974899) (lf 7969885235038023893014) (lf 974899) (lf 974899))) (node (node (lf 11879456909) (lf 1008900880973791243) (lf 11879456909) (lf 11879456909)) (node (lf 11946721428) (lf 1117012562409111592) (lf 11946721428) (lf 11946721428)) (node (lf 12765570287955625000986) (lf 122058542325854) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 25636487262) (lf 7969786163542802956324) (lf 25636487262) (lf 25636487262))) (node (node (lf 101165137297544) (lf 117657073008712) (lf 101165137297544) (lf 101165137297544)) (node (lf 1597507) (lf 1008906378532044854) (lf 1597507) (lf 1597507)) (node (lf 123709958095064) (lf 7305793433487435923464) (lf 123709958095064) (lf 123709958095064)) (node (lf 3227943) (lf 127556637884486) (lf 3227943) (lf 3227943))) (node (node (lf 8338730055520019054755) (lf 117658213859368) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 614413) (lf 1080983764853276730) (lf 614413) (lf 614413)) (node (lf 136905372803303) (lf 1071957875780075532) (lf 136905372803303) (lf 136905372803303)) (lf 3178841)))) (node (node (node (node (lf 1106053) (lf 3506533) (lf 1106053) (lf 1106053)) (node (lf 88858040197222780681601030) (lf 100066027700278) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14966972619) (lf 8265096213702441074752) (lf 14966972619) (lf 14966972619)) (node (lf 7584194661) (lf 828753600833699860) (lf 7584194661) (lf 7584194661))) (node (node (lf 95118293082253) (lf 117658214260822) (lf 95118293082253) (lf 95118293082253)) (node (lf 12819226791) (lf 1026915279751708712) (lf 12819226791) (lf 12819226791)) (node (lf 122610110881991) (lf 9150666041026793046100) (lf 122610110881991) (lf 122610110881991)) (node (lf 974951) (lf 999903581216423962) (lf 974951) (lf 974951))) (node (node (lf 1220629) (lf 1026920779927552054) (lf 1220629) (lf 1220629)) (node (lf 135802505322647) (lf 1026915279751823404) (lf 135802505322647) (lf 135802505322647)) (node (lf 6510321749) (lf 6124994647185017716744) (lf 6510321749) (lf 6510321749)) (node (lf 3547567) (lf 999900283486847014) (lf 3547567) (lf 3547567))) (node (node (lf 121506572181645) (lf 1080980466318344203) (lf 121506572181645) (lf 121506572181645)) (node (lf 6778691653) (lf 8412670160794827784246) (lf 6778691653) (lf 6778691653)) (node (lf 13134604257418382426148) (lf 7453151215494289850380) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3408183) (lf 1044943978355015748) (lf 3408183) (lf 3408183)))) (node (node (node (lf 872488965) (lf 3359091) (lf 872488965) (lf 872488965)) (node (lf 1400875) (lf 131951865233466) (lf 1400875) (lf 1400875)) (node (lf 5839151123) (lf 8486511185782886891584) (lf 5839151123) (lf 5839151123)) (node (lf 13503521126143398363182) (lf 7969885233938512265236) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 647215) (lf 136349911810059) (lf 647215) (lf 647215)) (node (lf 106114751783085) (lf 963875879145439272) (lf 106114751783085) (lf 106114751783085)) (node (lf 9076798001593970114710) (lf 8486511200076538052698) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1693419988264583256) (lf 15570763808) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 117108525670533) (lf 123151745236999) (lf 117108525670533) (lf 117108525670533)) (node (lf 1414163272303001642) (lf 1035922479140896812) (lf 1414163272303001642) (lf 1414163272303001642)) (node (lf 6376087639) (lf 855774098280972296) (lf 6376087639) (lf 6376087639)) (node (lf 3260687) (lf 8781541985277836836906) (lf 3260687) (lf 3260687))) (node (node (lf 12819095703) (lf 1117012562409111563) (lf 12819095703) (lf 12819095703)) (node (lf 98531217785703672605851654) (lf 9150611981338590085174) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 61029808365639) (lf 855768600991186956) (lf 61029808365639) (lf 61029808365639)) (lf 3195205))) (node (node (node (lf 11074183301) (lf 3416479) (lf 11074183301) (lf 11074183301)) (node (lf 90673421238059478307651620) (lf 126454307012680) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 102762974726248130400632900) (lf 1035945568885194824) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 141303419314353) (lf 127555698081814) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 7600842271574581133446) (lf 819749693805658123) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1499315) (lf 1026937269984591912) (lf 1499315) (lf 1499315)) (node (lf 14564384981) (lf 891787500862357512) (lf 14564384981) (lf 14564384981)) (node (lf 958525) (lf 1071965570347876384) (lf 958525) (lf 958525))) (node (node (lf 118209782145171) (lf 954868683447631936) (lf 118209782145171) (lf 118209782145171)) (node (lf 1581121) (lf 9150566939844758159404) (lf 1581121) (lf 1581121)) (node (lf 1843297) (lf 891813890416492552) (lf 1843297) (lf 1843297)) (node (lf 3277083) (lf 107764891713604) (lf 3277083) (lf 3277083))) (node (node (lf 6644097059) (lf 1080990363466727526) (lf 6644097059) (lf 6644097059)) (node (lf 5973286981) (lf 136347495497786) (lf 5973286981) (lf 5973286981)) (node (lf 127008828350631) (lf 7453250294686092181516) (lf 127008828350631) (lf 127008828350631)) (lf 3260753))) (node (node (node (lf 79791760605864921497911300) (lf 123154362793995) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1062944631225090188) (lf 1026940572277702746) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 48934106587207) (lf 1117024657037197384) (lf 48934106587207) (lf 48934106587207)) (node (lf 13651122103079349665842) (lf 765696601867157530) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 1543675923) (lf 1080958476085461003) (lf 1543675923) (lf 1543675923)) (node (lf 65424633159703) (lf 1117015860944044072) (lf 65424633159703) (lf 65424633159703)) (node (lf 122610379350219) (lf 828739306377019400) (lf 122610379350219) (lf 122610379350219)) (node (lf 17248952545) (lf 127555698196516) (lf 17248952545) (lf 17248952545))) (node (node (lf 118759605059720) (lf 123151745351691) (lf 118759605059720) (lf 118759605059720)) (node (lf 13624713411) (lf 864791188845625398) (lf 13624713411) (lf 13624713411)) (node (lf 140752589652184) (lf 7969885227341442498568) (lf 140752589652184) (lf 140752589652184)) (node (lf 3424553) (lf 127557845844056) (lf 3424553) (lf 3424553))) (node (node (lf 88255274378863047984037892) (lf 131951865233448) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 892941) (lf 1080987063388209210) (lf 892941) (lf 892941)) (node (lf 131957033582820) (lf 999903580276899852) (lf 131957033582820) (lf 131957033582820)) (lf 3359067))))) (node (node (node (node (node (lf 155653) (lf 3162463) (lf 155653) (lf 155653)) (node (lf 11611185285) (lf 94568469561388) (lf 11611185285) (lf 11611185285)) (node (lf 647243) (lf 1117024657037197370) (lf 647243) (lf 647243)) (node (lf 15906463915) (lf 8781541968785162420236) (lf 15906463915) (lf 15906463915))) (node (node (lf 106507) (lf 94568470110252) (lf 106507) (lf 106507)) (node (lf 7449485359) (lf 1035951070067343456) (lf 7449485359) (lf 7449485359)) (node (lf 52232641470487) (lf 8265123246295321624660) (lf 52232641470487) (lf 52232641470487)) (node (lf 1859763) (lf 828755800259641370) (lf 1859763) (lf 1859763))) (node (node (lf 5570224147) (lf 100060390408199) (lf 5570224147) (lf 5570224147)) (node (lf 1396180759362191382) (lf 1117024657037197352) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 122610245001371) (lf 6124985639985762959368) (lf 122610245001371) (lf 122610245001371)) (node (lf 3187075) (lf 1044957170347261988) (lf 3187075) (lf 3187075))) (node (node (lf 10404368998033136959498) (lf 131950455947336) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 15235342531) (lf 9150449851752004452406) (lf 15235342531) (lf 15235342531)) (node (lf 15504023779) (lf 5534689831825006821388) (lf 15504023779) (lf 15504023779)) (node (lf 3244331) (lf 972885284402954308) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1204359) (lf 3162479) (lf 1204359) (lf 1204359)) (node (lf 1035923583015338118) (lf 1026920781068402742) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 6510207049) (lf 8265105220901695832128) (lf 6510207049) (lf 6510207049)) (node (lf 892973) (lf 104465953882132) (lf 892973) (lf 892973))) (node (node (lf 774704907479523466) (lf 123155772080139) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 62125695688745) (lf 1026920777309929512) (lf 62125695688745) (lf 62125695688745)) (node (lf 122609976631447) (lf 9150566962934502342742) (lf 122609976631447) (lf 122609976631447)) (node (lf 7986667575) (lf 127554354970656) (lf 7986667575) (lf 7986667575))) (node (node (lf 14295408787) (lf 1116992771199516683) (lf 14295408787) (lf 14295408787)) (node (lf 9076653869361651826838) (lf 7896071249239915102252) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14832853149) (lf 7969669054559328321544) (lf 14832853149) (lf 14832853149)) (node (lf 3260681) (lf 127556100866086) (lf 3260681) (lf 3260681))) (node (node (lf 120956816359564) (lf 1026938371845161046) (lf 120956816359564) (lf 120956816359564)) (node (lf 125358554259650) (lf 8486466144289054965814) (lf 125358554259650) (lf 125358554259650)) (node (lf 125909316706469) (lf 5682272791614206427148) (lf 125909316706469) (lf 125909316706469)) (node (lf 3440955) (lf 1044953874094030918) (lf 3440955) (lf 3440955)))) (node (node (node (lf 2483134469) (lf 3375481) (lf 2483134469) (lf 2483134469)) (node (lf 11745452195) (lf 981890282352754752) (lf 11745452195) (lf 11745452195)) (node (lf 14698602707) (lf 9150666030031676768320) (lf 14698602707) (lf 14698602707)) (node (lf 16040911023) (lf 891795194289324054) (lf 16040911023) (lf 16040911023))) (node (node (lf 1433745) (lf 9060286504) (lf 1433745) (lf 1433745)) (node (lf 132503030833297) (lf 116553870278696) (lf 132503030833297) (lf 132503030833297)) (node (lf 53332287348809) (lf 9150612001129799385178) (lf 53332287348809) (lf 53332287348809)) (node (lf 136905775456473) (lf 122058542137376) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 47832447049751) (lf 126450682773515) (lf 47832447049751) (lf 47832447049751)) (node (lf 4362575931) (lf 8855392013067104190508) (lf 4362575931) (lf 4362575931)) (node (lf 123710025195735) (lf 7231871349203642138632) (lf 123710025195735) (lf 123710025195735)) (node (lf 3227925) (lf 127555698294832) (lf 3227925) (lf 3227925))) (node (node (lf 1297071879269629968) (lf 1080987064931844192) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 963883583311200390) (lf 1008911876090232890) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 131407277777123) (lf 792710503452639244) (lf 131407277777123) (lf 131407277777123)) (lf 3293511))) (node (node (node (lf 188423) (lf 3359103) (lf 188423) (lf 188423)) (node (lf 97318390292645) (lf 1026937273742819412) (lf 97318390292645) (lf 97318390292645)) (node (lf 119311307530437) (lf 1035947767908483144) (lf 119311307530437) (lf 119311307530437)) (node (lf 1153054011731804336) (lf 999903580947988502) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 2214731785) (lf 94567060275244) (lf 2214731785) (lf 2214731785)) (node (lf 12416606373) (lf 1035945568885194792) (lf 12416606373) (lf 12416606373)) (node (lf 15101272277) (lf 999883787524096026) (lf 15101272277) (lf 15101272277)) (node (lf 2105581) (lf 828753601907441700) (lf 2105581) (lf 2105581))) (node (node (lf 12416376969) (lf 1026926274868150283) (lf 12416376969) (lf 12416376969)) (node (lf 141300197744825) (lf 8855464070661142249516) (lf 141300197744825) (lf 141300197744825)) (node (lf 53332690018337) (lf 882809989696618504) (lf 53332690018337) (lf 53332690018337)) (node (lf 3277089) (lf 15570813112) (lf 3277089) (lf 3277089))) (node (node (lf 12013838499) (lf 1117024657037197323) (lf 12013838499) (lf 12013838499)) (node (lf 1663051) (lf 1008923970718318650) (lf 1663051) (lf 1663051)) (node (lf 9076870068535266394278) (lf 7969786150348663422988) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3424597)))) (node (node (node (node (lf 155659) (lf 3318163) (lf 155659) (lf 155659)) (node (lf 1026915284114751620) (lf 1008900885000749100) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 5302214727) (lf 1008911876090298432) (lf 5302214727) (lf 5302214727)) (node (lf 15235375275) (lf 8781623033578455236620) (lf 15235375275) (lf 15235375275))) (node (node (lf 1155211) (lf 10470121530) (lf 1155211) (lf 1155211)) (node (lf 11879702699) (lf 1117018062383415396) (lf 11879702699) (lf 11879702699)) (node (lf 65426780905495) (lf 9150566961834990714964) (lf 65426780905495) (lf 65426780905495)) (node (lf 958565) (lf 1044928582373425178) (lf 958565) (lf 958565))) (node (node (lf 14161191059) (lf 963870381587218443) (lf 14161191059) (lf 14161191059)) (node (lf 105015777091735) (lf 8264961094718503436332) (lf 105015777091735) (lf 105015777091735)) (node (lf 999920078253801626) (lf 7231790284410349322248) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3252619) (lf 7305703377987562766374) (lf 3252619) (lf 3252619))) (node (node (lf 711654513434574986) (lf 963886874261880843) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 1613893) (lf 1008906378532159542) (lf 1613893) (lf 1613893)) (node (lf 1892579) (lf 6124985642184786214924) (lf 1892579) (lf 1892579)) (node (lf 3375405) (lf 999907981678854214) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1335435) (lf 3309935) (lf 1335435) (lf 1335435)) (node (lf 26940786663461) (lf 10469572666) (lf 26940786663461) (lf 26940786663461)) (node (lf 925793) (lf 9150548936441364922432) (lf 925793) (lf 925793)) (node (lf 16175177957) (lf 891817189756682260) (lf 16175177957) (lf 16175177957))) (node (node (lf 385041) (lf 126454307283046) (lf 385041) (lf 385041)) (node (lf 62126769446957) (lf 4832313384) (lf 62126769446957) (lf 62126769446957)) (node (lf 135804653068439) (lf 9150593984532266614870) (lf 135804653068439) (lf 135804653068439)) (node (lf 16577781975) (lf 104465416192032) (lf 16577781975) (lf 16577781975))) (node (node (lf 10537312389) (lf 4832313355) (lf 10537312389) (lf 10537312389)) (node (lf 16711622839) (lf 8855301941074556616748) (lf 16711622839) (lf 16711622839)) (node (lf 1008927827197329564) (lf 101164196823048) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3195149) (lf 1044957170481479718) (lf 3195149) (lf 3195149))) (node (node (lf 6375612447) (lf 1080981567373705302) (lf 6375612447) (lf 6375612447)) (node (lf 1026937276495052932) (lf 8486484158687564480566) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 130307497435301) (lf 7231799293808627335180) (lf 130307497435301) (lf 130307497435301)) (node (lf 3350935) (lf 1044957173836922968) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9463472261) (lf 3473785) (lf 9463472261) (lf 9463472261)) (node (lf 26941055131661) (lf 1080969474155085888) (lf 26941055131661) (lf 26941055131661)) (node (lf 14698569875) (lf 1026937269984591944) (lf 14698569875) (lf 14698569875)) (node (lf 1657386792662171696) (lf 855780696290361366) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 1695883) (lf 125353654517800) (lf 1695883) (lf 1695883)) (node (lf 1080961229026328720) (lf 125351037042728) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 66526963769429) (lf 8855464099248444571744) (lf 66526963769429) (lf 66526963769429)) (node (lf 141303956054201) (lf 972885277557686304) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 10256777044239291965446) (lf 136347495383051) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 106115691372703) (lf 8412679162496524402732) (lf 106115691372703) (lf 106115691372703)) (node (lf 122610245099679) (lf 828759097586614280) (lf 122610245099679) (lf 122610245099679)) (node (lf 3227927) (lf 127556100948016) (lf 3227927) (lf 3227927))) (node (node (lf 10625756967207516225552) (lf 1117015860944044043) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 8486466157489704943750) (lf 116553870278714) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 131407277777095) (lf 1071933684510359564) (lf 131407277777095) (lf 131407277777095)) (lf 3162443))) (node (node (node (lf 1237127) (lf 3473791) (lf 1237127) (lf 1237127)) (node (lf 97318390243469) (lf 981902376980660310) (lf 97318390243469) (lf 97318390243469)) (node (lf 121510330671253) (lf 1080987063388209224) (lf 121510330671253) (lf 121510330671253)) (node (lf 958515) (lf 7453367393773962166294) (lf 958515) (lf 958515))) (node (node (lf 270353) (lf 963864884028997643) (lf 270353) (lf 270353)) (node (lf 12349489316) (lf 1026940568519524392) (lf 12349489316) (lf 12349489316)) (node (lf 1794139) (lf 104465416757296) (lf 1794139) (lf 1794139)) (node (lf 210014640652382) (lf 828759099465662500) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 14563844233) (lf 116557561364552) (lf 14563844233) (lf 14563844233)) (node (lf 140750441922744) (lf 100060390441014) (lf 140750441922744) (lf 140750441922744)) (node (lf 6510288929) (lf 999903580008464392) (lf 6510288929) (lf 6510288929)) (node (lf 3309861) (lf 972885284000301124) (lf 3309861) (lf 3309861))) (node (node (lf 15235080355) (lf 105563585773608) (lf 15235080355) (lf 15235080355)) (node (lf 14698504387) (lf 1008926169741606970) (lf 14698504387) (lf 14698504387)) (node (lf 9076870067985174806694) (lf 909828289194442764) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3408215)))) (node (node (node (node (lf 548883) (lf 3391845) (lf 548883) (lf 548883)) (node (lf 30239724216359) (lf 1116987276057837612) (lf 30239724216359) (lf 30239724216359)) (node (lf 7449731143) (lf 1116998268757803072) (lf 7449731143) (lf 7449731143)) (node (lf 129757540335786) (lf 891794094777696276) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 1155085) (lf 116558702633044) (lf 1155085) (lf 1155085)) (node (lf 11745452199) (lf 94562832187432) (lf 11745452199) (lf 11745452199)) (node (lf 122610110882003) (lf 9150593983432754987092) (lf 122610110882003) (lf 122610110882003)) (node (lf 8121147495) (lf 104465953931290) (lf 8121147495) (lf 8121147495))) (node (node (lf 12013756563) (lf 1008906378532012043) (lf 12013756563) (lf 12013756563)) (node (lf 100617327796375) (lf 94562832302124) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510321755) (lf 1044916486537379848) (lf 6510321755) (lf 6510321755)) (node (lf 3449251) (lf 891813892429758502) (lf 3449251) (lf 3449251))) (node (node (lf 981871590588432522) (lf 1026937269984591883) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 6778593349) (lf 1116992771199664182) (lf 6778593349) (lf 6778593349)) (node (lf 1859747) (lf 855765302456254476) (lf 1859747) (lf 1859747)) (node (lf 3178801) (lf 127558248546398) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1597603) (lf 3441009) (lf 1597603) (lf 1597603)) (node (lf 1333091880732508196) (lf 123155772080186) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 5839167571) (lf 8855419045659984740416) (lf 5839167571) (lf 5839167571)) (node (lf 7584211047) (lf 127556100718612) (lf 7584211047) (lf 7584211047))) (node (node (lf 385035) (lf 131951865454704) (lf 385035) (lf 385035)) (node (lf 91880723694654925561987088) (lf 136347495383080) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 9076798002144061571222) (lf 9150621006130030886998) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2039929) (lf 127555160375328) (lf 2039929) (lf 2039929))) (node (node (lf 14295408773) (lf 117653516009483) (lf 14295408773) (lf 14295408773)) (node (lf 16711688377) (lf 981879282807144492) (lf 16711688377) (lf 16711688377)) (node (lf 6510338135) (lf 972852292208558088) (lf 6510338135) (lf 6510338135)) (node (lf 3162383) (lf 104465954062378) (lf 3162383) (lf 3162383))) (node (node (lf 10671579287) (lf 1026940568519524363) (lf 10671579287) (lf 10671579287)) (node (lf 56630687899719) (lf 8486511180285328752694) (lf 56630687899719) (lf 56630687899719)) (node (lf 1062975421309026468) (lf 693631310576697356) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3473729))) (node (node (node (lf 10000375941) (lf 3219847) (lf 10000375941) (lf 10000375941)) (node (lf 26941055082509) (lf 119857237147720) (lf 26941055082509) (lf 26941055082509)) (node (lf 51133264076821) (lf 981902372551442504) (lf 51133264076821) (lf 51133264076821)) (node (lf 132507192074417) (lf 104465953898518) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1433759) (lf 136348502523944) (lf 1433759) (lf 1433759)) (node (lf 1466419) (lf 963886874261880872) (lf 1466419) (lf 1466419)) (node (lf 12691900407449987498056) (lf 9150621013826612281444) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 1153058410315055288) (lf 972886377069330464) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 12282224791) (lf 105557948629003) (lf 12282224791) (lf 12282224791)) (node (lf 105565935485086) (lf 8265123224305089069100) (lf 105565935485086) (lf 105565935485086)) (node (lf 1008928926708908190) (lf 7969786148149640167432) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3162395) (lf 8191246178216592326704) (lf 3162395) (lf 3162395))) (node (node (lf 2885984291) (lf 1080989262411497483) (lf 2885984291) (lf 2885984291)) (node (lf 5973286983) (lf 125351037042746) (lf 5973286983) (lf 5973286983)) (node (lf 128108608413863) (lf 828755799320117260) (lf 128108608413863) (lf 128108608413863)) (lf 3490125))) (node (node (node (lf 40134926016521) (lf 9060024331) (lf 40134926016521) (lf 40134926016521)) (node (lf 792728653582860428) (lf 1080981568782991446) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 990909030104334484) (lf 1117018059967332424) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 811091) (lf 1044943975268007958) (lf 811091) (lf 811091))) (node (node (lf 11879456905) (lf 1008900883859898412) (lf 11879456905) (lf 11879456905)) (node (lf 12349374612) (lf 1026943867054456872) (lf 12349374612) (lf 12349374612)) (node (lf 12765570287955624935450) (lf 5460866824533992112136) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 17249018097) (lf 104465954013220) (lf 17249018097) (lf 17249018097))) (node (node (lf 118757323341960) (lf 119855827861576) (lf 118757323341960) (lf 118757323341960)) (node (lf 4765294659) (lf 1026920777309962294) (lf 4765294659) (lf 4765294659)) (node (lf 1153045214564942040) (lf 7969876220142187741192) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3260711) (lf 1071965575314260038) (lf 3260711) (lf 3260711))) (node (node (lf 1351717) (lf 119857237147688) (lf 1351717) (lf 1351717)) (node (lf 761925) (lf 1117012562409111610) (lf 761925) (lf 761925)) (node (lf 136905372803301) (lf 891817189219811340) (lf 136905372803301) (lf 136905372803301)) (lf 3227993)))) (node (node (node (node (lf 1138821) (lf 3539301) (lf 1138821) (lf 1138821)) (node (lf 88859811084653856798556166) (lf 954863187030343734) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 16040714443) (lf 8412670166292385923136) (lf 16040714443) (lf 16040714443)) (node (lf 925805) (lf 7305658332095684329492) (lf 925805) (lf 925805))) (node (node (lf 95118293049477) (lf 117658213859339) (lf 95118293049477) (lf 95118293049477)) (node (lf 16040452263) (lf 1116987273641295912) (lf 16040452263) (lf 16040452263)) (node (lf 122610110881943) (lf 8265123247394833252438) (lf 122610110881943) (lf 122610110881943)) (node (lf 974935) (lf 1044942876024799258) (lf 974935) (lf 974935))) (node (node (lf 151734014066692) (lf 1035927979182309430) (lf 151734014066692) (lf 151734014066692)) (node (lf 7010591510958326464662) (lf 1080958476085575724) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 794717) (lf 6493929528659879837704) (lf 794717) (lf 794717)) (node (lf 3383707) (lf 127555698212902) (lf 3383707) (lf 3383707))) (node (node (lf 86321998758028) (lf 1117009263874179083) (lf 86321998758028) (lf 86321998758028)) (node (lf 55531042021381) (lf 8486457137089800208438) (lf 55531042021381) (lf 55531042021381)) (node (lf 107598678076771388835266596) (lf 7969660049559096819724) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3424567) (lf 8781541999571487998020) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1409359877) (lf 3391859) (lf 1409359877) (lf 1409359877)) (node (lf 10994466657705893576714) (lf 136349911810106) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 14430150867) (lf 9150593972437638709312) (lf 14430150867) (lf 14430150867)) (node (lf 16175194343) (lf 1044943975133790228) (lf 16175194343) (lf 16175194343))) (node (node (lf 81605370723245044590002182) (lf 136349911965816) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 132503030849709) (lf 981890277923356712) (lf 132503030849709) (lf 132503030849709)) (node (lf 1777753) (lf 8855446081551400173658) (lf 1777753) (lf 1777753)) (node (lf 206716307144792) (lf 107764890763296) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 14295474325) (lf 123151745237003) (lf 14295474325) (lf 14295474325)) (node (lf 1414163272303001626) (lf 1080958476085690412) (lf 1414163272303001626) (lf 1414163272303001626)) (node (lf 6376087631) (lf 7305649318299359805448) (lf 6376087631) (lf 6376087631)) (node (lf 3293455) (lf 104465954111536) (lf 3293455) (lf 3293455))) (node (node (lf 14966579351) (lf 1026943869403299936) (lf 14966579351) (lf 14966579351)) (node (lf 98531217821735768226848774) (lf 9150620988537844842550) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 61029808136231) (lf 7305604284502109274124) (lf 61029808136231) (lf 61029808136231)) (lf 3162439))) (node (node (node (lf 13221666949) (lf 3441021) (lf 13221666949) (lf 13221666949)) (node (lf 90673421184014633310388236) (lf 131951865233480) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 102762974726248130400632852) (lf 1080981565829988424) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1153054011731837160) (lf 1071957876451164182) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1187857) (lf 819749699509993516) (lf 1187857) (lf 1187857)) (node (lf 1466531) (lf 1080980466318344232) (lf 1466531) (lf 1466531)) (node (lf 136904298930391) (lf 909808496441638932) (lf 136904298930391) (lf 136904298930391)) (node (lf 893021) (lf 127557845057568) (lf 893021) (lf 893021))) (node (node (lf 7896026205551422750854) (lf 963875879145439243) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 175926223011888) (lf 8412724198492798189612) (lf 175926223011888) (lf 175926223011888)) (node (lf 53332690051161) (lf 909828288926007304) (lf 53332690051161) (lf 53332690051161)) (node (lf 3326235) (lf 108864403341382) (lf 3326235) (lf 3326235))) (node (node (lf 3422904355) (lf 1080990361923141643) (lf 3422904355) (lf 3422904355)) (node (lf 4899512329) (lf 1008922871206674490) (lf 4899512329) (lf 4899512329)) (node (lf 135805726941383) (lf 7969759128750899150860) (lf 135805726941383) (lf 135805726941383)) (lf 3293521))) (node (node (node (lf 9740205152083120300038) (lf 131950455947275) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 1062946280693858444) (lf 1035947771532460122) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 52232775721031) (lf 8043744303011894837332) (lf 52232775721031) (lf 52232775721031)) (node (lf 2023651) (lf 855774099488931866) (lf 2023651) (lf 2023651))) (node (node (lf 1812111379) (lf 1116987273641295883) (lf 1812111379) (lf 1812111379)) (node (lf 1396146124410372118) (lf 1035953265466703912) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 122610379350171) (lf 7231754255613330292744) (lf 122610379350171) (lf 122610379350171)) (node (lf 17248952513) (lf 882809991575666724) (lf 17248952513) (lf 17248952513))) (node (node (lf 118759605043336) (lf 125353386082376) (lf 118759605043336) (lf 118759605043336)) (node (lf 14161584323) (lf 7822284278442500816950) (lf 14161584323) (lf 14161584323)) (node (lf 1859683) (lf 8191246156226359771144) (lf 1859683) (lf 1859683)) (node (lf 3457321) (lf 1071975470918910040) (lf 3457321) (lf 3457321))) (node (node (lf 10773348923200854310916) (lf 136349911810088) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 6241689613) (lf 1117015860944044090) (lf 6241689613) (lf 6241689613)) (node (lf 136355080093924) (lf 7305793435686459179020) (lf 136355080093924) (lf 136355080093924)) (lf 3391835))))) (node (node (node (node (node (lf 286725) (lf 3211615) (lf 286725) (lf 286725)) (node (lf 15369347237) (lf 954857689472204844) (lf 15369347237) (lf 15369347237)) (node (lf 647239) (lf 954868679756546112) (lf 647239) (lf 647239)) (node (lf 16040878283) (lf 8781559983183671934988) (lf 16040878283) (lf 16040878283))) (node (node (lf 221195) (lf 100066027552779) (lf 221195) (lf 221195)) (node (lf 3154468903) (lf 1117015863360159840) (lf 3154468903) (lf 3154468903)) (node (lf 47834326425623) (lf 8412697198885266473044) (lf 47834326425623) (lf 47834326425623)) (node (lf 1728691) (lf 855777398023864346) (lf 1728691) (lf 1728691))) (node (node (lf 10134659219) (lf 100064618414134) (lf 10134659219) (lf 10134659219)) (node (lf 105015777091763) (lf 7084369473998944649260) (lf 105015777091763) (lf 105015777091763)) (node (lf 120410684874907) (lf 6493920521460625080328) (lf 120410684874907) (lf 120410684874907)) (node (lf 3195139) (lf 828755801064947750) (lf 3195139) (lf 3195139))) (node (node (lf 10404369013426501148682) (lf 136348502523976) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 14161633475) (lf 954863182198407222) (lf 14161633475) (lf 14161633475)) (node (lf 1876195) (lf 5682263784414951669772) (lf 1876195) (lf 1876195)) (node (lf 3260715) (lf 999906882167226436) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1335431) (lf 3211631) (lf 1335431) (lf 1335431)) (node (lf 1035927981061849222) (lf 1080963976596946998) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 7584096335) (lf 8412679173491640680512) (lf 7584096335) (lf 7584096335)) (node (lf 1974509) (lf 882806691967041556) (lf 1974509) (lf 1974509))) (node (node (lf 774704907278172292) (lf 123155772432480) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 62126769446959) (lf 1080963973643681832) (lf 62126769446959) (lf 62126769446959)) (node (lf 118211661586583) (lf 8412724221582542372950) (lf 118211661586583) (lf 118211661586583)) (node (lf 16712130791) (lf 101166210138144) (lf 16712130791) (lf 16712130791))) (node (node (lf 10537312403) (lf 1116992772475125814) (lf 10537312403) (lf 10537312403)) (node (lf 9076653868811560468630) (lf 8043645201829859950636) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101305045) (lf 1044917586049024008) (lf 15101305045) (lf 15101305045)) (node (lf 3293449) (lf 7305793449980110340134) (lf 3293449) (lf 3293449))) (node (node (lf 1302559) (lf 1026938369496236043) (lf 1302559) (lf 1302559)) (node (lf 116561454579844) (lf 9150548930943806783542) (lf 116561454579844) (lf 116561454579844)) (node (lf 130307766132933) (lf 675616912067182604) (lf 130307766132933) (lf 130307766132933)) (node (lf 3473723) (lf 8781623065464292442182) (lf 3473723) (lf 3473723)))) (node (node (node (lf 4630618117) (lf 3408249) (lf 4630618117) (lf 4630618117)) (node (lf 783720904639398026) (lf 1008911880117026880) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14430134467) (lf 963886874261880904) (lf 14430134467) (lf 14430134467)) (node (lf 1080995317645164718) (lf 828753600967917590) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1695889) (lf 9328721960) (lf 1695889) (lf 1695889)) (node (lf 132504104607889) (lf 117653516124200) (lf 132504104607889) (lf 132504104607889)) (node (lf 66526963769431) (lf 8855473103149164445786) (lf 66526963769431) (lf 66526963769431)) (node (lf 136905775325369) (lf 15570812960) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 10256632915856606773254) (lf 126453166161978) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 4094124077) (lf 9150539918246993887276) (lf 4094124077) (lf 4094124077)) (node (lf 123710025162959) (lf 7305658325498614562824) (lf 123710025162959) (lf 123710025162959)) (node (lf 3277077) (lf 1071957878195994672) (lf 3277077) (lf 3277077))) (node (node (lf 1297089471455674384) (lf 1080987063388209163) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 1035941177349128326) (lf 1026926274868150330) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 128108608643271) (lf 104463000141836) (lf 128108608643271) (lf 128108608643271)) (lf 3342663))) (node (node (node (lf 319495) (lf 3383707) (lf 319495) (lf 319495)) (node (lf 97318390292621) (lf 1035944472997576788) (lf 97318390292621) (lf 97318390292621)) (node (lf 117112149942421) (lf 1117012562409111624) (lf 117112149942421) (lf 117112149942421)) (node (lf 1153054011597586608) (lf 127556100734998) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 3288473609) (lf 94567328710700) (lf 3288473609) (lf 3288473609)) (node (lf 12416606357) (lf 1080981565829988392) (lf 12416606357) (lf 12416606357)) (node (lf 16711885013) (lf 111058526748704) (lf 16711885013) (lf 16711885013)) (node (lf 2105565) (lf 855775199671664676) (lf 2105565) (lf 2105565))) (node (node (lf 14563860617) (lf 1080969471201902603) (lf 14563860617) (lf 14563860617)) (node (lf 141300197695665) (lf 9150611975841031946284) (lf 141300197695665) (lf 141300197695665)) (node (lf 6510338081) (lf 891817188951375880) (lf 6510338081) (lf 6510338081)) (node (lf 3326241) (lf 130854635896942) (lf 3326241) (lf 3326241))) (node (node (lf 15235063971) (lf 94568469332008) (lf 15235063971) (lf 15235063971)) (node (lf 6107553867) (lf 1026938369496236090) (lf 6107553867) (lf 6107553867)) (node (lf 8781695141208057757862) (lf 104465953816588) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3473749)))) (node (node (node (node (lf 286731) (lf 3342687) (lf 286731) (lf 286731)) (node (lf 1368103) (lf 1026915283510263852) (lf 1368103) (lf 1368103)) (node (lf 6375989323) (lf 1026926274868215872) (lf 6375989323) (lf 6375989323)) (node (lf 130857723248842) (lf 1071984264059142156) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 1269899) (lf 105563585773579) (lf 1269899) (lf 1269899)) (node (lf 11879702695) (lf 1117019161895043174) (lf 11879702695) (lf 11879702695)) (node (lf 103367511432038939215151174) (lf 8412724220483030745172) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 958549) (lf 8781415875692177211418) (lf 958549) (lf 958549))) (node (node (lf 10403111059) (lf 981884780365135883) (lf 10403111059) (lf 10403111059)) (node (lf 101717107859607) (lf 8412535047308448284716) (lf 101717107859607) (lf 101717107859607)) (node (lf 990912328639266970) (lf 7305577260705321746440) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3285391) (lf 7969786164642314584102) (lf 3285391) (lf 3285391))) (node (node (lf 8043492070650799079562) (lf 981901273039798283) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 46734143692867) (lf 1026920777310076982) (lf 46734143692867) (lf 46734143692867)) (node (lf 15504007363) (lf 6272559594774731063308) (lf 15504007363) (lf 15504007363)) (node (lf 3391789) (lf 127556637933638) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1597579) (lf 3342703) (lf 1597579) (lf 1597579)) (node (lf 22542605918217) (lf 116558702215226) (lf 22542605918217) (lf 22542605918217)) (node (lf 7584096329) (lf 8265123235300205346880) (lf 7584096329) (lf 7584096329)) (node (lf 16175177901) (lf 909831588266197012) (lf 16175177901) (lf 16175177901))) (node (node (lf 647185) (lf 126454307012619) (lf 647185) (lf 647185)) (node (lf 35737416572945) (lf 119852807700520) (lf 35737416572945) (lf 35737416572945)) (node (lf 135804116066455) (lf 8486529212276024311894) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577781943) (lf 882802288551657504) (lf 16577781943) (lf 16577781943))) (node (node (lf 1286293) (lf 9328721978) (lf 1286293) (lf 1286293)) (node (lf 136902151184567) (lf 9150449846254446313516) (lf 136902151184567) (lf 136902151184567)) (node (lf 1826911) (lf 104462731706376) (lf 1826911) (lf 1826911)) (node (lf 3244301) (lf 8781650069469870669862) (lf 3244301) (lf 3244301))) (node (node (lf 2080595991) (lf 1080981565829988363) (lf 2080595991) (lf 2080595991)) (node (lf 125358554259588) (lf 8855419040162426601526) (lf 125358554259588) (lf 125358554259588)) (node (lf 1062977070778040516) (lf 7305586270103599759372) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3375425) (lf 1071984269562069086) (lf 3375425) (lf 3375425)))) (node (node (node (lf 10000343173) (lf 3506553) (lf 10000343173) (lf 10000343173)) (node (lf 59926672416811) (lf 1116998271174115392) (lf 59926672416811) (lf 59926672416811)) (node (lf 8043744303020015894674) (lf 1035944469373550664) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 132507192107241) (lf 7231916392896497319958) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1302663) (lf 126453166161960) (lf 1302663) (lf 1302663)) (node (lf 8855301943827497320592) (lf 126450682888232) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 66526426865737) (lf 9150612004428334268512) (lf 66526426865737) (lf 66526426865737)) (node (lf 136904835801273) (lf 999906875724562464) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 84023517546408279781031942) (lf 136348770959418) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 864796144030826654) (lf 8486466138791496826924) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1008928926708973774) (lf 855780695350837256) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3277079) (lf 7305793455477668479024) (lf 3277079) (lf 3277079))) (node (node (lf 1297089473536073744) (lf 1117015862219309152) (lf 1297089473536073744) (lf 1297089473536073744)) (node (lf 4899528773) (lf 117653516124218) (lf 4899528773) (lf 4899528773)) (node (lf 131407277777063) (lf 855774098549407756) (lf 131407277777063) (lf 131407277777063)) (lf 3244363))) (node (node (node (lf 1368199) (lf 3506559) (lf 1368199) (lf 1368199)) (node (lf 130304007577765) (lf 1008923974744932438) (lf 130304007577765) (lf 130304007577765)) (node (lf 990910679573217476) (lf 1117015860944044104) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 974947) (lf 8191237156723686408214) (lf 974947) (lf 974947))) (node (node (lf 401425) (lf 981879282806915083) (lf 401425) (lf 401425)) (node (lf 12349489300) (lf 1035947767908483112) (lf 12349489300) (lf 12349489300)) (node (lf 52232909840411) (lf 12752191605) (lf 52232909840411) (lf 52232909840411)) (node (lf 25636552814) (lf 855780697229885476) (lf 25636552814) (lf 25636552814))) (node (node (lf 14564139157) (lf 117653516124167) (lf 14564139157) (lf 14564139157)) (node (lf 140750441922736) (lf 963870381587251254) (lf 140750441922736) (lf 140750441922736)) (node (lf 123710025212121) (lf 127556100620296) (lf 123710025212121) (lf 123710025212121)) (node (lf 3162407) (lf 127556503666756) (lf 3162407) (lf 3162407))) (node (node (lf 12013887651) (lf 10469572648) (lf 12013887651) (lf 12013887651)) (node (lf 981897982089117834) (lf 1026940568519524410) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 132506789404901) (lf 972878683977744396) (lf 132506789404901) (lf 132506789404901)) (lf 3424599)))) (node (node (node (node (lf 548899) (lf 3424613) (lf 548899) (lf 548899)) (node (lf 56628003282983) (lf 100066027585590) (lf 56628003282983) (lf 56628003282983)) (node (lf 7449862223) (lf 7896161332227578953792) (lf 7449862223) (lf 7449862223)) (node (lf 130857051963562) (lf 855774099086278676) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 9887652990688889487364) (lf 116558702215179) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 12819226795) (lf 981879282806915112) (lf 12819226795) (lf 12819226795)) (node (lf 119311441748167) (lf 9150611997831264501844) (lf 119311441748167) (lf 119311441748167)) (node (lf 8121147479) (lf 909828290133966874) (lf 8121147479) (lf 8121147479))) (node (node (lf 14161240211) (lf 1008906381418037302) (lf 14161240211) (lf 14161240211)) (node (lf 105015642742935) (lf 954857684640153644) (lf 105015642742935) (lf 105015642742935)) (node (lf 6241869909) (lf 8781316786604770230280) (lf 6241869909) (lf 6241869909)) (node (lf 3482023) (lf 909828290939273254) (lf 3482023) (lf 3482023))) (node (node (lf 86322065875085) (lf 1035944469373550603) (lf 86322065875085) (lf 86322065875085)) (node (lf 55531042054213) (lf 8043735279319965663286) (lf 55531042054213) (lf 55531042054213)) (node (lf 1876069) (lf 7231790286609372577804) (lf 1876069) (lf 1876069)) (node (lf 3309873) (lf 1071978769856446558) (lf 3309873) (lf 3309873)))) (node (node (node (lf 7158066364012550996100) (lf 3457393) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1333088032240467976) (lf 125354795368506) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 6107603027) (lf 9150566950839874437184) (lf 6107603027) (lf 6107603027)) (node (lf 7584211023) (lf 7305793440084505690132) (lf 7584211023) (lf 7584211023))) (node (node (lf 385055) (lf 136349911810055) (lf 385055) (lf 385055)) (node (lf 91882494582086001678942224) (lf 105557948629032) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 9076770979996205891734) (lf 9150666042126304673878) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1693419988264583256) (lf 12752191520) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1745045) (lf 119852807700491) (lf 1745045) (lf 1745045)) (node (lf 2039993) (lf 1008900880974020652) (lf 2039993) (lf 2039993)) (node (lf 53332690001951) (lf 127552475889672) (lf 53332690001951) (lf 53332690001951)) (node (lf 3211535) (lf 127555698245674) (lf 3211535) (lf 3211535))) (node (node (lf 12819095707) (lf 1035947767908483083) (lf 12819095707) (lf 12819095707)) (node (lf 56630687883331) (lf 8855446061760190873654) (lf 56630687883331) (lf 56630687883331)) (node (lf 1062977070777794724) (lf 6272586616372495335436) (lf 1062977070777794724) (lf 1062977070777794724)) (lf 3522881))) (node (node (node (lf 11074117765) (lf 3375485) (lf 11074117765) (lf 11074117765)) (node (lf 59926672416781) (lf 123155772080200) (lf 59926672416781) (lf 59926672416781)) (node (lf 48933972254741) (lf 1008923970718318664) (lf 48933972254741) (lf 48933972254741)) (node (lf 141303419363505) (lf 891813891356016662) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1695903) (lf 136347495235595) (lf 1695903) (lf 1695903)) (node (lf 3959873587) (lf 981901273039798312) (lf 3959873587) (lf 3959873587)) (node (lf 123709622509781) (lf 9150666049822886068324) (lf 123709622509781) (lf 123709622509781)) (node (lf 1121531562716496056) (lf 999907975236206624) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 14429708439) (lf 105562444988480) (lf 14429708439) (lf 14429708439)) (node (lf 864796144030826654) (lf 8412697176895033917484) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1008928926440472734) (lf 104465953783816) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3195163) (lf 1044943977012838448) (lf 3195163) (lf 3195163))) (node (node (lf 6644080675) (lf 1117018059967332363) (lf 6644080675) (lf 6644080675)) (node (lf 4899528713) (lf 126450682888250) (lf 4899528713) (lf 4899528713)) (node (lf 131407143526599) (lf 855777397084340236) (lf 131407143526599) (lf 131407143526599)) (lf 3178833))) (node (node (node (lf 9740061023700435124228) (lf 105562176487435) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1062946280693907620) (lf 1117010365802020950) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 990910679573102740) (lf 1080990361923141704) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 811059) (lf 8781541974282720559126) (lf 811059) (lf 811059))) (node (node (lf 96766755176584) (lf 1026915279751708683) (lf 96766755176584) (lf 96766755176584)) (node (lf 1499191) (lf 1035951066443415592) (lf 1499191) (lf 1499191)) (node (lf 12765561280206010400794) (lf 5682227753418909384712) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 17249018081) (lf 891813892295540772) (lf 17249018081) (lf 17249018081))) (node (node (lf 118759605059732) (lf 123151745351687) (lf 118759605059732) (lf 118759605059732)) (node (lf 5033746499) (lf 1035927976698921014) (lf 5033746499) (lf 5033746499)) (node (lf 140752589668572) (lf 1044942874816839688) (lf 140752589668572) (lf 140752589668572)) (node (lf 3309863) (lf 127556906319946) (lf 3309863) (lf 3309863))) (node (node (lf 55528357437477) (lf 123155772080168) (lf 55528357437477) (lf 55528357437477)) (node (lf 565261) (lf 1026943867054456890) (lf 565261) (lf 565261)) (node (lf 1117024664621465828) (lf 909831587729326092) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3277145)))) (node (node (node (node (lf 1204357) (lf 3359079) (lf 1204357) (lf 1204357)) (node (lf 88859811120685952352403462) (lf 963870386285101110) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14966972615) (lf 8486457142587358347328) (lf 14966972615) (lf 14966972615)) (node (lf 7584194605) (lf 855780696156143636) (lf 7584194605) (lf 7584194605))) (node (node (lf 6346382602072256233604) (lf 119857237147659) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 16040583343) (lf 100059450884136) (lf 16040583343) (lf 16040583343)) (node (lf 135804250415303) (lf 8412697199984778100822) (lf 135804250415303) (lf 135804250415303)) (node (lf 974903) (lf 8781532969282489057306) (lf 974903) (lf 974903))) (node (node (lf 1243039678052057092) (lf 1080963975187660854) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 9076653869361651925158) (lf 1116987273641410604) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 761941) (lf 855766401699463176) (lf 761941) (lf 761941)) (node (lf 3178761) (lf 1071957877524906022) (lf 3178761) (lf 3178761))) (node (node (lf 120956816408724) (lf 981902372551442443) (lf 120956816408724) (lf 120956816408724)) (node (lf 97926681115941660810297348) (lf 9150539923744552026166) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 13134604257418382180388) (lf 8191020978444014092300) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3522871) (lf 8191327254005001420868) (lf 3522871) (lf 3522871)))) (node (node (node (lf 2483101701) (lf 3424627) (lf 2483101701) (lf 2483101701)) (node (lf 10994520702000933650442) (lf 105563585839168) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 14698586323) (lf 8486529200181396406336) (lf 14698586323) (lf 14698586323)) (node (lf 16175194319) (lf 8781541973183208931348) (lf 16175194319) (lf 16175194319))) (node (node (lf 1187979) (lf 3892641803) (lf 1187979) (lf 1187979)) (node (lf 132504104607919) (lf 1026926274868150312) (lf 132504104607919) (lf 132504104607919)) (node (lf 53332287348821) (lf 9150593986731289870426) (lf 53332287348821) (lf 53332287348821)) (node (lf 141303956300009) (lf 108864402407456) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 14295408773) (lf 123154631229498) (lf 14295408773) (lf 14295408773)) (node (lf 1414163272302936090) (lf 1116987273641525292) (lf 1414163272302936090) (lf 1414163272302936090)) (node (lf 6376087583) (lf 7969732104954111623176) (lf 6376087583) (lf 6376087583)) (node (lf 3326223) (lf 882806693846089776) (lf 3326223) (lf 3326223))) (node (node (lf 14966841503) (lf 1026943867054456843) (lf 14966841503) (lf 14966841503)) (node (lf 98531217821735768159698950) (lf 9150666024534118629430) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13208400242012121219110) (lf 7453178237092054122508) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3211591))) (node (node (node (lf 13221798021) (lf 3473789) (lf 13221798021) (lf 13221798021)) (node (lf 90673421238059478307651596) (lf 136349911810120) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 102762974708232082422267924) (lf 1117010363385823304) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 9445818464107210014896) (lf 882809990636142614) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 1140957193) (lf 94561892663307) (lf 1140957193) (lf 1140957193)) (node (lf 1466515) (lf 1117009263874179112) (lf 1466515) (lf 1466515)) (node (lf 15101272279) (lf 909809595953266710) (lf 15101272279) (lf 15101272279)) (node (lf 892989) (lf 1071975465952673824) (lf 892989) (lf 892989))) (node (node (lf 10134659209) (lf 981890277923356683) (lf 10134659209) (lf 10134659209)) (node (lf 175926223011872) (lf 8486511174787770613804) (lf 175926223011872) (lf 175926223011872)) (node (lf 6510338141) (lf 972878683709308936) (lf 6510338141) (lf 6510338141)) (node (lf 3178785) (lf 111063426596938) (lf 3178785) (lf 3178785))) (node (node (lf 6644129827) (lf 1080990363735162982) (lf 6644129827) (lf 6644129827)) (node (lf 48933166948361) (lf 1026937269984591930) (lf 48933166948361) (lf 48933166948361)) (node (lf 131407143297191) (lf 828759097855049740) (lf 131407143297191) (lf 131407143297191)) (lf 3342673))) (node (node (node (lf 9731907717) (lf 136348502523915) (lf 9731907717) (lf 9731907717)) (node (lf 1433647) (lf 1080983767806247002) (lf 1433647) (lf 1433647)) (node (lf 52232775720983) (lf 8265105231896812109908) (lf 52232775720983) (lf 52232775720983)) (node (lf 2023635) (lf 828753601236353050) (lf 2023635) (lf 2023635))) (node (node (lf 3422724115) (lf 100059450884107) (lf 3422724115) (lf 3422724115)) (node (lf 1396180759362289702) (lf 1080989262411497512) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 121510733439179) (lf 7305541231908302716936) (lf 121510733439179) (lf 121510733439179)) (node (lf 17248821441) (lf 972881984123240484) (lf 17248821441) (lf 17248821441))) (node (node (lf 1269787) (lf 125353654517832) (lf 1269787) (lf 1269787)) (node (lf 15235326147) (lf 7896071254737473241142) (lf 15235326147) (lf 15235326147)) (node (lf 6913040483) (lf 1044943974328483848) (lf 6913040483) (lf 6913040483)) (node (lf 3522857) (lf 127558248497246) (lf 3522857) (lf 3522857))) (node (node (lf 11611185315) (lf 819749700650844204) (lf 11611185315) (lf 11611185315)) (node (lf 7315431437) (lf 1080989262411497530) (lf 7315431437) (lf 7315431437)) (node (lf 136355549880550) (lf 1044942875085275148) (lf 136355549880550) (lf 136355549880550)) (lf 3440987))))) (node (node (node (node (node (lf 548869) (lf 3244383) (lf 548869) (lf 548869)) (node (lf 125905692565637) (lf 963864888726962220) (lf 125905692565637) (lf 125905692565637)) (node (lf 778319) (lf 963875879145504832) (lf 778319) (lf 778319)) (node (lf 16040878251) (lf 8191327223218675843084) (lf 16040878251) (lf 16040878251))) (node (node (lf 352267) (lf 100066028249142) (lf 352267) (lf 352267)) (node (lf 7449468971) (lf 1035953269090599012) (lf 7449468971) (lf 7449468971)) (node (lf 52232641372183) (lf 8486484175180238897236) (lf 52232641372183) (lf 52232641372183)) (node (lf 135255098540210) (lf 7969759136447480545306) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 10403094675) (lf 100060390408203) (lf 10403094675) (lf 10403094675)) (node (lf 101717107957927) (lf 819749695013699628) (lf 101717107957927) (lf 101717107957927)) (node (lf 999920078253867210) (lf 828743704423596040) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3219847) (lf 828759099599880230) (lf 3219847) (lf 3219847))) (node (node (lf 120407194837147) (lf 136347495497739) (lf 120407194837147) (lf 120407194837147)) (node (lf 15235375299) (lf 963870381587365942) (lf 15235375299) (lf 15235375299)) (node (lf 15369789635) (lf 666609712812425228) (lf 15369789635) (lf 15369789635)) (node (lf 3309867) (lf 127556503715908) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1597575) (lf 3244399) (lf 1597575) (lf 1597575)) (node (lf 1035927981531652230) (lf 1116992773615976502) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 794697) (lf 8486466149786613104704) (lf 794697) (lf 794697)) (node (lf 1941733) (lf 127555698065428) (lf 1941733) (lf 1941733))) (node (node (lf 139275) (lf 125354795368459) (lf 139275) (lf 139275)) (node (lf 35737416605737) (lf 1116992771199516712) (lf 35737416605737) (lf 35737416605737)) (node (lf 135804653068487) (lf 8486511197877514797142) (lf 135804653068487) (lf 135804653068487)) (node (lf 16712130775) (lf 891803990382395424) (lf 16712130775) (lf 16712130775))) (node (node (lf 117108525670547) (lf 105557411708939) (lf 117108525670547) (lf 117108525670547)) (node (lf 12953526455) (lf 8265006130714777223212) (lf 12953526455) (lf 12953526455)) (node (lf 15101304989) (lf 855768600722751496) (lf 15101304989) (lf 15101304989)) (node (lf 3326217) (lf 7969885243834116915238) (lf 3326217) (lf 3326217))) (node (node (lf 2214846491) (lf 1035945568885194763) (lf 2214846491) (lf 2214846491)) (node (lf 125357547602052) (lf 8265123229802647207990) (lf 125357547602052) (lf 125357547602052)) (node (lf 130307766132901) (lf 6493929530858903093260) (lf 130307766132901) (lf 130307766132901)) (node (lf 3506491) (lf 1044957172628963398) (lf 3506491) (lf 3506491)))) (node (node (node (lf 2483200005) (lf 3424633) (lf 2483200005) (lf 2483200005)) (node (lf 1417261) (lf 1026926278626541632) (lf 1417261) (lf 1417261)) (node (lf 14430134419) (lf 981901273039798344) (lf 14430134419) (lf 14430134419)) (node (lf 1974385) (lf 7305658333195195957270) (lf 1974385) (lf 1974385))) (node (node (lf 1302667) (lf 123154362794024) (lf 1302667) (lf 1302667)) (node (lf 864788446912544912) (lf 119852807815208) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 66526426882121) (lf 9150621008329054142554) (lf 66526426882121) (lf 66526426882121)) (node (lf 141303956185305) (lf 130854635290656) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 10256777031044682629126) (lf 131948912001035) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 4362575917) (lf 8043744281021662281772) (lf 4362575917) (lf 4362575917)) (node (lf 123710025162911) (lf 7969741112153366380552) (lf 123710025162911) (lf 123710025162911)) (node (lf 3162391) (lf 909831590145245232) (lf 3162391) (lf 3162391))) (node (node (lf 1297089473536073758) (lf 1117015860944044039) (lf 1297089473536073758) (lf 1297089473536073758)) (node (lf 1035945575395639430) (lf 1080969471201902650) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 128108608643239) (lf 891789696731185164) (lf 128108608643239) (lf 128108608643239)) (lf 3424585))) (node (node (node (lf 581639) (lf 3408255) (lf 581639) (lf 581639)) (node (lf 95119232770189) (lf 1080980469271363668) (lf 95119232770189) (lf 95119232770189)) (node (lf 121510599237829) (lf 1026943867054456904) (lf 121510599237829) (lf 121510599237829)) (node (lf 974965) (lf 1071961174986047510) (lf 974965) (lf 974965))) (node (node (lf 139273) (lf 954857684640038923) (lf 139273) (lf 139273)) (node (lf 12013838485) (lf 1117010363385823272) (lf 12013838485) (lf 12013838485)) (node (lf 16711950553) (lf 101166210785318) (lf 16711950553) (lf 16711950553)) (node (lf 1941725) (lf 7305658340891777351716) (lf 1941725) (lf 1941725))) (node (node (lf 14564139159) (lf 1116998268757737483) (lf 14564139159) (lf 14564139159)) (node (lf 106115624272048) (lf 9150620983040286703660) (lf 106115624272048) (lf 106115624272048)) (node (lf 53332555800609) (lf 909831587460890632) (lf 53332555800609) (lf 53332555800609)) (node (lf 3178789) (lf 891820490707484740) (lf 3178789) (lf 3178789))) (node (node (lf 11476983971) (lf 100066027552808) (lf 11476983971) (lf 11476983971)) (node (lf 12175256455500754599946) (lf 1035945568885194810) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 9076843046387410583718) (lf 882806691430170636) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3490133)))) (node (node (node (node (lf 548875) (lf 3514795) (lf 548875) (lf 548875)) (node (lf 30239321546787) (lf 1035922482765021228) (lf 30239321546787) (lf 30239321546787)) (node (lf 7449731147) (lf 1035933474257174592) (lf 7449731147) (lf 7449731147)) (node (lf 130857723248810) (lf 7305586274501646270484) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 1400971) (lf 10470088776) (lf 1400971) (lf 1400971)) (node (lf 12819243183) (lf 1117024659453182064) (lf 12819243183) (lf 12819243183)) (node (lf 103367511432038939215151126) (lf 8486511196778003169364) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2023543) (lf 7305703371390492999706) (lf 2023543) (lf 2023543))) (node (node (lf 12013723795) (lf 981884783653765174) (lf 12013723795) (lf 12013723795)) (node (lf 105015642841255) (lf 8855256905078282829868) (lf 105015642841255) (lf 105015642841255)) (node (lf 999919527894007962) (lf 7969660047360073564168) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3318163) (lf 104465954029606) (lf 3318163) (lf 3318163))) (node (node (lf 981871590655615114) (lf 1008922873824018516) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 55531042021443) (lf 1035927976699035702) (lf 55531042021443) (lf 55531042021443)) (node (lf 15504007331) (lf 6493920523659648335884) (lf 15504007331) (lf 15504007331)) (node (lf 3457325) (lf 999917877283504216) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1335443) (lf 3375473) (lf 1335443) (lf 1335443)) (node (lf 26940786663433) (lf 117658213859386) (lf 26940786663433) (lf 26940786663433)) (node (lf 12396716473472877395984) (lf 8412697187890150195264) (lf 12396716473472877395984) (lf 12396716473472877395984)) (node (lf 15906676909) (lf 972881983049498644) (lf 15906676909) (lf 15906676909))) (node (node (lf 90119) (lf 126454307315814) (lf 90119) (lf 90119)) (node (lf 62126769446953) (lf 123151745237032) (lf 62126769446953) (lf 62126769446953)) (node (lf 9076798002144061571270) (lf 9150611998930776129622) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16577650871) (lf 891809487940616224) (lf 16577650871) (lf 16577650871))) (node (node (lf 14295474325) (lf 116553870163979) (lf 14295474325) (lf 14295474325)) (node (lf 16711622839) (lf 954857684640268332) (lf 16711622839) (lf 16711622839)) (node (lf 53332690034775) (lf 882780298318970888) (lf 53332690034775) (lf 53332690034775)) (node (lf 3260685) (lf 828759099868315690) (lf 3260685) (lf 3260685))) (node (node (lf 6375596059) (lf 1117010363385823243) (lf 6375596059) (lf 6375596059)) (node (lf 1630279) (lf 9150566945342316298294) (lf 1630279) (lf 1630279)) (node (lf 1062977070778040484) (lf 7453160222693544607756) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3408193))) (node (node (node (lf 11074084997) (lf 3539321) (lf 11074084997) (lf 11074084997)) (node (lf 24741897609229) (lf 116558702215240) (lf 24741897609229) (lf 24741897609229)) (node (lf 1744981) (lf 1080980466318344264) (lf 1744981) (lf 1744981)) (node (lf 132507192107185) (lf 7305703369191469744150) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1433735) (lf 131950455947304) (lf 1433735) (lf 1433735)) (node (lf 1080969475564880016) (lf 131948912115752) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 66526963769417) (lf 9150621011627589025888) (lf 66526963769417) (lf 66526963769417)) (node (lf 1153058410315186392) (lf 127556502716448) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 12282159251) (lf 105557948628999) (lf 12282159251) (lf 12282159251)) (node (lf 105565935550638) (lf 8855401020266358947884) (lf 105565935550638) (lf 105565935550638)) (node (lf 8265145767599913156766) (lf 7231916385199915925512) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3293463) (lf 7453376415266868084784) (lf 3293463) (lf 3293463))) (node (node (lf 1335331) (lf 1035953267681312868) (lf 1335331) (lf 1335331)) (node (lf 48933166964805) (lf 119852807815226) (lf 48933166964805) (lf 48933166964805)) (node (lf 135805324288199) (lf 828753600296828940) (lf 135805324288199) (lf 135805324288199)) (lf 3391821))) (node (node (node (lf 1630343) (lf 3539327) (lf 1630343) (lf 1630343)) (node (lf 130304007577741) (lf 1026938373254447190) (lf 130304007577741) (lf 130304007577741)) (node (lf 990910679573217428) (lf 1035953265466703944) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 974931) (lf 8781532967083465801750) (lf 974931) (lf 974931))) (node (node (lf 9731940489) (lf 981879286095626284) (lf 9731940489) (lf 9731940489)) (node (lf 101167016476820) (lf 1080983764853276712) (lf 101167016476820) (lf 101167016476820)) (node (lf 12765570287955625001034) (lf 111063426048074) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 25636552798) (lf 7305703376888051138596) (lf 25636552798) (lf 25636552798))) (node (node (lf 14564139145) (lf 117656804573256) (lf 14564139145) (lf 14564139145)) (node (lf 140750441873584) (lf 981884780365168694) (lf 140750441873584) (lf 140750441873584)) (node (lf 141302345490649) (lf 1071961174046523400) (lf 141302345490649) (lf 141302345490649)) (node (lf 3211559) (lf 972886383511928902) (lf 3211559) (lf 3211559))) (node (node (lf 15235113123) (lf 116558702215208) (lf 15235113123) (lf 15235113123)) (node (lf 614469) (lf 1035947767908483130) (lf 614469) (lf 614469)) (node (lf 136904835916005) (lf 127555697999884) (lf 136904835916005) (lf 136904835916005)) (lf 3490135)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457381) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 56628540153895) (lf 864791194482769974) (lf 56628540153895) (lf 56628540153895)) (node (lf 13893198023) (lf 8043735284817523802176) (lf 13893198023) (lf 13893198023)) (node (lf 1941613) (lf 7305649324896429572116) (lf 1941613) (lf 1941613))) (node (node (lf 86321394720901) (lf 116558702665812) (lf 86321394720901) (lf 86321394720901)) (node (lf 16040452267) (lf 1008900880973791272) (lf 16040452267) (lf 16040452267)) (node (lf 119311441748119) (lf 9150621005030519259220) (lf 119311441748119) (lf 119311441748119)) (node (lf 8121147447) (lf 909831588668850202) (lf 8121147447) (lf 8121147447))) (node (node (lf 7748434236364146507923) (lf 1026920777309929479) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135802505322663) (lf 1008900880973905964) (lf 135802505322663) (lf 135802505322663)) (node (lf 761947) (lf 6051207670890045292552) (lf 761947) (lf 761947)) (node (lf 3514795) (lf 972878685722574886) (lf 3514795) (lf 3514795))) (node (node (lf 121506572230797) (lf 1080980467862077524) (lf 121506572230797) (lf 121506572230797)) (node (lf 46734143692805) (lf 8265096208204882935862) (lf 46734143692805) (lf 46734143692805)) (node (lf 13134604257418382426180) (lf 7305577262904345001996) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3359031) (lf 7969885260326791331908) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1089541) (lf 3482023) (lf 1089541) (lf 1089541)) (node (lf 1333091880732491784) (lf 126454307012666) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 6107619411) (lf 8412724209487914467392) (lf 6107619411) (lf 6107619411)) (node (lf 7584210991) (lf 7969876226739257507860) (lf 7584210991) (lf 7584210991))) (node (node (lf 647199) (lf 136349911933048) (lf 647199) (lf 647199)) (node (lf 91882494649641645491159056) (lf 954868679756480552) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 9076798002144061472918) (lf 8412724223781565628506) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 206716307161204) (lf 108863999754272) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 10537312389) (lf 119856096297018) (lf 10537312389) (lf 10537312389)) (node (lf 16711688377) (lf 1026915279751938092) (lf 16711688377) (lf 16711688377)) (node (lf 6510338079) (lf 828752500516749320) (lf 6510338079) (lf 6510338079)) (node (lf 3244303) (lf 909831589742592042) (lf 3244303) (lf 3244303))) (node (node (lf 14966579355) (lf 1080983764853276683) (lf 14966579355) (lf 14966579355)) (node (lf 98530627489893313900199942) (lf 9150593966940080570422) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1892455) (lf 828747003226963980) (lf 1892455) (lf 1892455)) (lf 3547567))) (node (node (node (lf 13221601413) (lf 3391869) (lf 13221601413) (lf 13221601413)) (node (lf 90671650296583557193433100) (lf 125354795368520) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 51132995510293) (lf 1026938369496236104) (lf 51132995510293) (lf 51132995510293)) (node (lf 132507057856689) (lf 972878684648833046) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1695919) (lf 136348770959400) (lf 1695919) (lf 1695919)) (node (lf 3691405347) (lf 1008922871206674472) (lf 3691405347) (lf 3691405347)) (node (lf 136903762043093) (lf 9150666050922397696102) (lf 136903762043093) (lf 136903762043093)) (node (lf 1153058409375531192) (lf 127556636950560) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 14429905047) (lf 954868679756480523) (lf 14429905047) (lf 14429905047)) (node (lf 105015575691422) (lf 8855419034664868462636) (lf 105015575691422) (lf 105015575691422)) (node (lf 1004422578034032798) (lf 882806691161735176) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3244315) (lf 8781541988576371720240) (lf 3244315) (lf 3244315))) (node (node (lf 2886000675) (lf 1117018061242564708) (lf 2886000675) (lf 2886000675)) (node (lf 48933166964745) (lf 131948912115770) (lf 48933166964745) (lf 48933166964745)) (node (lf 131407143526567) (lf 7231889365801174908940) (lf 131407143526567) (lf 131407143526567)) (lf 3244369))) (node (node (node (lf 9740205138888510980100) (lf 9060286475) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1062946280693907596) (lf 1008926173768187994) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1761367) (lf 1117019159478976584) (lf 1761367) (lf 1761367)) (node (lf 679987) (lf 1044953870872805398) (lf 679987) (lf 679987))) (node (node (lf 1204243) (lf 1035922479140667403) (lf 1204243) (lf 1204243)) (node (lf 30239992635415) (lf 1080987063388209192) (lf 30239992635415) (lf 30239992635415)) (node (lf 12765570287405265141786) (lf 6272523563778688778248) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 17249018049) (lf 999900283352629284) (lf 17249018049) (lf 17249018049))) (node (node (lf 972878684649324680) (lf 123154362794056) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 13356277955) (lf 1116992771199549494) (lf 13356277955) (lf 13356277955)) (node (lf 140752589668568) (lf 8781532959386884407304) (lf 140752589668568) (lf 140752589668568)) (node (lf 3326247) (lf 999917876880851032) (lf 3326247) (lf 3326247))) (node (node (lf 10773096719422698307588) (lf 125354795368488) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 761869) (lf 1035951066443415610) (lf 761869) (lf 761869)) (node (lf 1117024664621465828) (lf 972881982512627724) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3342681)))) (node (node (node (node (lf 1335429) (lf 3424615) (lf 1335429) (lf 1335429)) (node (lf 127005875298467) (lf 981884784794615862) (lf 127005875298467) (lf 127005875298467)) (node (lf 16040714439) (lf 8855392024062220468288) (lf 16040714439) (lf 16040714439)) (node (lf 893029) (lf 7305703368091958116372) (lf 893029) (lf 893029))) (node (node (lf 702640716170477700) (lf 119857237549146) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1450033) (lf 100060390408232) (lf 1450033) (lf 1450033)) (node (lf 119311441649815) (lf 8486484176279750525014) (lf 119311441649815) (lf 119311441649815)) (node (lf 7986798679) (lf 8781650062872800903194) (lf 7986798679) (lf 7986798679))) (node (node (lf 151738241949714) (lf 1080963973643681803) (lf 151738241949714) (lf 151738241949714)) (node (lf 9076653869361651925142) (lf 864785691287486508) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101305051) (lf 7231799291609604079624) (lf 15101305051) (lf 15101305051)) (node (lf 3211529) (lf 972881984257458214) (lf 3211529) (lf 3211529))) (node (node (lf 120956816408716) (lf 1008923973335646294) (lf 120956816408716) (lf 120956816408716)) (node (lf 125908377182403) (lf 8043744286519220420662) (lf 125908377182403) (lf 125908377182403)) (node (lf 128108474425541) (lf 1044916486805815308) (lf 128108474425541) (lf 128108474425541)) (node (lf 3359035) (lf 1044953873959813188) (lf 3359035) (lf 3359035)))) (node (node (node (lf 4630585349) (lf 3506547) (lf 4630585349) (lf 4630585349)) (node (lf 11745468587) (lf 954868684588482624) (lf 11745468587) (lf 11745468587)) (node (lf 14295916739) (lf 9150611986836148224064) (lf 14295916739) (lf 14295916739)) (node (lf 16175194287) (lf 1044953870738587668) (lf 16175194287) (lf 16175194287))) (node (node (lf 1187975) (lf 9328607272) (lf 1187975) (lf 1187975)) (node (lf 106114751766673) (lf 1080969471201902632) (lf 106114751766673) (lf 106114751766673)) (node (lf 48934106603593) (lf 8486529214475047567450) (lf 48934106603593) (lf 48934106603593)) (node (lf 141303956299993) (lf 111063425695776) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 1237015) (lf 125351036928011) (lf 1237015) (lf 1237015)) (node (lf 11584825526706189451290) (lf 8265096202707324796972) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 6376054863) (lf 828753600028393480) (lf 6376054863) (lf 6376054863)) (node (lf 3178773) (lf 891813893100847152) (lf 3178773) (lf 3178773))) (node (node (lf 999903581552459926) (lf 1035951068658057312) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 127008023044291) (lf 105557948629050) (lf 127008023044291) (lf 127008023044291)) (node (lf 13208400238163494748198) (lf 8191048000041778364428) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3227975))) (node (node (node (lf 1105927) (lf 3506557) (lf 1105927) (lf 1105927)) (node (lf 90673421238057828838834188) (lf 981901277469032532) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 102762974726246480931749908) (lf 1008926169741606984) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1085498367919587504) (lf 891817189890899990) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 2214731789) (lf 94567328596012) (lf 2214731789) (lf 2214731789)) (node (lf 12282388643) (lf 981902372551442472) (lf 12282388643) (lf 12282388643)) (node (lf 16711885015) (lf 765696606900404250) (lf 16711885015) (lf 16711885015)) (node (lf 761917) (lf 127558247759904) (lf 761917) (lf 761917))) (node (node (lf 12416376981) (lf 1008911878707740736) (lf 12416376981) (lf 12416376981)) (node (lf 1441187618913386528) (lf 8855446056262632734764) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 53332690051105) (lf 999900281473581064) (lf 53332690051105) (lf 53332690051105)) (node (lf 3211553) (lf 118760007991384) (lf 3211553) (lf 3211553))) (node (node (lf 11208532131) (lf 1117019159478976523) (lf 11208532131) (lf 11208532131)) (node (lf 5973286921) (lf 1035944469373550650) (lf 5973286921) (lf 5973286921)) (node (lf 135805189808295) (lf 855780695619272716) (lf 135805189808295) (lf 135805189808295)) (lf 3375445))) (node (node (node (lf 79174032212100) (lf 10469310475) (lf 79174032212100) (lf 79174032212100)) (node (lf 3288719403) (lf 1117012564825276506) (lf 3288719403) (lf 3288719403)) (node (lf 65426915254343) (lf 8412679184486756958292) (lf 65426915254343) (lf 65426915254343)) (node (lf 2023603) (lf 855775199000576026) (lf 2023603) (lf 2023603))) (node (node (lf 5570207763) (lf 100064886734902) (lf 5570207763) (lf 5570207763)) (node (lf 1396180759362289686) (lf 1117018059967332392) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 121510733373595) (lf 5534689829625983565832) (lf 121510733373595) (lf 121510733373595)) (node (lf 1157561459784024256) (lf 127556100849700) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 50031738740763) (lf 126452897726536) (lf 50031738740763) (lf 50031738740763)) (node (lf 13624729795) (lf 8265006136212335362102) (lf 13624729795) (lf 13624729795)) (node (lf 6778806307) (lf 1044953869933281288) (lf 6778806307) (lf 6778806307)) (node (lf 3162411) (lf 130857454469230) (lf 3162411) (lf 3162411))) (node (node (lf 125905692565667) (lf 94568469446700) (lf 125905692565667) (lf 125905692565667)) (node (lf 12249124504285399777292) (lf 1117018059967332410) (lf 12249124504285399777292) (lf 12249124504285399777292)) (node (lf 136355549880548) (lf 7453376395475658784780) (lf 136355549880548) (lf 136355549880548)) (lf 3490139))))))
set_option maxRecDepth 524288 in
private def p34419 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x72a890c68906a1447e047828b01b1447603080bb0e66214438e8079000a41aa88dc2c301b144662d4911780ba0e9a847c061222d1d1e83e87468f7f02ec84781468e6f02ec399873710a2210438e87bf222f01dc00383b6a22b01b414680d8a22742c40e5510380c2440a888c559085d443e43386eaa21b0314167510b85ea0d5a883c40300c20dd4883510980c2441e1ea83b8a20b02ec39b90af00f1440e00380768e7b1cf405d510180c2051a87fc0c1018e027a7f5c5651fd543f685787d6a1f71ccc05d506ba0d6086a87cc13b08e520ee42c883b0cf143de030822d007a01d2833d06700f51c8603080770e4221043b081c4a12b0ca418f507b8aca10ba3bac061212a202c3ba82190022001483d509580c21c943a79094a1eb091c16350f38e961d5a83fc017017641fc382478790161e1a3e2c7ab0f8943c61b08653059d1cd639a80ba9fd702ec2178feb0e6543be148865aa1db00ec03080e300ee43ae3a0811aa1d303c416350e7a162070a842c1df2109417e036905ea1cb0a3c1a950e3a18e4386119877b1095431e34490c6a1bf0d0c1ad50dd8362415419d90db90ce1e8642c87a0a1b31d2c3b0478590521e1286bc29906a5425e04580f104d6425a86ac8470f61434e0f982f0a1a30a3411050cf8d6e4336370884510b2215a3bdc8370ef5432e0af836a8e2f1c5c3f3505f851a417a864c361069d431e34886b6a18b0cc417550c390ce1fee42c87faa0b30abc1ad479fa1721e7c4329058908f2124423473b8e7602ea860c7ef101e21b23f0c8590fc142fe09682ec8e370d6c38d879ea17b1a6c29986eea17706d41ab50b985aa0cea431c86510c641523a0c74110a61c7a85bc4210aa51c4607787108f0308ec05d907f0f011dfe428877ea16b17fc2f150b383ae16ec10e477190821dc2858c761215f210439050a580ca08bc85250ad80c602ec847814ca15703b405d50a990ca1e7a853c0d506ad429601d80748e57214c3954fdb8cf21b847ed8838a1471bbc850c6e11fb6218a84fcfc1102141be2cc867920de204284bc05501391dbe043806503ae425c11d876f211b214c3c0476d80ca425a388c08b00960272387c7c501761c4439e47038eda1dd4381870f0e3a1f0c846509d8e6e02ea846d08d00f1426e42087bea1331dd440587c2a12f075c10d509580ea000c0a25093809e3fb2848d08f01751c3638680ba8e9721043a5508f8e96210439b470d8e1a1ce23cac70f0f29423600383b8a11721443a3452f80c614ba844c063007a038c843c07520cf02ec833871ca10b0a64036830904411d3641487588e1b1c343a68144a0ef41dc3b65083835a0512840c8510ed91d5642987548f7721443dd507f90a61cd283ec7030e171d740e2418f811a063a383c0c1058d14be08080bb0e661cd439b87030e0e1c2c3ae87550e9607140c1852f028d1dce3a688290ee541ee0a2807520f31d1c83bc8510e3941d608d90738ebe41c64298740a0df219441c506d8e1e1dd2835c77501761c3c39d4193811a04340c942b3856641a605d879320cf214439950658182418e0618356a0c301b414c905f83be088241ac06d0532077c11147158e2a20d27e1c6910dda3f0c35a4fc5811a064a1a8c6911f890d3e1a880d3069d1e7606a83528e331c643ce505d89ae1b4a82dc1e903d61a1a38bc717109941663d6835ca0af055c19050558d221bba815d02b0f3d1c4e42387130f620d6a829c69f07661232828c2d905d9413e354832b0da540a63799028a09b079401a471b8e361eb2825c2af16c541260f080550415411e21d84d72071411634e86eea0871eb43cbc8650f2d410619a82eca07f04bc0ce503d8876136481dc529207304bc237503781ae0d5281ac331026a0bb2819c6a709be1bdc818c3330da520f641e86788fc721243f1502f82261a1a816c7ff101e1e9a3fcc8650ff140ae4328842a05317c436750278e261e6c17f50258fbe1fa643287e8a0470b1415e80d88c9b19343745021852a091280fc69d05f9407634684bf0866116280dc01d00620e927f2c37f1fc9406637a86d6a02f03040628552a02b0f4c6be501380de0f1435583c2a0231f04807c8290e994036037841720170f14804c5c50b9e1a1a803c0cb01a200d2802c61920071a2c2ce90018dc22054424885a83cb078c0f2868689631aac258806f082e0f127ffc06f082e0f0a7fec6a70a993fee32d866505223fe621080d89fef042c2264ff58cf61a042594ff38d4a1b527f8c37b06fa0b9c343480390a2200a7f7c06901e601fa7f6c06900fd3fae42887d49fd304840fe80349fcf0a443224fe58122105c1f644b7896e19f4258455180de0ddc1e2454d8aa203542a64fe3888a111c3428fdf05d53f86370835b10ae21643d74fdf8412080401a4fdd89de1b843fc8fdb90ca21527ecc1e704893f5e34486b70b323f56422881390b2204a7e9c2591fa31b843c7883710b93f3e342867d036606d418f4fcd8d0a04dc1764fcb8a2613c27e4c10b022a06727e3c6890d2217ac3188fc58d6e1bb47e1c8431f8321944314fbf8dea0cbc7dec4e70da53eee08a818c8d731a2434b86b89f7310fc22080349f6f0b547cac34306713c867ca8f8b0b763c827dac1e7052608a27d9cfb3170e133c5d04fb3898a131c5c54fb18556187412c4faf842e08ca35ac6890d69) (ReplayFast.packedGroup 6 0x12e28fcc6af063d47de21d8470a3eb10ec23751f385b20bba8f8c6af02ae0c7a8f7c12d115947b629685089287211c35b48f7928623da8f5c6f90dd147a62c2860ca3cf1bf41b544f38a6213ca8f2c84d0d69478e3f1845aa3c31a4435a91df908647767e086eea3b70a541a951d9908a1ad28ebc6fb0dd147562c485870069446e21e850685770aec88d51bd8a2a46f286ad0d506b9250e1a28942a3a704ec17851d18c4a1ba28e7c2ab04b947363c787a4a397021404485110a3e14944da91bd13294726213898089eb1ffc27a51c782da06728e2c5850b5d470e86686b4a3831bf437451bf85aa0d028dec43509e942ee14a90baa3770ddc1e151638386458c04a51b980ae027a8dbc3b9224a01e28dac2831bbd35be6b78d4ca367010403180df012a21048458728a363162c3064d6f850635ba8d7c527034546b601f83d10772381689280769bff38142dd8dfe8a93152422185068aef06cc086818a8ae315dc3728570a35702548b181c4a353044c0c551a781e646960288feca3470ca40ad51a18886147c2a18506a33f056c24d817aa33b082c16d82eca2ab0ddc2549154a2b7189c8ad519b837a155289cc593227117562ea85db0d0d46662758556a32f14a4374519587060e043435193a02a0e921b2c3650dd1464621a84eea31f03041a6517181e245c283bc1d121ee41dc10c518d85b20baa8c5c2cb23131bec1b55187880e203a8c2c06b037203628c1c6590dd1410e821835aa303014c050517f86c20d328bec5850b5944fe14281d7010e019484e8771227d45ee025809ea2f30a1c84e517180aa45c28bbc053013d45d616382cf0c5a09e28b9c26d0c261a0c176517184d602827fcc1bd1ff145be322916d8b16184a8b5c373076d45a631e80d8a2cf1eac3bb5165820a056a8b1c72b0ebd458680a83a8a1cf00e4873515f8a3a1b828aec42122893fe614e8ff8a2b7161430951598b16179a8abc6250c25455620e83c28ee7051c3b9821ca2a7030c0608352a2a342a442a514f864e0d5a8a6c3770749452e01983a6a2930f7c03d50d98ac611f40e290d9028d0536243814c8e17203c385514788aa04728a2c29d0c8941d683a81c4a287051c8798182a2830ddc1e5513f84320bd41a6513d894a2182894c41f0aa144261b983b8a20318a413a50fb853a0d4a876d0010b3543762d483a8a1671fbc33c50998202069c396872f0e961d8c0a281c305ea0d641a65089a15e01ea841c5a906ee0e9a83dc377075141ae37087b506b940561be837b0d0d403602a82710141402e0d7880e9fd301d483c908286470a741aa431b863619fc1914fb1a1320ee2297c1af0a5d2196032906a90c301bc805470f88161c3a42fc1ad21b91c0e033870290bb06a484444b1896212ca42cc37f2019215e0988fe890a7101c83d485180ce42ca424c0fb21d921060d4912880ff01bc03f483d8352440241bc40522111dbe142876e905b0f7c80a407980c201e203ac06100e901de030807680f7018403d459b8d16166a0c0c0850301086603282188477021c11d4183810a060a1dcc067077102560418094876f019c1db43bd80ce0ef21ddc067077506160428184843b019410e421b80ca086a0a6c0630299051e03181468293018c0a4414b80c6052a0a2c06302891176346845c88c31a34230445f8d1a117a22dc68d08b508f6043823c87cf02241f346b78d121ada35dc6890d751166346845890570d1c7d8459d8d1616722cbc68b0b2d166634585989053212441e481f9092207a3f6c8490fd91f1e42487c68f3721243cd477990921de240ac8491029208e42c88568f9f21643e7478d90b21e3200bc841002d1fce42087f28e8721043a1480f90a243ea380c8510e011f2e42888228f6f21443e547b58f6e1ed23d4c7b70f511e463db87908efb1edc3be47ff901e1ffa3f7c80f0fdd1f9e40787e68fa7203c3e947c9901e1f22410c8371041205e41b88168e132194384481d90ca20723d5c7ab105920363d5880c8fef1eac3fb47dd8f561f72405c80b10551dae405876a901320a440447f590521fd23b1c8290ec51c1642987048f73214c3dc476990a61da2370c8610dc1216e42f86e090af215c370485590aa1b8241fc85d0dc120e642d86e08cf320fc33c4709907219e200bc709002d1c1638280168e031c0400b50e781c6018487350838202018c84150d180da4342823c529208d4176353905ca043023c81043ed81220fb2052c08b0149028604580a0844301b4110422980da08a2112c06d0449088e0368222844f01b41134245811e09127ecc08f1fb10f1603783c482b701ac0ad409f8116027a04ec08b0139028e04580a29f7702347dd418d811a06320c5c08d031506460468190878f01bc1e343c980de0f221e1c06f078540a635290289fff0dfc7ff513b809e3fba7dac06d1f69439e8738074a273164401a51378dfe1ba2852c03b01ca43ac852478f906e1e3a89ac0e5214944ce35386cea263012c0778fec879701bc1e5512f8aa61554896c4430a191e1631482768eb31e143ac512b8dca0da2855c533168d41f60ae82ec8ea721443a9473381d20224855856b20fa1cca894c0f90289449e2b581c48e73077c10540bb8e7202ea192c163064942ae20190aa804b009400f807e8e8b20a43a251258f761c72387c06101121c3c8835123a1b2)) (q (ReplayFast.packedGroup 6 0x4a46048808f22b5243e048808f0c42456c4544909a516243c484491581960324048808f0dc61bec954490f912e14642658697068a1a2495949098ab20d14344808b011a4a4444392bd122a242428c885b0fce067c0cd85230232243a960c6130c2a189432252bb8c621bb2957c63b0cb923ce41188e9908a1aea46dc8db257623a44418697251a23cc26585190d6a21143f092aea577022c04692bb0a52220a95dd2bb11054a6e94d86e0a55f022c046819f0336148c08c92af11dd4a7e045808f0c5e4a7a953c08b011e0b0495352bf8dce09da95ec08b011a14a495dc13b03414ae634b86b6a56f0244047862122b6250295ac52509aa47d248dc6970d26246a959c6232385377e12782491bbd44b606580c70122023489685550a1537366e6824b1dd94ac634490cea55f10d422d490f88b610d448752ad81220234290843d0a194aae2f986ce8b87170c34352a9a2de1842953c62d04ed4a9641f88170b2d4a8e13b92a1819202f4167529f840a09e294ec69705aa0bfc94b86b6a143428437650cb8dca432a94cc6972531409e8138868a5371ea485c529985fe1ad494bc719109d4a5689d836ea5230244047862125214a4e29884f0a25b0244046912ca523456c48c528f8dce067a48ac90909962452946c08b011a149c0cf528b81160234944c12d03351c5e38b845aa50f1a9c3695285905221a2941c0c9017a0b2a8f1d1e3107123de47b8458a5031a248e1527f8526079c111527d851a49ca93dc057014149e656c8393158549de3368673091949d60f681ef0d0d49ce0ef8222a4e30dec21d83a4a4df16ec1dd526d82021efa935c089081a203a0fbc22d03a207da934c13105e53e767ce85610ad63b327cecf9d0aca3b2a933c0f104ca0282932c1b50315498e34c86eca4c3107c1e4525f8516098c92ec1e10489496e6f780411c4d496630c8a6e90c7218c42152578b3a3f5435b5255868e0d72181c06b060540e629384d5087640e2929c399072225ea928c3f107de3652927c689219b1ae41a390cca49b0d1c1558fe0a497192c38a884aa49338141db5247a18613c2922c3ed0c291fde26987f70e4d0c0e03784b685f70bec3388302a4870f541dd47898f561e22920c28f058d48fe1478354a28f01248a3523d811e0a5406c523b853208823a0c3dd08aa1d0403b523981f204046c247418e82047291bc1131f8943ce382871e8f7f018c3df4181835a06048798146a46b017401a52338b1a48c63568686a45f09fc0e98249047548b606b80c5004a088a915c649056d48a60d9810d02b5489e24c9223883a0f228f7c41723dd42460d4909102950d360da829506990b4607880a085930b4406182c8a3bf477c35c46d98cfe1b648205061851e0d5a796c6df146e14cc3ef88af9f821baa3fec4e720311b663fe86a90d4e1a94347867f066a488c09a82eb03e622bc7968343068a28fc50b8a4114020b5421982050db2291a796c34f066a28a450a834713fe07f44f48225042e3c3a539c81714df15f42cc4a37886612f422d4a079f8242f2457c6f70cfe0cd417581f3026a488c3fe81190d521a9c35286df0dba1a3c1b5836f051e0d5c06a81bd115e28dc1a28a0714de29845108a0b08660b5410286d9150129be1a2906f1436281429982c113de41845339145042e18cc7964a0783e628745038205058227c45378a73042e15f431985990b7a2074408506f8dbe22aa51bca2f145a22ac51948af89ce15c2455c433244d1b6636e86d90afa41ba3fec6a90d4a19fc51b8343068a0cd491182eb141e292437b88ab115e0dac1b7828f058209b41ab80d5228a1ff2913c4bd217a116c8e4c7e310d12f7e2738b758a4e15ca51bc6a5146e04d45ef4a378cfe410451b86a717ce10cc3548b750dbe046422d87df1f8247248225225866a0daa8e4c6a717ce14b429c853317de2fdc28f86f50ae928de8e48c010cfe28dc911c335217d47268e48bdf099a2f528e4c4bb0cfa40ec51b49df8dee1ba24edc5250dd1270629291c0936b149423649a78d5217cc4cac6f30da126062218508915b041c0c547fd84c6215c2c8860e8fdb19fc8204431915a10c44ed89b52392277c3f684e713811fb625d91c913be021404485130a6213cc3fe87e30fda139426f89951302269c21a901d0d36481e1e6848c93b7148c8e489df240e276c910c6f323a1487e1a1833ca3df0dfc1e24431a3de10c290ec68d0a3a20fa908c6f30dd10eb6315866487470e8c01083ac886326042189210a437015c8e5c37907491f462f991c4886326042188995239647244ef86f50fa21ba290cc6830b6523de3f3885a8fa3260421889952396022404288f7237a26d428e91c913be1bd4041861707220ffc3e887e3203a269c90bc5430ae5485637a86e891ef10c44ca91cb0d1a14743ff91c913be1bd437486170c5223dc42d51cba392277c3728511084e27048e587fd0fc60e4480e89a70d4e484e19a86d2886310c42929211884e2702218d20f136a11bc21d8431134e1ffc34d853910da1bba907c521087a11ba8e4d1c92417211486351c9a41647244e086f90ff6472c8e8520d8fc2204c2cb867308b1482e90389daa41314741cc83fea40f10a44c04431810a0224218843d087626d44d392058a7213da901c43d08e5480610282f0a3ff0cc417951fd840a16ba8fdc1570d5e) (q (ReplayFast.packedGroup 6 0x2474482899709be25bc35184e512d210cc34689770d9a263c43b806f00da01ac034805f004e006446189110be217cc4bf897b0752085c2be8f131a7e391478883b501ce050433c803f05ae43cc03b4911a5d211744cb891d120a230c26f896f0d4613944b484330d1a25dc3668951131e1b0c06780cd017e01bc036806b059e260c1578f071c92244417b86790bf23cec2bd83230bd527660348d12939f005400291b6935701ac0348d24934726fc7d692e6932f117497480d1019e033419a930106aa137c2aa8f60931f146403580690fce28dc08c817088bb0ccc97484e50dee117436893031ef91f9631585ac88bb4c6408c92e908ba25dc4b484df115625ba22ec7e50be617bc98c811925d2137c4d1845d131e10b44cb445da5d212ec4d5842d08b9268e1ed93148fcb4c6408c89d9204a1f942f884271305264631090ce8fcb4ba426f93190232276481284bb0fca25ec4e789a3263626423f2d31925d2137c08c86f713b2409425d927712d2260c4b7897f0a3241bc219845b1186238c3f2862103ea29ca93bd319023227642139024a0a710cc829506f85820dba812d2e9097625dc4c789bb1386137c1ca85f108bb267c4df843320a6409422e49d9804e006497493190752046425d806913b225dc4c789bb09be0e5430c899f086611743f287df102e1fa42cb927707aa355a4ecc119085a25a44bd84df0d1a146430c896f146e1f8c83788389357270c4ec89ab263714642199053204a28da98cc06900d605c298bc0d1019a155298ac06f00d20f346ac4d0b80de342c1ea83db1c69342e03780691a1a0f3468553138a26428a988c39b0e094c3e1ea83db1ecd24464889309118d4c3601380190b4a0ea2196c6a9065a22a2985c62f0dd14c262f988c3085a233a977c43308b14ba60358069066a05e248ec6a906564ba2488c5ef0be64bbc488842d123a085c4ec51ad86e646b2785c06f00da01a46a28ee79dce08c4785530780de01b403483d307be3512977c5ef25dd4c16115822d1aa524464888217137d4c0e06880cd0d4e15527d6c911137e085c4634fa79e563e9c2dd8faca603033c066806d00d60c6c35488a906a54bfe82292fd86b64bee3da886ea5f314a41d252f784c60b1a97ac5230dd14bce69b822b1a954bc6117822d1dd54bbe482821712fd4bb6317820525d7486417552e980da01ac16c8320a5cf01bc03683b31e514b96037806d25c7160c2f352e180de01a46ac822f1e7d423e39187c107aa423a96fc28110c91c0e381821aa5bb044c084819ca5b7148c0d152d986e60f3c1db52d783a24b56144821aa5a7401c1e252d1883e0f12967c58b0c294b361bc83eca59714047e252c9a0b60882963c06303621cea95bc445251b0e1c34346638a063f9232fc65f0dc6198a945c1951159450e0809142a397181434351c382fa0cea8c0c06b00d205ca8b6c06d044600ac06c50e7908a204c2cb4ddd887627763578686926f187c49b49d1887e0e9a4a4c5270ae925161949050926f0e4c2cb48ab8a3222aa498c6e7033e46040ce47d38fa62062492c5af0b5a01748e549218b0a08fc307491b85ba04a417849198a2614c427748ff8c420d1c0fa82a704c1237e271920e91970244047916c91770cc444588bb1195235e14f864a91a314cc7b048bba54e4a7c45d85f91151232e44592a711964a7c2fb48cb819200ac110888b254e0cc4465892111a223fc4ee48cb91160244045808f11ae237c8ad86290c26232c13b82790c2215ec30c829f03e618c432589250b31237e48d888b11be1adc42288130122022c047915b0c52184c4e882790af618640f9859891bf0324015822111160cc4048808f11fe456c46f86191231237e46f80910116023c8ad8629123209dc13c829f03e6192c92c8925902a20ca46fc091011e18c446f48d7819200ac110833113c2249446b88ff842e3c6a46fc6290c2122fe35288a98dee1b4244bc6f709ca1b4a445c8971152253449b833111fe1a5c35b888b0d12237c95b88451046252446f80c9017a022c04788bf05960aa46ee82511e5d222e498888b127924de19888971152253434488ff11be4adc4a28937127a4ae449888451046022c0478f3504a237ba49bc89711174a3444549318a32144c49892ad126d262679a8def04963d0a4a2c331112e237c47f80c9003600ac11088bf1312085c4a285ed1282082c0fa80c9018e0d5c779498991be0244045801b011e00ac7828dcf1e2a093c771820b0b520fbc78848978662262437e88971f7a22ee06580c90122023c33d86a52581225e4c4928d112e22ea4c4c897115226224e6c5af0d060baa4c4c9cd084e2622867c1f50b394016048808d0a46142a7edc3f107de36aa48ac1a721cd243e35286d091b71a1417648b389b64a1a454c6f71151225e9458897110d227e34a84c12385225e46d928b112e4ab444f890f0d2e0d143448517219d229642286b6912f236c94588a5112d22a619880c9018e0d5c1b548978662245444b890f068a1a2428e8839102a216c3f38091011e456c45483990dd2189445990050b2e07cc484c67305e6046422f48a591b6242494588a50a3e144437382d50d2e0d143448091011e243c44b889f086a184c2bd8fdaa58b0e642cb52c38cf24ace3f38458a55318ac374490991b60cc4484801b00564a4409a820b05e5) (ReplayFast.packedGroup 6 0x1b3484090710cf2113c08e801101fa086494c84e313910bde00b830301c600ec037806d00d60f6c21381c50ec242bc3a1807505ee1fac89a8e471e4a1f2479447eb80de01ac7a68f551c9e1f264c780f9089e0472244c2f9084e005c1ef83db09120c0c071803b0f9203e40d490748f9301bc0358027003239a47388e730d9a4be4688448d8a463f12244c303023201ac034817102e612ec43880170606038c01d805f07b612242ac84e309ba139c2468893113222dc0d5840708661a540e286b50ec21d7442190af0e96203c3f4807509222104109806f00da3c947948d070d9a3442362c331058d123625d84e309ba139c4498899116e10cc34a848d0fde4792244c42711410be6181811926310bde469806f1e1608561168eee83b306a40e2401780d201bc0358d210606005c69881a901f2051c3a5876101d6109c0e24017860601a4037806b1a4211dc00b8d7908fa0f646bd8d71023203440668d050cf1012601380190a4a0e9200bc4bb00d201bc10a80bf004e006427184e70092005c29383a5013e35c41fa8cfc80930c0c034806f042a34c4075806b1a4206a42ac805f038a1d843a5884105ea35cc6b2401780d201bc10a8d310aea14b433c8d7106060124034806f01d601ac69081a9042a156407c806d1a8a336402f81c50ec21d0c3a5811d108210cc1c682f705f212343f587ef107621340ec86bb10fa005a10ac06900de35640358d211c2e35e469880270032386c2b282150d9a1b14272832f1aae0ea497289a2842b01a4037830300d6348470b8d311c361594203848901d606a407c806d1a8a27243e4838b1aae085421489c2842b21e402f8393137617b44df8fad118e0bd410a870c9c3701bc034847701a203342aa8d7a8f931ad43e483e09c2f11f426184c705ae27226bec6510dd134be03780691a5e0f346984d5780de01a46a7cd7d1a870f346ba4d0d879a33ea1a8c3cd1a9d0c0e686835100de01a41818d591a3f0f346ab4d0b80d601a41e68d1e86070d44181816d1a1534561e68d429a1b0f6c1ea8351060601bc7b3816d1c6934062c185ac99ff1504406875086a30c0c0138019074a11a4686835100d601a427184d907aa33fc68a8d009c1f1c543da864b0dba0d6a688ca371a1f0d948c190f29a1b343c1a8806f1c7234342b28e129a1b01bc0348d0d1c7638ac203806b1c1e01b470d80270032384c1d38d110b5221e470b822d10b938ae036806f1c360a041448e1f1c5638f41b0865321e538e6687816d0605348e31992629a1f009c00c83a5060611a498c4d07804e006423383a490f71a1433f84b886070d44296806f1a46343c2b8830310f63c041ef8ed30aca341a181c52d0ae20c0a6b9c0cf019a1bf41aa4d3381ca08bc140880f0f7e1c7400180749a1f01bc68783d507be38e2687c06f00d2343c6864d2380de49b41ea83df1edd0c0e1ea83d30a5a0c0c03580691a66348c68ac565090e267a43dc52d060601bc03580691a6235e42b58d2108fa267a1a8c35107aa21ea4ecc1d710c921ee4ec90dd1a2a0d4443d83df00de0f6c93b8f968edb0a143b64d53845a41da469c29f045e3c2a467c2391f6d21ee37e86f910f60f5403790f307be3d4243dc3d51e0208bc37a92de86a3345486e89d900de01a4936887b1af23c041ec8d7105d234ec93b86fd0df21bd48798d51045601a403790f31aa2336446788d30c920d4243dd26d00d20f4c1e684051ae643e41748d3d0af201b40348d4703a201ac69180cf019a017c37e86f90dea43cc6998d53035203ac140822b1ad20d5417a82190ee2427443e887b0c923f0a96fc8d310c7218c8635277a1f215e2936c06f00d235641e98d5ca36f18b4374510b84564b7a87cc027003211ac1d250f3819e02fc1674d1593b243748798d1500d20f340b684e30cf2355a68ad0f31a2a2762879d0dd13b201bc0b684e30cf24c3a878c3d51d6d43764ec8427025a2282848c5eb1e4f18c47e148af8d6a22bc4214d1580de01a40b68d589a0f0ba46838d149e0301bc03693071e4d34561ef8f009a270f7c7d149d9884e01bc0368069004e00644ec8e1b1a1a342c71d8d13074e16a46838e169a272764688c06f00d234341ef8e391a06342a4ecc3d513b1341e11688c69a0b483c2ab4d03804e006427183a493b301a4689842700d22764682887908ee01ac67f8d07019e033402f8d03080a3404075909122163422682c06b00d213740b94d0380d201b468180cf017e0a241408d151a1243c46824d0f87a6343a4ecc0691a2201ac0b990dd0ada15bc2718d0b13b24c3437450dd80d24c5c68850cf8f82426c807909d0016051a812c5830b5d3496340867b09691f263e4884c94e717fc2fe85830b6528de06780bf0cae17fc31782ca8bd315f42cb45e58bd219ec2f249979b0e06a46c1498f804e006486e497b8d221baa4afc5030aa5247626c83a4922314a487c4877835a49b233cc02700320e9222ec5210dd10b5e974845d132e1b3416b867909ca033c05f806f00da01a4013801910ee3564789930f075217cc98482cf25c121de06780bf00da01a4013801907aa0f3469f8d57075217cc98485a9059e4bca33cc6cd00de01a4013801909ca137c4cf88770be217cc33c4877918e257c06780bf00de01a44e182cf055e352c1ea8f3e8cf326fc1d483b3076b4c3c6ac42d7a5d2)))) (q (q (ReplayFast.packedGroup 6 0x4d66029809ca6af0a9c87153558a2e146c65e53538d5a163c34353518a7214c4655534d8d0219f49a6534f8a36145c616534d843e17aa9a5c53919493f567ea86b4a69318ac2c185ed0b594d1e3558686a68b146c542508fa11e159c2ad934386ba4bec822508f8d723f44421855f211d2a0628d8a80948b146c5225341854e3f82389c7130d6d4cfe4d5865ea56718844114819a5662062996d32d0dd54cf630f839911ed4cee40a87b0a67310d447b533787324832384c4330e114c7698e8818a66b007c86850ef8afa1a4c7eb50e7a1de19923f7c7ef0fce1a6c873533389962952873c4330a66439a998c6ad064144ce26f9132a5571a9c37992aa91ef1a3447b532f8be21b423e9c4cd0d710ffe1ff87d30b354cb6318865aa6571a4c35b532980aa0292946c38525194c9e26084cb19494c9606b80c5058e4c5a991c3a50b65298628e851b14c14c8602a809ea63f0a7c13a531d8fce1182474d20d11d14c6e2c185ed0b5d4c5e20d8660a62b0e64977530d9f120f347c15309802225da800d0010b314c1e14e8660a6071a942f553018d5617aa979c0911f7211b42378379024e00d2974c69b0a72428a973c0d506a94b96008898492a300444a852e1852a4b7e0da8352a5ab186447952cba1b61bba93bc17d033d49be34e86eca4db05f40d0522b8d5612ba903d02d237948163f38818a3d30e1c1bc85aca3cb07bc0f085ae90e321c443451df8996133463551ab8d0219ec257519f8c663f0a8c0c1b3021a06328bdc5ef0b06442a680c5ef1a01458e34c86330dd544d692c864b045616f2885c6a50bc131ee298853318f5311626284cf188943e621a8918a1cf481c22c50dd888e1a1a86cc539194d429629c8862a11f3f0482245758df215d283bc9cf02f141d61ca901ca0e30f0c2f54fd9819e00d27e8d0d50d713eb602e827a9f2f18643704f558992132c52e4f2d8992132c6394f258d224ac2447c011111d3c2e26484bd180d3c0626484cb097a3172777c699042e263a773d0b91daf436c3764ed38d3a477a75bc0df23553a9e0dd919e9d4306ac86c426f81d209ba6efc0e7211d37366ef8dcc9ce703b49154e718d363cb2387c0e70e1d124634a849083ef00f40fb4e69882649ba0c0c1010301391e02080949c8710dc90244f38a2613ca429c0eb10a5214614388509aaf07a46ab4d0580ba34124afc1b712bd0ec60db83b092431bec83748978c52248219bc337112d0c8e0de83228fa318ac3e84e3b81e601fa71cc62723d134360db8d0c918f171c46348b38dea22ca715c12d1289386e1498fd88e0716ec3814e1788420a5c06c4d7b883a12648dd4d7983be088212ecfd104b935de3c6825c9ae707d43108a6e9ae30a3411347378e6e000400792489aaf0c1c1124d4983be0892698c6190b2d34be2c286270b5d34a634283209a4303e401d883d20f201da4e7d16502f51c0e4e787029a3710840de85529a3328b41a18a3e9a2f0d0c5204491898210cc2484d158a4a11ba689c6af0d5a0f1a00bc3d5002d20b6689882d1afd344e1ea8d129a231abc25483209a1f0e6464b4d0d822a4b2a685c0ef22f5341613185a91a0707841054cfd887a142267dc58f006922be34888ae99b3172c9684a37822a14147e249c9861642ea10acee7045e08524afc41912bd270e37989bf866a1b424d5c2c70c5a0b3a4d1c527133f1be48db498f8c661bb4434879b103e0bf433a85bc918f19ec340905b051a088a3f5c61f0b2d0be6349857d21ce1ada02fc61f1fad00662dd92d480231fac00883d500d2017c035899f05f200444c78d071356109c3668d111a3626ac034806b00da34640138019074e16a468b822b118d267e008805f1a06263e1ea8d0a91a7145445bc43508b121d60e8910a90831c4c35d405f80be1fac0138019074a0e9c27184d9002201bc03684270852267c4e183b3137e17b431d85e48763140c0c64351897213a2181c1a901d21efa02fc011116e01a4469835105f20c0c420898f050234bc0748d2f066206a407c805f10ea0ec40e1484180d222dc469801106a234bc1ac898f050203a40d48303079a109c6b181c5035203e4034805f0ec20ec43a58087010a21046a48d2905ea0d321d8c7610eba1d2c40783b1028d234e45b87eb05f2004418180691a5e355c0d486cd146e268c46990f314e6091c1ac826b1a1a01044ddc0df22c5268e0088069116e0c0c17c8d570ca6268c209898f1a5e06a407c8019137603ac4e48087010635249338cfa93930a2406780cd00d2017c38682f522fe358a4ddc3cd0021268e1e68d76931f01b40348d1491a7033c05f82ca916f0f5400848a1889a1a1a44cc6f50af1224e296886290fb0d7443cc7b110e3211c86347eb860604648c047c983621226243814685ef483c1d2426f84a6025200bc3db1f31004600b830300de01b40088eb71d4e0bdc75784890cf209bc1358ed71d4208b405f8019013e343c2938427118d19e605f801901411226037803b1b8e0374244872d012a091c33c46c5889e0e9233cc0cf017e1b12244c06f1b8e03740358e4301f201b4753803b215e1d0c87b811d1d42113c76b898f07b63b2217bc3030022005c037806b1c8603e403690a51d4d00461818017007601bc036806b09120bdc05a81a91caa391c72783db07be109c89a822f1cd239c4739871d0e3e) (ReplayFast.packedGroup 6 0x4ffc307542585c200d2013c205004d50167a58d6d045e3c8a97cc29b044534ce0328d32a307460c2d752f38a66328a63dcc7b28090cf61a186ef21b60cf2972c39f025e25de48d82f105b600d2013c057004e18ac2c28e390c1e225c0df921b06f209044bb891b200d47ae118822b1a7d25de90d809900ae022c966897723d547f609d82f292ef486c81e801125ca25bc4bb91fb8a66218a8f5c52901b24bcc0c38469033935f697c86e8804f18ac2c280270b5e148c6be433f9ac23d0c1178f1a804f0cfc0139165840a1f42013c629067e161401385290dd219448fe41278a523ee401a812708dd009e3148585004e47f20dfc52723d5009e19f863d0c764ffc11f85850c52194432986e9037e009c68350578a5a21c2013c527011e08e431880990136099c89881990b664c8c1c5802701b20bc416c817302aa130ca1241bf8c520cfc32981bf1a0f081413d4cc78de2498c6638531199d32063579056837f18a419f86510dd2149c25d863d0c764ffc11f808f047218c42c280990136099c0cb85b326460e2c2a88d0706f603640df852d190238ac8b241bf89d205540df91fb069d50968b288b6a84704b417954098d0a0c728fdd1fb09d13b5e1a18ed706794dde9bb8b9c9e033c046098c21099230ea780cf01099a132c60551659f86491c43387a122ca2e747db8be0a48f49bc3768699177545963d087e111a62fcc7db8bae916f320489088b6867f4ffc120823f0b0a18a410285b30b5e0cfc2f78645018a108420f82cf04f6026c8b2901b0a52110409386e90d8e11ba8b2d13101aa401c1bd839f2812066437486c90d7a1b1c257924722ca05e2a04c33505e5501663e853919054a4e78392f11a950cfe31482050b0a16bc2d99293067d1cde0338736a5bb1ac434352938bfa406c2e4852908824b74343524780b6491c1d2433f825a0cfa246c523030e143219fd3ff040a023c12086290b0a16cc2d785fd091a0cfc2e4809b0b961734a118035248f0b6480a48b7986a14c461d448d847e18a413d82cf0182068c246819a867f081431485850b5e4ffc047823f0b6617f42e485cd0b96190430482390c62026404d913107160bc4179868505a60cfc37f86e90a22148c2948197074a009c06c88b70a5a153423b8c8110e2491c34e926f10ce21a43d087fb0f363edc17f8be117e62fec0c09292a48f2e4c2138bb6990321c45b6d409187522de1a781bf027e05540b388b70d3a409c93748b789863b047e38bb6867f149c374819d02fa0cfc2b781b702e601ac06c433fa82e15c425d84e309ba501419f8fc727b90cfe19f8fc324de320443387a10fc23edc4698bf2867f2db41a1833f1f8e1e8c6408baf0fc622da5b6cb6d248e2dbaa02d121280a310aa11cfc725c950862939214a83f04240858686a7c31a449f0541d8a52068aa0dcfc503355066372819ca82f148c2835415865e0c729ffc5850c524ffc8fe5413a422148c1f6541185aa503e10b901ea81b085c791540b855e4bfa9ffc629040a09d432993fea813109c609540795f2085c66754058852304aa01c44b0a11500630d9280a7ff09e413a809927fb0a4416753fb8c364fe628e8fe0a7ef186c958497b840a16ca438c87112f54fd631485272381320664593c519014fce60284c718294fc67e0926ea7df1aac2f153eda45205ca9f5d2290339238e00888e2a7d31a64659518f8186463a9f3c377078d4f9628b8c88a7c704b40ce53e18d361a745d252478d3614e421b92470dd54f7e0628556a7bb145c28e8c8aa7b7147464653d98a5211ba9a0c34726814f5e9d28c36a7ab131463f53d38df6408c1b753d18d561a1c67dc58d19f54f3e9a98034a79b00cc10550c1a182123a996c7e126594e461a393908e131c2440853cb8f1a1eba9e4c4452465430e28c85312526430c82253c785561c4a38bc7170d75206e40d877d1f5d202605d88090a814f1634d84370a72491c37753c3854e2b5a997c6f30d520cac99753c180b21ce2650c5310a663282855c53121554efe09784e508dd0976155825ca77b085c2de53bb8832153a9dcc03308994ede1cc88d3240a16729dac1190976116a9d9c29b25914ec60628554a75f04b417853ad854e3eba9d5c4451fbd4ea61578b1ea65b219c99653a785560aa455d53a5866242fa9d1c2a90c954e862228686a73f0cac828539d826e0824178532d8d3614cc996539b8856109c6275399855e2a529cbc05703414e5619786d4a7270aac3255391854e4bfa9c7c6e306dd4e361c8901ca71705f40ce538990861ada9c3c29b04414e162c185b0a70718ac98d537f8a3a4dfa99cc39126714e0600f803307494dfe28d8517190548c62c19230a6fb146c6245293886a4a4a9bdc6970d262e6a9bcc2a904b1263e34e898ea6ef2edc2648b92a6e7146428a8cbc9e033c0460c5371854e0d6a780c4cf180932ae5cb84cd1715311621988f6898732ac7808c4509853b6e76d85651f5532ae9b9937119554dd62898c8aa6e731f464984c718914dc626084cd18a932ae63684bf1955130e64084c318a14dbe14580f105954db6062854ea6d715842b58ec29d833b042b28f8ea6d3068c0778172a6cf035c06282caa6cb1a5434b8ba0823b047483981c4a6c717bc36a53618c56484297ed2fd0dd94d7e92590c6a6bb179c2f1935b883e0f0a1afc7af06bd)) (q (ReplayFast.packedGroup 6 0x45ce13191728a5f021429750cf80c6433a7d8c5bb1f620062a4fc1a9229d52761ed803f00ed49266ef83d5201e20f40098003249121de0428876a937013c82652b38d164acaa4cc68b1045525e15f82b901b140fe0be903ea92b145c41c44db89b61b3a9c6c51d2719524e09a948ca923016c1d2548f83e61672a46c4e31a29435686a86b6a91714c482254898c1e386c2f55439a84a50e2a3fc67d0cfe045aa31c0ef0141506e2c3839f0b59460e29191829fb303247ec54038eaa1c7a949c69125254df62968572a6ef18ac2c29462a64706f41a95183a82e14342a481b701b132ae28e937c916f32ac9bb4027804e18ac45b820504f64c8c8c152e587424b92991c5290c5622dc102802704f6500c329947f0b3e38e429192cd26460354a0d5487887a11047e25485a3b606d40cf54838b1207fc2d752f3a6a24bcc65e51838c5616148c154538b12514aa40c445071151fe315947d8b0a16ca9d0c6af274135f61048d7ca8f7077c640547985b248caa3bc63f263619829f9d3f3098213346034f358a862602127cef91bde093c79a54759fda05caa39c12f11bd51c6124835aa8df0e7c21f8472a8db18ec307546b8ce21bba86ec6ab21b9500ea0185870b5d519e28e851b1925514e3159452a8cb18ac2d9805b26455176048945ca8c716bc4928cec916f22dc0139457825a068a991c62b28ae4c8aa30c52d1301515605e80c9058d500e2d785b50d064e741d253ef817e033c16345e58bca4fbc7ff53e98312500a99cc0d728cd4c6e14582910c1d4a262c2862b263618ec92ad25f0c1d331e4928e3898630a2c1224b6da5f649524eec217186122dea2a946328c2149c29485230dca009c315858528ca4abc67683ed070a19843048b6d09863c044ee834f0b0a22dc4af928896db18c41f185270a52148c7e18b6d26724fa41a38cc710ce21bc3fd87b526e22b7487c8af0a8ab14a40139454a8d33cec6f282531de54abe31585ed255d518ea3085230a52518a383c0d30e0d518ea319468a8370074095941aa8d3161431585b30b5e194c71c860f06f20a2c1f69467818a0b1aa30c6fb0c56518437454658c5618f498b8e38a8c3148c37d802728c1518e92f862b0b0a33b43078653124951869d2812d06620b740cd836b28bf06d47e2545d86f200d2a2dc631224151661989422a87b50f45e884cd17b550f6265943ca8af0de42d954558a4618ac2c294550b660de480d932307da04dca2b5455a8aa38e2a2bc0d5283551563158585286a514e00f80332645514606b8244a88f2b5c10b8c8ea883051c005880ea29f03e40a34679853a0d5a013c0272882081402a86fb011619e405080c30182031407893d3229e0db2a20c027288206648ff54418c56475a126c38507d9009e045862b004e0934294813b08e611d43408685087a10fc22085b305da3f7c8e380cd1f894ffe2c293fea6732d841a39338995732ac267944aa7574eac4ee5339a6fe31b46498cbd0c464ce2a1bc34728814eaea1c93aaa7d3109c59e53df868e4dc2126c62b037e093295bc0c127bd4a4e34d93e88217113408582eca48f055c64091f923470a6411150f1832a05ea4bdc41d07890936126897b004e18ac2c285b30b5a015405080c30b0a148c31582010dd20914328860e9f0b121c43b4e99897612dc261424d849a25ec013862b0b0a16cc02a8e9919d93b0e1a1835c9d33028406283ec99db1614a23424d804e18ac2c385ad049a148c374865119d938c61a190b893bb0b644ee4d6b868a42e2676c3eb1c71093612684c3088a3c04019897b004218ac01385872692028406180c1018a454c1228553116f130c25d860f22b618c48f784af0d1e4484376942b10de4dac1a387b526e22be2126c03312f6008431580270b0e16cc2d68031269244c405080c3018203140789153048a3f142a9860f22b618c432886e9033209342748f5f234613a40b9424d916e4dfc12692b70d1e1bb4890886710de1f843da8ced25260d1c9b88add15a20e44a1b4ced9f0a35ac7618e991c620f6c424424d85c60b647b091212526491c1a3886719da3ccc79d824d104534ae8788d2a92f725ec3418205275d513e968865e92f718ac013897aa89b061c28448ab958622ac564544b970a2e2c2658b92a8932b442138af89afb3f7ca168d7ca88f08048f551e58d5a509434351c5a85a1a1a6bec12505d9009e01382471afa47142d1820123ca486c8f551e580ae022c294839f027649ec0ce80bf018a03c401a865f03120fb48f251c58c564712a22c03b00ed409e34e90272089510e0d487bea5e30ddca1651eb8c5650d471c4d37a3d634dc9788ee2a8830a9c12b543f854e08caa1ec4cf179550ee19081110d0d50de57888d315b9009e02b802705a250daa1cc6af21b950de013808b0c5635f432f86650dca50dc90d8379083649ec30292cd017e16bc09d8fdf031206728f2c62b0b0a184c8f29434a86f35f431580270cbe015c04588e3286608042d194358c2618fc12254338b5e1a0c2c3858905e250c60928034a85f2cd42658b2e9afb009c02b808b0b5235f490d927b017e4b92a16c2db05ba00d2479c68911e5509616f9424a8572cf45b084c9168950a60dd8178a84f110ca0b4d7d8b3e009c3158e390c26194431f8d7ca5272d842988b589afb091401980571af947ae8f59292a7ff) (q (ReplayFast.packedGroup 6 0x196c3188665053e14b47fe94df09f2184c92f8d2f1a86346417881191e16302c7388c069e170d0c5154d43a21e1f846558d431e161bae37590e72ae621ba785cc051e163e82873cb6b25fe2efa16bc625255a0b5a4b4d0df15550b5e31282d722fa0124379865b0c7618c429684df0a9a11744b44d4398ce187ca4c4969897618943798cab1a8625a27d0cc07181a4c546024d438d321bac6a1886692d331344b4839918dd350e6a194df14ad350e7d08d4329be293a6a1c4331a853e86a6f8a509a871f841cc845892e70d1c501496fa392234a16bc6250de6196c31e90e70cca139c27284df0aaa03040de82d7244a0e8c69792f722b525a66348c59189a1464219932d08b1012637986250cca350c8d380490c4a1bcc32d863d0cca18ec913896924a6350c4b783d51ada3fe40de82c5231e3e8435489730da14ab62b692109a871bcc312865b0c76489c4b492ad07aa350a956c6f30c4a199432d863b244e25a4929816f079a3db2929c82d01e63fb402883cd07a63e7a913d2272446129c36749698c4a1bcc32d863d12d220b427384df0aaa06f47c64fa189c2135c2aa497387461614aa186e90ada42da4b7c01b005a4a4495683a892d31894379866501e625a48d28f9892d30f647d1816f1ee10b5e30289250745034627c950880930044312896f05ae136c06880cd242a012428f852522fa155c4b492531f4125be16b84db261200444b7853912e54c2616b86250a3e484216bd30905ae55dc3538427296555de16b852d261201bc0358011296614c425c844312e555d621d9346aae71ed486f51f3865247caab8c091011e455aab7c4330982116a815c6b920563eda4edc6f913b51e16045808f0f0955b628f86e8aad718a446552cf8122023c96755698cfe1a0c2f0524d8c3a4932956c0cb018e4ab427084d70a9d559e06480c706a526563548994aacb155428f850ca583032c0648091011e4b02ab1c02d00360e9aab0c4690751557e221850eaabb19fc175555b8c5a484281bd55b0dfe15543549036aab71a9c37f55598a3628caaabc279013f03c404f5555a4fe231c307514588364512aa9d2a71115554607c81b1028d495e30c9256a24b4494a60554f8e3a01d2aa6c57d2549552e073949ca1ab1a5c86a5549a26205ca739c0ed1ce5551e31495458b16183a9dec6a12779550e2d685af05c601741008687202a112c01a5541a9ca35c432e49a78656269a98fc3431f6e0d6c11c931eaa7f0d0c7f0553d87c646c2a9dc22103d20baaa9cc4991ffd54de14c92c8aa6b13e43745533a83e00d28ecd20d23b154c634385eb20b654c28a5c01f229554c614c830f0441029602980a4aa5f0b6c175552d859254ae31782052049549631785aea87350e401a52978d2e549494b90c6aa530e4428e861f11d1549e221824caa4b085ca5740e580c2039413f80baa18310cc34d90bd0a6612f4860411d81f206a408e54638096518aa91d2b50a4a1354a90c05b08d9547e16a8338a8db162ca36551d8a5211caa8dc63b2361502633e94089d17021c0428e8aaa33077c18a923a8e07104c381471b8e363eda5b6cb6d24dd45668ac8644aa2f36546c58d97082607441b983cf1f615456174836eaa2700f403b55118eaa060aa87c101028d543608081828487190c121860ea4eb49d412251c18c524702a85c4190a064b32a84c4192599541e0f385cd044539fe1be83a69cf749d48104d279cfe349c87b8e7aaa0b171c3435503807201daa80c61d0c322cdaa7fc57b0c251a5634b8695170d53f6088815aa0d3149483454fb803a53ea834c4e30af139ce14190691ce553ee01883a6a24706a48918144a9f3074410d54f78c5250829b5ca550a62294a893c0eb224d3b069b58ec0950728844fa8217150553d62c185ef0b5d53ce0f38293044153c620b837f079553be39c832785b20c9c02c82eca9db0fdc1304e0f8c66348c157886b1c1e21baa75c291221a3f9aa5ec627297953a63718274a9cf18b413a54e58536089aa71c15702f1136e37a84daa9c350b401a812105d9265619589948e2f10cc2608716a8f70ca416c947b248d4a1694286eea9bf148c90854dd88320fb2a6dc6850cfe12caa6cc13b241d20162a081830eaa2012a6bc58b0bc54c5e98b863d0c1953561f58506a4b3111c25a509f9a46427c92c54d3864e4142a68c3272319533e02e945ca48f0ca492354ab898252ac35d54cd8c2e1832a65c195031944160309104a993416c11254c78ba61542a01c03b01f6038c0c1940300ed53160d8847d229d4b6620892d8a987101424092d8a983102c1ba83b6a97f03ec0d3818283df09140f7860c8e8300ec3a0414d83620532a5ec5850c1d33f62908cfca977085c2e054b981ca01e28e1d06d0439123e16a91c2887303e421c848ea96f040c07c845aa96b15f402f50b181c6070c8588076a96714cc4b754b1890e4922a57c2d505f952b631686fb05821972a55c8450fc24bbaa54c4bb1f85529e3198d23226b15f430c886710d221ac409881f0e2a44d29afc2a90c3a4d7aa52c6930d6e210ca51cfc11a45528615790dea44b1bdc912426f808209ba6efc4051bbd39ce1418e7289b71a9c26d546d8c4a51b29dfc529277d252637e894897bf1bd45ef4e4781be391a79ac51f1e694fa629193e8a90718bca414fbf8d523efa386c0630e19) (ReplayFast.packedGroup 6 0xa2484e911d215e08b4a4e80771b12365401b9082abab03ac6c355d38b6e07a46cb80d52ba30f148f795cf86ee535e9288d9883d307a4a6b55cd879a45aa0f4c1e9090e56fa0f4cd87080a03ac9248cf32232361c0d281e92b971d2c3b0912683d307a46c955c78822571c6cb55c982de366aae3c415081a36846cc837f19b141e683c807aab8b0a146c7925f1b191c6e1a1871aab6f0214ae145358b1618242f144898c123662184c0e91b0d07a60d281b9036a06f46c1923909123672012c0250a6a07a2012c309004956d62e98222804b360c0128d8686134324184402599e6009401e95b51b11009601280e32b6e3fa4ae1cd85036a364a184c175061207a2012d5c3004945d63a887c5077500960698221018200948ba55c3865236428bac0d322ea089cae0cd9106130c246c95175a2ea535e6c181b91b2545d66cf85cd1b42174c6cb841319e645d4a6b95bf9b3a06f46c9517599e60304069822129e6077c6c482311b1e45d46798d910462363cadec3611b25535e6cb84871b4216dc0d282f502961d443e295b9077a01cc00780130e1a0a1ca6b8d92ab7740440a555b9890e0eeaadbc2f503d3034c0f48220ab6b034c4a28d78ab670bd4110554f901e0014aa755b18ba6367aad7cd83090e367410f8299037a0d5aacfd0c919e521761438da104fe363cacf885cab5b06e40ad54d7a9ae3632ac5d4f31b191dce146927d044e562c6c4400d801600343b955ab853256a63ed8d8aab4f424c67954f988123682149c6ab096a0efc149511190c2367a149c0cf0192162c8e240e78b6e366c13e805100ba33cc6c480e707be544c38e9081222236341498d8b045a53e2888cd890b6e08e48888d8b051a363c139824904622a4a888c1d3050a08b410d4d538806101420384091b32365c6ce8da106fe12a49ad485d81e633cc6c380db018621746c591111aa6088a888c0db01e633cc6c3885d1b16030c8888d972b4e088a888cd8701e633cc0d4808700c2036c06280c107aa4924243951308ee367438e8727101e1f741438d931b42457432391110aa9569e01980c507894ab617a8359231d354e2018405080e36646cb8d9d255a53c242ec087050a08b46a9885d05ea101c2048d911b2636746d095a586c20c8aabdc477090e55eaad1c1ab1b0d567e2e68d9e9fd7101c7f55565837a1824ab28556a05f343403781bd083a48f406d8295205e363c079925f19e63624acf8d8b1aa6568617a917f1b21567ea79927f0d5a0c3c2ec8686a05f34340de959f1b323ffc28184a71f8a182c817559fab3e366c6bd9250ab3f018c399559da1263622acdc04f1b1208ac6c7932d1b2203cc6c3816f1b3e008466c8da10512360c075959b081236647ff841723de11dc35588771b0a198ca9384b2a8831f5c3ea874b2881566e8d29250ab33174c91683c4ab2f006c05e8fecab2b194c6cf559380d203cc06c558f80e2563aac8c1671b21563e0bd958d8616364aac5c22d2b1336441868d8aa46b405491a55819b220c346c15181ab0a03ac1ba806708060224ac58d8f2a0e56243e687d7213a06ac0d481a71b2636746c18d852302443cac05181880619246d083e709d646048d78d1aab17469c9285589ab1206a49968d82ab13541c0338089080603ac40787d506ea426c1dc85b7219203ac6cd910f24a2191c32491a51b42561e06180c50c89541e13e827f05020a0c6c68d8b2a0e3682ac1c281080a019c0768421083636746cc80891b0e06ac84e909b2b0656161e99118ab075304243847b1b0656060b28d9aaaff363c11880ed0506192493f82b50492363200ac015085d55f61b08d90aaf7056c6c141e983be07a41785579818a3fb2abbc0e700f1272614c8d928a6b0c346c8401587aa104c41b9107077627246cc8535002a367299ad3351fd91e26143823b0f1218e2aa1c28b058e1a1413182f0a9af53cca59c3091b21276604389d8a89b0bd48b3cd8d069a36123edc2890b76104c07686491c0a33cc6c8816f1b36361c88787db101618e288ccd9b219305bc6c84e0581da0a24117870387aa1c0a413c477028d005620290c9104e426c1dc8371002a0dcc7028d94a1930a0c32484050c713ec66c281a71b0d38166cf82830c921014a8485031b0a44640d68d891b26360c7028d8b0b7608ac31c91670435381607683150cf236424e4c3731b2a003c1b88d9f05061924076840500ce1cf439d87ab0f0e18e42db85bb1b1644646c4922f24fe363233ccd87034a069c0d58d851b3a364c91484a3095619e4a9b8d8a8cf348a425489c91b1a365c0b18cf302ce366c1eb84771c0a19e46d04e059f6239a40038e049f63104c2dd81d71f620ee411787c31b1e41b442882f52192364a996c1631b21170e2e485c2a62b02640d15309893a125434352ad8942129c82d525381c6070a913c523289947261fa83ef1b31443e202856b07a610ba87ec02107890eae02e83aaa1cf039c1ef842f21fa01da7d0d27f24fa09e2738c6a51a8718eca6b46eb8f7e433c36cc013076d1b5e77c8f1b045a358227dcd7129e651b216bc1b709f6063a12fc62304bd012631286f305ae1b3c02486e908ba14947fe40498de60b5c36b83330de61894332865b05ae1b3c354868f009218c414f852d1a86508436c86eb1479350e37986250dd20b5c36786a70d521a3c33d867f0092))))) (q (q (q (ReplayFast.packedGroup 6 0x9414a8d8f1b0e06a49248cf32b2610646cc80890f7d0a560a48d97061a56a203fc1491b2e01fc6d08d93051e56ac6c74023abaa00646c18023043306a46c34023861a362c0a48d971b26008c147829d1b1e1f6c6d0402388ee008c00c8d83061a362c14a8d9105ea364c0a48d970902366c03180ab004a4274857887505660864117844685670c346c581111b0a00646c18063015600bc4ec88651b1a0744810834d1b12497c12383590566363a43ac217076601ecacf429588ee0a5400c8d83015603dc3868023822a36740888d85004600a401280891b32106428192b701b10a5608a8d9d0222361401280d7052a02246cc874f8a06155a14ac019052a360a244c419029b140c1f64115805e12246c58d93053256cc2448d8b1b260a6400c8d83036205246cb84870222361408a8113015603dc017814d0ea21f14aea90ad010e02240078d8d1b320ef42db82290c160c5c34344898e9e12246c9474f8292365c3a78da10b7600646c181b1090e02ac07b95d5001a42b2244c4891b1e440c01295a08e9f00646c181b10292365c24380ab01ee57543a744898032360c0d881491b2e121c05580f7061212246d0874f87961efa244c1490fb6365a1e5c087011212246c6411187960442223c16f19e50f2e1e58da10032360c0d680850292365c05580f72baa10146c88f850e1a367417a95a51b2504462238d9305ea04443a744478292365c2028d8f1b260c241e58da10032360c0d680850292365c05580f7004600a48568487090236746cd8ff9219203d2088c11107970c346c581491b2e111c88181491b2e0c346c583cb088f1f6c6c743cb9b22364c88e81491b2e104c00c8d83035a021405580f705ea5754386430d805e364c14c830ba966088214ac0f701561c320a4c0191b0600c40a481b1035a36746c2841d0619052622381491b1508668bf8d8e829302ac18582190b6e0f2c6798d93052a052417a874f804a0d5a14ac28f052a363c6c68309045e2762223d5b104310f2e00c8031003a07a47f680c50786404c22390c909650c2e10c8d9f0b9653e210cc031078a00646c180ab01ee100420e84171b3a36640d880892baa1efc0188477078d05260a4841d1b3a00646c184010362575407b80ab082e3664044870c829300c41e285b7078602acaea83cb1b3a12646cd81e919e60c2c0a483df1b1e1d3c807821920da1c8c6c58077000a0872185c03107860f2c6ce84991b3602ac0a4874f201e41b41ef8723061621d46c543cbabaa00c41e285b70786111c23b80191b0602ac07b81b1080e42b4042800d1b0a362c089958486170c24a4e8d95298e367a10cc02f07960a341854079843201e243ac22f297208660028218829300646c180f708ee05221e5d1030032360c05580f70062008c014802501b2036c6c381a90e1a02146c2830d82260454888430b881236842ee822280330c2c00c81119b4201fe14e8d9280330c2c00c91031b1d006600c8d8b005e043c0888d9f1b220c3411285d12a09006618580c3003a006411787db19e601fc6cb401986123ec418580d7021a361404280310796367420a801919e61f6c6cb88750b6e0f1243ac309018621d4ace40199f6201940868d85010a02ac39d906d2b1a365caa78018ab1b0c2c06b803102a20f0a1e5c40900ca0c247d8830b021a36140428111021e02ac018873b20da364c06b82951b1a075c00c83cb1b2d3ec60868fb0879712a46cf900907950c2e6c9802506ae0c2c6c85353a6a61852ac2c5d90bbe1a1a9a9c629048902ae055827d005e0884ae080aaa2470f54ac28cf28157362c1408d8f004a00a413e80ab1b26008c06c82851b1a00bc81082bf23b502ae6c582851b1a0a046c78d9305123684055827d01ee00942108d9d06ae0d4c17a82e11b0e0d641b086070aca50ec18c91231b054d36ac6867883d707ac0f38033078a105c30a4feb83563faa16fc2df269a4d4aa8bc4130b760ee2a5cc22f297138ee20f80250522564c00d8e3a8e6701940d582810e6548e623b84eb0a814476012917e8eef4464aea8d8b1b2e074400c87770fba361ca8b910f0c92469c6c75103851e364a867c0e300ed1dcead183d52baa104c0338287010e02ec407873d201e1c743e29103219e16ec6c5927d1ae2362417a803d00f21dcc6c184870db20532867c087050e104c03395d50e7a1f14407871d07aa433a881c0672baa1cf43e2880f0e3a0f542db90cfa20620da841c2870475418e86783b683d307a4817c37f2b9d07a64bd81e92b62362a750c02504fa0a0c81741e9883a0f0c2548d83094211dc4bd8d8700d200940f495d51b3e17142e58da1051221dc7508d851b26566c0468fed23ca418a817d5931b1d3a864bd85b7083a0f0c23b84a91b0606a46c995d513b221dc6c6902f1b0907a62048da119b2367a012c02519e63a840608d9102de366c8d283d91b29009675095d503d2365c0128d8b01aa0f7c1ed8d9b1b2a367c2a891bb1af6172c23b849f1b3a36846c195c7051221dcae14ea19d42101cadf4ea1abaa361c6c981b9036a06f46c192391b3a420c7508d9aa107567cadb8d9f03d2365c0128d8b01aa420c6d085cb0aa2365488e82851b1a18248e4511d81aa07a46cb90831b42172c2a88d952baa00946c58065034a4274857949ca1075754ae981e91b2e00946c58065034a) (ReplayFast.packedGroup 6 0x3664117841d1b3a49ac3c9841f1b42192415b835900f2363401291db1b2501e603c806b1b2e008c00a8d8b05020034679822f06120184012808713b242742db90af022236541bb92d1078a368406b8e7306b244fc6c94111807e0f6cabb4079880e36746c9806b1b2e01bc20484031b4236640488ff880d70ebc01180151b160a040068cf3045e0c240128e0500f20f542028da102223634047829701b201ac6c1821910e60a52088c0151b1600346798023045e0a0420283d51c0a36841d7807903ae364c14e82b30432360c8c2808d012236146cc837502221e0c3e6823d02fe0f9a159c0151b16021c202800d19e60f540118281045e0c2414ac06120cd00564e4801481ef17446c840159b3e008c0068cf301ee365c14a85b70b9a36841418649002a0acc1188d891b2242146c942b386120034679876b006e001c01f803d106e36546c487c30b52077c3ca820b048e0ad200ac649080a003467983d506121c7439387bb0fba005214ac0f71b2e008c14f800d19e600949398d89007a08c43b587250f2a55fc11182b322d903de2e982950ba6009420f916c8047363c6cf802301ee362c2e9814c81ef363c011806f004a100407b8409080636846cc82910122036207bcd911b1e367c07b8da106621cca07bcd8f069a03dc6c682852baa003467980610e06075c88183ca8e0703dc6c681d71b22363c1a68d9f016e364c14783610e660b3c1638da10c8e091c3c4440181ee36340eb8285001a33cc6c895d51b1e008c1a6806101ae100420e841f1b3a36841e585d1a69a06c46c143cb810e1cf439d87ab0f0e18e48418647048e0b2a07bc00d19e603dc6c8822d1b12363cade836481ef57546c7802300de0d340128d910796447c07b8401083a105c20f8d891b3a36646d081d101124b5c144906d0ba221921e5cd912baa363c011806f069a367c0068cf300c200946c68087050a1db4836910307960364200841d0e7636742e8d34d258e360a1e5c091119a17142e5861481ef363c011806f1b3e009488f8d05082e535a011c0231b2e367c0068cf3004a17446cc80f71b1a023c88a8d8b07961dcc3298da124a20a243818d05045a362207bc3cb047217446cc8d970046367c01287771b16231c07b86148eef0d340068cf3220e1ef48468d9f03ae1ccc6d08d9321060a3c87a45d18ba20f2c88182ce8ee70094879911e8ba3008c0128091222a362c6cb8d912b7a367c3298da10cae1964374800d19e60a24381822d1b120d946c687731b3a1014aea834d01a246b46ca436585164bda011cd97069a367c0068cf301ae0d94373877707961ccc1678da10c8e355c6c588c71f421f6c2e885ed1c76366420c8d9d0ee63634aa180230d0d38ee0068cf32baa441c84d87d707de36541d184671b36443c6c34d57848e10040068cf305121c0c1168d8904c6363443ac1d70f111c0e0068cf32baa1c0a3edd4f320be09e23bbc3cb26710d9606b8365079626aa1b2c0d71b3e1ba432c82cf06ca36423b5c3d52aed0d366cf83cb0e6636841a68d8b0b76365c2db91ef1b32103c044806f051200346798061004a57543b5828b223e0b1c20e82631b3a3624116803d2b46421a3b5cd9f07961ccc6d0834d1b1616ec6cb85b723de47246ca855101ae26ac30847338ca64ff20fcc22d03a200f4abb81f9088f1dac39243cbaafa364a1a6c5b702990c3682d8222801b00346cf430b9fda48b487e41e985064272006c00d1b4207a46cb902f19b107a60f48d8f2a0e4cb46c18d872baa44640f5c40503520f4c24081eb001e1baa006c1e91b1e541caea8d87265a360c0d48063081219240068d972192366c8878481288107ae1e9830a801b18c40f48d8f2a0e361c9968d83035236440f58d8b061a021c04480851b1a36646c28fff23de11dc2db800d1b260bd485d430d8eee5754204932d1b06018c0f48d8f2a0e361c0d4873d101a18c46c881eb1b1615941868d991ffe48e47f2430d83d2363c6c387332b9107ae2e99599245a355c0f5838307924e8411241e9ab2e0c346d081e91b210c366c380251c760c346cb91811b3107a68d38d9501e6361cacb8fed02de111c0108d9b0ad60f641e58d9703d256642b8834c8797366c1ec8477081257546c3932d1b0606a41d7918106e6418c1e584b6888f469c6ca932d1b0605bc6cd8447090211f46cb877783d23672223cd9b07b2361c2b584092baa4cb46c181a918aa15c40f48d9723020dcc83183cb9b321064750434d9592566c6c5430d88360a44ac9430b835212048314307880a0f3488440799b2e362c03c8d89060e3684702877719e501e614080672baa10040628019004a1f6c6d0841b084236646ce808906ea448cad1873b101e4274836871d21360edcabd82f500f2569a183c281083636642108d9d22460224aea84012b0633cc01e95a322090ace6d0841b1b3210846ce912306ea022403395d50802006401281e71b1a09fcad1909d21360edcabd84872b010a560f595b4829b57046b841499d4e367208ac03d219e361a088c22f0612422207bc29b0b9a45b2055c37719b101fe146830a80470c1c6c84019806205246cb81111b0a006420084110816008c6ce40198032361a011c14d1b31006603f8da10796575401180191b0602ac07b944280ff04546ce807f2baa008c0a48d970032360c05580f70052)) (q (ReplayFast.packedGroup 6 0x21143f0814d028207a4347867f069a0b540a1929910c6121c29c93d70b9e1aac35686a50c5e13a47c48f6f069e0d8c374852306c3320c9c68c5e869b431c42287e1029a0c4e5ed938d17a10c2686388431f8205340a081e90d4a1a3c1ac90450a720adc5fa8beb0bda18bc2919136856f210c7e090450a7e213c3da8797108a1e8416a834321be42e4761814325320a84156852e829b05043558ca5029a308c15b85ed218e2b84654884f055e1ed486f8be2856f1aac0a08ca515c20adca958b48856f1aac0a68c230d1e089e1a393710443250c3d841418d1e0504452414385fe11f4822414183d21a24355868f0f421f8411382b704420b5418484c108661aec94c91e11f8620ec4218143028214e42bf879705fa0a2418986df2ade52ac1cd811b0e7e1dfc3a9823b03060d02189d51f217208ec3ac8182861307a411082d50d560adc3d0867f0cfa0c2464d8523052642e40be8509062614b4813431390be450a184c6890a2a187c411829386860a4a110c6ab03d20adc5f187e104410ade15b8c7b10c50ade3d08bdb05aa148c33f867d274a30641a1833b02fa47b443142b58cfe31ec9d28c1927222b5a159cd6b02fa47b48f042958cfe4e945e142278d5619fc1138c7d0a3a4acc1a38293a74a308a113d0c7109e1ed43f0867f044208669d28c1927be2b5a0f4c6ab0d5a2e84863884510261f840f48bb104322c2c3108227047b19fc33e813b2a3a0bc41c5948e84331ab40f48bb1218e21143f086ab17420864113cb97044313040bf421b8c52551c13a863111ad086635690c7108a1e843558ba10c52465c10c86fb16fe51b411c8b71243e218c0be852d0a7233f45d342198c52465c352814d0dfd07a635686a5004e2ed42148b8a83cf50641b7417f88660e6428e8458829b19fc9d24149824a067208ac203027a0bc203fd37326ea324a03cc107299501d607481e880d71b940d14025836a066a011c0eb230d006602b945c802b191420d8612801b038ca584005801a0bd403a8d8b0046360c002801500f2417c6c4885d2b150036006801501ea01d46c580050046360c00a8d930032363442e8d8903be01fa00ccd9300ea362c03580231b060034679801501b6006401281e701ce36147f4803d1b12098c81040e7a4ca40847e28523262901d66c880e7001a33cc00a80db00ea362487b871f0ed200146c982811b1e0d84164824703ed039e00282891b420a04aca8d8e80eb001414095c480d700140068cf300d6362c1408289050a08b46c78da11b2636346cf8d891b220d843298263059101ae6c98005017201d2002c00d00d600142028d97002a03142048da11b3e172c3298fe6800b364c0028d8b00eb52cc0118d83002a036c061800d19e608841138d9f0ba6361c6cb95af249100160118d83001a33cc0a48359000a1c8c3b18d870352494a002c0e7002a036c0068cf300ea045400080048293364c00a80c3004a0d4a08ac023132d001608a8d8f01ce008c6c1801501b603140068cf300c2203c84e90871a661c743b8800508ee01ec10d83b30b6e0f246cb411581ce364c0118d83002a036c0068cf31b0e06a43ba8d9105ea0d8408a8087010a459a08ac0231b0600546c381a901b603140068cf300c2203c843871d000600fc03d87bf1b2a0f5423b814881cf364c0118d83002a036c062800d19e60184117822d1b1e367c6c48d9106c2361c0d480e7101e427438e909b293a04546ca800700061c343df821708ee20dc0a4d1bb1b2d039e0118d831b0e06a40438085289a039a08ac01501b603140068cf3293a01dc6ca83df07aa16a402e8d9b1b2e41ec26c91ba8223030c11040f783be48d2073c0150046360c06d800d19e6021c0058d8d028a34148078d950e465272011c02302ae01e401180e71b16053435580f681cf00546c380230222365c2548d9d0356101c24f8d9b0ad6003467983df0ae2039c06d806115922e2c4bc8213101d044607387bb002a361c011847701b60034679801907aa101473494c11b4236643048d8d050a1cdc0d58679029103de07387bb002a01e4011847701860034679814d0b6e4b242528d971aa6490a073c0790046039c6c5814d0d5603dc6cd849720b64344073958881ef008c00a800d19e601e40738d8b029a1aac38e80db017e02f400c83df022a52746c48d9520be077c189923481cf1fc438e801500f2361c011847701b6003467980e7045a367c6c48d9102ce366c1ef856b219e527426880371b2a113c68285a91b1a41ec1428d97080a4d3439b40e7802a008c06d800d19e645246cd849f1b2e0f5403d4079801a01ae07a8014804756440068cf300320094ac7815a802b008c184806b1b2e01e400a841d01ee367200ac06b1b2e00346798023002a362c1178d93004a01bc91e8d8d01ce044438e90810eda16dca78914129ad0446073806b1b2e00346798023002a362c117811123763652073c06b1b2e01bc0068cf3004600546c5822f061200946c9923d1b1a05fc2db876d21021c74073849f2292366a073c00d19e6008c00a8d8b045e00940358d9700de364c91e8d8d02fe16dc3b690810e3a04446ca80791b0606b40d88d851b3a0234250849901b2039c149417f80d657446cb407980f236340358d9700de00940bf923d1b2505fe0068cf300c2008c18480151b160a040358d97082e) (q (ReplayFast.packedGroup 6 0x3d92258c443096143363d0848e8963141c22189810aee12c2182c305069d432620a87889f53043cad64e079f520fc470341918322143285dc4d91ffe0f0c06b935b0d0619fc342860d0c5249d430a4133824604cc01a40df834e037a856c61d2725363630f8d8c8fdf12fc3f750a5834e500a844c4112b7107ae07581eaa10f06a40a5508181d6443a072c08701c941ee31293169b131bdc6c44b758dfa2dd2839c4052b9941be132936ea093099c824506d81e64cd2738c04f0e71163e2f88e708487163c121506781ba540a82ec47b25b14136290911aa063189c8be502f8c4a546a810c43b2a45064e0d981929fd31a4ca004fd580d2526a7d8c68d25850b86170943a9f431894a1a4f858c4a504a1ffc61f07fd3cae097941c9e53187c9db4f0386860cea761c62528ed317e1bb838108e5314e629853318bd33fe67f914e8613140c1844ea980b2413206fc0df038906b60d6950e9d4f015c1bc83a69d4706d491e4d298cfa34a23dec67b0d061ef2640c6f719013a86869859c9cff146c1cc84cb23b1086609a82189ce71a2426bc51b0c3e208a236c4d708da4172367c6a709ae1b3a735c62d232d39a635183b30afa085c2df4e3b8a66428a702c6a522f64b8c812829b1af11fbe28c87ee9b431bcc8994d9f804e17ea6cec6a3076652ea6cdc6990c6644d48b14d998d1a478a6cbc69b21be4bec3774d958dfa149c2bc4d93825e05ea6c8c4e32075363e92586b69b1b147499b4d8b8c3a3c926c4c6a52061361e10b8f289b0b1334a9442b38df60aca6c1c61d26f1360619494e1026241426abd18307d203642a5c54b244d354e345868d1895352e35395270d0d34d6309860d052e19123c0c0870f0134ce02d95609a37160c9a34d058be633ca186c31f06420a641864cf38c5616ba652c28f059603048304c9b86564632641c3352846280a640c33318fb0bac33f86d2940f281c3ef4beb8afa14fa236c43b23ea11b402d83a706ee057c25a4bb585b24eaa5d8c12d02f50d7e411856b06bd2e86313947c96ff19d417e4b49a8f65342585d3c123192a5e2bd866d2576183a518c8f30d764784427855f0f6a3b0a4ecc32f1393137c943417f897a05fa4cbd13922ad25e61cc8393189d250e16c86869263147485148cd919a515a46bc4052491233629185271a35193e32a864f0dd1231e2e694e4915f22bc500834313fd22be1a38345145101be03792f08323062c0c881b70a0d22967ed8e6a913f46541e147f3a4f21fcc1c88aca90e704dc0928cfa90cb016c8b047f3873249e2056c4d10fe21fcc3dd8761076e02dc05681c4833f449c839914680a7067c029819c90bf016402a81a08a8b15142b8485d8df20cc4837483b85b251e49e747db8de641723e6d1d5040a07723dfc20512ed1ef68ca83c68f2b08140f4c6e703d2486417847938df247423c3c5eb0c6222ba3bbc6230c3e2d523bac61308364b323b9cfd50b391db66a583db1e791da631689308e7700bc00e820a8e6f17cc31287d100ba45f2392c7251d46159478147258e4a08b475485651e551c9669a85651b011c0e35b82af21c119e637d862d058219922e8c63f22d115fea1682f08a7f0e643f54327864e5342177c2d9065204c41774497840604dc178448385b20ca48f8446b8652463220fc2d906523202200c2d90b064eac9c143cba9a2454a1cdc38b25d90d8e1a18a3086c3327c2998cb88627328465d4309836e4eea15bd2f90c1d0ace1608368852b189471c8e7f0c1903de03680f685270a144ec421989b247d20f4c39f074211ac4bb41dd8c5e16ca0a6c631297905060a081e90d5619fc33e81dd17c614a40a686bb108a1e8409d82ed08de0a4c24791c683bb077433e8141207612ec35d8845102608645fa861f047908663528bd1004e10a45fc41dd828207a433e81dd207612ec35d91e10a721a3c33f93a5185a0adc57441dd8282077410c91e083bb05040ee8219897653620eec1410a5a33f40be867d0a52141c29f81e904320b54344868f0b6e1aec94c8fc3108a210c24186310f4220ec3cb82b306820bf40ee8789041a191c352867b0bfe179210cc2d50cfa053435d8fc323c22114318852d0f4233f40be8360829b12ec81d414183d21aac33f867d0282053418482950a460c4c1b18bdb07960e6c822886f0f6a54ac10c8b3e87370b54347867d0a5a11f428482ff02fa1e643d08d6b07350f2e35d88450f420acc1cdd52b167d0d8e0f4814d09821aec4218fc1208a14b414a85230cfa14240be814d09821aec42787b50cfe1aac0f4814106260c241b1952b162e4e945e193df155d0d8e2608fc30c621aec42287a105aa0d861a0834d847252f2189c523191a2fd499386bb23c2211429687a10a1205f485c834327ad0a560a681410d560a546468cb7264e0ad629c91e0852b0c24a95814d03d20c4c14a8b530a723b4a14ac6ab03d20c4c15a8309029a1474344867b29560e2c2d68617219a227c1a28294862705340f486ab09820ad615a8b3e86130534852830915d219f4291830906c6431c4218797108a1e840f4868f0b6e2abc16a82b305fa1dbc54b8fb706990c2633e867f03d205341b190a506c2148c18490c7108a1e843478313056e0acc9d28b26862721143f0831286c71aac35284c286c3431c42287e106c20532184c309069b431c42187971f82) (ReplayFast.packedGroup 6 0x2e4249814b09763cc4692814500ce0f4c1dd83bd060e39347208dab0c92020c7f58e6d0aae39741878fda860f0f4c18383f52136369c6d287d70ad648621decdb107ea39ba1ddc40507a60bd40f5848120c60eec84d87d70dd60ef476846eb897615642aa8dc907ea3e721ded2191d5a0fd46e1414580d2013c7f680c324e602f40ef81112472052c798913122761ab42e3849301720bd406d83bd1b5a371c7018de11bf6018c0d4856b08120f6490c87d70faa1d2c407800b02890ef61de804f03be04444a2815d02d239521dec04f03be04447f680c324e61ab403480bd2472171c24983bd07ea3b221dec04f2262077c0888fed018649cc3568069017a48e42e3849301720bd406d8751077a38f40b48f72877b44c40278fed01b6077c08882f5017244ec06192730d5a01a405e92390b8e124c3a8814b0ad606a403180830812203c3ea83bd1c6a387c1ec9218877b013c0ef81111fda030c93986ad00d202f491c85c7092605a41fa8f6682970ef40a5816902d63dba0a5c3bd2262052c700816f1bd1052e1de814b0172013c7f680c324e601a405e81df022248e42e386ad05ea036c04187c51c263b6407c84090e1a06c475e86eb1da91f161de814b009e44c40ef81111fda030c93986ad00d202f491c85c7092602e417a80db0ea20fd471a47518352020c07c870d08124b0a1dec04f1fda030c9398069017a077c08892390d5a171c24983bc8dd70c3c7ed8e21256d124e2d4894505d244fa1dec04f03be044489883bd128a05a40b58dec877b077c02781111fda036c06192730172052c2028069017a48e42e386ad05ea020c1fa83bd02d605bc3758e1101f21c340d88ebb1d9a0c3ca9884931fb64ada375c40503521c3407c8e24877b101417a8ecb03521c3407c8e3702d23daa0a5ce4b1e62013c0ef8111128a05a472b40b9809e077c08882f5227644c40a58e9d1c36091c05c86eb077a54640b28f888dd71bac1418e031f4a3b648d9816b1c791bae7a88eaf1bc205ac92140b9a276052c74e804f1fda030c9398069017a077c0888e1b018a030489886eb040a077c25d813f1a4a3a7405c80b52472171c35685b705ea2514174913505b238ac9258fdb0d0e3eec2ab87511f360f646e04751897615c41418e8f1e9e3d347a983d909da314a375c14b009e077c088913b128a05741dece750506393a134cfb92566130a0a5c14b1ce2386ca5e414b80d2013c7f680c324e602f40ef81110b6e2294134814b009e077c088894502d205ac7bd414b817202d417a848102961d443e283bd06e23602134c8a5009e3fb4061927303be044405a85b705ea09a424083d322e909a614188a500d2013c7f680c324e602f40ef811124723ce413482470b8e1ab417a913b226238741878e4b0dd6378a725c04f03be396c0884e1d850646d47558f49236605ac70e48a5a27622941418e4b1ca254640b28f489ca3013c0ef81112276394472dc16b1289392e452828300d2013c7f680c324e602f40ef811124723ce413482470b8e1ab489d84bb1cb6392c842830f0dd605d272dc283016a44ec898951902ba46d47558e1d0ad6010475b48a59cb62294a8c81631ec922960278fed018649cc03480bd03be044491c85c70d5a44c47339085061e54c40ba918725ae0dec4524e5b82ca05bc72d4f39809e3fb4061954724e53cc602781df24a2044274ece9d1eae0a1c7984e9d84fe0a0c79c4dc19b8204048f892c29b833a741fa8dc0a0c706c424395bb21111bae96b860c801f1bac00790629b7b020c0448dbca5af02443438385230d4b0e7cd83f51c053b4676883f51b954aee53f853914e94ace95b8570a4f3104c1dd4d258d5e12d469286851c4149ae15382af16d13e3e345868d19293ac67dc84729c434e84a1c4de39bc63ac48d98e2088fb3e3c243847d1f113e3e7c584811f1d49963569094a4a704cc238509585b24252928c15d1289492e0488daf1b013f6e343844b88963f6a924c52703393f6e22480349b5f0e14a3c48a59fb622941fa8dae828b06a40a25243a366387a8f8d1f102892b8626084cb15c148e635681df0bc216346c0522d86620d9a8bac41322ea052a913cb0315360aac56052198812192421751f1890245d28f6c58521ea34d27fbc4651fed478e28d89f48477075c142823aa3b318a42c982410c1d41e683c8146861756642e980330616030c1114e17811e385a805c085201543f60da91a89feb43f47fa51c9899a132c59a518b8ac23b6a088c1111fd9461e034804d2a65460e3f98f6ca303147452745f58bea3de28bfc67d0cf61424373860ea2fb1474534516d809e46728b4cfff0bd5459e06980c10372462c3835141a282066a8a4c19b0346148ca2f5143a0a20d3a8a0d2db032544fe16c90510d0e11948b0513580ba077c036808f29e60b64828923502524582899c08704fe427229fc51d07324c7429f4e5f88f611f472f51238c3e188c5b2511f8ca652f288ec61b10a924de2be8936a23709040f85119913e17aa88ac6990a621bba821d04328213f2e3d087fb067619dc7e5502da05a13ca888c61f1701443e20d83eca1e720043ff87a910da43ca884c353051e4c1a882c2392a8d440e11c946ca1fb25ec69250f58c8646c2126cfe5049a12d24dac43b136919c642a90a3215219c478150f3a8d63c0a870cf3b0c92)))) (q (q (ReplayFast.packedGroup 6 0x448ea4ecd8022525a765c01129c13b2600894329d770044a2e4d7d802235f25dac0111769049e00881269d5f0044a164ead80224b924bbc01112ed3aae00894249d3b004491e42bb80220aea747c0111ff139fe00890229ceb00447fd48578022215a738c0111fbd39be0088fe281b3004406c4035802200d2736c0111f71399e30f8e010a4e23dc25d857886bf0abc1af497392e628f2731c6210c322cea698c3431479206636f83991b6219b433788191a61398647b866f250139767158a568fd714741cc8da70cda19bc40c87ea9133139c44c4e5ba87a2f6272bc3e3205d39567968c669ca3162ca444e4f8a2a294a726c2390c1d392e82793b5273d39061578aca9c7b07cc64d4e37a736312271ac0ed20fd389601793b89c3f0d141a18b1e9c3b186c30f8c709c274c6c166c0f105993846a9a8e389c0717f44924e0198a20e646394dfb8022112ca6a80349bd3004489c4de389b2483a6f0c2ab1525053611c814c9b9318943304d99802204dca18453f8afa14fa4d5c4331b312616102862f1399260e19891e692ff1bf41b7488f8a5a2dd2008c011111d254610b82fc89df0fbc27740cf819e0bc2494c13b23a61a14a8e49058276474c342846e839b18a430741c785aa084c17e40a9839a02a40e3401186620042471c51f0f25233e2909202918705f47184713880a0eda1aac4eb07d9033e3428472819b0d1ca388fb6817f04ec24940698c521ba2008c88f0652223c0088069066a2612034c0690022260c48286970d6e212c3bd80cd053e004446180bf03e60d947d7946d12fd033600889050d2e254403493ef0d6e213c3da88450f42033c05f89ab019901a6008890500d20044461895111c60a9c1a3806d8d2e1c4a034c0111186260c482869712a21acc31680690d6e211442787a10f6a01b4066d31f125101b60088951040a17eca3688cf125101a606780cd00da01a41aa9404930700444c189510022241446192b9055e213c3da90df125111f623e8e629b8f1a5c9584dc1a0761a148e94db18d6a36b66c688449b5718bca104da78c3e39fa6a3c61f2a99317e0d581c491b704ec46d951c911f4c64096888e91bf1a4ca5a48a58462351a3e2c47d1cc11c3609a88de8bb3016c9cb4467868a284a1c4cfe70c1d0cde30b829685670acc3e2903505ba1a142ec813523fe0cc419b847300ba00d4a37919c866f0cdc159870d026a40d4342867f0d0617648ff86e70a42119c2d6820b00420a5c1f6841b01ae09143074337856640d43428135066247fc1c4833708e50e2602e85a923390cde198813523fe1c3419b9051206a13647d48da506d31b941b74337826a40d434282dd066217648ff8337299e229423943378bb204d4198905123fe40d4342867f066e0da486887c505ba1a0c62f83890bfe17ec32985ea871316a41c48fde86d344ac1b484730df6353e2d485fe98bf1c3409a9035066242ec62f88a58dca0daa159c7c50e1a136481a867f066e0b742ec813523fe0cc41018205006a229462f8da7056617fc6a74da78dca0cc482891ff1f520dbc6d2d13b02e1353e1988f62914b04d48ff8d4f206a1a0c452826d24a9353e4528135066247fc10187c5206a0b7434185d906de1b8c3728eb1299e1832452c135066241448ff90350cfe0cdc3e28205114a34946a48d4f1b4a030406293d322b136966a78135066241448ff90350cfe0cdc3868205114a13648498da51f5205c26d2cd251a9219fc1599159083645cc1b34d4f86620ae414e83669a4b1a0c33f86850bce4eccab448a5924217fa3e2c70d206a19fc19b86830d0a04d41989051005a032444590bb259222ec94f92a70bfe179a386c13523fe40d4342846f06621c323b9c05d23391d461a28a02852f1834309829724e91c36372836f227605ea375c62311e5177e1c98772802f005c6a745dd884e10ac5eb45d985b640d22ebcfff1c71124e2948474877b16240ef85ae801b3df47b884111ee23ae472c800d1ac10eee0268fec861f13742b8430b94ee14e4536430785de3fb2134c4e909863de2127d1c9285508a66618531199905162b58ede82230c2c05c805106ee04447f680c502d205bc1e28145078504461bb805100d20444114824f043e3fb405e814f0069093e1bb81110452093c1e180d502b6043ca7e9584849f04441148051061602e403483c104d108a61bb93e7078a12b425280d702ae416c114411186ee0c2c05c811120da0c1c7da93e712f60f14a2780d701aa08a49c0843b09b240f425983570d4e15148a58d0b29063b041278b5d16c252945af430780a20c2c05c80692af209a61bb83a50bbe17741e1843b09b20514091905b259e00d20a2c3a523ea1b9c81283a6822301447f6837700a201a405e80c5284a0f141e1821f0bb2388205cc04f03be3fb408880c324e602e435680bd00d20b648ca8d808173077c02781111fda030c9398f3104d2013c7f6806903be44ec05c80bd0222030c93985d705b238843568fdb256e1a1c7dc81450b9a07cca69816b230e3fc4a8a85710dc616b40a58fab18a614c49a58f29189109a60278fed22a649920a5cf9f079a3e8a0a2c04f1fda02e406192730bae17340ef811109761ab405e806905b20ca47ed8e210d0e3fcc13440b983be013c0888fed018649cc35685b701b6031406080bd227644c403492390b8e) (ReplayFast.packedGroup 6 0x1fc0f382b31a6108f6a7985e483cf01fc0f386dd0276093c2b38343068a08f44bec4bb1f3908f611e82b3182108f609d8529233e1aec7e191e1108a210c318852d10263f0411e897d165e10f4826951d1d4e068a597cb33165e318a4bed48b0a7225f459a8c69165f551c2c594f3216925f62949039180e4704598456780fe079c127813b0d2e1b745eb845309761aec2288845179e204c21e823d2a3a0e2c2f4859717aa15ec33a86bb10861e5c34b8fc323c20bf4318852d041a41342f58fff085640e45e84453827614a4482849303e63eba228c6bb10863f048f0948b0a722f4481c8bcc849f0acc7b941e780fe2dac1a182b316f101fe6a9807f03ce093c6398c7917262f6452e8c510c32457c3d490b902fa148c9f1424f849e293c03f824f03ce11442b384bb1aa6130452b897d165e477c2298c5a965f186459787a922bd2cbe26590b902fa3d3c79a8a5492fb12ec45b8b8708a7147c229456789762f2ca1e84c10a3e2f34229cf350a864684258857706fe12da228ca571a42293a149c2d50d223f0c35c8fd1108a210c4278ed303561e843cb87b5082a547c17e90df01d20a4a127c07f0a4625f425d824f025a0cc40d1913102f5093e4be824f03ce01fc2758b2f0d2211445c28c4f180a0b5430c90d51b8e448486388630ace06ac20a884510861e847e087972172050c7fd82fe88a325f425d807f098211448ef8b8918b5114603f897d09822dd40f38b2f069e18641d18dc7025a114c2288e2896eb12ec45b8b89170d2cbe25d8c4b1caa218c296857092fb093c03f81e7165e25f429186bb108a210c3d08fc11a422e1485c904502fa14b42848685274925f66258c7112fa187428e88f2965f093c03f81e7165e2dd45c88c11050f1aec7e191e105aa3f44422884f082a4a643d087b52172547c1ad828701d214ba5bac6910d763f0c8cf8845109e18c43d087b51b622e147fc8c4d220a547a597cc71181a1aec4be884f0e430aacab9424f96ea01fa0f3c24f14ba093c50c8d3100fe293c52b81e709763d3c2658a550a3e1bf490b424f849e1c845ec496b89763652390cc7318a21c842ff83a307323db2390c3430662304a127c07f0a462dd41a1834512d612ec6308721025a0cc48ff81a3033a43c46d6824f165d36b609693152125318625d93f317123c024b5c3450a461aec42287a112fa34844b58b85189e2cbc16a919f1f8647846308c4c92fb1aec42287a10a4625f46388b8d166e0b548cf8fc323c231bc630c6310a5a551c8ec93e9047237ec1a0809b026e49b25bacbd317962dd425d84c1287a2f345c4c5430ae12dd65b581e78d2e36c203fc1e714ba079c03f8b750976293c7a78f5514aa1bf4198898306de41842a3857096eb079c50c835f8d2e293c6d88a5683cf01fc6a9835f03ce31446398c791726319434e8619086a1454851853118da1bf473341e786be01fc5ba833103cd2dd65ba86971fe61ad25bacd5317222e345c492d483cf12ec096942302f605d489d819303cd0d7e36f86dd00fe0d7c6288c7317262f646328345086a2cf45ba886710261f841cc859d08be07cc08c91fe96eb522c9fa8c6c86bf431c421879700fe0d7c4478697188e0b5417f813f112612ec5ba84c329b64e92623c4bb0e4250f2447c4bb116e1c86447886286bf01fc86388431f820d7c42286df0dba1c846308dad266e311a6d6c345218e210c7e08d21165e522c9fa8c489a4336b48634c619b1a2f2a1afcbd3171a31841a2948b166e4fd4633407f80fe29746988e32856b393c527407f869e0ad469084bb1aa604b47ef8f011c6631cc63c8ad118da01fc30c835e9c673fcc8634d218bfe38ca15ac34f0bfe0ad423b8f911a423d8a719cf7310320e8c1cc8f869a43059c0b7816d1d8a39946b68e3301c634827fdc10110093fe66278c05165e0aac1ad4b89970a14545c44ff3908e21146a98e1d10461474a4a8c4690332f2c1a18c048e432e1440c8b90856b17fc3908f4f0bfe0ad4390c34f0e423e44261812d1fbd1c8609687209fe331949748c5c9cc7398ca808c709e9f3d3c5274a53972621f45bc42b594ba294c15a8a509fc7190432180d89fbf149c8d7819d2262064c0b94721869e13a42ac8527235e067489881931ada38cc7328ec501c600ec0d487209fb745a48d84fbb8d164a92008d4fb00213ee602e8e6c9f6b0ca47d24faf8716495a7d5c13523ed3e9609a90509ed3146c52a4f0b88e6033c220843f040607f401a4d319e1634c45df4de79ed20fc41f78de69ed33da41fa8dea9f4709fc7824f9d8a5211bc23a843f074e3e6e02b81a29ef714a409d89050926345402e89d09ee72f4c1a18c0c9ecf03c41674e1f9c3e2efc1a38b129ecb0b8c3b94f578d021a1488c4f53836a06727a8c5291b2204bc27185731a1a06727a7ca5d09822942758c0f10145206e0fa8d73054e206a008c0111d61385e0088e169e9300447ed444b8022112a710c0111c413ce6008924a9e63004492942b380220aca754c0111d5104ce00881329aaf00446ab4ea380223a8a6c0c0111b01265e00889968f7f00443df479580221e52200c011080115fe008857e8f9b00443e64cfb802233ea796c01127a121ce008887283d300440f44f298022471241dc0111075174600885d08033004400c4edf802248d276cc011299d3b5600891e49da3)) (q (ReplayFast.packedGroup 6 0x4ffa590cb2128551e5694f87948f9b4a7c3e64d179afa3eca590d42f2392133c59f4a2f9a2e28ba58acb1516420d145e04b15868e0d0c58a4eada57a3ab27abc67d1ead41b67c68d6d07a23e1a831c6ab0d06418c75744658d0e40542329490a0c70efc2f54d219a4227a282dca35068a283281fca350686291a727c51d0a362b5a168c13b125254741048e4e84d709ac168503b82f2408cad650358a2e27ca532c51d14c925ae28e896a94cf1474533502382f604140bc4ffb826a0bc26f2cf5d07e2379268ac12105e126d668a89b494c714745314903a64e240a1b0c3610a6243627fcc51b27b53fd64f5834713c92e6e5d984cb17353fce87e81b5115b22b41764ff1868a2f0a7efc51b0a3a2e5a7e8d16706d606f425c4fb385d60bcc09b8eae9f5f36641784f9d9b323abc1764f73837a06e425b4f559b32434a7a8c51d147d3d3e36f908e9da7146c5104ec58a3a286a733c51d13dd39960188eca9973145c28d8cb89cb705445274b0b961609d272ac5250431393e1008e6c9c670e841cf8034920b14a409d946f120a11bc2208e70850f1acc1434e2990aa3f04822856320d536b628b8a7c9b2b145c53c4b2b96560d0c1a38b1a96572cac1a28bc68323147c0c84d21868a279263fc4c7099a31fa68ac343068e2c62683ccfb0bc5318669283bf1d5d314e0b6836a95c349fc5704c4f843e0c72625c05500b2068a623c58325c60ddc9ae4c098c462caa5e7c44b0a0d2f2e28d851d191d2e2e28e851b19212e2637386e30af12e163178d0695c3088c1468274898b2b8426247bf82661efa5bac62316410ade93f82b6966718f49664b2f8c46280a585d32104ed2b4e15984e894a708046c04a4f8b0e3fd20bbc32902ed28ae219933c94330e4431188f6936b2ca41a28bc4932f00cc010820a8a97110c2a5497d83de1842083c191020e14324b5c51714bd253e06093b0929310f4343492d9cda3b52192c3250639240e9ea8c8c898b2b4c2628ad691270d1c58b488f96160bb243ed1a502e5217662b84c1189520666cc81a28ea3548423747498dce1b9432e4573854e437a23ac61d055654fa228c2d9128a0ca442b82ea888b1114796407f850e297403f8451050e31cc5c98bd90ae631b437d847518a214a48e8447585aa11d4632852323a111d6345869d291614c421a8867250a1fec2be90f91cae31da228c28714ba0a1c3a88c6d18262f64639868b17262064628861f027614a46098bd906862e4c3a4845108ea157c0ce89032089206634585190c3e1d261a1869d049e38ec42a90a318ca3174854852d0e911fae9be90a28ea30a1c52e8573920e01fa143c57305660a1a1afc4d513690a1e03f8573050e0d7c5278a571456223c28e861f1e4a21743a8435f8fd60a1c1af4573850e01fc6988819143215cc4498a3d14aa21f42b18862912734c435d91e11456210c2b3936a8ae724b429286f90976224c2b9492da3c214b427186f90a4a15ca40cc2871031223e9998a4e903334c452b861f23023c923f5c287143114de30f8f24850f0a1c159807f050e14dc25d812d066247fc490916d02f514de03f82870a6e1fac16a9299027e04b419891ff124245b40b847eb90322f4c5e587eb17a12066143807f10321bec7a84819850e14dc40c896b05aa4a6409f812d066247fc6d2897e9033311c8f0852d129114de1438b8d0d222e144478db0871f0fac306428780fe24b4143838f0a6e206460591fb207a301a40cc94f1031254e62985310a7231524a7c4bb025e124c81d84410a524af448281a300ba4124753899690330b5429486b9108a1e8481f8f028a6f01fc4be8286871f01fc143897d17a247ec81e8bcc850f24b45298b2f050e0e3c29b47498a46123e24789808a6f1a24905861f1956208a1c7c2d50d2e1b7436f88190686254c4a78f0118163b4c35a929923f614b42988537108a210c6038c090f421f843cb8523130252dc17e817d0682075c0a38749241a0e3c988428798963dcc6068e55050d2cbe529807f125a2cbc29386f9236e387a597c5270df204b40ce817d21721e8c3d4884710de1aec82a84bb26f9294e03f892d0d2e2f4c5e589071cb636c2496c07f171a2dac4968a53171647ec81e8b8694a72dac496897d8df23d42496cb79120e0d0ca258b8b0c3e28c2483c6f903cf149c8e8407f83ce01fc52e490382fa219c3d090b88acf3f0485490450a5a114c85c424f8a624c4a03fc1e700fe04ec5ec824f0a5231cc63c86190d162e4c34e8451087a54740d1819d1d4e05f482690b90a5a4b2a23ad3430f3e14b4229c17d19f9114609d8c65207a3fc42898c6d0527138c7ef424f86860acc60941e780fe0acc229845100fe079c52b8a5b026a12ec907824f26d6218a127c5251a2a11d4342838b0d2e434c92b41e788a61a5c228824f03ce1ad442787b514b6467c51e90590525114e50c845188a601fc0f3824f027625f434b852908a21ad2229c07f03ce093c2298903172218641598566920704ec29484bb29b247d47ef8fb28acf1aec42787b51f8618dc31a91e116f2241c4818a531462437c0d582b10e15114e09d8529171a431c228c845219a0672127ca2b17ae079c03f82b316d61a5c5e9845309761aec42787b5027614a44968bbf08a247841ad8bcf0a5a0aac21e93e9209a0fac0d18b132a3a452c04d803483cf) (q (ReplayFast.packedGroup 6 0x1bec31291c506de0164090865324be34f2083cd031a79027e16594d106b20cc486291ff05b604c411681071a5e40ec86886d704d2260c1d1809f0fe63fcc48a41078596431433f8685045a17fc313868306620b6c8ff813105ba2e8475d82970bfa38e432083492522534481d809f1d9a0ea40bc91a3219606ec2618107088e254c70344479ede0f546ae43a9845a17fc16590c50cfe1a14313868305b647fc09882dd17423aec14b85fd1c72534481d809f048e17341a483a91f8e29721d4d1ff0bfa1734223422d859647fc09890c505b60b7433f868506621bdc4548c8118fa314c7f9822d0bf2189c5d089df1d7638e4295915d0a1d08b616591ff19021bdc62988f7051e0cc4862867f11520b6c341822d1ffe172c9a9860c845b0b2c8ff8c810dee314c47b90c505b6534491d83311fe631f433f813102321a0c34285eb0c82466c65282470c520ea4309850f20de175445589531dee357c1168f188bab431416d94d123fe314c91d8447866238ec67c81f781c614fc77a90f7088e07da29fc3d51e250ea631486092aad0e162ed9260802b005430743499ffe172c71c433392a63dda165c33105960d24199838512fe48ca1c2c2cb06920ccc84b925f0a7e497c0bd805920460e1483b87390752082c0198593117e175498d80151a7917565c48e08870b497c02c862903fa0ae41c28d3d1fce00542c89006870b01643148d3d05ce55ac1c285d5230e20b403f42cb86920ccc274897f24be0b2c29fc5850c4e24948ad42cb86920ccc27486fd238a048402c811912fe260c1478ff324be12ec1d188571d36082c16580330b2603141e3801700fe398c8c087170a7e48f47f38691248a4a048bf8a5b14b2416c2968d9a9d370e8c25d86291a7a18c493080171f8614fa69ec60f0c2202446f448578dfa471402c897f24be162c42b8739041600cc65288bf8d5a4d7242bc2e72a8e55ac42b83850baa51e41c4c01700fd0cce19988a9117e0cb433d86f70666489447b8ca5214e497c314838891ef0ccc37b836e86930cc447b836f245a1bdc2ff85fd2076080410283491e7209148ad48f78662497c69e88f70bfe17f48ad8201040a3ce483b48f7866248946c488f69a7b497c1988d3d0bfe17f4274915b0402081437e8f39194934f692f83310dee489436191c511ee0b9c2c585ef0d0e0e1491e8ca4870b162c314956b10ae0e1430948a5914a4c1469e822f1de1229678688a51dd137f63f989159d9e3a6c6fe89151ae9499637d91c5866247141b552578ada00322edd35b0bb646526add295243133e667c83f11ab53bd61ea8ef48e2f2b14561871715a1432ead690caa4ab16a41d4525387ea373a925c3bb05e5491e19891d487534f341d452438662472291ec33129a60b64a7781610641173e2e7889ea47344ec4bf8268a0770cc44bf922d09d240ea83bd03b20ee0d9a91ac6fd194948ce26183311ef138262618e0907ea3e7a63bcf6d18a30fd46f7453f98a231dc29f8c72a433463490bc2f3009a48367f69203818603040798357245947f68ca9007113d41de0bc916720ed47c676c837904020ea28eac6f7252a47528e2c2ed1f5205c247bc6f711ee413c81d48f78bf208041048205051e0b2c05e8ecb0062030463e85a70dee1b0c47b815b13be05c417391c50a55479e01d8039000922ae4558ac4a3cb038c0e551df80b6017417951d5990205ac17951c99ac20f6c7b64d1f995e14e466143b59a3e0ed26acc3df07a63562650cd6107aa3dc2189cca1062532a609982ec98fb0cc44bf86fd1f7e139c63e913b23450c4e65485390625471636185f9040216847a44d1fa61e347a853c0d7214d38ee0b58d2a8d471a8c71d51a3866240ec4c148f786625344a6982d90402058462991a3064119ce346883f102e0e542cb867311ed32961b78ca506d54706291930aa36b14749f24a778a36145c53b519f8a2e28228cec9f30a2a27ba4e8c12f13a1461e9198cfb1da945ce28b8a1e96e70d0c5b9491b9236285a3e6c7cd142d230e461819ca2db023c04592a2a2d3204c3f085970ce6117a89fd1311a7d22b68d488aca273145c5214b278a220862449cb270686224a89ac217197d25de293812d235e25dc0ce512b825a49248d792292a911e5609a8794a2331acc0134ff18a4a04d49f58ff092ef518c9f640cfa8de033c1d0897696b74f7c5ad4c7fa262469c13d485d98fe2172882c1fd0afd1e563ca929f040a1efc900946f07423aba7f8c52709c6124c9b4887c93a3149c0d1809b1b22138c4e88492964f3fc4593499f8a3e267a864c20f21911dce46d8772a1f33abc17550d9854e2d3a869c201275d2c8e1548b2291b7236c95e839f1a2d43361cf8eaea17708bc79d4773a3fa04ec3b988daa16b0d6c14f8b84a11f188c28e8e6187223982764d29f0c5e16bc341939d1d91246e1a18a148f9b0d1c4fe47bf92361f340ee8683022916d694f862f2836520c2da83a10f7d293e2c18a4e9b27138c6c9508981da486246bc0e311ad3ab675682d1a57a0b42482d2bd12093fde30c85e88a8f149c44c430f8a8e0c3a1bdc37b1fed36f60428dbc9f1f1a247c74fa986223ea20a1c69b02851dd63ba860e88db1a9c23640e7836a039a402c4212ac906be0d788049c0b17bc7024d578886355a011c1ab004540de0de9036a10b0b649234d7d8c52) (ReplayFast.packedGroup 6 0x3404f88b30572119c10285ff04da270419942b9813e1bf4198836f013e1bf4233833105d6003445982b9064e0afc24e92ed253e13746548f7310ad127619885ff07461b5c8c14467866248d404f43279306027a15fc4d50a4a15e2148c8cb13bd0a362338a3a84e70afc31e41298b5217ea04fc00d013e5344a3d800d013e5344a69832704e604a416c86af232a107c09081df2b0a00d424a88910ba62b4a094c2d90d5e465421d812903ca22fc9694273813e5344006947b013e0b6400693c9064e534419894d3083e077c09080350d5e0acc8c983b51121027e0069033013d07de1d18388813f09cc04f8331056607dc14682f305da497c16e849d23de456c19888bb05da32a42fe800d00fe0a4431e449da4be169410485b123e2456a146c27303ee027c159828d00b20b9c2ea91ef024212749b385e71fce38e224ec331001a07f49699195093a12b40bc45d580b204842d2820526ce3f9c2ea91f11c7117562d285b18bfa40c22d2c3a311ed0a362fe833105d61b5c45d86830baa26142d88a7323be01bc65041f784e6027c19881f705da0a34692817b057f0cc40068291893e05c2146c33105e60bb4006905f0bfe16a410482052506418c2e583b514aa10ac52d41f784e6027c00688ab0b0607dc02c82e704020814941844483ef22ac1598331001a0bac0fb93850c9e52420fbc00d06620bac45582b3026207dc1df94911d5e4bb444541f784e60034198809f05661aac45582eb0d0a0a3409882db0b06507c2f58b0b2922169475d802d0522091c15f8fe302aa12e425a852d037a12ec3c38d2b03ee3552148c29126ce30c48b74b0b82620bac16d86850d56160ca0f92eb25da1b8c5a4836a91570acc04f85ff00fe0e8c92146d785d61b5c16d90d08bcf4d9c4cb83c484e70acc04f833104e60bcc2f385fd1a920cfc2ea8205115629ce5308ac315a22b242658a728bcf0cc413982ed0cfe1a142f3953706cd179e006833104e60bb434182f3013e0acc2f38209040a222c75783bf0c9e4954a40932920c6106c58547878f0e1852585c36701ea05c414e91848bcf17fc199c3a3066509ce04f833104e617f42f38d49067e17544c2888b013e0acc13983310262179c2fe8d49067e17541738121001a3b445858ad326123282585cacf139b10ac56445e78bfa0cc417586850cfe532419f85d5271e27322eac8ab00fd09ce159809f06620034090813104e60b9c2ea808f017a222c9c78b0a8bab1aac67d8f2d088a39bc0ef85ff067e179c2ea849515a509ce09882eb05b63204765808f011609cc4454c8185d60b6c34186850262048400686ab077e193c2ff83672a622d2414e8b8521fe0d5a5a4c6ab1cf60b2a327c3bf1a4906d6738941b0dce51ba04fc00d20660cc40068c810582027ca68832705b21abc0da91930c9e1abca6894e31692100491e464f8056082c9a49084836b1abc16c843b1bba07942c2820a813f1bec198836b013e03548308c80813f3204160888b058a0af419880d922ce027c6d282f2813f0cc48c4809f19020af416282c1111603641598eb10df60cc40068359037a06d4652955f0a564aa48eb864f00fe0e8c32b863d093a12540988121051a341c1e289970dae37f2652d52706fe32948098e7a813f320415e82c50582222c06c82b30df60cc40069189037a06d404f955f0a564aa48eb807f0746195c00b409f8662003437d82c1057a222c16280d92a4e3f4433f82eb00b219ec09091f124be18943078653002e027a654d1df00dd3296a3691ee99031bec198836e98fb480410286832a490a3614692c898a717149844b8986ee404a569c82d229a18f2287cad307b6143a569cd6307aa3e02539cad1159a2b3c6908fe893bf162c222d0dd088a00d248ac3db07aa3d3247bc5fb002e0a1c30a48bf8b1655d231ec63d07b20f7c6ba40cf83d2033a455c42708522bda2eac28715a100362ea833123aa0cc42ea800d115625fc89d942291570034569812d06621754a6982f305da44ec16e83672b5a05d242bd4d106ad0db6035914906d9175600688570dee175242bc857001a2b4c37e85d490af1c5c00645db8bb60e8cab1914b027637047dc846e8e2f0cc45d8463d9f3e0f6c6bf461598f210ac63645db8a520e8a2eac12d23890036159800c847b18ec817823d28d914fe31d8e508a1f0f346b244479ab2111a134cfff04d10ea6a7988c729790e1629f8d3e86973abc6544333a39201fa196cfff26b61852165cba11d76456a134d2610c29003600682690df60cc46ad4269801a0cc41349219248e0cc491c4269801a491c2ff85fd0c4e09a4a688a7324064692134c349252200349238331252a013c84982010b521b9437e8ecb129e13a426180311bf60ccc116cf6f079a3daa04fd37700fd0276a3694bd0bf5003604f86fb0c4a0d64198822d24ca04c400694d1218a34bc33c836f06d61a1433f868305b6554c7f982c521a20a5c765809d0dae0de46fe400d813e08b4932812102620cc437d862512420dbc1b582c5001a09a431e863b0792497c165809123e217448188017069601fa165d15722b6164c10542699a7a023c6818de9198d003604f86fb066208b493282e702424744024832d219609a41c2800c84d3189432d422d8662027c11690c523fe0b7416d81310df61894490836f0ca630c469e422d8662)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x13c1788ffb0bce43140988cfb03e2448c8be828d089a0d3c1d186151eb205b40b483a300fe0af47ff902e8bcf3fec178804f0b6e1a448628131115e33ec2f385111cce3b147a8896b0d6e44844318845109e14b420a87a10f6a37ec1ad93df039e0abc4ff87892a3d179e8628119026207c434885f70bce19145a045f7915e3c920f8cba10c4e34bc1d4938108ca07c475d85c921ea07ba262c3a30c2a3bea226cf8f069e0b2442b8d5d1a423bb47f081f516590b16a5e8e39048a035c966413d8c46186c58d404fa18a0bc435882c5027a131402785f70e12238c8be9123115e11322fbc8af0d2204644718a6112064ac2027c8af009d131635882f10b0a11945d0413d827a37a44a4444d898a284c1538cc6809f11348be804e889b07dc7c786910d6e21144bd8822858b431422682f10d623fec2fb81311bd20b122fbc2f10bee0bac0fb834f115e05b44b58f91009e25fc42e444d85e21ac409a864e858b1a1c2268e25251a0b12690cd21244d193e31385850c9d363e15388409aff0c840b0894491ef3b447a44785a3c62a0447b81f5233d032605e80c9059e1e126bad2911ce22e82260c4c114c935ae060936c9ad313648fb4d51942607d45454d45842a35141158d50998f3e3c7f08cc69ac7187c88882171879357e2c58fda9a4349ac621926b1a41357654d8add160634945604259868e09649e593de9ab7048409880349a8f18745854d358a4606240a4492985b6434a1b7c0a124f624a21b5d3a5025a0cc48ff82dd06de0dac8b8914893bf186c4ef492980aa24a2695c61b0c462d0a3cfc3430f3d3496346924c92fb23cc4be92b09a430aa459645b5840a17f42da4d0797822f0c6d38bc499f3188c5874ccb84560bf2663cc21187e30ec6158433097a4cf2622cae7188a2b72515c51714fd13162628a2a99730d242ff4ca983ea0cca652c2251a9254ba640c23920552e6e1cc8d468697045417581fd06952d8e9488b49917e2e82384cf8f187e2b043848c209207179c5a0861f12052d0635a88450fc255bc3118d8d16952c76313822507520ef2384cb2d170631046158bc905aa1a842be87091ae513162628af915ce12f456e4a2b95fe2b9c5158adc93834974a2982448f97270497788d314d51d9e3e58766820f1cec0834b0b8552363a569c6230c362da247bd34511ee2a02539c3991925222e0d1888b033929965328a4c8c9f193c2d946158c2a3802537c68b21d9299e0288eba8c7b090431e4a65868628ea308c60f0c2216441f64a2da83e00d250dd0630521277e30f8cca8ed700f43b549c1943628b48158a3e91430e7c099464fa02a2282322c64f0c890e3e69e808f1bd20e3c01a49858cda0cca4c1c4211a6925fe34488392562205433692c526f525f634986971735222e02b888a8eb3069c08081830eb208ea490c51d17b51c8630f86e0893b1a2caa642cb893a284a0f8c58503e20b2a2d8c523246d013e2d88cd50d16013a2d8c04f0d1616c45ff8b65187e1c8443740cd8686208c37087af0f524c7a027c717009e215c490882310721b843d78867102a1ea46918b6918862ef460180cd14dd25ee8908a650c66299a490cc4119ae49345b348f7a1de32e242bc85716c922ee8f791290c19215e66a924d187d013e0278b690c322d9238bc8570e2d1aae930865a864f47bc19380330d550ae62c982b8857b23dc45d82bc91ef3e046b183d71f0522fe1d090cc91770f741e78d6491570d3c7ac446788ce11ca454d30d07b20f4c7c042b99bd20ae40478d3c9123401422585089117068c05080c11f89215e1a2834717911e1e06b92e68e2f2c741a18b2c8daf19fc85f46018c36187c66a42b99bd2181c30080c905711aae2c882c48c9f448c26685e68297052c1ec83d31f31179e30f85e68c8b187c3118b36898334642608a2e8c7b555c13a461587260e4464a45e78c462d022eac543096116c666a8d2319a5169601881908a9310a430a44d59742189c75d8296895b139423786e50da512761a38a4c88cf1a049608e6c87a337a431d92dc8713189469e436d9ad20f547c44367878e25eca6d43338d164002193c3c525a247bc06b897c858b18947d0860c857b35a41e88f8884d30f24a28826883230fac0c842b98b2234f4803864484e70fa42a441f78c36187c3118b62809f18743108cd4801b0cc400640258c5616ca006c025001a013ca68809f8172107a026d13105e609ec0268fee809f009404f804f2419027e90b8025804a38ac04f4025813e0cc4012892103ee0814a1141f7801a40cc04f8331001a0acc096871702e217fc24f81f684d73ecc0fe82031f390096445809f0662009468b8021006209ac1b3836f0dca04b41b68f5304e509ae445809f0662009468b8021025a508c0b8826b22810096012809f06620034096942302e20d9c1b7806b02aa0154139c35701860282012c09f274a0ae413989971116027c19886fb05ce3abc02a8025214e0daa012c6fb1cfe00941b54273813e4e9415c800d04e640cc03f427385ce3d9416d820b00aa19fc16e82bd001a40cc2ff827285830d148a88d6a857f0e6462442bd813e0cc415e85ff2292489215ec8a907110ae6a2c809f8572027c198800d09ba538a15cc09f066225fc15c82c111160b1415e809f0dfa0cc4006836b09ba05e42a291848573027c198897f0662) (ReplayFast.packedGroup 6 0x1a5c35b88430f2e21143d081f11a321aec16a9121252e292443182fd0c62162c296820d2a8e46c411c834102fa33f45218fe50a724c0451746bb801a013435d8bc70e1310a414346bb801a013c0f88d19115e18a44ed8bc30c9f109c69841f19b0a34c2027c5370a36193c0f886bb0d2e1adc422884f0f421ed4288835b27be0abc02786290dd24c7c51986f91471013e3598883009d1aee3598ed322e6221c863884f142a013c3da899f21be0abc5124671826a35a2327c00d0c9e1a5c29b8f5122721adc42185671451193e0068a168c8b08e47ca41f18a6e399c28b89e713e61a5c0f889e88c2b0e4c62645f78c4628322f3c11922d1172629188908a7f007c88243d18c4e0f4227cc2051d91131610287be89830d0c338448f868628c2232c0eb1fd5115e2c18e5a889b24147bd435186a237ea1e8c0d723d90f06296918a871f26149584351811a02442854293825e0a4a179d2b3059d0b9628e8ac2852f14742668e60842b3aec5e7415982b20c320fdc12b1f3507e621d84d91e6107462c286270c262ccca5e416d81ae1e7209ec2151a8a34ea09cc5290272068a09bc3791c71046e7798f0f04563cea037c6f90af1013600680371c5600dc359813d253e07dc01393af1d9207742fe867f0752013437f91c11f8e172c7f28e38809b19fc94f806f026e0132037c527253e19fc0d1809b009b01bc7e340479fc60e3a01bc13d0c5e4a7c01b9383009a1a1433f868303ba22fc45d8047001a1acc25d90c72242218c42786310a5a1ed471c84af24364fcc26090b4808f013409e929f0d06077445f8037008e51947938e38808f04f40268037253e1a0ca9281dd117e0b64006816d261618bc9c188bb0d660d3c342867f2992191c123859505e6046c29581f9041e38bc78f8efd1f1244840e88289008e104c2dd81fb0ece18e2107c16706a107e629684f903f105b631786510cb238e490d827a823704f401b9383009a0b6434886b5108a1f84317929f0d06077400688bb117e1a1433f899f0f261dd42888239023605b4257852d01a207e643886311c7105b61c587ca82370e2c26e87ca809b04f401b82f105d64e0c317929f0d6616145d0804d08ca519402d88bb203619f471c846b02be05b431883d120ae12da026cba100b618bc94f863d114100de09e929f006e077434185870b12356c1784037801a04f42358d2f0b0a083c1d4862f253e091c2ca834f006e0a5c08d805b05ca01bc0268d551e1e3bcc6ac81f8852f00dc02d813d2a4a083c94f83a9023619fc03790908237048402d9525253e446c6ad8ebb202a172471c4037827a549410787950d6647cc90082d30cfe0ea401b84bb0d22431c43191211f8e210c296863106920f043cb94db1c7204fc2bb92cd05fe3cd445b4037a3e604f4a9283a9240219fc1a7820f0f2a0e2c94f82470d7621143d087e1052e234c7e385cb069201bc44b8e39078200dc0288057259a2e1416780c101b646a479a8a6108c2116407f811b0e7e1d0c3a287530e5a1c8c04a8d27297e371214bc67f05a64a7c68c91211f8e18c4037954700ae08e45c28339053e21045e0420f827a549435985fc827b1acc09e812d25220bc449481f70d0a19fc16e8ba11a5e189c01384d5052e17f402b81a30a460b1432092cc83ef1a0c2c385891f5d04f6235813c83d31be4ab6413da5221acc027c04f027a00340f481f70a2222bc8638845109e218c3d087b50a5a2c9c7628f5127be467c24789fe83ef17dc457861f218e213c3da81f7051a113486388430f2e21143d0912110c610543238691252e0b54a8f82fd041e188c3c4444da2220cde9ef8b0c851b188c58c41e983d2144410c8e6683d322bc34892b10317187c322413d801a013c0f4813d115e1a4435b912110c62114318852d0f4252f40c582392a3e3b1479282698c3633e209ec269115e1a4435b912110c6213c318852d0f6a062c09e8f251ea24dc44ff418ba97a2e842c2945313820b1480d80d30886062a134c8af1cce2a4454e86231b8d07a6027813503d208620c8c6250a7d013e0c88269009e003414642db8a3e1422146c34f22fa0a348918615098a354416d404f84d2064402782d30d0a0cdc515870d26890cde89193e1051a04d4a4683370d162a2a19bc6e1214628ec3d4852d25e6114c19d42bd9862447a134c19104d2013c15e917d089a4f841698336889b1a345344337851a1b8485087a90c6252f411c833914750b6e5738add15a212fc62242bd8c46284a134cb49009d0646006804f0d061134134868505a619fc15e834f115e0b7416d90c71e4a2114421884f14c2399c7628f5114c625ac40987970f6a064480f835b27be356c1158a050b3a115c70a42bd869e0cdc15e94f10bcd19163118a988bcf0e8c03f85fb0c8a41b47b1816f1f2109a6226804f05b61a0c33f8685056604d4457948d04d20af434886b72562210c76995590ace29da15ec61703ee0cdc7ff853e84d31a441128269115e179c15e8f248bcf1adc42787b50bf60d3c2f38eff1e4608ac1ad8d628bcf17ec7c68f230d6e44842dd884515f639cc57a444d809e2d8c16e82db0d0619fc3428ba11a5e189c1d48297089a516c7ed444d8c4e380c89088630c6214b4a5e82c51382034c0c5c18b0a121b9476142bd8f0a3b4caac81f18ace4e22027cd15009d04c60d88cfe809f)) (q (ReplayFast.packedGroup 6 0x20c441788131f821bb43368e3d0b3117861bd85d70bc2316a32fc6a50b5b17c44e1437b865a18c44b886950d5a00345628c070cbe2cc4153837b18ba01340f9935f21c6316c10685ed188e4d221bdc2d90d5a160c2f7832b231a285c100820924621b8c7a485ad06f64e7a34ac5d718b6197c381869518ba17445988ac505521a945c3832d0c620cd41a386d10dea31545b6856525fd1a562eb8c5b0cbe2cc419686310d2a351c56247038bae316c32f8b310c3a0cb431885ef158a317434a8b0a8cbf0814a9585ef009a31722ebc63b065b0cb40068c070cbe2cc41a38ac5054e1c0c2eb8c570d1618849ef8fe10f5e1e341fb88fe8e0700346038b8700da3172196c00d180e2b14356832d18ba1814313804d0d221d246af81f30bda08343818c5a865b0b64356858b0d0e0034562897106564cbc3f28b3114520b242eb8c5703ea3bac196888b0415175e2eb917a91173f34528432d8b1600cc16f81e106591f96195858b0d5a41448ec88911936016451647498d5a00346038ac50b0654ac02685e3166207cc10693568cbf18a42c59547236253cc7ff930318ba003460390c7108a1e8432f8b872a8e08e47db8bcc8cbf1acc23582050c0b178462d8ac518ba315c86388451026212c3bd86051662197c2fd94ad180e431c42787b5108a2f341a190df053e1d243c984d718a9197e86388451026212c3bd8605166218b44b891b11b5e1142302c1f51ae63164312800d0d5a357c603820d287d178662e8ac518ae191c14385ff218e212c38a86050c6218cc62c858b0d5a178c2f0820d1ffe46c43148b31055207d487146058c32192c15785d1801a301a258c685208111761ea892c85b72d5c1538aee858f14b416d4263965e3c92099c0910c5647a409983ed206234bc06b80c501aa106c0e885d10cbe098c37d82c6826718ac22e865f0c0a16bc3f2805d23d218ec1d686f3012212c444589c1087a33f41008f291ce204cc35884ab28fd270631591e908ba197c302862b0b5e1f9402e83a4911718ac22e865f0c0a16bc04891e914a512c622e865f0c5647a430285af0962024452944b183d211741d686e50de6009c32f862b23d218ec30285af0fca141444586b1124a257c26c84b09287081c0ff8034925b479c03b465b98ba31b46098bd90cab14cc6cb445d8c5616142d785850cb61954315845d1249196e92f94bc83d318ac37c865b083618143f281e92599222e34381e502263b6203dc0e300f519f6315867d0b66469c330467da2761982326c0670112102c84e463f820a40547544493896a12dc221901688e714a490793d90926110444543658ca219320c8c365110606442c586ad12850646356858b2ae218ec21d81910b16476409c892c86cb1654817863b28da53cc31285290276474481e8d5f00d619f47538472858b270416240558c7e0d9402a863b1b3d01561b280270c4a340c02c805524be01ac3304b198942218257dd2d10cb518fe31f86e506ca009c6258d028c7f0784122925f0c7e189432e436595f6003437981e106ca091431f8dc895fb1b3425b4afb81864972322c6750c892a5e345851b09ae29bc37088670cea1ea4322c645152d24c634689309323456c1e8925c87f71a2c31188130f1a208c4c883fb04c12a7611c8d8295330d0c41f412f825e46ba36ac6a70da92a462e59260950340f48dc46d9a1161eec24384110db21f22535c0d314d511f672f847c94d703041674a63847e09e2136c26d059129161e98d64945328a45918c2884b30a9c12c4a3981ae4432518c5291e1528be94683ec85e74c6c17941dda402081434181dc94530abc86c4a25884e10a45af4159a0a201641008159176928668ed90e504ed285e2f786d0942b2854153904a942b2a641558afc941b3b843248eb2941729d425f8a5c886710cc50c4a05840a46324ffd05112524632340c4190aa50a160eb82850f010566340858702b11aee29886ba82b31abc7558159006927a6317858903fe16ca4f3c26300291c4630d8c08814b1c4405249c18c0e18248f547bd8f7a4f9c2d647ef8fde21b24c2c1df056d260e3568856910f077c443497f8c520fac3ce877492f74e3c13b40a5814a05ea2e8c6250ba2196a26bc68b09ad25ae356946d1c36350a439c87303fa3d22494c6a90de64cbc369816110e30b6443890949237146c66749038d1614745cd48d38c3219ca45bc51b0a3a2cfa30ac3990c29054e0a981788a931524668842718f106468178fff0321228612087748273026c09c48918c5236bc8d84887a5f249f433048839b5e40ba438c83506412176294812f2629215e06b829d20e1210628e8c188f97427c5e5423d8b1608f23dfd03d1fe11e764c1860c8f0b1bf41b547758a464fa41a847678c4232a20f8c59503e11d1692f865c8e13013c0f9861f218e213c3da8709115e0e3a384c51b148a478c9ef8a0a8d7714cc53541f1809e187c0f990c7108a204c2ce8393050d013e026804f03e21c2435d8a811e491c26006804d009e40fa35dc04f009a1aec531870d1b291aee0f88f248c9f047417f45f7990251b20a1cfc10f2e050a0f8c46b03e2185c027804d144617dc34b86b7108a213c3d087b5263e28d20f8c00d009a291c027c46b009e003402686bb068622bc31481f11a32193c51989db0e1228e235dc00d009e22bc31489eb1236) (q (ReplayFast.packedGroup 6 0x1af65488f1a8d43140c0c945b59c3211a452845359a7e0e141ed85511e210ef61de938683ef07dc68244478d16186442a42e985920afe19a8f3a84b31bcc48741ff8f6a41620d0d33b1ae501ae00681ff1c9e0684a33806b054e431c42787b521be14d20d0c06b001a07fc72782a70a221b7c0d081f303ea3fe49b08b8b06b61ecc38a8d2f0bde20c43198bca834301ac00681ff1c9e0a9c1238a610a221b6c36f8e2b1fbe0d6c12c87af04721e343d08261012614d48218e31179605f4a3681a105920d3c132ceed05d23cea10dc6a10c664bf2035c00d04364dfc27581ff00d6519c36f8fdf0d2e1adc42288430f421e5c29a929d1f6e38c4a57875921a901ae03588b6843738ac530406ba6fe16d403542158d525052103c33504d507fe28d884080d7393c5c5821b1ff218bc0ff8fdf00d634047778bca80d707fc7ef821b1ff217642888a61261644b47278b8b040e09940358021202a085435e86c1206e3d8a132c69d14c21b7c13293e8840f086c7fc851114c24c2c655820700d701ac1d242078d060ddc102820683ff086c7fc851114c244b416c81fe840f18bc2d786c90d8e31fc223406b8136081c03541ff8d52176498582bf031207fc47b809b00d72e8402d806a8bb34e044f441ff83fe081c47b42bf8d520afc0ff885f0b0a3d2215fc6a9057e464c5d042bf8bb22e8210dcb8b043614448968a6119360afc0f987ca8a6b146c49042bf8d52326c9cf82d900b221ca10dce4f17161b7c7ef869d04360996296940b0a361b6c36f89311831086e7ef8a611716393c43c8bcb0d3a144489686db057e07cc29a886b0e2a4fa440a821b04ca090440c802106a114d6288912d14c21bb431886290b1620548ec95470c1a09941f58818857f3f7c5308e4f10f22f2c352869d0a2244b431480690b160afc43586ed0c62551c30694f307d614d4364826a857f1b6c40b859d0a360e4c15f48798d3a529a40ac62904f6440404d88a08b6b22dc2cdc5112ab500de73880368b2f21e42b94519897e414a26bc52902763c2a1f9cc01001a310458084d703e62a341f98b6703ea334c7568c97004e1a3466b851d24990fce26b81f31602003462083430a32334c345861f07e61ebc43390df20b20a7c66b94e70c5a2c2c93f8ccf123642f40668cb3083e2eea1f9c51919a6187c3458b01001a31041a188130f42208c48d8b0b19ae41643d68fc10c5219141f985968a332a3427c80270bf9135e5468b01001a31041a18b2309ae2c2c66b82af0a322b3c2da93fb192d14660068c4106862c0459184d71616335c82c87ad1f821ebc3d0881319a618642cc86290c89135e5918b01001a31041a18ccf0a32335c82c87af0b36135c669459b8bfa13e228cc02719a6187c591862d19a61a2c667800d18820d0c4f08c970a321b8441c88230f52205443386451a1e166a4f0ccd3199e2c8c0068c410686278409d8a3107162a5a591cb01001a31045b385730f5e1eb440987a11f822c8c3128645004e334c310859896472d9c0068c4116020a9c2b987af0f1a1eb47e0834313c2335c164882b0c3a08e4130809316461614a5e915b0c62451497e926f1b9a4a4c5da8bba964700346208b010ae61ebc153834307f6334a585c6f903ce2a32567c68d0b6a325a562c69d049d25be4b7948a80ab0154a364a5b81c61c2a465c8cb1fc529462d483a2948b003416c8a2d869e28a61b685cd87be291214dc5cd053649ca3e2d0af20cd11f623e87c4942f11ec50b497992f23dd250bc3cf20ba1f043fa84d2882703ec042806708260a0c05d874d06aa060a4e1c08722f12706275854c8beb130c27485f489db0ddc81841af89da06ba4bcc3f11bdd1e763ce850692e300341a7492d801a2de2455c6df29d91b5626f86d4895b04d425884ac91171bd47de48318c3a4e8a34acd2f20620174313820118c20a4208dc695023631e452d888b068e2cec2e888309117046c63c90c71116213c3da8acf023631e42e893711675222e08d8c7914b620c671582868e0753cca5e41438a720dea08dc83118d6046c638814306f642f443384d70e062f5a0a1c1432066296c81e811b18e225e41d18335115520c627386f502360cd480c86d30e931a942fc470386861a52226c4e108991a560068c108baf0cd47d2411b8236050e7158a5a82370cd45c88bd705aa00341a785d706f6046c3d68fc1028642f47af84e718d5046e567800d18220d3c5eb833521be15cc14f811a8baf2b3c006834f17220cd435384df26c6175c63a46058d4a285a08dcb3b040a18bca7a8ca5023517862c185ef0d4a4d746bc80d705360f0c8bd45d1840a01321bdc00d06f617841a786950c621814196cac5065a31640068c070bc20d3c7078c5b0ba227fa34acac5065a31640068c070bc20d3c7078c5b0ba244844ff8c5c8bc31784196837b0ba23d8c2fd866d93fe17e22f0c5d1158a0cb462c8b870baf085c6528f0e86f717440068ac5065a31641bd8a05194a2e1c10b834f1e1d0dee0068c07158a0cb462c8b31068e0a9c1bd8b8720862f321bdc00d180e2b141968c591c1e4f7c62d87b1134e211c1bd45d186520cb45628c59170e0cd462e929717990dee9958c5c865b1744196837b170d0cb65e683430bae316c196863124de21bc3da905915890dee56285e106f6175c62d8c570c320cb431882af0c96) (ReplayFast.packedGroup 6 0x3c47838063000e439c32386491e3a3c6c8ae92710b85001e03c8477016e3c4475280bb1a7e018c05e8003007600f470c8ee3000e3c740558f1311ae391425584a30c7d02ae03c8477016e3c4401c8dcf1d4a03c405d8d3f00c60d5c06d84a90156391419f81a920f1001e0018007000201e423b80b51e2e00e46e78ea50ad603c4783806306ae0a0c84483030fae391484d84a9076e3c4a03cc0b71e2202d478b80bb1a7e00e46e78ea50ad603c4783806100c60d5c06d80c1017a070c789840503923c741418649211207ac87387d51c8a000401d803d101e273c70c8ee31e1e069c08283191cfa4054754850100f1072605a80631e1e031406092b72336147c2bc86fd21f5070e05b8f11018a46ea05bc0b51e2e02ec69f80391b9e3a942b580f11e0e018c128954b0e461c9c3b187dd07de3c5429a80b723ca0d64787918f1a223ffa01ccea5017634fc01c80b51e2e018c1ab856b219e1c8c3b180df1cfa0fd478883f1038502ee0778dcf030a02ec7898063018a0ddc1e18b191e3502ee0778dcf01063a940798f07016a3c5c03180db10d63c441f88f1506f2542424484eb1cfa069c05d94bf0306386408083f681771014033856b0eb61d343a987dd01761d7484082a50391104e24083f782ba391205ac3f71b9e02d40c2c3f51e2102d60c28ea501e63c1c1fb8dcf010602d4789840500ce018c06d80c500a20fc478a83792a1212241d284eb1cfa11a40d38e19297e104c3a68f1d017618247d1418580c602d478983f71d4a03d66e78d3f0f8a173c07a87570ec20a7c1fa8f11030a0fe606f83f11cfa070ea858f14830b036c67385590ad235ac27583f107f23c542818e7d034e070ca9f818487ef02d4789806306ae036c07780f11a7e094478883f70ed601dc01d85b51e350fde03180b51e2603bc69f8ea50b9e10141ab80db018a1c7439387dd07ee10bc2ac919b1e1d173e23b849b08c7235c72243f78f76018c05a80ef04a23c440788f071a7e3c4c32386491e3a3c6c787915d0b6e170c883846324363c52128c0f11e0e03bc69f8f13080a0d5c06d803f235a01dc2db871d0e4e42bc3ee82510c8e192478e915d1e1d09463dd907308ee3a940788f07080a019c1ab80db07de10bc78a8559061239f404281a700ea44cc40140b580c6031478d84990b9e488a031c0631e32159475240639e32018c78980b51b9e3a9431b808300ce101c06d81ab04a2427439a87c5211a34fc1f883f501e63c547888f0700a21d6478d42518c6e094469f80f31e0e09fc7828609101109460d586370c62101c06d80c519ce00e43e2872d100e0fc41fb83f907ea3c5478892cd0c1213ac78285410d36428412880948c6f3c743878f0701e634fc752806706ae20dc31b88530fae1f161ab87c4906f34fc752808306ae008c38e90668e1f020c0338357050619242328ea4816b018c78980671e320d5c0788f071d4a02d478a80890e1e3c74141864908c91c3e78a8f1907de3c4478a80891d4a06ac0788f0701de34fc033835710be3c1413f870f106e119242fc0571e2a03c40778d3f10be1dac1338d030b523c6a3b5cd3f1a6e1dac771485f880e0d5c06d871d0e4e1eec3ee9107085e20de2db86472b0d02d675281ab01e23c1c033840706ae036c05a8727215e1f748999089100502d675281ab01e23c1c033840706ae036c05a90891e3a1824782913310be426c41b485f9d4a03bc69f8357000e433a41bc35701e23c1c8448f1d080e036c217864701de34fc41b85b72b0d02d675280ef1a7e0d5c06d885f10c1018e03188731e2a02d46e7885f81e2217a05acf1900c621cc78a80b51a7e03cc42fcf07050609fc401cf1d0c123c1205ac8731e2a02d420380c5116e1c7440183f51fca217c78848b786ae419a450c3f11b9d21ce1f883ef1b9e3c440788f0705061caa031cf19080e018c6e780ef01e23c1c29a8d3f1d4a0d5c06d886180c21f5c3ea90af0046000403b453586ae036c21790890c8e3c7478d85cb2b0d018e78c840701b6031404185351c8a018c0d8873d101a0fd41f88f111e2a3f9442fc4eb0a8211dc8dd45358a6a3a92395cf1d01563c6a29ac53508ee1caa404c3f11e291cae1f88fff1e2914d678c81ab0106101c06d872b06ae25b44ba849f0ae10d5e06285351e2e0f7c1ec83d31a7e3c447898f1b01e603bc1bb80ab1e0e373c75283c31e3a15ac23b828310be3c641ab81ab10c2202425280631c89217e29a8f1707be34fc0798f0707a63c4c78d83d91e2202ac78e828308123a942b580ef1b9e020c06d91551c8a018c0d4870a86af14d478b83d91e220f7c69f805107a63c4c1bb83571e1d14d629a8f1a9013101c04180db0e5720241f884eb1fca3c5229ac72b018a217c05585cb0a6a47bc0778de690bf1cac06d80c5017a217c78c88731e2215448dd8c5308ee127c72281b11d4a15943a38e1900b6418a3a3c747293d0d5e06080c3017a3aac1ab487387b634fc435c0ef24a5217e39588419af654e4788881987de3c52395c0db070a3c4c07980ef00ce10141e68f071b9e3a947888f1b010609bc39587b31e3a0a0c40c47b381e63c1c75280ef1b9e09bc394877f00a21eca40cc73503521f2e0b28e448f670fc478a875986f218241d38f050b5248bc771426f80a20fc478a837904de0e942348e1884df0e9c13785a91dc5)))) (q (q (ReplayFast.packedGroup 6 0x1d8c62f40f58126003c293927681e334fc1ef8385093e3c5a077c3f70352076424080750eb902ee1fa80bb1e2103960ec8ea4816b1d7415081ca80f309f406c40758f76422c1db8013028d018e83387230ec60fe2024cdcf000e45da021c07102f100f600380751e3a3a3c787400f9d4a00f40078f11007f001c8bb9252807b00f4024800f1e22494c0218007032a066473e8063010a069c08d816b01d6001c69f8061007e552c858871d0e460d643b181c5084a203c13e82a5059e3c1a031c7692421012601e800f1e2204d4274816b1d4a34fc024864700f200fc07180770e4e1f7403188531e3101260078f11007a04d40b58d3f007e3a9407181611c8a13a423b84bb00d6046403c80770e3a1c7c84587b9210e20f40098103009216541ce845b0fce213435c854880f300f400780431e2101262ff8f1a807b3c5c01e800f1e2202ac69f83dd009201fc09a803d1e2e107c2614049809204d4007803d01563c4478b8d3f07ba130c035800719ce04b400692ed083e4d647808b211b9e3c3c926924102363c1c9a482a704aa25f45684049801e3c4478b80ab1a7e0f74096800d25da25ca01ec00f1e22001c01e804907760fbc78a841928521552024c6b31e2e003c788847707b202ac69f954b0e461fd403c84d2807b1acc0038f19007a01241dd8d3e80933c5c78c8477001e3c4401f83dd1d4a158c3fb90ce807b1acc78b8ea5001e3c442b18a171e2600e67ff8818801f001c02d80b51e26003c01e8f1700923c6423d8038809300f409a800f1e2e02d4789838b00d6046429683d306f611fc23c8ea50ad6312422f91dd0fbd00f60b58d3f026a003c75280e302c2391427484bb016a3c4c033805b071601ac08c949107460dc41bc8f150112102c1c288d7090e122c2428f19009238dc23087df0ff23c6c52886c31dc6464c01e951305a61c7438f8fb10f6e0754382810109e20f9a024c5f30091003e05a8f1308ee003c0b58d3f02c2118c752400f88ee3c5c05d8d3f016a3c4c1eb8135000e52441bc8f15001e53046e787c1237206543b18ea51cfa069c89340bb80b6001c7f6403986f60f5c01c40b580b604d48a640ab800e0eea04ad0670e461d8c04a847b1e323a942b580df1cfa0fc405540959bbe1fd426880798ad63a92021c3db02d634fa01ccfed1a7d003e1eb912520cd001e0218dcf01de34fc03080f11e0e003c78c8ea50356159401c8407000e0d5c06d80c1012a3c1403c82671a6e01ec38e87230e4e1d8c3ee92370396214c73e82a52015025603081ab0aca101c043827f01ca44cc2328763215e072c157807a80f3001c061807880870fd47888039018a0fc4021407983da0912021d2cd1e2900e62758ea50072373c0078f19080e001c06d856503563c3c03c8e4507ea3c44021800f1e32031423b848723763c4a01cc00f1e32101c00380db1d4a159401c8f0f00f306ac7d48477008715044068765038900e60078f191d4a15940788f0701de34fc1ab80db018a39140ec87610eba1d9485786d90fba552c05a8f1321123c442a885cb1e39003e00380db001e3a9405b80391e22010c69f954b0e3a1c8c3a9876300f2025473e407980723c4403c800702260ec440c407980723c4443580791cfa00e47888007001e3a9405b80db1a7e552c38e87230ea61d8c04ac1c50ab235ac78784eb1f52060c0808e4480f300e47888007001e3a9405b867f0d0a036c06180431a7e0184aa583f5215e373c078825101323c1c93a86631e0a3c542019132808702ec01cc007001e3a9405b80db00f234fc07980ef1e0e373c04180431e2e35ec7898067080a03d40b58e19008200e404a8729101e3c3c14188cd1e3903d675280791a7e03bc6e780431e2e03cc783800f000e036c06080c31e1e3ea487e8e451cfa42641378f1a808701e469f80ef1b9e03d4021810986f2202207acea5000e003c05b856b00f234fc0778dcf01e63c1c01c8eb6816f06a47878fa91c89010e0778dcf000e19fc34280bd008601047718e1902123f5203cc071016e01e40bc40e7a14a39f203ccea5016e39140d4807100c2001c06d8d7b1e26101407a80f11e0e01e485791331e0a07b40738089010a3c5473e81130031039e00380711d4a35ec78980f501e23c1c03080b71c8a06a420280db00f242bc8998f0503da003c34280c11e1e01d478e880502264a2c073407980e2001c1ab80db00ee1dac01d8078816f001c00780c1021e0b640ad4039800e19fc34280c3048e092c05b400f88ee003c78881c31a7e552c38e87bb211641cc789849909523c5c72280391e1d070e00780bb90d63c4205bd2751e0902d669f835720ce01ec6e780f1067d003e00784051e261024395400f88ee3c3c05a8f170932126c722800f1a7e018c752400f9e26001c33f835701b6031406080c301e63c1c75281a9001e0a0c13f8f1d1e0a1ecc0f6824523b619e48ac40b59e1e02d425d80070cfe1a1405e8051016e12d41bb8eab20c902de05b8006816b3c3c0038d3f016a391405bc31120c902d675281a92b9600e675281a908ee0d5c06d9087107a0bd4001834f06b200e2055c4891e2901e61738e1880c712642e78f12807315ac88990ce800f018c03c8039000e3c3a01cc409080a100c78e8f131e2a128425391ca800f01e401c8dcf016e3c4402b80b51e2e02ec69f8ea50ad6) (ReplayFast.packedGroup 6 0x2478a840b00ce0224003880f04fa00f406c8f0708423c744e192671e09012e078803e8083210478980091e2a003c70c8477093653040258e44807f3c4401cc0091031008e2f88258801300e475280eb0012106402040099d4a008c7888009001e386403c803f08ee126424d8f131c8a10141e6916b00974044a4f403f809601e4004803f1a7e518c048856f0ada01a2048c03f1a7e342c03c800f06120674291854f00c706f4787403f80c601e4752800f1c3200fc2ac8309109239f201fc0231e22552c3918763080a019c03c8ea501d60244003803f01b209f404a874f1cf9025604281a714b501e675280eb00833c640d58565038a1d74020804b00463c443b090af2a9634fc84d8f1900f641ca031c0231e220f3402540619a16268ca31404b9ffe3c4a020c47700463c4400487bb211641cc789849901ca3c6201cc0131b9d00260118f111d4a003c70c8f17001239f407d81a7033d008e00980631b9d002678b80091e32106428192cd1e22003c70c80231c8a03e48a3873f0f76530c055402380121a8478c40098026373c78b83e3001e38642b080391d4a06ac02080eb038a1d843ae87650e961f74a628e45036604340048f1101ba214c0308091000e012c06c400981d615840d581c50eca1f743b087430eba02441f1800f1c32001c1ec914710a60024005806100f2008a01ccd3f0072038c752404b8096518c01a809523b101062b1800f1c320dc41bc837f1e223c4c22a83cf08f602b201ccf171e2a003c70c8d3f00760f7c2b0840700ee439c38e87230f761fd403080411e22115482e84d11e2611dc7f2920f007101863dd8f15082e106c7898f1d08f618cc93c40419e2e158469f83df080e003c70c803b00ee1c7484594c51c8a1c8c3fa90e70c8e02440308007259a13ac907804101b209f48058e7d021a0e8c9c080df1db23c4c026847b09a501060078e190366039c7524013801e386400980f91c8a03ec73e8093228215da009c185001e386402080131e2e202406e80e11a7e43ac83340df8236037c1d18fff0856017423b804d09a50386078818481bf0de417b8fe481bb0f4c06e8f128027202406f8d3f030a03840078e190082024c0098fff1e2643ac22e40df830a03840078e1900a23a940b28e4507e23c541bc80df00821b1408e40df81be03be213842b0235037e0c2880901be0ddc0778f170c8e003c70c804101ea3c642b0840721ce34fc7f2805105ed03d606f80ef001e02ec0ba40df81de3c5c3238f1307e23c541bc8ea507e23c54070856b21021f643b181c501be06ac07a40ef830a03bc078c007234903be32380e1001e386469f83f51e2203bc833871d0e4e0fc43a987dd1e2a004c7ff8f13080a10bc2ac80f11e320c24a848e7d09d652fc75240f190a63a92077c3f51e220e1406e880881cb003c70c8477093e55447224063800e46e4048837904d649ea009c37908ee003c70c801301ba54e424f8f191c8a06c48a7900f0e46419c0728d3e8027004c69f84d901e1004e07080ef1e2610140078e1900820de423b80770e3a1eec1db80130202391424d8f191d4a159403141019bbe403c0d687c901eb39f42448f1881e30de407a40ef86f23c4c1e983851e2e0396028891c81bb001c07780e501b903be0038f1901e2469407740f186f23ffc7f284eb09fe11dc0078e19080e03c47228427026103c6007849f01e247d407ac051074903be69f80e523de0de47ff858b1fca3cd467e8981074a0e8c373805d29ea249402685ed0a910396a9c83df1e2d02ee2548ffe81573f947894095853a3c3a046ce4501f21f2203dc47b090e1f2c78b4049875a44ec679403980720ddc7ff8f1500870fc41d280571b9d00fe0dd80e51c8900e601c8f10801f003c0218e45011a3c4401f8f1702ba34fc1ee8048801f001c03d800f22ee373c3918763008639142ac8ea501be15dc73e4043827e010c0558d3e808700fc021404980f60122046c03f001e023405d8f1501a215c2046c0ef012a023205dc0bb114101268338048812b01ec003809506f23c548dc88a0812b113c78980f5020234fc01f8f1707a602ec04a8dce82033c4c01f8f1707a6104c1bd40f5889e3c4c01f8f1707a6003c2ac847709a21fc43dd94c11e2a15c42a194dc81df02ec6e78377007e01ec00783f11e2a105c7f285d5078502ee003807b22ed00fe01f8f1108d200fc788808d80f6001c8dc94910212373a01fc03f00f7003c2ac808d1b9e06547528e7d034e01ec78880eb038a1d84857954b1a7e02ec0b58f168177003c0468dcf00f63c4475281951cfa069c2ac80eb038a1d84857954b1a7e426c05d80ef1e26104c83940ef9fca206205dc07b1e2202346e78ea5032a39f40d3800f0ab203ac0e28761215e552c69f875f0eaa13aca8683f680f702346e78ea5032a39f40d38085001e156407581c50ec21d9485787dd01763c4c03384050e1603bc69f838500f6544c21782a31dc645c478340ef81763c4c2028ea5001e1564075816b1e2e0f4c07740bb800e02ec06ed1a51a7d02ee0468dcf1d4a065473e81a7001e156407581c50ec242bc293800700e202ec03d95131dc640340df921522e2353c19f40bb86ee0f7c78b846929210236007855907ea3c4405d8d3f1d4a03d473e808d00c60e141ef83771e2e345c699406381ba419c03187231e32)) (q (ReplayFast.packedGroup 6 0xcd436a803d008617e20a3cb7100761a5ca1e8db0828b00345e18aaf028a2fec2e8943d162e224c6c7414597862abc08684df17ee4aac7078bf8828304f40808aae827b04f45fa8bf716e22abc5e8893710220cd440e87db1cd22f8a09ec6f317ee2dc42f9862b0d9e2f443de8be307662abcaa08d86821f3fdca518810808704345fa8b711786043c5fc8619055e010c31881318c964fc44174043821e010c314858b127a183c30694f326060dfc1038a32821f1bcc2f886250c76163c27d865c8087224c086804317e904362f780632a562c5c1648bc3054e0d3c7a5410997862dc45fd869702122fd42e88227162d04265fd858b17862dc434b893d03e21adc43191210282213c29686310f6a4f7c58b862923b2073430694f30bd63f941bf85230eea366404d81a280872dc45fc8bc3055e010c0368bfa80871a940218103866a12b2021cbc317f20abc30c868b008504065fc8b7110f22fda031c6f30c564d24702837701fe1b3c03140ff8bc24092031c62b00c503f65fa8bd117ee204c49b40fb8d4e1bcc26f921281eb2fec863884b10422fdc5b8821717f6431c42787b501ea16f4318800d17860d3c9ef8b170ba247642fd82251e4503d65bf8b7081e324944c840eb855e54fa073c51d20ea481449b40e5a6363d9a070c5f3004d036619a8f70812b121c3a3406180c2032c2ab4061a56e39d200fc5870b650076030820901b2007437c92af0b0a41ec1e480610e6e013400f862b056e0fcc2d98051004e0252030c01d0df203642c280e500c23fb433e80c101c2039c47192b681cf18ac2b8857502de4afc1b48a190c123792070c0e51fda1be42c2867d0c62036407088e3256e52a42b840e181c21be483485f3004e0034165917d01ce03645348a751426282c21940e781c217cc0138a5d01c217cc37c9069004e4604006897304c5039607086f9003a18ac33086310be603940df912114b9039607085f3003a1be495780d90b0a41ec1e4862b0f26149c29280e5009a514c1f982b70129039637c801d01c20364957858520f60f242d4800d076a0ca41a7850e812b27ec04a813c81c3007431586f90cc901be6b683d71f19007607080d9252218ac37c81bf01ca17cc2f686532aaa3ffc037801f003a008401b8d7507e6016c15e930b133e480406892cd05b2429c95d8f2080df039432994bd0c5603842c2925f0b660de41d2852509c601ba072c1e901c3161431586131c72194c92f8d2e81bb4ce483d40d981b20814676862b0df203742c29291176a06fc070832703d216a426e85790a2200341a78205115e22a41318a5c81c742ec6aa40d989ba11ac2c286f901ba18ac2d988bb01c201340df88e313b603640e89453058a31fc5228a5c81b31be406e8b1d0b0a0034070804d069e3b0c31585b3117606fc94888e313b60bac17881d128a609140b4830f0ae2151415d852d01b2173452e40e18be6136a06fc6250e8a52f206ed289255d0366452836d10c62b4205bc5850d0a19fc16e84d4815b162c72640ab8d16400c42d8fbb03e61f9c48440a18fde42f204aca750766297203dc6a9272900fea8b85bb23861f0a01ec6f3250d00ee01e803b0656003460c89ff192200fc59f803b007a0cac5028c8d15ae01ac03d40918c3252643d79058811b18c497e4077994a001a01dc00d0075018e68094f51c0a01748a6403b80ee324401e865f191e0234646803f167e018c01d408d807e2cfc102807719221f4401e4077972e00f401f8b3f011a3234317820529ea01da046c06b18322b5c03dc2af0c321a2ca9f8bda80f30cd41754077991e511c4c74063807a2e5c6a4944700970cd4003403d9926003460c803f167e012c01e806b0a6d012e2e88c8c807f00fc0068c18807f01ac01f8c8d0d16188c9a08ad6807f4f0c01f8b9717b60d1c34e92fd029a1c6a021c06b1fc100fe5ed834700d600fc648861d00863c946494043807e32441558359048e01ac19582c919d211d201fc03f15ae0d1c03589a7265e323464780418afa1d9a01fcc930b2e2b5a01dcc1900d62f6c1a1803b1922528c223403b95ae00ec649846b172e4a5c5ed403d86862f6a01dcc9b18322e5c316868b00d6187c0668bda80730d1c15392fc80270f040a28eda801f356c176400981f606ba003cea5001e386401e81ab01d615940e287610e96001c789803f0119001e01e856501d6004c6e780391e22001c8dc852d00123c540078e1906ee010c2278529209a06740c98e45023a00ec89f403f9e2601041c283d3007d01060048f1506ea42bc84d80eb001e38643898041288a34fa020c07b007900fe0b28f16807b3c6401e80091e2a00fc2058f13081e3c7402084a90d7901060078174807f3c3c01e8f171e32002478a800f1c32001c009856b1b9e022c7478f1d009634fc01d83ef07be433c8738f110e3a192402b877f1e0e02849339171048e3c1477181d3210500f678c8841007a004c1c291311b9d00f60078e191e32012c69f803b01c601dc38e90af007e210478980131b9e015c0208e450352018c01e40419e3200fc0098dcf00ae022c020837b10823c4c0048f1508160dd40078e19009634fc01d80e300ee1c743dd83b90d3e42bc03384bb0112001c67381bb007a069c05b8e7d1e1e04349148e8f06323c7480a85b9006a073c38080fd01fe42cc21c403d8116) (q (ReplayFast.packedGroup 6 0x2a241578a46840f33a47f041f780be046c15493a8807f0a2401f41ed840a0baa0f4c00d0bde54b20edc34320d5057e73b8f7902be38fa0e9d2bd09ad07463fe87491115037e37985f301bd04ce0998e38839f187c409851d0732179c75041cb83fa09ea0d0c1a127bd038607084f8838b30142148c1e83871334474412f8a2e10dc29c916310ce204c3fd84ef1fed02864fc81c31606028409d833505da1a149df40a1801a07140e18b03066a046c0978af715b613241a780a11ebe137c57241c985d605660ac85831769071671589f88387070c0068abe838704bc57b81c3099e017a0e1c6b3025e0d6437f8af723c214c457789f925ea185c2478ab0837b38ac89540398d3a00e20d9c8c7077906be3148a6281470dbc0514179868e05e20d6c4490b49069e71587be833f14548c84199805614fa0c7c4cd211d061665c85fc830738ac4bb41798c3a473a0b4c58b0571053631283268283017492a412f93f2149c0a08899160605340978ae509ba2ec2097c52711322c0c02f812f15b638ac55287d3108a1f849c6414da262017c7158aa5025e2b6c3e988450fc21334293851d0722118408c81a2825f05046c99131025d05067158527001a0cd4581920b025a06740be8aa5157e1e847188ab0816f204c5f5405f80be0cd402f80b703e601c40a0811b022e003455a8169213e2b343528a9f0c3205344f6812d0206222c8a18aab159201ac1a186a31c520dec0bbc4df1ebd05a671589ec828327b402f8aab0282003455a834300e2045c30f80b703e6053456187f30a3a1b844118a6f0f52219c312864482831bcc73583350ee502de03881170c3e017c05b811b13da326c54f869d001a2ad40a686252842537c5648ac702d2093a05bc05f19362a7c0068ab500e2045c0a6861902822a4c05b8629019a2aaa0b4c343155505060068ab5029a493405bc9ed00be147428d8ac3159213846e0407180be0cd44f6805f00e2326c54f88c503ee046c0a3800d156a053455580b7152636ac317806b0c36033205bc07113da0bac4628fb3004200cc12380b680e3017c4f680710b4e17cc08d9421139901c64f68141001a2ad41028a93068e017c0a38ac3029a147431186e10f6a05a4038896882d31bcc36b86d0829b27b402f868b0d1a045c5618147866a236a0a0c33500bf2b4402f81f3009a01fc0068ab502822a4c1a3805f15a207cc02681170d22187c02782d92562474c172414195a2017c0f9804d022e187c027800d156a1a248638843109e211c7e087b515560d0c82a90df292a14b414f8815158d017e0a386290282045c5688691001a2ad4863805f108a210c3d08fc10c8a2aaa0a3cad1001a2ad40a081170c3e43bc566858b15260d1c14382d9071e1ab428e85170d0e2b0c21e8ac682832b442e88a930d22003455a89ed01ea009c08d411797a6045c72e807e822f045c32f800d181a05040a38b8d022e18b43798343159631bca0890430e320a7c43792630c6219820a3c117028b0cac4ff4141801a30345658b370ae61ebc3d887ad0f421e6c7e0814502822e320a2c11705aa3edca07823928da31ba0a0c1170de63efc4ec8c67217a0dea08bc1411cba2f4c1a1811b171a01fc34e82d51c3a295c08b814500d6354c41c86e12a7e41ac85090a30f361ea415882a50c6a0bfc29790b8828b319c823832d0236390432a411797a601fc70e81170236051c352814518dd051e37a89be828b383c5654141801a303208bc11b06b2045c59b82ab21be1ec442390c718e60b247df8359027b0d3c15f4117823617fc08b85110a4a354c0758aca822f18a490a40df81be34ba084d407176d04062f6823c81ff092487740f58d6e2114425878d0e2a20ac0a690ac81cf035c1f640d986861b843d484c11e06487c29d81db0f0101ce9ef83471aee1eba038c11b1bc22ad2031c06317f601c45fc80e700d6010c006804d040a2c5c4498d8a80e32abc0318bfb01ce50f45e880d917ee1a4c35a88430fd2212c410877b108a1f8407f806b007624e449d80f517c613a4ab783b30a324074248838d072e03e40d8807300e208d411b82810422101c71a407196e204fc08c807102ed01ce1d982171b3a08d411985bf05061054039858120fd03d60318bfb01ce50f406c8bf70d261ad4421879701ea018c5fd80d9008651ec02640d981ce018c5fd806b0076010c49e9349071652ac5f1800d155e10040844063808604042f980d917ee269c03140d98b6e010c08085f30de618ac5e88da117c61aac1d980d8821b17bca9540ff946607cc021804d17f603f619a942281cf051c0738bf7155e03f4006810881cf03f45fd8aaf01ce2dc434b86b510961dec021800d0ba201345e18b1703e64eb207ec10100861bcc2f9862b0d9e506c4d380ff0279039e0738bfb0bae039c5fd84bb00862abc07e813d02032fe42148bd081fb362408640e789762f442638be30432010c21d893d01fa039c68d40fd80860134080820101f90406290903d087600c422b812302a2040433f836724b1040601881170d0e0b5c0c784b701aa404a07ec93d1c663eaa073c135117e11c2021c147155e00340218bfb218e211408480fc80872abc0068bf517a2051c0a080430076051432f8be301ce2fda021c04302010506557800d008605020a3ce2b14650516557800d028a2fd40a38bfb09be) (ReplayFast.packedGroup 6 0x88c6e840058a46005c0428083010e00146da94851b71001600b80890106021c0c380051bb2476c6fa400592be005422186a70312061c05785232ab6005c0408083284e0fac0348d57008e06bc11f88971faa3aa41d5800509be002a00ac015129e01a60628189002e0204058941707d618a4291955b034604ac3ba81cb048247647f3806904f102c600b85230102022404180870a0a376412080b10895005604080170a46556c00a80b18256068a023c6290112020c04388cb008e3764303879c808f18a41f486091fce09da00ac6290312061c0b48047006a072c12091d92636232c00a40478c5206240b481870066011c4bf40af887a4efa034c6a51d51005e00b862d29be1bcc735806b00d204743ef80af12ba24d44c683430d1a215430f89b31afa099c3e840af8de6021404484f30a621ffc43680af12ae411421a8e4b120102be042808909e620043d48087243e109c4954069810a022404389611362018c01d9207243d005e12380a7015e02c405980850112021c00b8069085625844d880630c36145c90f80d90f4e19a427a4069824e271200bc0ef002e026c4e2861b0a4601a44b08081010a021c0318343243e1ea44378d2308620fac2c581130b92112c2968ed5208a244a089c629010a021c120824319be3a1499186e119fa01aa034c961010a0224670850d0a1610f4296806b0982018a00bc0690dc61bcc00b8113030e062404cc099013605a430686130482385c3ba4113802e01a43798195048e064c089842b024f0214044808712ca251c4db902d243d04760428087215204744ae921f126904763fc8085011213ca089c0a7000202bc05880b3010a02244b089c51362018c30d851701b21a346728cdd023a336a00bc01700d2257c37986e3032a026c08993e90a0a1dd41f4816903c607946a586a90d821afc91481748227044c034801704ce35f40ca81970132026c4af812f0a36021409389b3278a2692097c1931fca1a9c43d84b9145e035451b4127832609547f282670de6049c21886a52a8e190432194750de61b2c3639159017205c2093c1f30b6e049c2338379222d049e28d8089010615f41ff83991332262c097898c822701a400b82671afa257c37986e30136091c05380af016202cc042896113be26f434581131362145c06c806282272584042808727d214143ba8d3d00c60794318868f1dad005e034895f0de6065404d8081010a021c093801712c2277c4de80630d160d0c90f87a90dc201ac28b8139136254748a58774802f0204034812712be1bcc37181950132026c7538113006600c42c883eb06fe3f140c982510c1209fc8988ae10bf2005c13d427fa2161b1ca3a42518de629aca744113810201a44af86f30dc6026c08994e904a21dd451c83ec84a3026412891d9030e0fa44658fe68227065c04d8241047e182c01a92df1f92044c34386bf1d81049e04d8d7d174234bc12083790d8e049c1d2427b8e4a017a034c19700d1002e053800b0106021c67b8ddb0e82375a12cd55d0da1092646c869d067907ee49388fd272222f20fcc01d13a9070e438819182c241420c6d109110e0c720bdc5950d6601fc21385950d6600340bd818d03e2002495e81391222187c1c582f90c524d9403186b7108a213c40987a10f6a16740f9819118724c7c5d941918d6600340bd818d03e214a40e1806882f7187c06881f1031a05ec59a839305f22d740c88a248273110421e843f04aa04e401a41c383221bfa0c6c17b00760e6403585950c3e070c143417b884e1654143416386863edca5790590edd048e291881518961dd207fc34300c5034607f82b301a103fe07f8fb501a103fe07f816301a2091c2ca8123269e14a409d8d35119e452c81e8f2b03f6028c4a78350824703fc0b180d10c42048c1a28f2482471a4431082470b2a04ec5548473050e07d425d85de81ff0d1c06881630a521a4431086b725622114421884f0f423f043da813b02f615cc86f8123278e02840ce819102fa2bd407f921e82f71a4431083472562146c0314163848e1c22091c48f0ab64152068c00d01a20d1c2ca83450d22341a068c69100d61884958406fa07a0d7c95a902100120e7c0918051a52218bc4a1863d0069002609a84d9256a40f47da843b23ee014400484b7031a0342004d1f729f640f421d8fb5256a014413d914b00de06340b1800914ce05ea0b1c07f02c628b20c6c78706ee0e9c02e804f1d822a12037d1f708763ed481e8259256a014413d914b2ac606340b1806f06ee0e9c02e81f9009e0aec2a4406fa4560d3c03f85fb00de3e420c6d1f7241e4b3421d805104f600268fb94fb207a483c0c68fb508ee09247498f5f1d6a3d847ae8e230ac61034004427b81aa0554068c4b7171212ca028d20f23ee4ad480b8051037621f2028d20f256a154c20e8fb50f0e42dc8fb843b08de0344373827b074e0144514807e84f70df43064259826a40f4685808b1f6a10ec95a84d91bc635a412c94fb2296015c80b803506ee48ac03f85fb105909be7ac83db1aa9098e985846c83f3136421d80210ea207e43738fac84b32a046b44255806609463148593048208d2125cbb9199a2b146614249a0ca429c1a7906123723a744bd42358c1e443c3094227a9e635c413a422580d6086630f8332813b17fc2fd863b0139050e0a18c648423))))) (q (q (q (ReplayFast.packedGroup 6 0x259402380010ba2258c00090c710863f0442287a10c321a4416c8081010a021c89083411a4618c433a8431112247647aa8fd6808f0004042808712021a5c35b88450f4246fc493400b80161be40f3888c802b01344b1400b8002002c4b1817b1c562232005c88d22320002002d21f11b900060068001111a00544408083010e21fc15380050db601ca002c001001a223400a8881008e22543468005116221fc15383470016020c04393df1fc21ebc310878d114e095c0f987d0808f011c272800a808f002c000804711621bcc006888d10fe005444082a7068e40a48278431110a410c444404780020034446887f002a22041538083010e18740394015800201bc451804700161bd400a8001113a021404491bd1c86225444d852504c501be00a8001010a022444e84f3008f011c4004015801a000400a888c80d31a2c39040178d163e5a00ac01500160004444801706861ea43d0886f0f5e42f444d887f20b203ec45840158c52002c006801500de258200ac629001600540378062802b00540428087243e1e843d783430c52002c034806f8dea55b2034d05911910056314800b00020054034899f114501a6ab689c4808f1ea400bc001001a02140438889243e223200ac6f30dea2712005c8b90003002c3c590a9001a00044b38085010e487c4a5400b8002005447d800b001a259c041808702f2278c00e89d511fe235200ac001129600340008967001600548548343002e26bc037899b0d1a147442a911d0c3e07e44f14017800200543d187e3002e266c9c68986802f000400580150f4e1ffc00b94731371005e0058001001a021404491bd133601bc72189ae802b00344b38013810a021c90f4005868e020c0438004801700040058e2b1245002e00089cb000200344b3869d010a021c4a5879f0aca0cf2000c00d0a8e0002002c61d04b90006000832b0002002c0428089010637ac0098e948003002c00280850112020c043834f002a000446e8e971e6e37d40cb9221128e0aac7a3828b05990006002800b002a0d3c04280890106021c90f87a50f523a5c79b8df519de1e3c4378197032a38b475f8001208a1bbc023869902f210c432f891e80030214043921f0f5221bc3d387ff011214b4000891309e642f44869427121500062968085010e487c3d4886f0f4e1ffc3d2878f0f461e6c044869d24de18c400088f109e642f4476942711d5000616a8343014e0004041808702f2005c035855f089e193a00bc6e10c2e188490881ef07a2274a00ac08501122384493896112020d1485c87a70f521ffc43784f3208a42f44ae852d284e256a005c005010a002c2968017002a23844938901068a42e486d9044802b005c00a800b0a5a001404280890106021c02381fb243e0cf43d287a70cde1a743c787ff09ee180c0bc890d29be247a023c085010e092446e4017802a002c4af86a901020214041939f024a0cac16c8c9b1b6e4a347389048802b002c4af8085010e00541a78e84802b0214043832f1d05004e0ca939e8017005c009819500164e7c19a834f010e3cca009c00b0106021c6ea8015069d002e00b80050c12386c305800b0026011c2f2843123de3e9a023c603032e1ba436386c90165004e005801725c2020c6fc400b8c16001400586f31d86091401980dd1f09002e009800b000a005c1648005008e4b8404180af0aca01a43248dc280d3011c26f8068815f020c2b08df68027182c30180050c12005c0cb80b10dd2011c7098565015e02cc36480128167518c87840af89be1b1c50680688017182c30180050c12005c00580b3032e02c43748e130aca02bc093818723b63b1a059c083000a002c3048dcb0c12020c2b18e0b010638343668df0815f28342b086c71db901a629989ac802f005c3048017000a021404180870c06182c0578dbf19c63a7c03480b11c263a44324812712ca251c2918981067a1a6c4d640b18de6198476190e880d3001402386f301be01a2057c0170c16180c00280b1015e011c06f89bd0d1601a2057c0850106159421580af0cc23b0c8748db2815f049c2998523015d02c637286f3008e10ac0938533015f26044d64047810a020c04380b2802f00140428083010e3a2400b80af0162011c74385610167258403188f1138a487c8e68178815f001437980ae8163021c0428e8d000a02bc1648e810c9223e44b282a7014102be31294df264a1842034c0850106021c4b0889300c623c44de921f0c421e943d4878f0dc205e428891d11389005e0428087002e3a22023c6c71d15005e3188005010a021c73c856500170214041808712c2018c4788ed7243e1a643d284310f1e197c0bc89c4800b002c00b80051b7a020c04480871bb237d48a98ea28017005c00280830112035c6de92df1be900160058005002e011c06b80d5082e0d4c0588193015d011e0058005002e011c35386a90d4a0d3ca7880b1032601a2058c017010a020c6dc40478016001400b8fe507da28bc01880470326517c057c12f00d3020c6fc8df31b52121c4d085311339011e00b8085010636e41828db68017001400b808501063ff400580d5036e06ec6de819b1b66368c7f28dbb0a9a11dc126816b11ae33d2005c005002e1a047fe8dbd1f8a48dc686802f0d0e154c041808901ae108420e858b001610c200ac083010e0cbc6e9400b9bfe) (ReplayFast.packedGroup 6 0x6e48c291db04fa0a747978f450476075c3c18771043a21442db83c51e7d01ee0028c8280c30014006805d93fe07da01bc0210d520b64447831c80570034015801b0116559c4729455041651a2010c005001a269c16481f70042559c79d402181b200344d382c9000a07dc16c82eb00061aa400282d9041208042d08f491f7e15344a98f4080070b6419482eb06520b64176812100b23ed400186ad000a00dc08d802100f638ac02f800d1ef201740fe820510ca01847a182af12aa304c67d8e2127e5018684b8c76800700dc010807b1c560ca4002805f05b20034a3d800300ba080c10282ed1f6a17d409080c91bd218a42288985067e06b4179405d859207dc7a14037800a00dca3d837b004201ec194800d1f6a000c7bc84c30df2054c054862511c63dc4030847b1ef900de4b581fd1e7240ba010c05d132a0ca40068021013e02e40ef803705b20bb47da80590242058418f9567001e360441d80f71c420e049a484e90e721be431692570dd10176010805d013f0ca416c8d7e80bb0ca401b81df00420b6400682ed1f6a04840b0831f2ace003c05380f71c56001415a811b00be00346989031022e024451e403780420ca40e1402180420ca416c82ed0d5a1aa4357867b0652001402f800d02d604d40b0833f09d20c6c1478037059209b44f340378d5a1abc00686f923a202a492b402186520c5c7b14005865200dc01083b5231a00dc01082d9001a001405c809f00ba41440ae816b2662052c06ac5fb003a17f204fc2d922a6085202ec005231a02e420f894f05b200dc01082ed02ba05ac09a8e99045900de235809f065200dc09f802105b201749288945023204d40b091610d521ab42fd80dc813f00dc19482d920fa00dc194813f00420b6400680d5013e405435482ed08d604640b0812901bb3dc46b083d702bd027e006809e81ab0b643569015013f0ca42358a530b52559c7b1405b9fb2088a01bc02105b2003419480370d521ab402d9153000a0bac0948ca080b70ca401b86ad0d520b64175812906523d8a01bd09506520b640069153000a05c409a805b23250086006802106ee344c04f803701aa0ca484a95671ab605c206ac03700420ddc68982d902ae053c8fe805d05dd00de010803706ee344c16c800d0652055c8dd93e702da313a04fc3771a260b6400680050222454c192403786ee00dc1bb8d13001a05b484a4037878a0f0c10f841e804300dc1c1802105b200b4019809f1c4200c41c0918707920314002832904dd027e01b838307020084018802d00660b640068e21230e05b41e44037865200da03ac4450b06082a01bcd13006e001406283c5078601d404f83ca80eb0b648fc8075063900de16c800d239200dc06a90090b8a174ca048d29037212944c1835281ab035416c85fb078e0f1406581c881ab344c16c86f3265e413c1e3849f092a0c3201bd1c9006e03542fc83c7078a032c06cc159193503568e48d1305b2003480485c50ba6502499881b9094a215c1a94037a392344c16c800d0bfa17fc2c192310ba607b417094090592559c3b68d17006e348205dcd49044d003e341858d001d02d66bc953a81670b2495094eb015e04dc97640b1818242fc2d89456815f02bc87c81fd1d9502be101926881530f2493086ab01ae031499f40a783be01647a44095820604d43f640898de617cc12c408785b630ca042c39915a9020e9d393991649020608a8e6c80e70cd40e8406f842e019e19a8076808b0dfc1c385ea800744c46f78073017a031406d80f31e86019c03e806f02d60574001824704a6262477c81e11a0613b46ad40039d7239647bc856b1bde06a475b81d9000601143b08f6d0e96209c8dd406f80e6019c75c80f3018644c46f78e2701063d8c0408e5902ea06a48d992ad00dd02066f78e271c8e1cbc3b181651ef2449c0d58f7d017625e203ac4a52b09019e7b88073080a3ae40798f4301b6030c89880671ef215ac1e9805f0102057472c848103d606a403a80b481033ae42b58f431bde389c0418e470e5e1cc43b187dd01520abc8404067800201cc20280671d7203cc7a180db018644c46f7816502d6396471381a901023df4041806f2366391c1ac82f50e523d8c407832305063dfa041cf431bde091c129898924ba3be2040c1a90aca0252039d1a51eda44c4628406fa26205ac6f7925b1375011e3138e1080271a74773400b8d1a457a004c00d00110016849830680030004422806e800300143d08001008e17440398013010204d40f987a100e61fec409800b06b2000435980850112002430f89330b3a390c1c588cf12690206000808105e21a1416c948d02f50206000813b009d011e02387a100e61e3400580830026237447f88bc80e7002c042808700e5011e3c6800b0002020c043804d03e6004c46e94371179004e3d0801300150016000800b0d12011c053851d015e001402688f5068e188c4114005810a1e340f980810f42002c0438004815f02143d0800b0002021c2e88072814f1e340008993009a07cc04085d111cd02060058083010e0d1c12f40478f9e011c3d0800b010a021c90f892e80e7487c49f406fa18e0002023c0890106187c904400b801a002a00ac6ad283e36bc01a400b8002020c043800b12ca011c470861d11820aa486388450f1a096c0f981f50029011e44689270016)) (q (ReplayFast.packedGroup 6 0xbd434c807900ba085c04481170042046c3198831055220cc41787790f36207c7e08233277a17048b181f30af619d41d7852d0b5e0c041d4813f090e001c57e837a811335cc40d88110f2e50440068bbe80ff197c08d40798c52189403c407b812a017203cc00d059207dc001800d027a0172030c42b18150176030800d1c3e000c02e85d100fd0186030805d00060a1a030c05d001a000c2e8804d00e207cc0308b1f16f21a5c03c811b1a8e4ae43188845297a1e3454e4079801a01840138a3c80c3017403885d100c2046c01390c7109e1ed49ef8a0280c301c486381ff109d01760068c1300ba0d0c5ec405d800601fc02e811b001a304c0018b9300be41643d787a10d3a0abc97e8631297a08e47db8bd880bb017459e800d0006017c6098b93054e00e43188bd900fe0d3438d405d80ba297202bc00f00ad017600180e100fd00b6266802c80af520c1028c7d0b5e161c6ad405593fa085c5074047a24218c40994021801a051401091650be61c1c91f83351ec5009635d830a804317cc37983ac801f081400180250f2a003c3288659170a015c90d8294801f00742f9800d00aa009c3ca802500420b0c8db852b0e660a7c3178c7f0b3e01342f6834f1c7222ec023946509fa0bc433f820f095e28a400740218c5e009400685f318fe17b4026802700ba2e148dc918f13f6018477280211e1101861f98217144d015631785ed00aa017693f88c71ae253a433040558be6009c00e804d0be617b4003810900aa001c1f98217084e2e4a02ac04d0be627ea012c0250b0e27a494f8d5b03b9007e02a805b195a18bc4d482050ba20fcc02e84c5003e22fc19a834a80bb016c65680550ba20fcc57182050c5e00342ec8ae1066a4bb404480b318fe34da02dc61f00062e8c02a805b196218b40068c270d160174653817b07e629c4a6f8be7193e0d0c562405d80aa268c538405b95c6003461382af00b6437c5f3405b95c60034613861900aa1a2c3d887ad108e3f0486383f30c52016c0758be680b7144490a8ca700d615742eb9045174501565a6800d184e2b8c9ef87af169a003461382a700aa32b40fa834707f501565a68055003a32c402d84e7037a29c202dc05b07e501565a6805507e61a441108ae3001a309c2b98be680b701340f98691001a03d46134055969a29c40068c27068e2b8c1538e2b1746015431592ff29be0d8202accb10856329a01ac0350389012e37a83350c0900fe2c187030bc500d601a8c21009600fc0358b1516ea3c92025c035184201540f9804a80ab00fc01d80550a6630542988c170a5a00d4610895900b3013c40a85230a9609cc15d4055806a218c610404b80aa174460d4035806a307455b81450095015601a8c1d00aa016c2be86dd0b3220443cb805880b700fc01a8c1d0afa089202ccb7b1782504455b405580aa05146104055806a237c60e403f80aa00fc6104055806a307455b8fbf009701bc5bd40358cbe308401a803f803a306c01bc6f90006079c0f840358cbe00d460d93831842174402a8a3e806b3084001817a803f0e7c00f402d899e00ea015c2170b6e19fc34294c9009500a60fa81f3160e00345bc802905a61a0c5b58e0f0686046c316955b0a2200ac11c83390f5201a2015c69904ea0a7c97e8631039900a60f98078804308c46a0400180021c2a00dc001258d0056000873c801f2f640068c1306f6196c6cb899f0285000e19482d905d6000c02c905080070054001829b001e006c2fd927f0b4e1684307401b800a000c00a829b03be006c01582d90d5a171c3438f491cda042c001801505360b64356800f251a000c4418e390bfd006e047801b005200b4010954700b500ae00a800f00060b64006802b140a46342fd81fd0406171c7109567090500ae8288015000a0b640108483231a01640ef80751069008602f800d2ace25544729455054e3cea00ac41f05b2000c007801501aa4cc4356831d037200340b691db06a60a747ab9231013900568288005002a003c715802114ba013408b80d114050086002800d002a25cc08c837b001e000c09a84e90282130c0358f6b0d3602946f683fd250226ac5344015801e000c16c800d05da28148c680590bf617fc0fe86ad26620c740829567110600d2007c2d90d5200848c682ed00b2005418e800d2ace07f41908105006a46540dc8a05000624a42fc800f21f64c0a00ac021231a000c14d8a05001a005437186f322da1f942fc4015804246340028a05022e0b64354800300be003401580d324e6008c2e3811b0d0e3f3c00a86e704e24a3c6988a3d012222647b440158042463401580c705b20bb402c81fd0006034c93985c7002a0a6c306402b8d520b64006802b21ae0c7a015c6a903221b4a010c6a905b2003401082c90de64cbc1758003001a0b2432b870705b20632010c005001a01740028021022e017c03081f5001a00dc354800305b20bd4775802b0642392441a8299053616dc2e9835326463d1479f81a51e82121c8ba402b8042001408b805f00c207d477589970e76003401b915302da00ac354800305b20c540dc9185000e476c14e8f2f03ae01ec01f913d113d00fe7a282f51e7e0b7c01f8edf06e63cf203dc66d00050186006803722a605b4002802100561aa402f82d905ea2c7c589807b03e6265c03090df0f621de4119820d0642) (q (ReplayFast.packedGroup 6 0x1ebc854816280db005c345803d0de601b4316806f2ab6465c28880850c3e2ab41a180719046215443390a90c8a3eea037c2f500de16dc10b8067002d01be00b806d0b3601bc03680170d3a00f4aad85290c2a016c1a18bee80df197c00b406d802e1bcc036851123a101b60378017007a01b4043808900e22d4a043c017007a2ba4038c4e7030501be07d801680db1564345854d00da2d1c0388ade80db005c17a83590a660cd41a78f60802f005c04f806f048e00f4043802700da431a037c06f014a027c00b85d117d901be00b8061007a021c05289a3013e029c0378ba9196e47ec64e8aeb207a4a5c6428cbf099617da053c09f001a021c01e8027185d029604f8087007a009c5aa409f810e005c0308625007a06fc0bd406d909e1ed4006806c810f01840068017011a30cc0508bad0d2e1adc4228843109e1e847e087970f6a49bc82293df082a2fc494b8fb710ea52ba03fc5850c4e08d4013925d01ce2642037c5d1002d013e86388450f424484027951e80cb0e4c0144017807a01fc00b935527ba010609d84e308e5005e03f8b5915e2005c153806e802f005c03f8b5917e60d140328cc315e207d430f868b00823f4c88183f2802f01fc5ac8bf3068a01946618af103ea187c66482a9002e400c3c883f504c101fe01e8061010e322c81e807f1945021e5f9808715e20194661861f0d1600f428e809f199203aca2c8c34813f01845d7808717e600f40328cc30c3e1a2c3169459019a30d2043c0651986021c645839927ba07cc5f9861f0d16027c40b8a9900dd027e0328cc30c3e1672048ca0702fd021e01e903d1946000c03fc00d175e2fcc01e8c3506860a4c0328cc30c3e1a2c65e93550d450196032808d199101be0068c3480cb009c01e40619c5600f202bcba900422eb2027c631015900f6014804f007a015c661800d186a000c5d7806114561a74578839300b71a2c30f80691fc23eec80187190cea332a01ec02900ae018404a833500ca12ec03784bf0992016c01e8c9d116632da02dcadf11662ba201ec335000601fc011803d00b6019c10b8b9e80ff00a41ca833503a201ac65d8619015501be19a8095000600a403786a50046222c644842d0075019604a806514bd01be56a8b9500de321a032c335012a00a4030807f00ca467446980a10046240c576406580fe0cd4006800300c2290c50f808720b229f4011806500ed021e6c687ae8107187c339407f80ae29e203cc083010d015e03c929f0c5e013c046807f00ae332203fc003011a01e4010810d014233140378bac80f301e403f808d1b5901fe0068003005201e421482c916ae028461982db00fe4d04047c34f19d502362148028811700340018af101422a8455d808304361a7497e8aed0c6217bc352803e80f3013c0108a7e80db2bac5f68b550ae630ba027c0790d22013c0f9806d011a022c8cf8dad206a0aa435b88450f1a22aa046c08b14ee007401b8d94811701b40308f2480db01e4030806d0db61a449fb807f8c462d5a036c0790eee191c036407b8472185c318954480f3174400181f11752003400d406d801a000c03085d100da04044f98a1f009a07cc2e8806100f2290c1538a0880f3431c42787b521c60d6c4ee406d98660b6c0368bac80eb516c3064065842e29ea030c363001a290a00dc2f503e2291c03082f503e21a5c35b8845109e1ed403a87a113ee0844543946d04723edc51a40158f56202c00a801b00ca0bea030c2f500c101d681f835a80c307c434b86b710861e5c4fb94111469017ea79954480bb013452886b30052000c102820104124a44171834f00be018403a85fd029a0172030c02909d222a40c283490299017e01480d500ea0d2402ec8a902de143a015cf5b005229441e68f58805300a402e802b0dea0cd427386d30d4a2964015807928420172015c003001a0174015805f0cbe018408d405f811a2954015805d00fe0234047808b00f6017c075806280f701ec035408f80ba1a2c3468117028e00ea046c08d0056017419a802306861772046c08b0056017404a833500be01ac011811b055e081c7f081e91aa5022e015805d011601fc02e86190c3a045c0868b0681171b741ac802b00ba1a9434e808b011e398c2f781f7011a00fa047c65f00b9022e015808b00ba1a9408b86190b5a046a045c10d00b900ae03d806b00522e3c0068c0f0056045c3458c690d3a017c30f808b06862f52045c02900f201747f0824f055e318c52c94df0235022634580718c424d02015c00d005231a4015837b0a6601745c78c0f217a219c52c87e100e2051c19a939100d6313459c84bd07364bba015c05d00560254014805d0dee303c010811b00d631343468071055e186ca9f8bd48057022c02e4029801a017c015811b000600a47778b788057017c02e8029011200340018b79177e50440158799001a017401081170d161bcc03c861f1046073c6989197180900a602f80890b6e000c04881170afa00a40f9808f042e2dac1a182188053000c02e805f0b6e01bc1ac8003069e017c02e8029066a3bca048c05d0042383c08d408f8006019c02e40898a220174044808f00be00340018b79160e383caad811a811f017c17a85b700de0172045c33513910226045811b01120034001805f1c1e2de2045c08900be017401081170342000c496408980be) (ReplayFast.packedGroup 6 0x33541a189d70f5e1eb43da87a11f82348c1f9858b00720fac300800b192a10f42b38bb90d5a3b544a4902105a632bc19d869b02fa0b1c3774039a34232bc34d86ef0dda14b4318904d299a002c64a4037a17a009643387a1004900b661f8aff27be1eb47e087af0f421ed461f83470ab2188c28d800b10463254333866b0dde3c0c2968453045100ae31692f4804b38ac09688c31771007e012802b185200b40158c29004a00dc32f801e806f2ae410b85b705ea019c012402d828a2df2015c647005600942158073184500ae5208025004230a431394210856308a012c0151855005e4418450802b000c00a804d0b0a4a443598017005616a40168101003a0b4410482011cda003409a88cf1ad21ac42a6868705c6450c0128f60805b005400b804d005616a416883a904124a4410085d1001a1acc01485fd007a00dc01c8a010d221adc425877b0ba20b2402685a905a227ac154802c807300a400a800d002e00ac35985fd006e01340f980390d2203d201cc029002a003400b802b0d6617f401b9291009a082410083a9007a16a416885d113ca1744164804d055e00b43be884f218d00de948804d041208041d4803d0ba20b242d482d10d22028435b884b0ef6292c01682a7142100b62d481f3122a08da015c017002a013431392910ba200343598029008e506c73886910d6e2114421884f0f423f043da8037011a00ac5258d3500fd00ae9ef8b0f24de18c4a5e82391f6e2c6a00bc02d002a01342e886b30056005c2fe402b8c4e16140784017802a005c0068039009a08041049291007a0d3c015403d8c4e0d242e58a1a805b00f401c80150ba21acc0138101163a431c003884f0f6a00b49ef8054807b00343488029002a174401a84cd0d6600f42e8800d00521c442e88042807300542e8800d005200e401a803f0e22010e14b8429165500fe014800d002a174401c8035099a1a44359803d804e04047a8803d099a431c42287e10722116433b90c710861e5c4f58951149100f658287cd0dd500e600a8039008e003402e40398072431c4218fc1108a1f8400a804d05c6080410486270b0a174400686b3005200f41348d2b0c46186c937938d0c622d3c71c82911c0500f6863884f0f6a10a49ef8b4316560a5a01cc029005a00de21480a0805b00542e8800d0d6600a4013801d23c63fd401688f30c46279200ac01502f607c40d38029002a1acc0bd80370bfe00341d190c7108a204c0f8861f072616747b681f3275e0c147c34015807e003400a803d0a524af409d81d30c52068ca7d809b1d4e37a403a401b8d0a020200ac043001a00fc01490c71086213c7e087970f6a26d41ad835d0096006c01c84cf217a3d3c81e8b4b002a493a025c3371545010e006803f1702006c86388431f82069c81e8c37217a309201fc00d0d6600a401e803f006a2e0455e84cd0d2e431c42288430f421f843cb80430c5247847e18bc50c62105416a929d2822071c17e81b1187a08342c595472362013c11c85e50dbe0d042ff94b70c8e06fc31c8c37104a14c4a884043965226d40c7403f801a00a401f804b00861a5c35b884f0f6a210c3cb8fc1007a43541ad8a15007218940df84cf00d623cc00ac1c1142a191c074926f208a108c14180150c72062c94b828c8087012c0068029007a00fc34b86b7109e1ed442187971f8221143d08247069e0e8c0218bdd15b249bc8228fb7295e4164a0890c880871acc01484cd07223e1c2ff809d1902010a025c04b001a26d2025c343001a00a401e803f0d2e1adc4218fc1008610a45fe4043a4de18c48ec90450a5a250431481bf008642f42988be5000a1dd41018058807f00f45cc8aa3218e133442787b516e6245c8f08fc306ba0d6c9ef852d035618c420a829f01d20a0c586800123b214c40918004807b006c5114039942a18940df8b5b15e5005e31381b300bd001600b800d000a00f40148547084e30b2002c00500722bac0308ba9007e2d549c8852d007a005c5ef8005007200a40368017196e10b4025403f800a00e40368017010a00fc025c65f198100fe00b803d29ee001401c8c850d1a2bac157806117521a74036806b17da0d0c075871b00f64bf201cc06d00c2005c08685ef00de012c01c88ef0d2900e6037803d002e051c02b806100da17bc35280390c6200fa037c017004201b408686b3152a0d1c045404b802e0d64036804b0a9a00f40a380570042043403c81e900de2d4c85583351e8101be03593910626349463d405780c2005c036804b000a015c0868b090c3a2a845ca806b0d1a03ac5b7406d80c2001400b833500ee01bc0369135175101b600b8335007a0d64030834f00da03f2037c35900c2005c01e834f066a03f40028aeb00db0084059820500f23cea002c03d1c5601b45b7803d1c5601b40028017007a1a2c1ac8aa1069e2c2431082a703ea15cc9a081a10f5e14445d5878d0cbe23fc164809304ca068a002c029068601b400b800500de2e9c04a8b9500d61324041406f802e53dc01e406d86b20bd400b834f00da01bc03c82e8810b025400b406f80da01bc28d808d002e00f48da844d197501be00b8095011a01bc036869d19120e6402d834317e101be0378adf0c3e005c345803d155a0d0c35194f715d101be03680a10c3e00f4123869d207a02140878aad0d160d0c41188550f32)))) (q (q (ReplayFast.packedGroup 6 0xdc013804b0056013405c80dd0d1a1b843d488230f3201440018084809b037434680870172208c3d7857300b1009e013802b0122012c00980531f1e004c015804d0d3a0344025851d10461b843cc87a900a20e6402d405181a20294a08951f220603c2026c04d004e3e3a026c02b0122034402580510026014c28e804c80a701fc01a80890f2601aa028c0d1003a01ac026c04d1c5601ba026c02b10461ebc030804b0ae603ea025c02b009600e4026868d068e002c28e87a90132024402b80511c56011a028c3471046219c93782c12a3e18c40be82390292014c1c4402b805603540638623004e021a015c0cb0c36185c36e80d3001a02dc0568051069e017c34e8585014208140158ba118fe08e4a8f871b0f461e6c06794ae80a3014406940cf845608bc69c40cb8c3e01e6009800f840a003c6974051840a11aa024cd2d02363af2004c0950092004c006868b207a395405c80df00a2002407786e101ea1ed403c93df013d014602480950012031a024c135012a4ad406c8135009219c42d49291019d012609a8d6909b204d48fa86e5256a18aca0d83a1020a03942d1804902e604d495a862b28360e848fa86e5020a0254072802702a2032c1aa805119d9032e06581b481cb18ac9c18cf315f6162422b8a4f2356401c0aa811081c3144c298834301ca3f2c33780e8816f186c04e40ad8c3601ca03bc0910a52149c084861f0c36004c01380d5006601dc1028ba10716000c089896f00bd024608485270a52024405680e701fe02dc070868d0cce00e403f86ef25f615ca07fc035013e1a3456280fb9c560212073c0ad01220424294806d0d1a038205bc0ad0122042429480b701c21a34333803300721bbc97d905881c3144485180e701f502de04881090a5203847c78013016e02b4073c51110aa3f04851866f01cd00ee01d808112621a3421a80eb0d323f7403b8e5701e102b60488527021214a42888531013e018c01d868d01fe1b843da80812682416403c807701c2004c05680b681ff187c311861b002601e407080768123149c08480ff0a621b9c29380ff01a214a4084810d00da047400980b70122029c0968e2b005a01bc8618181204e0b4c24b8290823b03842158072821b149c07f80d10686043400980e108560272086c3430a5200d429380ff02120e6401a8e2b010a3c044b740ff81fe027a056c109086a187c293868b0a2201a442a87b51f82039c000c5310a7a14ec056809f03b6437c15082ad0001039e28886e71fba1bc4318953c816f03c405b80f10c3e037c2888065093902de28881090a4e14a405b806300da1a642988beb23ba204205bc61f016e027c0738343093902de34c861f0d16093c88a834310ce02dc01a410ba7be0282030ce2b00c10016085810d00090096082802480530f84014411b87aa00a208cc3db0051045e1ef8028822b0ecc0144113899200a2088c4eb0aa5043e2758fc4800b1434002410d87d60012085c449000904262918004820b148400241038a3e0012080c443000900fe482803e8043008401340fb8d3203c2072d0f309e1032628d808081730394064870d017103de006805c81eb109c01440f3808e1a8c02740e990ce1bba00ac2d50d3a0d0c4118855214654fc0ed8799215214f429d80e905fa0a147db4013802a004a078c01507e503be00a944881cf005453940e5802a28aa06fc01514c9037600a82ca81b300542a440d5802a2b4a069c0150c01034600a8716819b005469040c9802a45f2063c015224502fe00a9350817300549a240b3802a22d2056c015138d02ae00a8cb4815300545d240a7802a2fa2052c0151791027e00a8c3a813b00546214099802a27ea049c0151509022e00a8a8e810f00545094085802a2e0a041c0151739020600a8af880ff00545a2407b802a2da203cc01516c101de00a8cd080eb00545db4073802a300a037c01516ed01b600a8be080cf00544a64061802a2c4202fc0151779017600a8a4c80b3005451d4057802a2aca02ac01516a1013e00a8ae6809b005454d404b802a2b02023c015154d010e00a8a74807b00545134039802a2b7201bc01514d100ce00a8c98806310f4002402b8c5209d40728278804b141c00240138026003461f401380262a2c57f8025000a2ffc1a1890719aa41643da802b2072010c64a85150c021b82015caff17fe004c545890719aa0abc0128caf1a3e365a009ca8b004a00141ac8ccd0452004c657854d1c561a6c21b90bd1772219c43487a10ff624641f18bff069e0d0c015951f05aa33c4373823929fe20a2016c033033100965458025187e148c5ff802d002600aa016c02517fe30fc4838039007900ae6578037199900963c2802b199a00945ff402b86d600ac291945680570cc4371802b13ae09ac018844907d6123404c402b8df600aa008c02f002100965b2802d0a362d948918e2b004a0acc7c7402597721a742ac83450582092c35190a302fa148ca308cae802738ac5dc8bff008e33341ac89d7005a2d9481e8f8f00d6012c00285230886152c012852d0a1205f485c80130f5218c4370860123b209cc15d8122804b0094822404b999a40f464a8aff05aa011c23b85312916430c97f902710ce0a8415687fb10ee0f940cf404786862ffa021d0391f1d00fe2ed80be807b437c57f82af0ae633544cf8b648073) (ReplayFast.packedGroup 5 0x2e00580118022009a005c00b003e18b402c80b90026187c00d801300ca0092005c0010062005c00d801900260024488838b000600fc9f084bb01b218b4005802b0db6032401486ef0a5a00547538f2a8053219c434886f10261f1c3da859d005208c486f402b8036004c30f802586861a2c038401f81b2005e00b86f9000214940078003236e004405c80d1018e00249f080130d16138c3f54017803e00044e88016803f034c007801b00261a2c00880d1019a02e47f0401b81ee000400d89d1001e013200dc00f009a03dc0208000803300ac008802b0002074c019801f001e000c1a7802529f6036401a8e6b03a621748d2813b257a00b400d93d90a520ebc22783650cb2046c6a68d551a1235bc0768f2b02ce00640248d1d1ace06a407c864d0e86047a01ac003047900960158001257a04ec016801b1b21007e078811501e200040078009003e01540278e0f015618b407880010012013c00780030bf60092019c02b048e004600087730012010409d92bd0a5200fc8e381a3014603044a78097290e0044488810f22963aec00a402b80b2009c00b800f00261a2c05c80df019621547e0883f102e01a43d48647048e0004004806500064f842f490a30dda3eec2ce84110cea07543c48338802f03dc00780df01a602e400b80130d16000400492e90156029c075804e802f0004018801700e610aca498062802f0004018800f01be034c009868b01723ed4a49801701d6022a013c087001e017406380b900261a2c9a08098804b02ec1a7940d0151005e000800901e6020200ac0310049003e1598001801a0004007808b002a003c05c802b0d1a017404c80eb00b1005601b800f9c560004015800f002e01b4039868d00ae0abc00a80d127f100560158001001e005c037807300ae3bbc07882af00ce00540984017814a003e000800f011a027200ac6310c5201dc8d8954529e604b40d1809b04ce0bc42bf867f0089003e000802b001e017c04180470d1a1474075400f801e01ac000812d249205f471887a10f5e147401994a10071003e0008077025a00ac007868d011a00ca007c34327164a6a000c00100b2009c00089a3001703d403140018006009c007800b00023e3c0158247007a02e402e80b300290006013800b001e3e3c4d1804d00d600ac048834310461ebc00b8081000200ea00bc12d033a05f4070400b804e003c7c7802b009601ac0058035068600dc42a8091215238ac09688c30105002e0138079004e012c015839900a20d0c90e800b102e1ea42f480f128da08e400b8fb701ea01d200bd56b002d0146013804b009b03d404f404b8df2040c8db4027804e)) (q (ReplayFast.packedGroup 4 0x3f409690930162066a002c0052126492a002c001001602f4061807d001e1a9c45984df13921b8c3728005002a00440ae94db092612cc8ca82eb1cde336405781068023000426f88b30d4e000c25882ed259212bc75783bf0025001600080c1115a22cc35380c5017a44bc08881010022124c0ae82ed000a3aba009c0031506001a008c37f1d5e2162007c001018a0304007894f2332040c44c400f801e44c4001800d069e15c4008815d002a004c7ff8de4802b000c006834f1d81004e001800d069e11f45364011801e01f406080bd000605d40ad802f1cc9003e00080db0182030c00586c302d6139c4a7800f05da0004273800302ca0254006834f0d0a46a496480111ec23d6c208801313e227bc4fa84872181004e0038e931d6a394c109852e8023000c006834f143a2344510400fa26203147ff91bb1bcd002e001800d069e3d8a004c3350003000400587950016003c00e8011012600040048013002214cc021401380260044000800900064f84377886f0f6a03dc9ef809880270044043400f80260354007801101ba02e4411808d0f5e0274085807a8027003c16480cd0006023a008c0010016003c29480211d5a0b440d385ab226d002e00780110002002400b800b017e270400c8003069e03647c58f930c5a3ffc54891b10bf5) (q (ReplayFast.packedGroup 2 0x146aa800d02363d8c7ad8a91237628e48704011800225c400280131aa9003e0008971000a35540088f5b001e004e08b8176802325c4002811b1aa9003e9f381191eb100264b880088017046c7ad40098002035c0028d5500123d7c26f811902363d648dd8f5a8013001408b8d54800b00240009131000a) (ReplayFast.packedGroup 1 0x1066a000c00480b500020044007802312e200146aa800d000e00547ac801301c628e48dd800a802b25c400281191aa9004e00080230142)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34419 : (runProg 6 (evenMask 217) (s34419,get4 s34419 0) p34419).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1.H4 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z307 := (m.upC 6 0 [4, 2] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z463 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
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
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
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
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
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
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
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
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6145 := (m.poolC false [9, 36] [57] 0 0 (by decide))
  have Z6209 := (m.poolC false [10, 36] [57] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6281 := (m.poolC false [12, 46] [57] 0 0 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h14 h28 h31 h38 h40 h52 h63 h64 h76 h80 h84 h90 h93 h94 h100 h102 h117 h127
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u26 := (R u90 Z1288 90)
  have u104 := (R u40 Z2030 40)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s34419 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3741,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u90 Z899 90),(R Z4924 u14 14),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1977,(R Z5579 u93 93),Z1977,Z1977⟩,⟨(R u117 Z2746 117),Z7018,(R u117 Z2746 117),(R u117 Z2746 117)⟩⟩,⟨⟨Z194,(R Z4055 u14 14),Z194,Z194⟩,⟨(R u7 Z1135 7),(R Z5036 u14 14),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2198,Z5759,Z2198,Z2198⟩,⟨(R u121 Z2961 121),Z7332,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4319,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1365 u28 28),(R Z5185 u84 84),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2334,(R Z6733 u80 80),Z2334,Z2334⟩,⟨Z3317,Z7548,Z3317,Z3317⟩⟩,⟨⟨(R Z620 u14 14),(R Z4495 u100 100),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R u65 Z1700 65),Z5437,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 Z2522 57),(R Z6881 u52 52),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3519,(R Z7769 u31 31),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3789,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z964 u84 84),(R Z4959 u14 14),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u71 Z2023 71),Z5615,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u62 Z2790 62),Z7124,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R Z296 u102 102),(R Z4094 u14 14),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1187,(R Z5094 u84 84),Z1187,Z1187⟩,⟨Z2226,Z5793,Z2226,Z2226⟩,⟨(R u57 Z3033 57),(R Z7404 u80 80),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u90 (R u76 Z469 76) 90),Z4360,(R u90 (R u76 Z469 76) 90),(R u90 (R u76 Z469 76) 90)⟩,⟨Z1391,Z5237,Z1391,Z1391⟩,⟨(R u126 Z2380 126),Z6757,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3353,(R Z7602 u31 31),Z3353,Z3353⟩⟩,⟨⟨(R Z703 u94 94),Z4595,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1758,Z5474,Z1758,Z1758⟩,⟨Z2590,Z6900,Z2590,Z2590⟩,⟨Z3591,(R Z7815 u52 52),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3854,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u117 Z1056 117),(R Z4982 u14 14),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u121 Z2119 121),Z5645,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u117 Z2863 117),(R Z7194 u80 80),(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4139 u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1223,(R Z5125 u84 84),Z1223,Z1223⟩,⟨Z2245,Z5825,Z2245,Z2245⟩,⟨Z3104,(R (R Z7457 u31 31) u80 80),Z3104,Z3104⟩⟩,⟨⟨Z509,(R Z4400 u93 93),Z509,Z509⟩,⟨(R (R Z1473 u31 31) u61 61),Z5271,(R (R Z1473 u31 31) u61 61),(R (R Z1473 u31 31) u61 61)⟩,⟨Z2423,(R Z6809 u31 31),Z2423,Z2423⟩,⟨Z3413,(R Z7694 u28 28),Z3413,Z3413⟩⟩,⟨⟨Z768,Z4655,Z768,Z768⟩,⟨Z1808,(R Z5511 u93 93),Z1808,Z1808⟩,⟨(R Z2638 u52 52),Z6931,(R Z2638 u52 52),(R Z2638 u52 52)⟩,Z3647⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3879,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1102,(R Z5014 u14 14),Z1102,Z1102⟩,⟨Z2162,(R Z5681 u100 100),Z2162,Z2162⟩,⟨(R Z2928 u104 104),(R Z7261 u31 31),(R Z2928 u104 104),(R Z2928 u104 104)⟩⟩,⟨⟨(R u40 (R u7 Z338 7) 40),Z4203,(R u40 (R u7 Z338 7) 40),(R u40 (R u7 Z338 7) 40)⟩,⟨(R u121 Z1277 121),(R Z5158 u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2280,Z6269,Z2280,Z2280⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R Z7488 u52 52) u80 80),(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u76 Z576 76),Z4443,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1637,Z5296,Z1637,Z1637⟩,⟨(R u40 Z2459 40),(R (R Z6846 u28 28) u52 52),(R u40 Z2459 40),(R u40 Z2459 40)⟩,⟨Z3471,(R (R Z7738 u28 28) u31 31),Z3471,Z3471⟩⟩,⟨⟨(R u65 Z843 65),Z4704,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1842 u52 52),(R Z5549 u93 93),(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨Z2660,Z6985,Z2660,Z2660⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3754,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u90 Z910 90),(R Z4929 u14 14),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R u40 (R u7 Z1987 7) 40),(R Z5590 u100 100),(R u40 (R u7 Z1987 7) 40),(R u40 (R u7 Z1987 7) 40)⟩,⟨(R u117 Z2761 117),(R Z7032 u52 52),(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4067 u14 14) u93 93),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1148 7),(R Z5044 u14 14),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2208,Z5765,Z2208,Z2208⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7340,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u65 Z421 65),Z4332,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1372,Z5214,Z1372,Z1372⟩,⟨(R Z2344 u125 125),(R Z6739 u31 31),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3321,(R Z7579 u31 31),Z3321,Z3321⟩⟩,⟨⟨Z632,(R Z4508 u100 100),Z632,Z632⟩,⟨Z1706,(R Z5446 u100 100),Z1706,Z1706⟩,⟨(R u121 Z2542 121),Z6887,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3525,(R Z7778 u31 31),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3823,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z969,(R (R Z4966 u14 14) u93 93),Z969,Z969⟩,⟨(R u40 (R u38 Z2042 38) 40),Z5622,(R u40 (R u38 Z2042 38) 40),(R u40 (R u38 Z2042 38) 40)⟩,⟨(R u126 (R u117 Z2807 117) 126),(R Z7137 u31 31),(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4100 u14 14),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1195,(R (R Z5102 u84 84) u93 93),Z1195,Z1195⟩,⟨Z2233,Z5799,Z2233,Z2233⟩,⟨(R u121 Z3048 121),(R (R Z7421 u52 52) u80 80),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u90 Z476 90),(R (R Z4374 u93 93) u100 100),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R u90 (R u76 Z1423 76) 90),Z5241,(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨(R u126 Z2393 126),Z6771,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3372,(R Z7616 u52 52),Z3372,Z3372⟩⟩,⟨⟨(R u7 Z710 7),Z4604,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1762 u100 100),Z5482,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2602,(R Z6908 u31 31),Z2602,Z2602⟩,⟨Z3596,Z7837,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3861,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1077,(R Z4986 u14 14),Z1077,Z1077⟩,⟨(R u121 Z2126 121),(R Z5665 u100 100),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u40 Z2888 40),(R Z7238 u28 28),(R u40 Z2888 40),(R u40 Z2888 40)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4163 u84 84),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1230 u84 84),(R (R Z5131 u84 84) u100 100),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2253,Z5835,Z2253,Z2253⟩,⟨Z3115,(R Z7461 u80 80),Z3115,Z3115⟩⟩,⟨⟨(R Z517 u12 12),(R Z4412 u93 93),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1584,Z5278,Z1584,Z1584⟩,⟨Z2438,Z6821,Z2438,Z2438⟩,⟨Z3424,(R Z7701 u31 31),Z3424,Z3424⟩⟩,⟨⟨(R Z782 u14 14),Z4666,(R Z782 u14 14),(R Z782 u14 14)⟩,⟨(R Z1816 u100 100),(R Z5519 u93 93),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨Z2644,(R Z6943 u80 80),Z2644,Z2644⟩,Z3658⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3883,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1109,(R Z5019 u14 14),Z1109,Z1109⟩,⟨Z2177,(R Z5688 u100 100),Z2177,Z2177⟩,⟨(R u57 Z2936 57),Z7265,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u7 Z342 7),Z4216,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u90 Z1328 90),(R Z5165 u84 84),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R Z2289 u100 100),(R Z6493 u28 28),(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),Z7497,(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126)⟩⟩,⟨⟨(R u76 Z586 76),(R Z4474 u100 100),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R Z1654 u94 94),Z5310,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u40 Z2469 40),(R Z6852 u31 31),(R u40 Z2469 40),(R u40 Z2469 40)⟩,⟨Z3489,(R Z7742 u28 28),Z3489,Z3489⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R Z4907 u14 14) u84 84) u93 93),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u117 Z1911 117),(R Z5557 u93 93),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2664,(R Z6994 u28 28),Z2664,Z2664⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3775,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z921,(R Z4934 u14 14),Z921,Z921⟩,⟨(R u7 Z1995 7),(R Z5595 u100 100),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R u117 Z2769 117) u125 125),(R Z7074 u80 80),(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4076 u14 14) u100 100),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1165 71),(R (R Z5059 u84 84) u93 93),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2213,Z5771,Z2213,Z2213⟩,⟨(R u63 (R u57 Z3019 57) 63),Z7350,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u65 Z428 65),Z4342,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1379,Z5220,Z1379,Z1379⟩,⟨Z2348,Z6745,Z2348,Z2348⟩,⟨Z3328,(R Z7589 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R Z650 u93 93),Z4566,(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R u38 Z1723 38),(R Z5451 u100 100),(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6891 u28 28),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3534,(R (R Z7792 u31 31) u52 52),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3827,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z982,(R (R Z4971 u14 14) u93 93),Z982,Z982⟩,⟨Z2083,Z5627,Z2083,Z2083⟩,⟨Z2825,(R Z7142 u31 31),Z2825,Z2825⟩⟩,⟨⟨(R u7 Z308 7),(R Z4111 u14 14),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1202,(R (R Z5112 u84 84) u93 93),Z1202,Z1202⟩,⟨Z2237,Z5808,Z2237,Z2237⟩,⟨(R Z3069 u127 127),(R Z7440 u80 80),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u90 (R u76 Z480 76) 90),(R Z4384 u93 93),(R u90 (R u76 Z480 76) 90),(R u90 (R u76 Z480 76) 90)⟩,⟨(R u90 (R u76 Z1432 76) 90),(R Z5249 u100 100),(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,⟨(R u63 Z2404 63),(R Z6786 u80 80),(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3380,Z7636,Z3380,Z3380⟩⟩,⟨⟨(R u7 Z723 7),Z4623,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1770,Z5488,Z1770,Z1770⟩,⟨(R Z2610 u122 122),Z6916,(R Z2610 u122 122),(R Z2610 u122 122)⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3866,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1084,(R (R Z4993 u14 14) u100 100),Z1084,Z1084⟩,⟨Z2147,(R Z5670 u100 100),Z2147,Z2147⟩,⟨Z2909,Z7244,Z2909,Z2909⟩⟩,⟨⟨(R u71 Z329 71),(R Z4180 u84 84),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1234 u84 84),(R (R Z5136 u84 84) u100 100),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨(R Z2264 u12 12),Z5850,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R Z3119 u122 122),(R Z7467 u80 80),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u76 Z523 76),(R Z4422 u100 100),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R (R Z1602 u93 93) u127 127),Z5283,(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R Z2450 u127 127),Z6832,(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨Z3430,Z7714,Z3430,Z3430⟩⟩,⟨⟨(R u1 Z814 1),Z4676,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1822,(R (R Z5525 u93 93) u100 100),Z1822,Z1822⟩,⟨Z2648,Z6965,Z2648,Z2648⟩,Z3674⟩⟩,⟨⟨⟨Z141,(R Z3899 u14 14),Z141,Z141⟩,⟨Z1121,(R Z5024 u14 14),Z1121,Z1121⟩,⟨(R Z2186 u122 122),(R Z5695 u100 100),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u57 Z2941 57),Z7274,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z363 71),Z4227,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),(R Z5170 u84 84),(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨(R Z2318 u61 61),(R Z6589 u31 31),(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),Z7518,(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R u76 Z593 76) u80 80),(R Z4480 u100 100),(R (R u76 Z593 76) u80 80),(R (R u76 Z593 76) u80 80)⟩,⟨Z1659,(R Z5424 u93 93),Z1659,Z1659⟩,⟨(R (R Z2502 u80 80) u104 104),Z6856,(R (R Z2502 u80 80) u104 104),(R (R Z2502 u80 80) u104 104)⟩,⟨Z3501,(R (R Z7752 u28 28) u52 52),Z3501,Z3501⟩⟩,⟨⟨Z859,(R (R Z4912 u14 14) u84 84),Z859,Z859⟩,⟨(R u40 (R u38 Z1928 38) 40),(R Z5563 u93 93),(R u40 (R u38 Z1928 38) 40),(R u40 (R u38 Z1928 38) 40)⟩,⟨Z2697,(R Z7000 u28 28),Z2697,Z2697⟩,Z3725⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3782,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z938,(R (R Z4954 u14 14) u100 100),Z938,Z938⟩,⟨(R u71 Z2018 71),Z5610,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u62 Z2783 62),(R Z7097 u28 28),(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨Z287,(R Z4086 u14 14),Z287,Z287⟩,⟨(R u71 Z1172 71),(R Z5067 u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2220,Z5786,Z2220,Z2220⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z7367 u31 31),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z440,Z4348,Z440,Z440⟩,⟨Z1386,(R Z5229 u93 93),Z1386,Z1386⟩,⟨(R u62 Z2360 62),Z6751,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3339,(R Z7594 u28 28),Z3339,Z3339⟩⟩,⟨⟨Z696,Z4579,Z696,Z696⟩,⟨(R u38 Z1729 38),Z5467,(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨(R Z2582 u52 52),Z6895,(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3574,(R Z7801 u52 52),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3833,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1023,(R (R Z4976 u14 14) u93 93),Z1023,Z1023⟩,⟨(R u57 Z2099 57),Z5633,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R Z2848 u53 53),Z7154,(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4115 u14 14),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1210,(R Z5118 u84 84),Z1210,Z1210⟩,⟨Z2241,Z5818,Z2241,Z2241⟩,⟨(R (R Z3094 u28 28) u64 64),(R (R (R Z7451 u28 28) u52 52) u80 80),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z484,(R Z4393 u93 93),Z484,Z484⟩,⟨(R (R Z1469 u31 31) u61 61),(R Z5253 u100 100),(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩,⟨(R u63 Z2413 63),(R Z6797 u31 31),(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3386,Z7672,Z3386,Z3386⟩⟩,⟨⟨(R u71 Z748 71),Z4643,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1788,Z5497,Z1788,Z1788⟩,⟨Z2625,(R Z6923 u31 31),Z2625,Z2625⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3875,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1098,(R (R Z4997 u14 14) u100 100),Z1098,Z1098⟩,⟨Z2157,(R Z5675 u100 100),Z2157,Z2157⟩,⟨Z2922,(R (R Z7255 u28 28) u52 52),Z2922,Z2922⟩⟩,⟨⟨(R u71 Z333 71),Z4195,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z5151 u84 84),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R u76 Z2272 76),Z6001,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨(R u62 Z3190 62),(R Z7473 u80 80),(R u62 Z3190 62),(R u62 Z3190 62)⟩⟩,⟨⟨Z535,Z4432,Z535,Z535⟩,⟨Z1606,Z5290,Z1606,Z1606⟩,⟨Z2454,(R Z6841 u28 28),Z2454,Z2454⟩,⟨Z3446,(R (R Z7733 u28 28) u31 31),Z3446,Z3446⟩⟩,⟨⟨(R u1 Z827 1),Z4698,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u40 Z1829 40),(R (R Z5530 u93 93) u100 100),(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨Z2655,Z6976,Z2655,Z2655⟩,Z3692⟩⟩,⟨⟨⟨Z164,Z3947,Z164,Z164⟩,⟨(R Z1127 u94 94),(R Z5030 u14 14),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2191,(R Z5705 u100 100),Z2191,Z2191⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z7295 u80 80),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u1 Z389 1),Z4243,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1361,(R Z5176 u84 84),Z1361,Z1361⟩,⟨Z2323,(R Z6721 u28 28),Z2323,Z2323⟩,⟨(R u126 Z3304 126),(R (R Z7529 u28 28) u52 52),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R (R u76 Z597 76) u80 80),(R Z4487 u100 100),(R (R u76 Z597 76) u80 80),(R (R u76 Z597 76) u80 80)⟩,⟨(R u65 Z1692 65),(R Z5431 u100 100),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2506 u80 80) u104 104),Z6865,(R (R Z2506 u80 80) u104 104),(R (R Z2506 u80 80) u104 104)⟩,⟨Z3510,(R (R Z7764 u28 28) u52 52),Z3510,Z3510⟩⟩,⟨⟨Z887,(R (R Z4918 u14 14) u84 84),Z887,Z887⟩,⟨(R u40 (R u38 Z1940 38) 40),(R Z5569 u93 93),(R u40 (R u38 Z1940 38) 40),(R u40 (R u38 Z1940 38) 40)⟩,⟨(R (R Z2715 u84 84) u100 100),(R Z7006 u31 31),(R (R Z2715 u84 84) u100 100),(R (R Z2715 u84 84) u100 100)⟩,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3750,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u90 Z907 90),(R (R Z4925 u14 14) u100 100),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨(R u40 (R u7 Z1981 7) 40),(R Z5584 u93 93),(R u40 (R u7 Z1981 7) 40),(R u40 (R u7 Z1981 7) 40)⟩,⟨(R u117 Z2755 117),Z7021,(R u117 Z2755 117),(R u117 Z2755 117)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4056 u14 14),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1139 7),(R Z5037 u14 14),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2202,Z5761,Z2202,Z2202⟩,⟨(R u121 Z2962 121),(R Z7333 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4321 u100 100),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R (R Z1366 u28 28) u31 31),(R Z5190 u84 84),(R (R Z1366 u28 28) u31 31),(R (R Z1366 u28 28) u31 31)⟩,⟨Z2336,Z6735,Z2336,Z2336⟩,⟨Z3318,(R Z7564 u52 52),Z3318,Z3318⟩⟩,⟨⟨(R Z621 u14 14),(R Z4502 u100 100),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R u65 Z1701 65),Z5441,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2535 121),Z6884,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3521,(R Z7772 u31 31),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3818,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z966 u84 84),(R Z4960 u14 14),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u40 Z2035 40),Z5618,(R u40 Z2035 40),(R u40 Z2035 40)⟩,⟨(R u62 (R u38 Z2792 38) 62),(R (R Z7128 u28 28) u31 31),(R u62 (R u38 Z2792 38) 62),(R u62 (R u38 Z2792 38) 62)⟩⟩,⟨⟨(R Z297 u102 102),(R Z4095 u14 14),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1189,(R Z5096 u84 84),Z1189,Z1189⟩,⟨Z2228,Z5794,Z2228,Z2228⟩,⟨(R u57 Z3034 57),(R (R Z7409 u52 52) u80 80),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u76 Z470 76),Z4363,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1392,Z5238,Z1392,Z1392⟩,⟨(R u126 Z2384 126),Z6760,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3355,(R (R Z7603 u31 31) u52 52),Z3355,Z3355⟩⟩,⟨⟨(R (R Z704 u80 80) u94 94),Z4598,(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨(R (R Z1759 u100 100) u102 102),Z5476,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨Z2596,Z6901,Z2596,Z2596⟩,⟨Z3593,(R Z7828 u52 52),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3858,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u117 Z1062 117),(R Z4983 u14 14),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u121 Z2121 121),Z5650,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u117 Z2864 117),(R Z7195 u80 80),(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4142 u84 84) u100 100),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1224,(R (R Z5128 u84 84) u100 100),Z1224,Z1224⟩,⟨Z2247,Z5826,Z2247,Z2247⟩,⟨Z3105,(R (R Z7458 u31 31) u80 80),Z3105,Z3105⟩⟩,⟨⟨Z512,(R Z4403 u93 93),Z512,Z512⟩,⟨(R u62 Z1504 62),Z5274,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2428,Z6810,Z2428,Z2428⟩,⟨Z3415,(R (R Z7695 u28 28) u52 52),Z3415,Z3415⟩⟩,⟨⟨(R (R Z779 u12 12) u14 14),Z4662,(R (R Z779 u12 12) u14 14),(R (R Z779 u12 12) u14 14)⟩,⟨(R Z1813 u100 100),(R Z5514 u93 93),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2640,(R Z6935 u80 80),Z2640,Z2640⟩,Z3649⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3880,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1103,(R Z5015 u14 14),Z1103,Z1103⟩,⟨Z2164,(R Z5682 u100 100),Z2164,Z2164⟩,⟨(R Z2929 u104 104),(R Z7262 u31 31),(R Z2929 u104 104),(R Z2929 u104 104)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4206 u100 100),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u90 Z1316 90),(R Z5160 u84 84),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R u76 Z2281 76),Z6281,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨(R u126 Z3201 126),(R Z7491 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u76 Z580 76),Z4447,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1639,Z5300,Z1639,Z1639⟩,⟨Z2461,(R Z6848 u31 31),Z2461,Z2461⟩,⟨Z3472,(R (R (R Z7739 u28 28) u31 31) u52 52),Z3472,Z3472⟩⟩,⟨⟨(R u65 Z845 65),Z4723,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1871,(R Z5552 u93 93),Z1871,Z1871⟩,⟨Z2661,Z6988,Z2661,Z2661⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3756,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z913 u84 84),(R Z4930 u14 14),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u7 Z1990 7),(R Z5591 u100 100),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u117 Z2764 117),Z7033,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4068 u14 14) u93 93),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1158 71),(R Z5045 u14 14),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2209,Z5766,Z2209,Z2209⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7341 u52 52),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u65 Z422 65),Z4335,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1373,Z5215,Z1373,Z1373⟩,⟨(R Z2345 u125 125),Z6740,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3322,Z7581,Z3322,Z3322⟩⟩,⟨⟨(R Z646 u93 93),Z4555,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1712,(R Z5447 u100 100),Z1712,Z1712⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6888,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3527,(R Z7779 u31 31),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3824,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z971,(R (R (R Z4967 u14 14) u93 93) u100 100),Z971,Z971⟩,⟨(R u40 (R u38 Z2044 38) 40),Z5623,(R u40 (R u38 Z2044 38) 40),(R u40 (R u38 Z2044 38) 40)⟩,⟨(R u126 Z2809 126),(R Z7138 u31 31),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4102 u14 14),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1197,(R (R (R Z5103 u84 84) u93 93) u100 100),Z1197,Z1197⟩,⟨Z2234,Z5800,Z2234,Z2234⟩,⟨(R u121 Z3058 121),(R (R Z7435 u31 31) u80 80),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u76 Z477 76),(R (R Z4375 u93 93) u100 100),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u90 Z1424 90),Z5244,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R Z2396 u102 102),(R (R Z6783 u28 28) u80 80),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3373,(R Z7630 u52 52),Z3373,Z3373⟩⟩,⟨⟨(R u7 Z714 7),Z4610,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1763 u102 102),Z5483,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2605,Z6909,Z2605,Z2605⟩,⟨Z3613,(R Z7849 u52 52),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3862,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1079,(R Z4988 u14 14),Z1079,Z1079⟩,⟨(R u121 Z2128 121),(R Z5666 u100 100),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R Z2900 u52 52) u64 64),(R Z7239 u31 31),(R (R Z2900 u52 52) u64 64),(R (R Z2900 u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4168 u84 84),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1231 u84 84),(R (R Z5132 u84 84) u100 100),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2254,Z5840,Z2254,Z2254⟩,⟨Z3116,(R Z7464 u80 80),Z3116,Z3116⟩⟩,⟨⟨(R Z518 u12 12),(R Z4415 u93 93),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1585,Z5279,Z1585,Z1585⟩,⟨Z2440,(R Z6829 u28 28),Z2440,Z2440⟩,⟨Z3425,(R (R Z7703 u31 31) u52 52),Z3425,Z3425⟩⟩,⟨⟨(R Z783 u12 12),Z4667,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1817,(R (R Z5522 u93 93) u100 100),Z1817,Z1817⟩,⟨Z2645,(R Z6945 u80 80),Z2645,Z2645⟩,Z3661⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3884,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1114,(R Z5021 u14 14),Z1114,Z1114⟩,⟨Z2180,(R Z5690 u100 100),Z2180,Z2180⟩,⟨(R u57 Z2937 57),Z7266,(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R u40 (R u7 Z343 7) 40),Z4219,(R u40 (R u7 Z343 7) 40),(R u40 (R u7 Z343 7) 40)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R Z5166 u84 84),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨Z2295,(R Z6497 u31 31),Z2295,Z2295⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z7512 u28 28),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u76 Z587 76),(R Z4476 u100 100),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R (R Z1655 u80 80) u94 94),(R (R Z5419 u93 93) u100 100),(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,⟨(R u40 Z2472 40),(R Z6853 u31 31),(R u40 Z2472 40),(R u40 Z2472 40)⟩,⟨Z3495,(R Z7744 u28 28),Z3495,Z3495⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z4908 u14 14) u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u117 Z1914 117),(R Z5559 u93 93),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2665,(R Z6995 u28 28),Z2665,Z2665⟩,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3776,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z922,(R Z4935 u14 14),Z922,Z922⟩,⟨(R u7 Z1996 7),(R Z5596 u100 100),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R u117 Z2770 117) u125 125),(R Z7075 u80 80),(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨Z247,(R Z4082 u14 14),Z247,Z247⟩,⟨(R u71 Z1167 71),(R (R Z5061 u84 84) u100 100),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2216,Z5772,Z2216,Z2216⟩,⟨(R u57 Z3020 57),(R (R Z7353 u28 28) u31 31),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4343,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1381,(R (R Z5223 u93 93) u100 100),Z1381,Z1381⟩,⟨(R u62 Z2351 62),(R Z6746 u52 52),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3333,(R Z7590 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R Z651 u93 93),Z4567,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u38 Z1724 38),(R Z5452 u100 100),(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6892 u31 31),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3545,(R (R Z7794 u31 31) u52 52),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3828,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z992 u28 28) u52 52),(R (R Z4972 u14 14) u93 93),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u57 Z2086 57),Z5629,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u63 Z2830 63),(R (R Z7143 u31 31) u52 52),(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4112 u14 14),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1203,(R (R Z5113 u84 84) u93 93),Z1203,Z1203⟩,⟨Z2238,Z5809,Z2238,Z2238⟩,⟨Z3071,(R (R Z7442 u52 52) u80 80),Z3071,Z3071⟩⟩,⟨⟨(R u76 Z481 76),(R Z4387 u93 93),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u90 Z1433 90),(R Z5250 u100 100),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u63 Z2407 63),(R Z6789 u80 80),(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3382,(R (R Z7643 u28 28) u31 31),Z3382,Z3382⟩⟩,⟨⟨(R u71 Z742 71),Z4627,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1773,Z5489,Z1773,Z1773⟩,⟨(R Z2611 u122 122),(R Z6917 u80 80),(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3617⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3868,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1088,(R (R Z4994 u14 14) u100 100),Z1088,Z1088⟩,⟨Z2149,(R Z5672 u100 100),Z2149,Z2149⟩,⟨Z2911,(R (R Z7248 u28 28) u31 31),Z2911,Z2911⟩⟩,⟨⟨(R u71 Z330 71),(R Z4182 u84 84),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1235,(R Z5148 u84 84),Z1235,Z1235⟩,⟨(R Z2267 u12 12),Z5855,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨(R Z3120 u122 122),(R Z7470 u80 80),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R u76 Z525 76),(R Z4423 u100 100),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R (R Z1603 u93 93) u127 127),Z5285,(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R Z2451 u127 127),Z6835,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3441,Z7715,Z3441,Z3441⟩⟩,⟨⟨(R u1 Z817 1),Z4683,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u40 Z1823 40),(R (R Z5526 u93 93) u100 100),(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨Z2649,(R Z6972 u28 28),Z2649,Z2649⟩,Z3677⟩⟩,⟨⟨⟨Z160,(R Z3903 u84 84),Z160,Z160⟩,⟨(R Z1123 u94 94),(R Z5026 u14 14),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R Z2187 u122 122),(R Z5696 u100 100),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u57 Z2945 57),(R Z7276 u52 52),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z366 71),Z4228,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),(R Z5172 u84 84),(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨(R Z2319 u61 61),Z6713,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨(R u126 Z3301 126),(R (R Z7522 u28 28) u31 31),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R (R u76 Z594 76) u80 80),(R Z4482 u100 100),(R (R u76 Z594 76) u80 80),(R (R u76 Z594 76) u80 80)⟩,⟨(R u1 Z1663 1),(R Z5425 u93 93),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2503 u80 80),Z6859,(R Z2503 u80 80),(R Z2503 u80 80)⟩,⟨Z3503,(R Z7753 u28 28),Z3503,Z3503⟩⟩,⟨⟨Z864,(R (R Z4913 u14 14) u84 84),Z864,Z864⟩,⟨(R u40 (R u38 Z1935 38) 40),(R Z5564 u93 93),(R u40 (R u38 Z1935 38) 40),(R u40 (R u38 Z1935 38) 40)⟩,⟨Z2703,(R Z7002 u31 31),Z2703,Z2703⟩,Z3727⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3783,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z940,(R Z4956 u14 14),Z940,Z940⟩,⟨(R u71 Z2019 71),Z5611,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u62 (R u38 Z2786 38) 62),Z7100,(R u62 (R u38 Z2786 38) 62),(R u62 (R u38 Z2786 38) 62)⟩⟩,⟨⟨Z290,(R Z4087 u14 14),Z290,Z290⟩,⟨(R u71 Z1174 71),(R Z5071 u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2222,Z5789,Z2222,Z2222⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z7375 u52 52),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R (R (R Z461 u12 12) u14 14) u26 26),Z4352,(R (R (R Z461 u12 12) u14 14) u26 26),(R (R (R Z461 u12 12) u14 14) u26 26)⟩,⟨Z1388,(R Z5232 u93 93),Z1388,Z1388⟩,⟨(R u62 (R u38 Z2362 38) 62),Z6753,(R u62 (R u38 Z2362 38) 62),(R u62 (R u38 Z2362 38) 62)⟩,⟨Z3341,(R (R Z7595 u28 28) u52 52),Z3341,Z3341⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),Z4583,(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨Z1732,Z5468,Z1732,Z1732⟩,⟨Z2585,Z6897,Z2585,Z2585⟩,⟨Z3575,Z7802,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3835,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1046 u53 53),(R (R Z4977 u14 14) u93 93),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u121 Z2112 121),Z5636,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u117 Z2852 117),(R Z7156 u52 52),(R u117 Z2852 117),(R u117 Z2852 117)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4116 u14 14),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1212,(R Z5119 u84 84),Z1212,Z1212⟩,⟨Z2242,Z5820,Z2242,Z2242⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R Z7453 u31 31) u80 80),(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u90 Z485 90),(R Z4395 u93 93),(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R (R Z1470 u31 31) u61 61),(R Z5255 u100 100),(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩,⟨(R u63 Z2415 63),Z6799,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3388,(R (R Z7688 u28 28) u31 31),Z3388,Z3388⟩⟩,⟨⟨(R u71 Z749 71),Z4650,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1790,Z5501,Z1790,Z1790⟩,⟨Z2632,Z6925,Z2632,Z2632⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3876,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1099,(R (R Z4999 u14 14) u100 100),Z1099,Z1099⟩,⟨Z2159,(R Z5677 u100 100),Z2159,Z2159⟩,⟨(R Z2925 u104 104),(R Z7256 u28 28),(R Z2925 u104 104),(R Z2925 u104 104)⟩⟩,⟨⟨Z334,Z4196,Z334,Z334⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z5154 u84 84),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2274,Z6145,Z2274,Z2274⟩,⟨(R u62 Z3191 62),(R (R Z7484 u52 52) u80 80),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z545,Z4435,Z545,Z545⟩,⟨(R (R (R Z1628 u28 28) u31 31) u64 64),Z5292,(R (R (R Z1628 u28 28) u31 31) u64 64),(R (R (R Z1628 u28 28) u31 31) u64 64)⟩,⟨Z2455,(R Z6842 u28 28),Z2455,Z2455⟩,⟨Z3449,(R (R Z7734 u28 28) u31 31),Z3449,Z3449⟩⟩,⟨⟨(R u1 Z828 1),Z4699,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u40 Z1831 40),(R Z5544 u93 93),(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨Z2656,Z6978,Z2656,Z2656⟩,Z3694⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3963,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R Z1128 u94 94),(R Z5031 u14 14),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2194,Z5753,Z2194,Z2194⟩,⟨(R u121 Z2955 121),(R Z7311 u31 31),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4247,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1362 u28 28) u31 31),(R Z5178 u84 84),(R (R Z1362 u28 28) u31 31),(R (R Z1362 u28 28) u31 31)⟩,⟨Z2325,Z6723,Z2325,Z2325⟩,⟨(R u126 Z3305 126),(R Z7531 u31 31),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R (R u76 Z598 76) u80 80),(R Z4490 u100 100),(R (R u76 Z598 76) u80 80),(R (R u76 Z598 76) u80 80)⟩,⟨(R u65 Z1694 65),Z5433,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2507,Z6866,Z2507,Z2507⟩,⟨Z3512,(R Z7765 u28 28),Z3512,Z3512⟩⟩,⟨⟨(R Z889 u26 26),(R (R Z4919 u14 14) u84 84),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R u38 Z1942 38),(R Z5570 u93 93),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R (R Z2716 u84 84) u100 100),Z7009,(R (R Z2716 u84 84) u100 100),(R (R Z2716 u84 84) u100 100)⟩,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3752,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u90 Z908 90),(R Z4927 u14 14),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R u40 (R u7 Z1984 7) 40),(R Z5588 u100 100),(R u40 (R u7 Z1984 7) 40),(R u40 (R u7 Z1984 7) 40)⟩,⟨(R u117 Z2757 117),Z7026,(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4063 u14 14),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1141 7),(R Z5040 u14 14),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2204,Z5762,Z2204,Z2204⟩,⟨(R u121 Z2963 121),(R Z7334 u31 31),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4322 u100 100),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1368,Z5209,Z1368,Z1368⟩,⟨Z2339,Z6737,Z2339,Z2339⟩,⟨Z3319,(R Z7568 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R Z623 u14 14),(R Z4506 u100 100),(R Z623 u14 14),(R Z623 u14 14)⟩,⟨(R u65 Z1703 65),(R Z5444 u100 100),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6885,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3522,(R Z7773 u31 31),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3820,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z967 u84 84),(R Z4963 u14 14),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u40 Z2038 40),Z5619,(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨(R u126 (R u117 Z2800 117) 126),(R Z7129 u28 28),(R u126 (R u117 Z2800 117) 126),(R u126 (R u117 Z2800 117) 126)⟩⟩,⟨⟨(R Z298 u102 102),(R Z4096 u14 14),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1191,(R Z5099 u84 84),Z1191,Z1191⟩,⟨Z2230,Z5796,Z2230,Z2230⟩,⟨(R u121 Z3046 121),(R (R Z7413 u28 28) u80 80),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u90 Z472 90),Z4364,(R u90 Z472 90),(R u90 Z472 90)⟩,⟨Z1393,Z5239,Z1393,Z1393⟩,⟨(R u126 Z2386 126),(R Z6762 u52 52),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3357,Z7605,Z3357,Z3357⟩⟩,⟨⟨Z705,Z4599,Z705,Z705⟩,⟨(R (R Z1760 u100 100) u102 102),Z5479,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨Z2598,(R Z6902 u80 80),Z2598,Z2598⟩,⟨Z3594,Z7829,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3859,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1070 u93 93),(R Z4984 u14 14),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u121 Z2123 121),(R Z5663 u100 100),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R Z2876 u127 127),(R Z7217 u28 28),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4144 u84 84) u100 100),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1228,(R (R Z5129 u84 84) u100 100),Z1228,Z1228⟩,⟨Z2248,Z5829,Z2248,Z2248⟩,⟨Z3107,(R (R (R Z7459 u31 31) u52 52) u80 80),Z3107,Z3107⟩⟩,⟨⟨(R Z514 u12 12),(R Z4404 u93 93),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u62 Z1509 62),Z5275,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2432,Z6811,Z2432,Z2432⟩,⟨Z3417,(R Z7696 u28 28),Z3417,Z3417⟩⟩,⟨⟨(R (R Z780 u12 12) u14 14),Z4663,(R (R Z780 u12 12) u14 14),(R (R Z780 u12 12) u14 14)⟩,⟨(R Z1814 u100 100),(R Z5515 u93 93),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2642,(R (R Z6937 u31 31) u80 80),Z2642,Z2642⟩,Z3651⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3881,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1105,(R Z5016 u14 14),Z1105,Z1105⟩,⟨Z2171,(R Z5685 u100 100),Z2171,Z2171⟩,⟨(R Z2930 u104 104),(R (R Z7263 u31 31) u52 52),(R Z2930 u104 104),(R Z2930 u104 104)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4208 u100 100),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u90 Z1317 90),(R Z5162 u84 84),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u76 Z2284 76),(R Z6325 u80 80),(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨(R u126 Z3202 126),(R Z7492 u31 31),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u76 Z581 76),Z4459,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1650,Z5301,Z1650,Z1650⟩,⟨(R u40 Z2463 40),(R Z6849 u31 31),(R u40 Z2463 40),(R u40 Z2463 40)⟩,⟨Z3475,(R (R Z7740 u28 28) u31 31),Z3475,Z3475⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z4904 u14 14) u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u38 Z1873 38),(R Z5553 u93 93),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨Z2662,(R (R Z6992 u28 28) u31 31),Z2662,Z2662⟩,Z3712⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3757,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z917,(R Z4931 u14 14),Z917,Z917⟩,⟨(R u7 Z1992 7),(R Z5592 u100 100),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R u117 Z2766 117) u125 125),(R Z7036 u52 52),(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4071 u14 14),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1161 71),(R Z5049 u14 14),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2210,Z5768,Z2210,Z2210⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7342,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u65 Z424 65),Z4339,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1375,Z5216,Z1375,Z1375⟩,⟨(R Z2346 u125 125),Z6741,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3324,Z7584,Z3324,Z3324⟩⟩,⟨⟨Z647,Z4559,Z647,Z647⟩,⟨Z1714,(R Z5448 u100 100),Z1714,Z1714⟩,⟨(R u121 Z2547 121),Z6889,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3528,(R (R Z7780 u31 31) u52 52),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3825,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z973,(R (R Z4969 u14 14) u93 93),Z973,Z973⟩,⟨(R u40 Z2047 40),Z5625,(R u40 Z2047 40),(R u40 Z2047 40)⟩,⟨(R u126 Z2813 126),(R Z7139 u31 31),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4103 u14 14),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1199,(R (R Z5107 u84 84) u93 93),Z1199,Z1199⟩,⟨Z2235,Z5802,Z2235,Z2235⟩,⟨(R u121 Z3059 121),(R Z7436 u80 80),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u90 (R u76 Z478 76) 90),(R (R Z4376 u93 93) u100 100),(R u90 (R u76 Z478 76) 90),(R u90 (R u76 Z478 76) 90)⟩,⟨Z1427,Z5245,Z1427,Z1427⟩,⟨Z2401,(R (R Z6784 u31 31) u80 80),Z2401,Z2401⟩,⟨Z3375,Z7631,Z3375,Z3375⟩⟩,⟨⟨(R u7 Z716 7),Z4611,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1764 u100 100) u102 102),Z5485,(R (R Z1764 u100 100) u102 102),(R (R Z1764 u100 100) u102 102)⟩,⟨(R Z2607 u122 122),Z6910,(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3614,(R Z7852 u52 52),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3863,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1080,(R Z4989 u14 14),Z1080,Z1080⟩,⟨Z2131,(R Z5667 u100 100),Z2131,Z2131⟩,⟨Z2905,Z7240,Z2905,Z2905⟩⟩,⟨⟨(R u71 Z327 71),(R Z4172 u84 84),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1232,(R (R Z5133 u84 84) u100 100),Z1232,Z1232⟩,⟨Z2256,Z5841,Z2256,Z2256⟩,⟨Z3117,(R Z7465 u80 80),Z3117,Z3117⟩⟩,⟨⟨Z519,(R Z4416 u93 93),Z519,Z519⟩,⟨(R Z1600 u93 93),Z5280,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R Z2448 u127 127),(R Z6830 u31 31),(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3427,Z7705,Z3427,Z3427⟩⟩,⟨⟨(R (R Z784 u12 12) u14 14),Z4668,(R (R Z784 u12 12) u14 14),(R (R Z784 u12 12) u14 14)⟩,⟨(R u40 Z1819 40),(R (R Z5523 u93 93) u100 100),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨Z2646,(R Z6950 u31 31),Z2646,Z2646⟩,Z3665⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3885,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1115,(R Z5022 u14 14),Z1115,Z1115⟩,⟨(R Z2183 u122 122),(R Z5691 u100 100),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u57 Z2939 57),Z7269,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u40 (R u7 Z344 7) 40),Z4223,(R u40 (R u7 Z344 7) 40),(R u40 (R u7 Z344 7) 40)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R Z5167 u84 84),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨Z2310,(R (R Z6533 u28 28) u31 31),Z2310,Z2310⟩,⟨(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R Z7513 u31 31),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u76 Z588 76),(R Z4477 u100 100),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R (R Z1656 u80 80) u94 94),(R Z5422 u93 93),(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,⟨Z2481,(R (R Z6854 u31 31) u52 52),Z2481,Z2481⟩,⟨Z3498,(R (R Z7746 u28 28) u52 52),Z3498,Z3498⟩⟩,⟨⟨(R u65 Z854 65),(R (R (R Z4909 u14 14) u84 84) u100 100),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1919 u102 102),(R Z5560 u93 93),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2693,(R Z6997 u28 28),Z2693,Z2693⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3778,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z924,(R (R Z4952 u14 14) u93 93),Z924,Z924⟩,⟨(R u7 Z1997 7),Z5608,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R u117 Z2771 117) u125 125),(R Z7086 u31 31),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R Z268 u14 14),(R Z4083 u14 14),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u71 Z1169 71),(R Z5065 u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2217,Z5777,Z2217,Z2217⟩,⟨(R u57 Z3021 57),(R Z7356 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4344,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1384,(R Z5225 u93 93),Z1384,Z1384⟩,⟨(R u62 Z2354 62),Z6747,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3335,(R Z7591 u28 28),Z3335,Z3335⟩⟩,⟨⟨Z683,Z4571,Z683,Z683⟩,⟨Z1726,Z5465,Z1726,Z1726⟩,⟨Z2560,Z6893,Z2560,Z2560⟩,⟨Z3550,(R Z7795 u31 31),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3829,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z994 u28 28) u52 52),(R (R Z4973 u14 14) u93 93),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R u57 Z2089 57),Z5630,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u63 Z2833 63),Z7145,(R u63 Z2833 63),(R u63 Z2833 63)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4113 u14 14),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1205,(R (R Z5115 u84 84) u100 100),Z1205,Z1205⟩,⟨Z2239,Z5814,Z2239,Z2239⟩,⟨(R (R Z3092 u52 52) u64 64),(R (R (R Z7444 u28 28) u31 31) u80 80),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R u90 (R u76 Z482 76) 90),(R Z4391 u93 93),(R u90 (R u76 Z482 76) 90),(R u90 (R u76 Z482 76) 90)⟩,⟨(R u90 (R u76 Z1436 76) 90),(R Z5251 u100 100),(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,⟨Z2408,(R (R Z6791 u52 52) u80 80),Z2408,Z2408⟩,⟨Z3384,(R (R Z7650 u28 28) u52 52),Z3384,Z3384⟩⟩,⟨⟨(R u71 Z745 71),Z4631,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1779,Z5491,Z1779,Z1779⟩,⟨(R Z2612 u122 122),Z6920,(R Z2612 u122 122),(R Z2612 u122 122)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3873,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1092,(R (R Z4995 u14 14) u100 100),Z1092,Z1092⟩,⟨Z2151,(R Z5673 u100 100),Z2151,Z2151⟩,⟨Z2913,(R Z7250 u28 28),Z2913,Z2913⟩⟩,⟨⟨(R u71 Z331 71),(R Z4183 u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u57 Z1248 57),(R Z5149 u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2269,Z5860,Z2269,Z2269⟩,⟨(R Z3121 u122 122),(R Z7471 u80 80),(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨(R u76 Z526 76),(R Z4424 u100 100),(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R Z1604 u127 127),Z5286,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R Z2452 u127 127),(R (R Z6839 u28 28) u31 31),(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3443,(R Z7716 u52 52),Z3443,Z3443⟩⟩,⟨⟨(R u1 Z821 1),Z4687,(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R u40 Z1825 40),(R (R Z5527 u93 93) u100 100),(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨Z2651,(R Z6973 u31 31),Z2651,Z2651⟩,Z3689⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3923,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R Z1124 u94 94),(R Z5027 u14 14),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R Z2188 u122 122),(R Z5699 u100 100),(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R u57 Z2946 57),Z7277,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R (R Z386 u80 80) u104 104),Z4231,(R (R Z386 u80 80) u104 104),(R (R Z386 u80 80) u104 104)⟩,⟨Z1341,(R Z5173 u84 84),Z1341,Z1341⟩,⟨(R Z2320 u61 61),Z6715,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨(R u126 Z3302 126),(R Z7524 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R (R u76 Z595 76) u80 80),(R Z4485 u100 100),(R (R u76 Z595 76) u80 80),(R (R u76 Z595 76) u80 80)⟩,⟨(R u1 Z1672 1),(R Z5426 u93 93),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2504 u80 80) u104 104),(R Z6861 u52 52),(R (R Z2504 u80 80) u104 104),(R (R Z2504 u80 80) u104 104)⟩,⟨Z3505,(R (R Z7757 u28 28) u52 52),Z3505,Z3505⟩⟩,⟨⟨Z877,(R (R Z4914 u14 14) u84 84),Z877,Z877⟩,⟨(R u40 (R u38 Z1937 38) 40),(R Z5566 u93 93),(R u40 (R u38 Z1937 38) 40),(R u40 (R u38 Z1937 38) 40)⟩,⟨(R Z2713 u100 100),(R Z7003 u31 31),(R Z2713 u100 100),(R Z2713 u100 100)⟩,Z3729⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3784,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z943,(R Z4957 u14 14),Z943,Z943⟩,⟨(R u71 Z2021 71),Z5612,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u62 Z2787 62),(R Z7119 u31 31),(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨Z294,(R Z4091 u14 14),Z294,Z294⟩,⟨(R u71 Z1175 71),(R (R Z5088 u84 84) u93 93),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2223,Z5790,Z2223,Z2223⟩,⟨(R u63 (R u57 Z3031 57) 63),Z7376,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R (R Z462 u12 12) u14 14),Z4358,(R (R Z462 u12 12) u14 14),(R (R Z462 u12 12) u14 14)⟩,⟨Z1389,(R Z5233 u93 93),Z1389,Z1389⟩,⟨(R u62 (R u38 Z2365 38) 62),(R Z6755 u31 31),(R u62 (R u38 Z2365 38) 62),(R u62 (R u38 Z2365 38) 62)⟩,⟨Z3351,(R Z7596 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R (R Z701 u80 80) u94 94),Z4591,(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨Z1736,Z5471,Z1736,Z1736⟩,⟨(R Z2586 u52 52),Z6898,(R Z2586 u52 52),(R Z2586 u52 52)⟩,⟨Z3579,Z7812,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3837,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1049 u53 53),(R (R Z4979 u14 14) u100 100),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u121 Z2115 121),Z5638,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u117 Z2854 117),Z7157,(R u117 Z2854 117),(R u117 Z2854 117)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4135 u84 84) u93 93),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1217,(R Z5121 u84 84),Z1217,Z1217⟩,⟨Z2243,Z5821,Z2243,Z2243⟩,⟨Z3102,(R (R Z7454 u31 31) u80 80),Z3102,Z3102⟩⟩,⟨⟨(R u90 Z486 90),(R Z4396 u93 93),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R (R Z1471 u31 31) u61 61),(R Z5256 u100 100),(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩,⟨(R u63 Z2417 63),Z6802,(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3390,(R Z7689 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R u71 Z751 71),Z4651,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1791,Z5506,Z1791,Z1791⟩,⟨(R Z2635 u52 52),Z6926,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3877,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1100,(R (R Z5000 u14 14) u100 100),Z1100,Z1100⟩,⟨Z2160,(R Z5678 u100 100),Z2160,Z2160⟩,⟨Z2926,(R Z7257 u31 31),Z2926,Z2926⟩⟩,⟨⟨(R u7 Z335 7),(R Z4199 u93 93),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z5155 u84 84),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u76 Z2275 76),Z6209,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R u62 Z3192 62),(R Z7485 u80 80),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R u76 Z574 76),Z4439,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R (R (R Z1629 u28 28) u31 31) u64 64),Z5293,(R (R (R Z1629 u28 28) u31 31) u64 64),(R (R (R Z1629 u28 28) u31 31) u64 64)⟩,⟨(R u40 Z2456 40),(R Z6844 u28 28),(R u40 Z2456 40),(R u40 Z2456 40)⟩,⟨Z3469,(R (R Z7735 u28 28) u31 31),Z3469,Z3469⟩⟩,⟨⟨(R u1 Z830 1),Z4700,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1833,(R Z5545 u93 93),Z1833,Z1833⟩,⟨Z2658,(R Z6982 u28 28),Z2658,Z2658⟩,Z3696⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3967,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1129,(R Z5033 u14 14),Z1129,Z1129⟩,⟨Z2196,Z5754,Z2196,Z2196⟩,⟨(R u121 Z2956 121),(R Z7322 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u1 Z395 1),(R Z4315 u93 93),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R (R Z1363 u28 28) u31 31),(R Z5180 u84 84),(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨Z2326,Z6724,Z2326,Z2326⟩,⟨(R u126 Z3306 126),(R Z7535 u31 31),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z599,(R Z4492 u100 100),Z599,Z599⟩,⟨(R u65 Z1695 65),Z5434,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u57 Z2509 57),(R Z6867 u52 52),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3515,(R (R Z7766 u28 28) u52 52),Z3515,Z3515⟩⟩,⟨⟨(R u90 Z895 90),(R Z4922 u14 14),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨(R u38 Z1943 38),(R Z5574 u93 93),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R (R Z2717 u84 84) u100 100),(R Z7014 u52 52),(R (R Z2717 u84 84) u100 100),(R (R Z2717 u84 84) u100 100)⟩,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3753,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z909,(R Z4928 u14 14),Z909,Z909⟩,⟨(R u40 (R u7 Z1986 7) 40),(R Z5589 u100 100),(R u40 (R u7 Z1986 7) 40),(R u40 (R u7 Z1986 7) 40)⟩,⟨(R u117 Z2758 117),Z7031,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4064 u14 14),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1145 7),(R Z5042 u14 14),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2207,Z5763,Z2207,Z2207⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7339,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4323 u100 100),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1369,(R Z5210 u100 100),Z1369,Z1369⟩,⟨(R Z2342 u125 125),(R Z6738 u28 28),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3320,(R Z7578 u28 28),Z3320,Z3320⟩⟩,⟨⟨Z629,(R Z4507 u100 100),Z629,Z629⟩,⟨(R u65 Z1704 65),(R Z5445 u100 100),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2541 121),(R Z6886 u80 80),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3524,(R (R Z7774 u31 31) u52 52),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3821,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z968 u84 84),(R Z4964 u14 14),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u40 (R u38 Z2041 38) 40),Z5620,(R u40 (R u38 Z2041 38) 40),(R u40 (R u38 Z2041 38) 40)⟩,⟨(R u126 (R u117 Z2803 117) 126),(R (R Z7135 u28 28) u52 52),(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4099 u14 14),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1193,(R Z5100 u84 84),Z1193,Z1193⟩,⟨Z2232,Z5797,Z2232,Z2232⟩,⟨(R u121 Z3047 121),(R Z7416 u80 80),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z473,(R Z4371 u93 93),Z473,Z473⟩,⟨(R u90 Z1421 90),Z5240,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u126 Z2390 126),(R Z6770 u31 31),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3359,Z7614,Z3359,Z3359⟩⟩,⟨⟨(R u7 Z707 7),Z4603,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1761 u100 100) u102 102),Z5481,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨Z2599,Z6906,Z2599,Z2599⟩,⟨Z3595,(R Z7830 u52 52),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3860,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1076,(R Z4985 u14 14),Z1076,Z1076⟩,⟨(R u121 Z2125 121),(R Z5664 u100 100),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2878,Z7220,Z2878,Z2878⟩⟩,⟨⟨(R u71 Z324 71),(R Z4162 u84 84),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1229 u84 84),(R (R Z5130 u84 84) u100 100),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2250,Z5830,Z2250,Z2250⟩,⟨Z3114,(R (R Z7460 u31 31) u80 80),Z3114,Z3114⟩⟩,⟨⟨(R Z515 u12 12),(R Z4411 u93 93),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u62 Z1515 62),Z5277,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2434,Z6814,Z2434,Z2434⟩,⟨Z3422,(R Z7699 u31 31),Z3422,Z3422⟩⟩,⟨⟨(R (R Z781 u12 12) u14 14),Z4665,(R (R Z781 u12 12) u14 14),(R (R Z781 u12 12) u14 14)⟩,⟨(R Z1815 u100 100),(R Z5518 u93 93),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2643,(R Z6939 u80 80),Z2643,Z2643⟩,Z3654⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3882,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1108,(R Z5018 u14 14),Z1108,Z1108⟩,⟨Z2173,(R Z5687 u100 100),Z2173,Z2173⟩,⟨(R u57 Z2933 57),(R Z7264 u31 31),(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u40 (R u7 Z341 7) 40),Z4215,(R u40 (R u7 Z341 7) 40),(R u40 (R u7 Z341 7) 40)⟩,⟨(R u90 Z1322 90),(R Z5163 u84 84),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u76 Z2287 76),(R Z6409 u28 28),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R u126 Z3207 126),Z7494,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u76 Z582 76),Z4463,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R (R Z1653 u80 80) u94 94),Z5305,(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨Z2467,(R Z6850 u31 31),Z2467,Z2467⟩,⟨Z3488,(R Z7741 u28 28),Z3488,Z3488⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4906 u14 14) u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1897 u53 53),(R Z5554 u93 93),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨Z2663,(R Z6993 u28 28),Z2663,Z2663⟩,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3763,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z919,(R Z4932 u14 14),Z919,Z919⟩,⟨(R u7 Z1993 7),(R Z5593 u100 100),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R u117 Z2767 117) u125 125),Z7046,(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4074 u14 14) u100 100),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1163 71),(R Z5054 u14 14),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2212,Z5769,Z2212,Z2212⟩,⟨Z3018,Z7346,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z427 65),Z4340,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1378,Z5219,Z1378,Z1378⟩,⟨(R Z2347 u125 125),Z6744,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3326,(R (R Z7588 u28 28) u31 31),Z3326,Z3326⟩⟩,⟨⟨(R Z649 u93 93),Z4562,(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1720,(R Z5449 u100 100),Z1720,Z1720⟩,⟨(R u121 Z2548 121),Z6890,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3531,(R Z7791 u31 31),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3826,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z976,(R (R Z4970 u14 14) u93 93),Z976,Z976⟩,⟨(R u40 Z2055 40),Z5626,(R u40 Z2055 40),(R u40 Z2055 40)⟩,⟨(R u126 Z2816 126),(R Z7141 u31 31),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z307 7),(R Z4104 u14 14),(R u7 Z307 7),(R u7 Z307 7)⟩,⟨Z1200,(R (R Z5108 u84 84) u93 93),Z1200,Z1200⟩,⟨Z2236,Z5805,Z2236,Z2236⟩,⟨(R u121 Z3060 121),(R Z7437 u80 80),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u76 Z479 76),(R Z4383 u93 93),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u76 Z1430 76),(R Z5248 u100 100),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2402,(R Z6785 u80 80),Z2402,Z2402⟩,⟨Z3376,(R Z7633 u28 28),Z3376,Z3376⟩⟩,⟨⟨(R u7 Z720 7),Z4615,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1765,Z5486,Z1765,Z1765⟩,⟨(R Z2608 u122 122),Z6911,(R Z2608 u122 122),(R Z2608 u122 122)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3864,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1082,(R (R Z4992 u14 14) u100 100),Z1082,Z1082⟩,⟨Z2136,(R Z5669 u100 100),Z2136,Z2136⟩,⟨Z2908,Z7241,Z2908,Z2908⟩⟩,⟨⟨(R u71 Z328 71),(R Z4178 u84 84),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1233 u84 84),(R (R Z5135 u84 84) u100 100),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2259,Z5845,Z2259,Z2259⟩,⟨(R Z3118 u122 122),(R (R Z7466 u52 52) u80 80),(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨(R u76 Z522 76),(R Z4421 u100 100),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R (R Z1601 u93 93) u127 127),Z5282,(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨Z2449,Z6831,Z2449,Z2449⟩,⟨Z3428,Z7712,Z3428,Z3428⟩⟩,⟨⟨Z811,Z4674,Z811,Z811⟩,⟨Z1820,(R (R Z5524 u93 93) u100 100),Z1820,Z1820⟩,⟨Z2647,(R Z6961 u28 28),Z2647,Z2647⟩,Z3672⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3886,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1118,(R Z5023 u14 14),Z1118,Z1118⟩,⟨(R Z2185 u122 122),(R Z5693 u100 100),(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R u57 Z2940 57),Z7271,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z361 71),Z4224,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R u90 Z1338 90) u122 122),(R Z5169 u84 84),(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨(R Z2316 u61 61),(R Z6577 u31 31),(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),Z7515,(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u76 Z592 76),(R Z4478 u100 100),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R (R Z1658 u80 80) u94 94),(R Z5423 u93 93),(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,⟨Z2486,(R Z6855 u31 31),Z2486,Z2486⟩,⟨Z3500,(R Z7750 u28 28),Z3500,Z3500⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z4911 u14 14) u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u40 (R u38 Z1925 38) 40),(R Z5561 u93 93),(R u40 (R u38 Z1925 38) 40),(R u40 (R u38 Z1925 38) 40)⟩,⟨Z2694,(R (R Z6999 u28 28) u52 52),Z2694,Z2694⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3780,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z926,(R Z4953 u14 14),Z926,Z926⟩,⟨(R u71 Z2016 71),Z5609,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2772,Z7088,Z2772,Z2772⟩⟩,⟨⟨Z284,(R Z4084 u14 14),Z284,Z284⟩,⟨(R u71 Z1171 71),(R Z5066 u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2219,Z5781,Z2219,Z2219⟩,⟨(R u57 Z3022 57),(R Z7364 u31 31),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z436,Z4345,Z436,Z436⟩,⟨Z1385,(R Z5228 u93 93),Z1385,Z1385⟩,⟨(R u62 (R u38 Z2356 38) 62),Z6750,(R u62 (R u38 Z2356 38) 62),(R u62 (R u38 Z2356 38) 62)⟩,⟨Z3337,(R Z7593 u28 28),Z3337,Z3337⟩⟩,⟨⟨Z687,Z4578,Z687,Z687⟩,⟨Z1727,Z5466,Z1727,Z1727⟩,⟨(R Z2581 u52 52),Z6894,(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3572,Z7799,Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z35,Z3830,Z35,Z35⟩,⟨(R (R Z996 u28 28) u52 52),(R (R Z4974 u14 14) u93 93),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u57 Z2095 57),Z5632,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u63 Z2834 63),Z7148,(R u63 Z2834 63),(R u63 Z2834 63)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4114 u14 14),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1207,(R Z5117 u84 84),Z1207,Z1207⟩,⟨Z2240,Z5817,Z2240,Z2240⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R Z7446 u28 28) u80 80),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u90 Z483 90),(R Z4392 u93 93),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R u76 Z1439 76),(R Z5252 u100 100),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u63 Z2411 63),(R Z6796 u28 28),(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3385,(R Z7654 u31 31),Z3385,Z3385⟩⟩,⟨⟨(R u71 Z746 71),Z4639,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1787,Z5492,Z1787,Z1787⟩,⟨Z2613,(R Z6922 u28 28),Z2613,Z2613⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3874,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1097,(R (R Z4996 u14 14) u100 100),Z1097,Z1097⟩,⟨Z2154,(R Z5674 u100 100),Z2154,Z2154⟩,⟨Z2917,(R Z7253 u28 28),Z2917,Z2917⟩⟩,⟨⟨(R u71 Z332 71),(R Z4184 u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u57 Z1250 57),(R Z5150 u84 84),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2271,Z5866,Z2271,Z2271⟩,⟨(R Z3123 u122 122),(R (R Z7472 u52 52) u80 80),(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨(R u76 Z529 76),Z4431,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R (R Z1605 u93 93) u127 127),Z5289,(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R Z2453 u127 127),(R Z6840 u28 28),(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3445,Z7717,Z3445,Z3445⟩⟩,⟨⟨(R u1 Z823 1),Z4688,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1827,(R (R Z5529 u93 93) u100 100),Z1827,Z1827⟩,⟨Z2652,Z6974,Z2652,Z2652⟩,Z3691⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z3927 u100 100),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R Z1126 u94 94),(R Z5029 u14 14),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2189,(R Z5700 u100 100),Z2189,Z2189⟩,⟨(R u57 Z2947 57),(R Z7288 u52 52),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z387,Z4235,Z387,Z387⟩,⟨Z1355,(R Z5175 u84 84),Z1355,Z1355⟩,⟨(R Z2321 u61 61),Z6719,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨(R u126 Z3303 126),(R Z7528 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u76 Z596 76),(R Z4486 u100 100),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R u65 Z1689 65),(R Z5429 u93 93),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2505 u80 80) u104 104),Z6862,(R (R Z2505 u80 80) u104 104),(R (R Z2505 u80 80) u104 104)⟩,⟨Z3506,(R Z7763 u28 28),Z3506,Z3506⟩⟩,⟨⟨(R Z885 u26 26),(R (R Z4915 u14 14) u84 84),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u40 (R u38 Z1939 38) 40),(R Z5567 u93 93),(R u40 (R u38 Z1939 38) 40),(R u40 (R u38 Z1939 38) 40)⟩,⟨(R Z2714 u84 84),(R Z7005 u31 31),(R Z2714 u84 84),(R Z2714 u84 84)⟩,Z3732⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3787,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z958,(R Z4958 u14 14),Z958,Z958⟩,⟨(R u71 Z2022 71),Z5614,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u62 (R u38 Z2789 38) 62),Z7121,(R u62 (R u38 Z2789 38) 62),(R u62 (R u38 Z2789 38) 62)⟩⟩,⟨⟨(R Z295 u102 102),(R Z4092 u14 14),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1182,(R (R Z5090 u84 84) u100 100),Z1182,Z1182⟩,⟨Z2224,Z5791,Z2224,Z2224⟩,⟨(R u57 Z3032 57),Z7396,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R (R (R Z463 u12 12) u14 14) u26 26),Z4359,(R (R (R Z463 u12 12) u14 14) u26 26),(R (R (R Z463 u12 12) u14 14) u26 26)⟩,⟨Z1390,(R Z5235 u100 100),Z1390,Z1390⟩,⟨(R u126 Z2377 126),Z6756,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3352,(R Z7601 u31 31),Z3352,Z3352⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),Z4594,(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨Z1746,Z5473,Z1746,Z1746⟩,⟨Z2589,(R Z6899 u52 52),Z2589,Z2589⟩,⟨Z3589,(R Z7813 u52 52),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3840,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u117 Z1053 117),(R Z4981 u14 14),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u121 Z2117 121),Z5641,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u117 Z2855 117),(R Z7168 u52 52),(R u117 Z2855 117),(R u117 Z2855 117)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4136 u84 84) u93 93),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1222,(R Z5124 u84 84),Z1222,Z1222⟩,⟨Z2244,Z5823,Z2244,Z2244⟩,⟨Z3103,(R (R Z7455 u31 31) u80 80),Z3103,Z3103⟩⟩,⟨⟨Z493,(R Z4399 u93 93),Z493,Z493⟩,⟨(R Z1472 u61 61),Z5270,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R u63 Z2418 63),(R Z6808 u28 28),(R u63 Z2418 63),(R u63 Z2418 63)⟩,⟨Z3412,(R Z7690 u28 28),Z3412,Z3412⟩⟩,⟨⟨(R Z754 u80 80),Z4654,(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1805,(R (R Z5509 u93 93) u100 100),Z1805,Z1805⟩,⟨(R Z2637 u52 52),Z6929,(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3645⟩⟩,⟨⟨⟨Z88,Z3878,Z88,Z88⟩,⟨Z1101,(R Z5013 u14 14),Z1101,Z1101⟩,⟨Z2161,(R Z5680 u100 100),Z2161,Z2161⟩,⟨(R Z2927 u104 104),(R Z7258 u31 31),(R Z2927 u104 104),(R Z2927 u104 104)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4200 u93 93),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u121 Z1276 121),(R Z5157 u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u76 Z2278 76),Z6245,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R u62 Z3193 62),(R (R Z7486 u52 52) u80 80),(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R u76 Z575 76),Z4442,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R (R Z1632 u28 28) u64 64),Z5295,(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨Z2458,(R Z6845 u28 28),Z2458,Z2458⟩,⟨Z3470,(R (R Z7737 u28 28) u31 31),Z3470,Z3470⟩⟩,⟨⟨(R u65 Z840 65),Z4703,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u40 Z1836 40),(R Z5546 u93 93),(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨Z2659,(R Z6983 u31 31),Z2659,Z2659⟩,Z3707⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R (R Z4051 u14 14) u84 84),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R u7 Z1132 7),(R Z5034 u14 14),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2197,Z5755,Z2197,Z2197⟩,⟨(R u121 Z2957 121),(R Z7323 u31 31),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4316 u93 93),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R (R Z1364 u28 28) u31 31),(R Z5181 u84 84),(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨Z2330,Z6731,Z2330,Z2330⟩,⟨(R Z3315 u127 127),(R (R Z7537 u31 31) u52 52),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨Z615,(R Z4494 u100 100),Z615,Z615⟩,⟨(R u65 Z1698 65),Z5436,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 Z2516 57),(R Z6879 u52 52),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3517,(R (R Z7768 u28 28) u52 52),Z3517,Z3517⟩⟩,⟨⟨Z897,(R (R Z4923 u14 14) u93 93),Z897,Z897⟩,⟨(R u38 Z1949 38),(R Z5575 u93 93),(R u38 Z1949 38),(R u38 Z1949 38)⟩,⟨(R (R Z2718 u84 84) u100 100),Z7016,(R (R Z2718 u84 84) u100 100),(R (R Z2718 u84 84) u100 100)⟩,Z3739⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34419 ok34419)
