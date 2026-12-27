import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s39963 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3260715) (lf 7453367402570055188518) (lf 90117)) (node (lf 123708011454609) (lf 1035953265466703883) (lf 123708011454609) (lf 123708011454609)) (node (lf 13356277955) (lf 9150611993433217990732) (lf 13356277955) (lf 13356277955)) (node (lf 9371954918371161129118) (lf 7231979437793722482700) (lf 9371954918371161129118) (lf 9371954918371161129118))) (node (node (lf 1138699) (lf 3359067) (lf 108864000032838) (lf 1138699)) (node (lf 1400875) (lf 864785690750533676) (lf 1400875) (lf 1400875)) (node (lf 57729259986953) (lf 909815093511405600) (lf 57729259986953) (lf 57729259986953)) (node (lf 57731273498697) (lf 828747003898052630) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 11879587985) (lf 9060139019) (lf 11879587985) (lf 11879587985)) (node (lf 11216124835161333678096) (lf 1026937269984591926) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 7449731147) (lf 7305631303900850290696) (lf 7449731147) (lf 7449731147)) (node (lf 1657386792662138960) (lf 8781559988681230073878) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 6862900449933387776138) (lf 1144016568994218042) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 855787295844221098) (lf 8412634137495366893632) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 12544308434414017740820) (lf 1071931485487693832) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 140204310257855) (lf 7305766425083811184672) (lf 140204310257855) (lf 140204310257855)))) (node (node (node (lf 1335431) (lf 3440955) (lf 101166479114282) (lf 1335431)) (node (lf 12013854883) (lf 1117024657037197323) (lf 12013854883) (lf 12013854883)) (node (lf 55531042086981) (lf 9371972926716181774420) (lf 55531042086981) (lf 55531042086981)) (node (lf 6913024067) (lf 8191029990041315360788) (lf 6913024067) (lf 6913024067))) (node (node (lf 81000834017453136398098442) (lf 3424613) (lf 7453376422963449479230) (lf 81000834017453136398098442)) (node (lf 24741897609229) (lf 8412616112101741101100) (lf 24741897609229) (lf 24741897609229)) (node (lf 14027399305) (lf 5903588682303826657288) (lf 14027399305) (lf 14027399305)) (node (lf 16040878283) (lf 6125057705276382412822) (lf 16040878283) (lf 16040878283))) (node (node (lf 12013756563) (lf 1035913683047514123) (lf 12013756563) (lf 12013756563)) (node (lf 3691405347) (lf 1144039658134208566) (lf 3691405347) (lf 3691405347)) (node (lf 44535523156041) (lf 7453232278088559411208) (lf 44535523156041) (lf 44535523156041)) (node (lf 974899) (lf 7010510430214329516058) (lf 974899) (lf 974899))) (node (node (lf 103914654638235) (lf 918844284206678088) (lf 103914654638235) (lf 103914654638235)) (node (lf 35738356244535) (lf 9371972915721065496640) (lf 35738356244535) (lf 35738356244535)) (node (lf 16711950549) (lf 8781316788803793485836) (lf 16711950549) (lf 16711950549)) (node (lf 3482023) (lf 909815092638990368) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4630618117) (lf 3195205) (lf 101166881767472) (lf 4630618117)) (node (lf 1351813) (lf 7379562406379015110684) (lf 1351813) (lf 1351813)) (node (lf 125908377182341) (lf 9371981937213971415130) (lf 125908377182341) (lf 125908377182341)) (node (lf 107598678058756990325784612) (lf 7453205263087864905748) (lf 107598678058756990325784612) (lf 107598678058756990325784612))) (node (node (lf 1187975) (lf 3457393) (lf 891820485338775620) (lf 1187975)) (node (lf 8707709976289488486564) (lf 864793387331960886) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8043708269824413548682) (lf 828743704423596040) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 15906676941) (lf 8191120063133374562326) (lf 15906676941) (lf 15906676941))) (node (node (lf 188435) (lf 109960223064118) (lf 188435) (lf 188435)) (node (lf 12416491669) (lf 8486403096093294919738) (lf 12416491669) (lf 12416491669)) (node (lf 132506252353743) (lf 855785093397463048) (lf 132506252353743) (lf 132506252353743)) (node (lf 8523817079) (lf 909811794104107034) (lf 8523817079) (lf 8523817079))) (node (node (lf 6375612447) (lf 1035940073541779532) (lf 6375612447) (lf 6375612447)) (node (lf 864796144299262110) (lf 9150539933640156676168) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 122610245066955) (lf 7231817308207136849932) (lf 122610245066955) (lf 122610245066955)) (node (lf 3211535) (lf 792723701350400036) (lf 3211535) (lf 3211535)))) (node (node (node (lf 73735) (lf 3178833) (lf 8781650074967428808752) (lf 73735)) (node (lf 11879637157) (lf 9150539909450900865052) (lf 11879637157) (lf 11879637157)) (node (lf 98531217785703672605851654) (lf 9150666049822886068324) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 108203214782563847118798918) (lf 8191210134026410508308) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 2214731789) (lf 3187075) (lf 1071967769371410506) (lf 2214731789)) (node (lf 11879702699) (lf 1116998268757737526) (lf 11879702699) (lf 11879702699)) (node (lf 130306155323589) (lf 7305586267904576503816) (lf 130306155323589) (lf 130306155323589)) (node (lf 140203907735783) (lf 8191210135125922136086) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1269787) (lf 136348770959414) (lf 1269787) (lf 1269787)) (node (lf 16711688377) (lf 9371972912422530613306) (lf 16711688377) (lf 16711688377)) (node (lf 1728595) (lf 7453367386077380771848) (lf 1728595) (lf 1728595)) (node (lf 1693419988264583272) (lf 8781397864592202580000) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 14966841503) (lf 1008926172627337306) (lf 14966841503) (lf 14966841503)) (node (lf 106115691389105) (lf 9371972920119112007752) (lf 106115691389105) (lf 106115691389105)) (node (lf 69825498701855) (lf 7305658327697637818380) (lf 69825498701855) (lf 69825498701855)) (node (lf 3440925) (lf 7010528451209908797478) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 286731) (lf 3522861) (lf 7674755353052736733222) (lf 286731)) (node (lf 8265006124671624773776) (lf 1117018061242564708) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 13624729795) (lf 9371981929517390020684) (lf 13624729795) (lf 13624729795)) (node (lf 53332689952801) (lf 7453367388276404027404) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 614411) (lf 3490139) (lf 111063023288394) (lf 614411)) (node (lf 10994466657705893576714) (lf 1144008871808253996) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 57729796874249) (lf 909818392046288934) (lf 57729796874249) (lf 57729796874249)) (node (lf 66528037642341) (lf 7674539171474529533974) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1204243) (lf 136348502523915) (lf 1204243) (lf 1204243)) (node (lf 12953460909) (lf 1144030862041055286) (lf 12953460909) (lf 12953460909)) (node (lf 14027448523) (lf 720650714149552136) (lf 14027448523) (lf 14027448523)) (node (lf 132507192107185) (lf 8781650060673777647638) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 8043618172539877081226) (lf 954868683179196480) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 855786745484361882) (lf 8486457142587358347328) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 117112149942421) (lf 6051198665889813790732) (lf 117112149942421) (lf 117112149942421)) (node (lf 140204243140798) (lf 855771897110446112) (lf 140204243140798) (lf 140204243140798)))) (node (node (node (lf 1597579) (lf 3244351) (lf 855777394668585002) (lf 1597579)) (node (lf 8338730055520019054755) (lf 1144050654123114616) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 117111478853827) (lf 9150666041026793046100) (lf 117111478853827) (lf 117111478853827)) (node (lf 15369789635) (lf 828747003763834900) (lf 15369789635) (lf 15369789635))) (node (node (lf 112711552966797) (lf 3359079) (lf 7674755366246876266558) (lf 112711552966797)) (node (lf 1351104630041640972) (lf 9150503889449974857772) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 99739700883462732043010058) (lf 6493884492663606050824) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 130857723248842) (lf 7453223278585886048278) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 5704425491) (lf 900814492534374444) (lf 5704425491) (lf 5704425491)) (node (lf 1466531) (lf 1117024657037197366) (lf 1466531) (lf 1466531)) (node (lf 62128917192781) (lf 8781397851398063046664) (lf 62128917192781) (lf 62128917192781)) (node (lf 13651122103079349665842) (lf 7453250302382673575962) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 103914654638229) (lf 1008916276754251848) (lf 103914654638229) (lf 103914654638229)) (node (lf 69823216705591) (lf 9372062987713613070400) (lf 69823216705591) (lf 69823216705591)) (node (lf 15034122440) (lf 6124994649384040972300) (lf 15034122440) (lf 15034122440)) (node (lf 3178761) (lf 999887085186564128) (lf 3178761) (lf 3178761)))) (node (node (node (lf 9463472261) (lf 3293511) (lf 7453340386469849055280) (lf 9463472261)) (node (lf 15369347237) (lf 9371810766343270563868) (lf 15369347237) (lf 15369347237)) (node (lf 8412670170696942895236) (lf 8486529217773582450784) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 129757741858980) (lf 7305658332095684329492) (lf 129757741858980) (lf 129757741858980))) (node (node (lf 1302667) (lf 3391859) (lf 8781650085962545086532) (lf 1302667)) (node (lf 8707709976289488437388) (lf 981886979388424246) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 42336231399437) (lf 7674512142180183867400) (lf 42336231399437) (lf 42336231399437)) (node (lf 69826572574823) (lf 792716004769005590) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 86871553228934) (lf 116557561364534) (lf 86871553228934) (lf 86871553228934)) (node (lf 101167016476820) (lf 7822338323837052616762) (lf 101167016476820) (lf 101167016476820)) (node (lf 132506252353741) (lf 936849886690279432) (lf 132506252353741) (lf 132506252353741)) (node (lf 8523800679) (lf 6493992592248802672672) (lf 8523800679) (lf 8523800679))) (node (node (lf 4228112407) (lf 1117004867103031372) (lf 4228112407) (lf 4228112407)) (node (lf 1144019871287591070) (lf 8486484168583169130568) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 122060489244874) (lf 6125039685380314759180) (lf 122060489244874) (lf 122060489244874)) (node (lf 3326223) (lf 101166076461092) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1122439) (lf 3342673) (lf 936853188446388286) (lf 1122439)) (node (lf 11879637129) (lf 9371954881531346681884) (lf 11879637129) (lf 11879637129)) (node (lf 127007486173379) (lf 9372026979807314968678) (lf 127007486173379) (lf 127007486173379)) (node (lf 135805726941383) (lf 7453376399873705295892) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 3288473609) (lf 3416479) (lf 3288473609) (lf 3288473609)) (node (lf 11745452199) (lf 1008916274136809526) (lf 11745452199) (lf 11745452199)) (node (lf 1062963875027697860) (lf 675614717875765256) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 17114718439) (lf 7453367393773962166294) (lf 17114718439) (lf 17114718439))) (node (node (lf 85232590831888008332066826) (lf 864793392365174842) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 34638576115755) (lf 9372026955618059157562) (lf 34638576115755) (lf 34638576115755)) (node (lf 679955) (lf 7453376393276635529224) (lf 679955) (lf 679955)) (node (lf 16712122552) (lf 7674638256163890004000) (lf 16712122552) (lf 16712122552))) (node (node (lf 53330676293663) (lf 1117012563684425818) (lf 53330676293663) (lf 53330676293663)) (node (lf 106115557171361) (lf 9150666034429723279432) (lf 106115557171361) (lf 106115557171361)) (node (lf 8523603999) (lf 7453250294686092181516) (lf 8523603999) (lf 8523603999)) (node (lf 3277089) (lf 882806693175001126) (lf 3277089) (lf 3277089))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309873) (lf 8191291208715307974694) (lf 77978150488493595035746308)) (node (lf 2617548835) (lf 1080990363735162982) (lf 2617548835) (lf 2617548835)) (node (lf 15235375299) (lf 9150566961834990714964) (lf 15235375299) (lf 15235375299)) (node (lf 193520556703776) (lf 936825695286984716) (lf 193520556703776) (lf 193520556703776))) (node (node (lf 1663115) (lf 3318163) (lf 122058139566174) (lf 1663115)) (node (lf 12550774955) (lf 9371783753541599313964) (lf 12550774955) (lf 12550774955)) (node (lf 13490512069) (lf 936853183950094398) (lf 13490512069) (lf 13490512069)) (node (lf 13282196226605860044900) (lf 6493974572352735019030) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 5570256915) (lf 864776899422322716) (lf 5570256915) (lf 5570256915)) (node (lf 132504104607917) (lf 1026943867054456886) (lf 132504104607917) (lf 132504104607917)) (node (lf 13893198023) (lf 7453223270889304653832) (lf 13893198023) (lf 13893198023)) (node (lf 132507124990128) (lf 828750302701420570) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 15944730714125) (lf 1035933476472012864) (lf 15944730714125) (lf 15944730714125)) (node (lf 12685107357) (lf 9150566950839874437184) (lf 12685107357) (lf 12685107357)) (node (lf 5570617367) (lf 828743704692031500) (lf 5570617367) (lf 5570617367)) (node (lf 3187075) (lf 8191237162221244547104) (lf 3187075) (lf 3187075)))) (node (node (node (lf 7158066364012550996100) (lf 3375425) (lf 8191264189316566958122) (lf 7158066364012550996100)) (node (lf 10773348923200854310916) (lf 837755296490635292) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 117111747322053) (lf 8486511200076538052698) (lf 117111747322053) (lf 117111747322053)) (node (lf 15504007331) (lf 7453178241490100633620) (lf 15504007331) (lf 15504007331))) (node (node (lf 7527046286980976582794) (lf 3342697) (lf 8191291221909447508030) (lf 7527046286980976582794)) (node (lf 103915460059301) (lf 9150566939844758159404) (lf 103915460059301) (lf 103915460059301)) (node (lf 13893214411) (lf 7453115184498247565320) (lf 13893214411) (lf 13893214411)) (node (lf 130857051963562) (lf 7305658333195195957270) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 117108525670547) (lf 1035922479140667403) (lf 117108525670547) (lf 117108525670547)) (node (lf 12685090995) (lf 7822284280641524072506) (lf 12685090995) (lf 12685090995)) (node (lf 101553901283135817486237712) (lf 7305676339897124077576) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1859795) (lf 999900282681540634) (lf 1859795) (lf 1859795))) (node (node (lf 846764701413228692) (lf 1035937872303685643) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 96114251522628260181950494) (lf 8412634141893413404744) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 136354475966664) (lf 7231799293808627335180) (lf 136354475966664) (lf 136354475966664)) (node (lf 3326217) (lf 7010510435711887654948) (lf 3326217) (lf 3326217)))) (node (node (node (lf 10000375941) (lf 3195211) (lf 891809490222497840) (lf 10000375941)) (node (lf 10846928735012479320070) (lf 8412616103305648078876) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 43435608825923) (lf 9150621011627589025888) (lf 43435608825923) (lf 43435608825923)) (node (lf 1892455) (lf 7453277320681902964756) (lf 1892455) (lf 1892455))) (node (node (lf 1433735) (lf 3252619) (lf 936857581124190278) (lf 1433735)) (node (lf 4228259887) (lf 900825483422728246) (lf 4228259887) (lf 4228259887)) (node (lf 1495239061920104460) (lf 5903633718300100444168) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 13503521126143398363182) (lf 909828289865531414) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 2214780949) (lf 123154631229494) (lf 2214780949) (lf 2214780949)) (node (lf 30239992635415) (lf 9371864826031473524794) (lf 30239992635415) (lf 30239992635415)) (node (lf 132505178546321) (lf 7231979435594699227144) (lf 132505178546321) (lf 132505178546321)) (node (lf 7986798647) (lf 6494001599448057430048) (lf 7986798647) (lf 7986798647))) (node (node (lf 10805829783) (lf 1026937272333533268) (lf 10805829783) (lf 10805829783)) (node (lf 175926223028272) (lf 8412724213885960978504) (lf 175926223028272) (lf 175926223028272)) (node (lf 999919527894007962) (lf 7231844329804901122060) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3162395) (lf 8191210142822503530532) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1122313) (lf 3473749) (lf 891820490707484740) (lf 1122313)) (node (lf 12416491657) (lf 9371972895929856196636) (lf 12416491657) (lf 12416491657)) (node (lf 1035941177416278150) (lf 909801899371872264) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 1108016365720846534) (lf 7674755343157132083220) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 5436219409) (lf 3539325) (lf 5436219409) (lf 5436219409)) (node (lf 16040452263) (lf 1117002666804314166) (lf 16040452263) (lf 16040452263)) (node (lf 1062963875027648652) (lf 7010456377123196321800) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 17114718383) (lf 7453376400973216923670) (lf 17114718383) (lf 17114718383))) (node (node (lf 102815008792731) (lf 981886982677020730) (lf 102815008792731) (lf 102815008792731)) (node (lf 1414164371814629402) (lf 8043681241621995257920) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 14295916691) (lf 8781541966586139164680) (lf 14295916691) (lf 14295916691)) (node (lf 2089087) (lf 882806692772347936) (lf 2089087) (lf 2089087))) (node (node (lf 4362346513) (lf 1035951068658057312) (lf 4362346513) (lf 4362346513)) (node (lf 869299194305118368) (lf 8486457149184428113996) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 123710025195679) (lf 792710507210866700) (lf 123710025195679) (lf 123710025195679)) (node (lf 3162407) (lf 999900283486847014) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1335429) (lf 3424567) (lf 7453277332776530870314) (lf 1335429)) (node (lf 6644097059) (lf 1144040758250029158) (lf 6644097059) (lf 6644097059)) (node (lf 46734412128323) (lf 9371954912317672259668) (lf 46734412128323) (lf 46734412128323)) (node (lf 15101206689) (lf 828744804740546580) (lf 15101206689) (lf 15101206689))) (node (node (lf 42334217805837) (lf 3490145) (lf 7453367415764194721854) (lf 42334217805837)) (node (lf 6862972516324592599178) (lf 7527172396562072010796) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 13490512009) (lf 1071978764957499486) (lf 13490512009) (lf 13490512009)) (node (lf 16040960203) (lf 7453205264187376533526) (lf 16040960203) (lf 16040960203))) (node (node (lf 14161191059) (lf 954848892238331932) (lf 14161191059) (lf 14161191059)) (node (lf 16174686353) (lf 1144037459110920246) (lf 16174686353) (lf 16174686353)) (node (lf 16040714439) (lf 828753600028393480) (lf 16040714439) (lf 16040714439)) (node (lf 958547) (lf 7453205266386399789082) (lf 958547) (lf 958547))) (node (node (lf 1279038238836817932) (lf 1116998269764829248) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1548461) (lf 9371954901322555981888) (lf 1548461) (lf 1548461)) (node (lf 1540295950055653398) (lf 7453151215494289850380) (lf 1540295950055653398) (lf 1540295950055653398)) (node (lf 3293443) (lf 8191246169420499304480) (lf 3293443) (lf 3293443)))) (node (node (node (lf 2483101701) (lf 3522881) (lf 999892582744703018) (lf 2483101701)) (node (lf 15369281699) (lf 1144000075715231772) (lf 15369281699) (lf 15369281699)) (node (lf 117111478853765) (lf 8855464095949909688410) (lf 117111478853765) (lf 117111478853765)) (node (lf 57731139264581) (lf 828750302298767380) (lf 57731139264581) (lf 57731139264581))) (node (node (lf 647199) (lf 3309935) (lf 8781650082664010203198) (lf 647199)) (node (lf 130304007577741) (lf 9150620983040286703660) (lf 130304007577741) (lf 130304007577741)) (node (lf 120410416439491) (lf 5682263782215928414216) (lf 120410416439491) (lf 120410416439491)) (node (lf 1941677) (lf 747680008495218710) (lf 1941677) (lf 1941677))) (node (node (lf 14295474325) (lf 102263641554998) (lf 14295474325) (lf 14295474325)) (node (lf 12685041813) (lf 9371810782835944980538) (lf 12685041813) (lf 12685041813)) (node (lf 114912858317001) (lf 7305703361494888349704) (lf 114912858317001) (lf 114912858317001)) (node (lf 991349) (lf 7453367395972985421850) (lf 991349) (lf 991349))) (node (node (lf 1302559) (lf 1144024265575612488) (lf 1302559) (lf 1302559)) (node (lf 140200686117039) (lf 9371864833728054919240) (lf 140200686117039) (lf 140200686117039)) (node (lf 1558297154224275530) (lf 6125012663782550487052) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3260685) (lf 7453250307880231714852) (lf 3260685) (lf 3260685)))) (node (node (node (lf 13221666949) (lf 3391821) (lf 8781560002974881234992) (lf 13221666949)) (node (lf 11745419427) (lf 9371846795140289593372) (lf 11745419427) (lf 11745419427)) (node (lf 5302181955) (lf 9372063005305799114848) (lf 5302181955) (lf 5302181955)) (node (lf 57731273252903) (lf 936849887495585812) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1695919) (lf 3449251) (lf 8191291228506517274698) (lf 1695919)) (node (lf 7449468971) (lf 1008911876090232886) (lf 7449468971) (lf 7449468971)) (node (lf 130306155323595) (lf 6493929528659879837704) (lf 130306155323595) (lf 130306155323595)) (node (lf 16175194343) (lf 1071957876451164182) (lf 16175194343) (lf 16175194343))) (node (node (lf 1261025489326342152) (lf 126453166161974) (lf 1261025489326342152) (lf 1261025489326342152)) (node (lf 11437512784544503578646) (lf 9371900854828492554298) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 8855378520966094717072) (lf 8191210127429340741640) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 17114783975) (lf 7453232291282698944544) (lf 17114783975) (lf 17114783975))) (node (node (lf 12819095707) (lf 1117009264881107028) (lf 12819095707) (lf 12819095707)) (node (lf 175926222913568) (lf 9371954905720602493000) (lf 175926222913568) (lf 175926222913568)) (node (lf 69825498701915) (lf 7010501415318493364236) (lf 69825498701915) (lf 69825498701915)) (node (lf 3293467) (lf 8191264186018032074788) (lf 3293467) (lf 3293467)))) (node (node (node (lf 9731907717) (lf 3408215) (lf 107764488405060) (lf 9731907717)) (node (lf 96768164659336) (lf 9150666010240467468316) (lf 96768164659336) (lf 96768164659336)) (node (lf 57729259987013) (lf 720658411603361814) (lf 57729259987013) (lf 57729259987013)) (node (lf 1108016365720617126) (lf 936830093333495828) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 14026940557) (lf 3441023) (lf 14026940557) (lf 14026940557)) (node (lf 62126769446957) (lf 1117004865827602486) (lf 62126769446957) (lf 62126769446957)) (node (lf 6376005711) (lf 8191047997842755108872) (lf 6376005711) (lf 6376005711)) (node (lf 62129856913489) (lf 8781541974282720559126) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 120409073885339) (lf 1035930175722176523) (lf 120409073885339) (lf 120409073885339)) (node (lf 105016045559963) (lf 8855337980866691924032) (lf 105016045559963) (lf 105016045559963)) (node (lf 1744981) (lf 8781559980984648679432) (lf 1744981) (lf 1744981)) (node (lf 1720444884563509310) (lf 999900283084193824) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 123705863954589) (lf 1117015862219309152) (lf 123705863954589) (lf 123705863954589)) (node (lf 1597507) (lf 9150593979034708475980) (lf 1597507) (lf 1597507)) (node (lf 140202699612319) (lf 936849886958714892) (lf 140202699612319) (lf 140202699612319)) (node (lf 3326247) (lf 7305766428382346068006) (lf 3326247) (lf 3326247)))))) (node (node (node (node (node (lf 155653) (lf 3309867) (lf 7453376409769309945894) (lf 155653)) (node (lf 864779649745649808) (lf 1035953267949748324) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 13624713411) (lf 9371972922318135263308) (lf 13624713411) (lf 13624713411)) (node (lf 1144037465621381278) (lf 7453340366678639755276) (lf 1144037465621381278) (lf 1144037465621381278))) (node (node (lf 106507) (lf 3391835) (lf 1071965575314260038) (lf 106507)) (node (lf 32438747504683) (lf 900814488306368556) (lf 32438747504683) (lf 32438747504683)) (node (lf 57729796874309) (lf 999887086058979360) (lf 57729796874309) (lf 57729796874309)) (node (lf 66528037642343) (lf 7010456384819777716246) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 14027071633) (lf 116557292929035) (lf 14027071633) (lf 14027071633)) (node (lf 11879702701) (lf 1035944469373550646) (lf 11879702701) (lf 11879702701)) (node (lf 6375989319) (lf 7453205256490795139080) (lf 6375989319) (lf 6375989319)) (node (lf 1657386792662138928) (lf 8191291199919214952470) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 8043492070650799079562) (lf 1144016569262653498) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 855787295844221082) (lf 9150503900445091135552) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1531287650685190164) (lf 5534689831825006821388) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 140203773386943) (lf 7453340377673756033056) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 1597575) (lf 3506491) (lf 1071957877793341482) (lf 1597575)) (node (lf 15235080355) (lf 1117024658312331376) (lf 15235080355) (lf 15235080355)) (node (lf 97926090784102505085681668) (lf 8855473099850629562452) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 6913024035) (lf 675621314945531924) (lf 6913024035) (lf 6913024035))) (node (node (lf 86321394720901) (lf 3457381) (lf 7674737351848366751806) (lf 86321394720901)) (node (lf 26941055082509) (lf 8855337969871575646252) (lf 26941055082509) (lf 26941055082509)) (node (lf 936859236700815496) (lf 6051162634893771505672) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16040878251) (lf 6272631657866327261206) (lf 16040878251) (lf 16040878251))) (node (node (lf 14161240211) (lf 1116978478555529244) (lf 14161240211) (lf 14161240211)) (node (lf 3691405331) (lf 1080990361923141686) (lf 3691405331) (lf 3691405331)) (node (lf 62127843434573) (lf 7674593206973476683784) (lf 62127843434573) (lf 62127843434573)) (node (lf 811091) (lf 7305658335394219212826) (lf 811091) (lf 811091))) (node (node (lf 86322065875085) (lf 918844284475113544) (lf 86322065875085) (lf 86322065875085)) (node (lf 69823350956091) (lf 9150620994035402981440) (lf 69823350956091) (lf 69823350956091)) (node (lf 16711852233) (lf 5682272791614206427148) (lf 16711852233) (lf 16711852233)) (node (lf 3514795) (lf 8781559994178788212768) (lf 3514795) (lf 3514795)))) (node (node (node (lf 2483200005) (lf 3162439) (lf 1071957878195994672) (lf 2483200005)) (node (lf 1876133) (lf 8412580074508629049372) (lf 1876133) (lf 1876133)) (node (lf 8412670172896167502018) (lf 9150666044325327929434) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 13134604253569890156580) (lf 8191075026037589147668) (lf 13134604253569890156580) (lf 13134604253569890156580))) (node (node (lf 1302673) (lf 3482023) (lf 8191291225207982391364) (lf 1302673)) (node (lf 8707655931444491223180) (lf 900822184887795766) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1679437) (lf 7010429355525432049672) (lf 1679437) (lf 1679437)) (node (lf 15906676909) (lf 828759098526138390) (lf 15906676909) (lf 15906676909))) (node (node (lf 3691241495) (lf 112159246352438) (lf 3691241495) (lf 3691241495)) (node (lf 12684927125) (lf 8855337977568157040698) (lf 12684927125) (lf 12684927125)) (node (lf 123709085556937) (lf 882806691161735176) (lf 123709085556937) (lf 123709085556937)) (node (lf 8121147495) (lf 8781559990880253329434) (lf 8121147495) (lf 8121147495))) (node (node (lf 2080595991) (lf 1035940071326973963) (lf 2080595991) (lf 2080595991)) (node (lf 1144019871287689390) (lf 9371900862525073948744) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 122610245066907) (lf 7305604284502109274124) (lf 122610245066907) (lf 122610245066907)) (node (lf 3244303) (lf 855785095276511268) (lf 3244303) (lf 3244303)))) (node (node (node (lf 188423) (lf 3211601) (lf 882809992917844030) (lf 188423)) (node (lf 12416508069) (lf 8412724189696705167388) (lf 12416508069) (lf 12416508069)) (node (lf 113812943986883) (lf 9372026978707803340900) (lf 113812943986883) (lf 113812943986883)) (node (lf 131407143526599) (lf 855765300040679444) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 3288473613) (lf 3219847) (lf 999913473465630800) (lf 3288473613)) (node (lf 11879702695) (lf 1144019866924613686) (lf 11879702695) (lf 11879702695)) (node (lf 114912724033677) (lf 7453160220494521352200) (lf 114912724033677) (lf 114912724033677)) (node (lf 132507192058031) (lf 855766399552307222) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 50031738724379) (lf 139647037456438) (lf 50031738724379) (lf 50031738724379)) (node (lf 2039993) (lf 9150620990736868098106) (lf 2039993) (lf 2039993)) (node (lf 696403) (lf 7674728314962298044424) (lf 696403) (lf 696403)) (node (lf 206716307161204) (lf 7453250305681208459296) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 8191210140627843104918) (lf 1035947767908483083) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 106115691389089) (lf 8855473093253559795784) (lf 106115691389089) (lf 106115691389089)) (node (lf 6376087631) (lf 7453232280287582666764) (lf 6376087631) (lf 6376087631)) (node (lf 3490077) (lf 7453250308979743342630) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 548875) (lf 3178801) (lf 8191264187117543702566) (lf 548875)) (node (lf 1008911880453079184) (lf 1144039658738401380) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 14161600707) (lf 9150666036628746534988) (lf 14161600707) (lf 14161600707)) (node (lf 193520556818512) (lf 7674755338759085572108) (lf 193520556818512) (lf 193520556818512))) (node (node (lf 1155211) (lf 3539291) (lf 1071967774337515594) (lf 1155211)) (node (lf 10994520702001000833034) (lf 7084387488397454164012) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 12101532526851584983048) (lf 909820591069544490) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 62129454227529) (lf 8191048005539336503318) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 1543675923) (lf 774704907143184412) (lf 1543675923) (lf 1543675923)) (node (lf 11879686289) (lf 1080983764853276726) (lf 11879686289) (lf 11879686289)) (node (lf 14027448519) (lf 6272631650169745866760) (lf 14027448519) (lf 14027448519)) (node (lf 132507191877809) (lf 1071939182069088278) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1286173) (lf 981890280943468608) (lf 1286173) (lf 1286173)) (node (lf 12953559227) (lf 8855392024062220468288) (lf 12953559227) (lf 12953559227)) (node (lf 14295802005) (lf 6124985642184786214924) (lf 14295802005) (lf 14295802005)) (node (lf 140203706269886) (lf 7305793446681575456800) (lf 140203706269886) (lf 140203706269886)))) (node (node (node (lf 1335443) (lf 3277119) (lf 7453367404769078444074) (lf 1335443)) (node (lf 1351717) (lf 7379472334386467536924) (lf 1351717) (lf 1351717)) (node (lf 125907571876035) (lf 9372026969911710318676) (lf 125907571876035) (lf 125907571876035)) (node (lf 15369789603) (lf 7010456383720266088468) (lf 15369789603) (lf 15369789603))) (node (node (lf 6346382602072256233604) (lf 3408231) (lf 8191264200311683235902) (lf 6346382602072256233604)) (node (lf 1351106279510409228) (lf 8486457131592242069548) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 12175202411205714526218) (lf 7010393326728413020168) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 130857723248810) (lf 738672809240461334) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 5704491029) (lf 900814492802809900) (lf 5704491029) (lf 5704491029)) (node (lf 1466515) (lf 1144050653250650166) (lf 1466515) (lf 1466515)) (node (lf 62128917192777) (lf 6494019600652427411464) (lf 62128917192777) (lf 62128917192777)) (node (lf 2023651) (lf 7010555466210603302938) (lf 2023651) (lf 2023651))) (node (node (lf 103914654638221) (lf 1026930675263766600) (lf 103914654638221) (lf 103914654638221)) (node (lf 96111964126363120197550110) (lf 7822338331533634011208) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 16644833492) (lf 6272568601973985820684) (lf 16644833492) (lf 16644833492)) (node (lf 3211529) (lf 8781650066171335786528) (lf 3211529) (lf 3211529)))) (node (node (node (lf 10000343173) (lf 3457353) (lf 855780693203468336) (lf 10000343173)) (node (lf 15369281669) (lf 7527172387765978988572) (lf 15369281669) (lf 15369281669)) (node (lf 8412670172895966150788) (lf 8855464099248444571744) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 125909249589412) (lf 7453232284685629177876) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 1433739) (lf 3424627) (lf 1071964470836527172) (lf 1433739)) (node (lf 1433647) (lf 1026922976333217846) (lf 1433647) (lf 1433647)) (node (lf 44535388872717) (lf 8191020976244990836744) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129856897103) (lf 855785094336987158) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 86871553228934) (lf 119855827861558) (lf 86871553228934) (lf 86871553228934)) (node (lf 103366039732372) (lf 8412634134196832010298) (lf 103366039732372) (lf 103366039732372)) (node (lf 123709085556881) (lf 999900281473581064) (lf 123709085556881) (lf 123709085556881)) (node (lf 1040503) (lf 828752502127362080) (lf 1040503) (lf 1040503))) (node (node (lf 6375596055) (lf 981901276059746388) (lf 6375596055) (lf 6375596055)) (node (lf 1144019321196232862) (lf 8855419050058031251528) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 122060489244826) (lf 6272613637970259607564) (lf 122060489244826) (lf 122060489244826)) (node (lf 3408153) (lf 7305766427282834440228) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1237127) (lf 3375445) (lf 999903583229689918) (lf 1237127)) (node (lf 12416508041) (lf 8486529180390187106332) (lf 12416508041) (lf 12416508041)) (node (lf 927851487757353094) (lf 9372063008604333998182) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 135805726941351) (lf 7674737328758622568468) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 5435957257) (lf 3441021) (lf 5435957257) (lf 5435957257)) (node (lf 12819226795) (lf 1026930672914726966) (lf 12819226795) (lf 12819226795)) (node (lf 936861435992506508) (lf 8781325793804024987656) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 16040911055) (lf 7674728322658879438870) (lf 16040911055) (lf 16040911055))) (node (node (lf 85232590957989897477251082) (lf 900822189115768890) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 34638576050203) (lf 9372062984415078187066) (lf 34638576050203) (lf 34638576050203)) (node (lf 6107586627) (lf 7674737322161552801800) (lf 6107586627) (lf 6107586627)) (node (lf 3113076) (lf 792721502327144480) (lf 3113076) (lf 3113076))) (node (node (lf 4362346525) (lf 1144034161180262490) (lf 4362346525) (lf 4362346525)) (node (lf 106115557105825) (lf 9372026963314640552008) (lf 106115557105825) (lf 106115557105825)) (node (lf 105785658228184424664121374) (lf 765688909446594572) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3178789) (lf 891813892429758502) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1106053) (lf 3195187) (lf 999890383721447462) (lf 1106053)) (node (lf 2885984291) (lf 1117019160485757030) (lf 2885984291) (lf 2885984291)) (node (lf 8338874188302428700867) (lf 8412724220483030745172) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15101321425) (lf 5682272796012252938260) (lf 15101321425) (lf 15101321425))) (node (node (lf 1155085) (lf 3375457) (lf 1071978769453793374) (lf 1155085)) (node (lf 11745452195) (lf 7379562415175108132908) (lf 11745452195) (lf 11745452195)) (node (lf 110514274869385) (lf 104461457227838) (lf 110514274869385) (lf 110514274869385)) (node (lf 13282160193960349040712) (lf 828750302432985110) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 10134659219) (lf 900805696441352220) (lf 10134659219) (lf 10134659219)) (node (lf 132503030833297) (lf 1035951066443415606) (lf 132503030833297) (lf 132503030833297)) (node (lf 14966972619) (lf 8191093033839028895752) (lf 14966972619) (lf 14966972619)) (node (lf 1085498367919390896) (lf 7010483408616565243930) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 18143888187405) (lf 1035933474257109003) (lf 18143888187405) (lf 18143888187405)) (node (lf 1581245) (lf 8412724209487914467392) (lf 1581245) (lf 1581245)) (node (lf 7986733127) (lf 7010429357724455305228) (lf 7986733127) (lf 7986733127)) (node (lf 3195139) (lf 882793494874718240) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1089541) (lf 3408193) (lf 909820590197129258) (lf 1089541)) (node (lf 1315106069256880132) (lf 864776894657511452) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 125907840344261) (lf 8855446081551400173658) (lf 125907840344261) (lf 125907840344261)) (node (lf 1859779) (lf 6125039689778361270292) (lf 1859779) (lf 1859779))) (node (node (lf 7527046286980775231620) (lf 3162479) (lf 936853183077679166) (lf 7527046286980775231620)) (node (lf 130303739125925) (lf 9150593961442522431532) (lf 130303739125925) (lf 130303739125925)) (node (lf 120410282221763) (lf 7674476113383164837896) (lf 120410282221763) (lf 120410282221763)) (node (lf 1974509) (lf 7453232285785140805654) (lf 1974509) (lf 1974509))) (node (node (lf 14295408787) (lf 1035922481624170540) (lf 14295408787) (lf 14295408787)) (node (lf 12416606373) (lf 8412580091001303466042) (lf 12416606373) (lf 12416606373)) (node (lf 101553901350691461298487312) (lf 7453250292487068925960) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 1859763) (lf 7305766421785276301338) (lf 1859763) (lf 1859763))) (node (node (lf 846764701413228684) (lf 1080973870792310856) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 106115691405487) (lf 8486421118188385828936) (lf 106115691405487) (lf 106115691405487)) (node (lf 1794139) (lf 7453160222693544607756) (lf 1794139) (lf 1794139)) (node (lf 3178765) (lf 7453232293481722200100) (lf 3178765) (lf 3178765)))) (node (node (node (lf 11074117765) (lf 3260747) (lf 7674755358550294872112) (lf 11074117765)) (node (lf 10847144907794593103878) (lf 8486403079600620503068) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 56629748359235) (lf 9371981940512506298464) (lf 56629748359235) (lf 56629748359235)) (node (lf 57731273482279) (lf 792714905257377812) (lf 57731273482279) (lf 57731273482279))) (node (node (lf 1695879) (lf 3375481) (lf 999907975907491910) (lf 1695879)) (node (lf 7449485359) (lf 918839882200645686) (lf 7449485359) (lf 7449485359)) (node (lf 1495237412451287052) (lf 6051207670890045292552) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 13503584177088541343790) (lf 936849887629803542) (lf 13503584177088541343790) (lf 13503584177088541343790))) (node (node (lf 1543675913) (lf 125353386082358) (lf 1543675913) (lf 1543675913)) (node (lf 34638307581975) (lf 8412670162993851039802) (lf 34638307581975) (lf 34638307581975)) (node (lf 132506252353681) (lf 7305766411889671651336) (lf 132506252353681) (lf 132506252353681)) (node (lf 974903) (lf 828753601639006240) (lf 974903) (lf 974903))) (node (node (lf 12819112095) (lf 1035944471588290644) (lf 12819112095) (lf 12819112095)) (node (lf 175926223028256) (lf 8486511190180933402696) (lf 175926223028256) (lf 175926223028256)) (node (lf 1826911) (lf 7305631306099873546252) (lf 1826911) (lf 1826911)) (node (lf 3195163) (lf 855774096133701668) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1140924421) (lf 3490133) (lf 909834889216999492) (lf 1140924421)) (node (lf 12416589961) (lf 8855473069064303984668) (lf 12416589961) (lf 12416589961)) (node (lf 1035941177349128326) (lf 666609718516678668) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1108016365720846502) (lf 8191264177221939052564) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 9731940489) (lf 3359103) (lf 9731940489) (lf 9731940489)) (node (lf 16040583343) (lf 1144024264971190326) (lf 16040583343) (lf 16040583343)) (node (lf 1695823) (lf 7231817306008113594376) (lf 1695823) (lf 1695823)) (node (lf 140203773452495) (lf 7674737329858134196246) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 120407194837147) (lf 1008908580172857402) (lf 120407194837147) (lf 120407194837147)) (node (lf 1414164371814563866) (lf 8265042170506912530496) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 14698569923) (lf 7674755336560062316552) (lf 14698569923) (lf 14698569923)) (node (lf 69826438225983) (lf 891813892027105312) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 6510092321) (lf 1035951066443415563) (lf 6510092321) (lf 6510092321)) (node (lf 869299194305052832) (lf 9150539935839179931724) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 140202833862863) (lf 855785093665898508) (lf 140202833862863) (lf 140202833862863)) (node (lf 3211559) (lf 101166210678822) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1597573) (lf 3522871) (lf 792726999885283370) (lf 1597573)) (node (lf 11208532131) (lf 1144040757645852683) (lf 11208532131) (lf 11208532131)) (node (lf 46734412161093) (lf 8486529211176512684116) (lf 46734412161093) (lf 46734412161093)) (node (lf 123709957996704) (lf 7305586274501646270484) (lf 123709957996704) (lf 123709957996704))) (node (node (lf 80999653353768227677749252) (lf 3514795) (lf 7674728344649111994430) (lf 80999653353768227677749252)) (node (lf 1417261) (lf 7822320301741961707564) (lf 1417261) (lf 1417261)) (node (lf 14027399365) (lf 5460866824533992112136) (lf 14027399365) (lf 14027399365)) (node (lf 16040960171) (lf 8191075027137100775446) (lf 16040960171) (lf 16040960171))) (node (node (lf 10403111059) (lf 1008892087498440732) (lf 10403111059) (lf 10403111059)) (node (lf 8855301943827497320592) (lf 1035953265466703926) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 16040845519) (lf 7010510420318724866056) (lf 16040845519) (lf 16040845519)) (node (lf 958515) (lf 8191075029336124031002) (lf 958515) (lf 958515))) (node (node (lf 1279039888305586188) (lf 1116998270033264704) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 1548445) (lf 8486529200181396406336) (lf 1548445) (lf 1548445)) (node (lf 1540295949250248726) (lf 7674512144379207122956) (lf 1540295949250248726) (lf 1540295949250248726)) (node (lf 3318163) (lf 891800694129475616) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4630585349) (lf 3547567) (lf 855785096081817648) (lf 4630585349)) (node (lf 15369281699) (lf 7084387479601361141788) (lf 15369281699) (lf 15369281699)) (node (lf 125907571875973) (lf 9150612001129799385178) (lf 125907571875973) (lf 125907571875973)) (node (lf 57731139018789) (lf 7010483405318030360596) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 647215) (lf 3342703) (lf 1071961172301643838) (lf 647215)) (node (lf 103915460010125) (lf 9371981911925203976236) (lf 103915460010125) (lf 103915460010125)) (node (lf 13893198019) (lf 5903624711100845686792) (lf 13893198019) (lf 13893198019)) (node (lf 16175177957) (lf 6494019608349008805910) (lf 16175177957) (lf 16175177957))) (node (node (lf 14295408773) (lf 102263909990454) (lf 14295408773) (lf 14295408773)) (node (lf 12013838485) (lf 7527172404258653405242) (lf 12013838485) (lf 12013838485)) (node (lf 123709085573325) (lf 7453277314084833198088) (lf 123709085573325) (lf 123709085573325)) (node (lf 958565) (lf 7453376403172240179226) (lf 958565) (lf 958565))) (node (node (lf 2214846491) (lf 954875280248963148) (lf 2214846491) (lf 2214846491)) (node (lf 140200686117023) (lf 8412670170690432434248) (lf 140200686117023) (lf 140200686117023)) (node (lf 1558297154224275482) (lf 6272586616372495335436) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3293453) (lf 765702103586127908) (lf 3293453) (lf 3293453)))) (node (node (node (lf 13221798021) (lf 3440973) (lf 8191291214212866113584) (lf 13221798021)) (node (lf 15503515811) (lf 9150503880653881835548) (lf 15503515811) (lf 15503515811)) (node (lf 56630151012419) (lf 8855473108646722584676) (lf 56630151012419) (lf 56630151012419)) (node (lf 61029808365607) (lf 7305766418486741418004) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 7600842271574581133446) (lf 3473785) (lf 936859780147445834) (lf 7600842271574581133446)) (node (lf 4228243495) (lf 1026926274868150326) (lf 4228243495) (lf 4228243495)) (node (lf 114912724082829) (lf 828744803935240200) (lf 114912724082829) (lf 114912724082829)) (node (lf 17114734831) (lf 7305766419586253045782) (lf 17114734831) (lf 17114734831))) (node (node (lf 153933775552532) (lf 131950455947318) (lf 153933775552532) (lf 153933775552532)) (node (lf 11437512780695877238806) (lf 9371954898024021098554) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 8855446076609906966672) (lf 855758702970912776) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 139654621749478) (lf 7674593220167616217120) (lf 139654621749478) (lf 139654621749478))) (node (node (lf 14966579355) (lf 1117009265149542484) (lf 14966579355) (lf 14966579355)) (node (lf 106115691421881) (lf 8486529204579442917448) (lf 106115691421881) (lf 106115691421881)) (node (lf 6510338127) (lf 7453223273088327909388) (lf 6510338127) (lf 6510338127)) (node (lf 3326235) (lf 909817291662245924) (lf 3326235) (lf 3326235)))) (node (node (node (lf 13490004101) (lf 3424599) (lf 909835988728627270) (lf 13490004101)) (node (lf 101166211170440) (lf 9372026939125384740892) (lf 101166211170440) (lf 101166211170440)) (node (lf 40136939708425) (lf 909809595953266710) (lf 40136939708425) (lf 40136939708425)) (node (lf 9076870067985174806694) (lf 999880488116797460) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 10805715081) (lf 3506559) (lf 10805715081) (lf 10805715081)) (node (lf 11215908654132681342992) (lf 1144026463994478646) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 7449747535) (lf 6125039683181291503624) (lf 7449747535) (lf 7449747535)) (node (lf 62129856913457) (lf 7674755344256643710998) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 120407194820755) (lf 1035930178205564986) (lf 120407194820755) (lf 120407194820755)) (node (lf 103916399583387) (lf 9150485886046581620800) (lf 103916399583387) (lf 103916399583387)) (node (lf 46734814781461) (lf 8191291192222633558024) (lf 46734814781461) (lf 46734814781461)) (node (lf 1720444884026638398) (lf 101165808025632) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 123708011454623) (lf 1144037459715145824) (lf 123708011454623) (lf 123708011454623)) (node (lf 4765294659) (lf 9371954907919625748556) (lf 4765294659) (lf 4765294659)) (node (lf 1144037465621479630) (lf 999900281742016524) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3162411) (lf 7453340380972290916390) (lf 3162411) (lf 3162411)))))) (node (node (node (node (node (lf 286725) (lf 3457325) (lf 7674737338654227218470) (lf 286725)) (node (lf 1008894837821505680) (lf 1080989263955099748) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 14161584323) (lf 8855473095452583051340) (lf 14161584323) (lf 14161584323)) (node (lf 1144036915530023070) (lf 8191210129628363997196) (lf 1144036915530023070) (lf 1144036915530023070))) (node (node (lf 221195) (lf 3440987) (lf 936859785516154954) (lf 221195)) (node (lf 32438613270563) (lf 981879282806997036) (lf 32438613270563) (lf 32438613270563)) (node (lf 44535120437257) (lf 87968782811168) (lf 44535120437257) (lf 44535120437257)) (node (lf 62129454243913) (lf 7231817313704694988822) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 14027202705) (lf 123154362793995) (lf 14027202705) (lf 14027202705)) (node (lf 12953460911) (lf 1080980466318344246) (lf 12953460911) (lf 12953460911)) (node (lf 7449731143) (lf 7674566185375712411656) (lf 7449731143) (lf 7449731143)) (node (lf 1657386792661942320) (lf 936831192845123606) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 8043618172539944263818) (lf 900825487650652224) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 855787295844155546) (lf 9371864829330008408128) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 14295916741) (lf 5682263784414951669772) (lf 14295916741) (lf 14295916741)) (node (lf 140204243271902) (lf 7674701306558673305632) (lf 140204243271902) (lf 140204243271902)))) (node (node (node (lf 1204363) (lf 3522875) (lf 7231979454286396899370) (lf 1204363)) (node (lf 12013887651) (lf 1144046255808168048) (lf 12013887651) (lf 12013887651)) (node (lf 97926681079912863791333380) (lf 9150621005030519259220) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15504023779) (lf 6125012668180596998164) (lf 15504023779) (lf 15504023779))) (node (node (lf 112709673787525) (lf 3506533) (lf 8191246185913173721150) (lf 112709673787525)) (node (lf 1351106279510458404) (lf 9150485875051465343020) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 1663051) (lf 6124949611188743929864) (lf 1663051) (lf 1663051)) (node (lf 16040681643) (lf 6493992586751244533782) (lf 16040681643) (lf 16040681643))) (node (node (lf 7748434236364146507923) (lf 1116978478823964700) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11289668611578869858322) (lf 1117019159478976566) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 62127843434569) (lf 8191102041038283653128) (lf 62127843434569) (lf 62127843434569)) (node (lf 811059) (lf 7453232287984164061210) (lf 811059) (lf 811059))) (node (node (lf 103914386186381) (lf 954873081225707592) (lf 103914386186381) (lf 103914386186381)) (node (lf 69823350956087) (lf 9371981922920320254016) (lf 69823350956087) (lf 69823350956087)) (node (lf 16711950537) (lf 5903633720499123699724) (lf 16711950537) (lf 16711950537)) (node (lf 3547567) (lf 936836690403262496) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630683653) (lf 3211591) (lf 7231979457584931782704) (lf 4630683653)) (node (lf 15369281669) (lf 8486367050803601473564) (lf 15369281669) (lf 15369281669)) (node (lf 7822338331541218279556) (lf 9372026973210245202010) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 13134604255219358924836) (lf 720657311219318804) (lf 13134604255219358924836) (lf 13134604255219358924836))) (node (node (lf 1433745) (lf 3539313) (lf 936856481612562500) (lf 1433745)) (node (lf 8707709976289488486540) (lf 918836583665713206) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 44535388921925) (lf 7305577260705321746440) (lf 44535388921925) (lf 44535388921925)) (node (lf 15906480301) (lf 7010555464011580047382) (lf 15906480301) (lf 15906480301))) (node (node (lf 253975) (lf 112159514787894) (lf 253975) (lf 253975)) (node (lf 103366442500260) (lf 9150485882748046737466) (lf 103366442500260) (lf 103366442500260)) (node (lf 132505178579145) (lf 891813890416492552) (lf 132505178579145) (lf 132505178579145)) (node (lf 991351) (lf 999883786651680794) (lf 991351) (lf 991351))) (node (node (lf 4228112411) (lf 1035940073810214988) (lf 4228112411) (lf 4228112411)) (node (lf 1144019871287689374) (lf 8265123239698251857992) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 122610245001371) (lf 7453178237092054122508) (lf 122610245001371) (lf 122610245001371)) (node (lf 3260687) (lf 909828290805055524) (lf 3260687) (lf 3260687)))) (node (node (node (lf 319495) (lf 3244369) (lf 891817192172601406) (lf 319495)) (node (lf 11208532105) (lf 8486511165991677591580) (lf 11208532105) (lf 11208532105)) (node (lf 127007083520195) (lf 9372063007504822370404) (lf 127007083520195) (lf 127007083520195)) (node (lf 131407143526567) (lf 7453367392674450538516) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 5435957261) (lf 3375485) (lf 8781650092559614853200) (lf 5435957261)) (node (lf 12819243183) (lf 918844280247222326) (lf 12819243183) (lf 12819243183)) (node (lf 130306155323533) (lf 7674521149379438624776) (lf 130306155323533) (lf 130306155323533)) (node (lf 140203907735759) (lf 8781505945485701529622) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 50031738740763) (lf 139647305891894) (lf 50031738740763) (lf 50031738740763)) (node (lf 16711688377) (lf 9371981919621785370682) (lf 16711688377) (lf 16711688377)) (node (lf 6107603027) (lf 8191237149027105013768) (lf 6107603027) (lf 6107603027)) (node (lf 206716307144808) (lf 7010555469509138186272) (lf 206716307144808) (lf 206716307144808))) (node (node (lf 1318945) (lf 1035947770391609434) (lf 1318945) (lf 1318945)) (node (lf 106115691323553) (lf 9150620998433449492552) (lf 106115691323553) (lf 106115691323553)) (node (lf 8523604059) (lf 8191102043237306908684) (lf 8523604059) (lf 8523604059)) (node (lf 3522845) (lf 7453277330577507614758) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 286739) (lf 3211569) (lf 909818391173873702) (lf 286739)) (node (lf 1008911880453062800) (lf 1080990363466727526) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 15235342531) (lf 9372062994310682837068) (lf 15235342531) (lf 15235342531)) (node (lf 193520556818464) (lf 8191264172823892541452) (lf 193520556818464) (lf 193520556818464))) (node (node (lf 1269899) (lf 3162463) (lf 999913478834339920) (lf 1269899)) (node (lf 10994520702000933650442) (lf 7379535393577343860780) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 12101532530700077023240) (lf 855780694075883568) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 66527500738633) (lf 693636812966674454) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1812111379) (lf 85770967105564) (lf 1812111379) (lf 1812111379)) (node (lf 16174686381) (lf 1117012562409111606) (lf 16174686381) (lf 16174686381)) (node (lf 14966989007) (lf 6493992579054663139336) (lf 14966989007) (lf 14966989007)) (node (lf 132507057660081) (lf 6125039693076896153626) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 18143888236565) (lf 1008911878707740736) (lf 18143888236565) (lf 18143888236565)) (node (lf 1548475) (lf 9150539929242110165056) (lf 1548475) (lf 1548475)) (node (lf 117112082825364) (lf 6272559594774731063308) (lf 117112082825364) (lf 117112082825364)) (node (lf 1148553160883421374) (lf 7453367399271520305184) (lf 1148553160883421374) (lf 1148553160883421374)))) (node (node (node (lf 1597587) (lf 3309887) (lf 7453376411968333201450) (lf 1597587)) (node (lf 55528357404677) (lf 9150359765465805717532) (lf 55528357404677) (lf 55528357404677)) (node (lf 117111747289283) (lf 9372062998708729348180) (lf 117111747289283) (lf 117111747289283)) (node (lf 1892579) (lf 7231817312605183361044) (lf 1892579) (lf 1892579))) (node (node (lf 7526974222789667537028) (lf 3539303) (lf 909831585313407038) (lf 7526974222789667537028)) (node (lf 97318390292645) (lf 9150539918246993887276) (lf 97318390292645) (lf 97318390292645)) (node (lf 12175256455500821782538) (lf 7231754255613330292744) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 130857723052202) (lf 828753600967917590) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 5704425477) (lf 954857688331354156) (lf 5704425477) (lf 5704425477)) (node (lf 12550824099) (lf 7379562422871689527354) (lf 12550824099) (lf 12550824099)) (node (lf 101553901350691461298487368) (lf 7010528434717234380808) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 2023635) (lf 7453277323980437848090) (lf 2023635) (lf 2023635))) (node (node (lf 103914386137229) (lf 1026930672914726923) (lf 103914386137229) (lf 103914386137229)) (node (lf 96114251527134608856825886) (lf 8043699260418551283784) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 16644735176) (lf 6493929530858903093260) (lf 16644735176) (lf 16644735176)) (node (lf 3227913) (lf 1071944679627227168) (lf 3227913) (lf 3227913)))) (node (node (node (lf 11074084997) (lf 3490121) (lf 882802290967740464) (lf 11074084997)) (node (lf 56628540137507) (lf 7822320292945868685340) (lf 56628540137507) (lf 56628540137507)) (node (lf 8412670172896167501956) (lf 9150612004428334268512) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1062975421309026468) (lf 8191102047635353419796) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 1695883) (lf 3506547) (lf 7674755370644922777670) (lf 1695883)) (node (lf 3288719403) (lf 1035930175722176566) (lf 3288719403) (lf 3288719403)) (node (lf 1495239061920104516) (lf 666607518621007880) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 62129856897071) (lf 882806692101259286) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 10134634630) (lf 119856096297014) (lf 10134634630) (lf 10134634630)) (node (lf 103366442385556) (lf 8855355991966666555450) (lf 103366442385556) (lf 103366442385556)) (node (lf 132506252353737) (lf 101164197412872) (lf 132506252353737) (lf 132506252353737)) (node (lf 8523800631) (lf 7453223284083444187168) (lf 8523800631) (lf 8523800631))) (node (node (lf 6375858207) (lf 981901276328181844) (lf 6375858207) (lf 6375858207)) (node (lf 1581121) (lf 9150566955237920948296) (lf 1581121) (lf 1581121)) (node (lf 122060489179290) (lf 828750301761896460) (lf 122060489179290) (lf 122060489179290)) (node (lf 3490073) (lf 7453340379872779288612) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1368199) (lf 3391829) (lf 104465953521726) (lf 1368199)) (node (lf 12416589989) (lf 8855464061865049227292) (lf 12416589989) (lf 12416589989)) (node (lf 8486430125394151096454) (lf 9372063014101892137072) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 131407143297191) (lf 8191246162823429537812) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 3288604689) (lf 3473789) (lf 3288604689) (lf 3288604689)) (node (lf 16040452267) (lf 1035937872303685686) (lf 16040452267) (lf 16040452267)) (node (lf 1062963875027697804) (lf 5903651732698609958920) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 16040911023) (lf 8191237156723686408214) (lf 16040911023) (lf 16040911023))) (node (node (lf 85232590957989897410068490) (lf 900822189384204346) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 32439015923739) (lf 7527172407557188288576) (lf 32439015923739) (lf 32439015923739)) (node (lf 14698586323) (lf 8191246156226359771144) (lf 14698586323) (lf 14698586323)) (node (lf 1941693) (lf 8781442900588476366880) (lf 1941693) (lf 1941693))) (node (node (lf 6509830173) (lf 1144034161448697946) (lf 6509830173) (lf 6509830173)) (node (lf 106115288670369) (lf 9372062992111659581512) (lf 106115288670369) (lf 106115288670369)) (node (lf 123710025195727) (lf 7010555458514021908492) (lf 123710025195727) (lf 123710025195727)) (node (lf 3195173) (lf 909828290939273254) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1138821) (lf 3359031) (lf 8781650069469870669862) (lf 1138821)) (node (lf 2886000675) (lf 1117019159478976523) (lf 2886000675) (lf 2886000675)) (node (lf 1613893) (lf 8486511196778003169364) (lf 1613893) (lf 1613893)) (node (lf 15101321377) (lf 6124994653782087483412) (lf 15101321377) (lf 15101321377))) (node (node (lf 24740957921293) (lf 3408225) (lf 130854232637544) (lf 24740957921293)) (node (lf 12550791339) (lf 9150449846254446313516) (lf 12550791339) (lf 12550791339)) (node (lf 14027399367) (lf 936859781019861066) (lf 14027399367) (lf 14027399367)) (node (lf 13282196226605860044872) (lf 7010483406417541988374) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 10403094675) (lf 900805696709787676) (lf 10403094675) (lf 10403094675)) (node (lf 12953460881) (lf 1080987063388209206) (lf 12953460881) (lf 12953460881)) (node (lf 16040714443) (lf 738665112659066888) (lf 16040714443) (lf 16040714443)) (node (lf 132507124760752) (lf 7231844337501482516506) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 1279039888305635348) (lf 1035933476740448320) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 12953559213) (lf 8855446067257749012544) (lf 12953559213) (lf 12953559213)) (node (lf 6375923735) (lf 7231790286609372577804) (lf 6375923735) (lf 6375923735)) (node (lf 3227907) (lf 7453376406470775062560) (lf 3227907) (lf 3227907)))) (node (node (node (lf 872488965) (lf 3440961) (lf 8781559999676346351658) (lf 872488965)) (node (lf 11611185315) (lf 1026906483658768412) (lf 11611185315) (lf 11611185315)) (node (lf 112713432342661) (lf 9150593986731289870426) (lf 112713432342661) (lf 112713432342661)) (node (lf 1859747) (lf 6272613642368306118676) (lf 1859747) (lf 1859747))) (node (node (lf 253969) (lf 3244399) (lf 8781587032269226901566) (lf 253969)) (node (lf 97318390243469) (lf 9150611975841031946284) (lf 97318390243469) (lf 97318390243469)) (node (lf 13758980291) (lf 8190984947447971807240) (lf 13758980291) (lf 13758980291)) (node (lf 1941733) (lf 7674593214670058078230) (lf 1941733) (lf 1941733))) (node (node (lf 10537312389) (lf 1116987274648551468) (lf 10537312389) (lf 10537312389)) (node (lf 12416606357) (lf 8486367067296275890234) (lf 12416606357) (lf 12416606357)) (node (lf 101553901350691461298454544) (lf 8191120055436793167880) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 1728691) (lf 7453340374375221149722) (lf 1728691) (lf 1728691))) (node (node (lf 846763051944411276) (lf 1117002667811340360) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 106115691405471) (lf 8855355999663247949896) (lf 106115691405471) (lf 106115691405471)) (node (lf 52232909840411) (lf 7674521151578461880332) (lf 52232909840411) (lf 52232909840411)) (node (lf 3195149) (lf 828755800930730020) (lf 3195149) (lf 3195149)))) (node (node (node (lf 13221601413) (lf 3293515) (lf 8191264192615101841456) (lf 13221601413)) (node (lf 10847144912193109417990) (lf 8855337961075482624028) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 5302198343) (lf 9150666047623862812768) (lf 5302198343) (lf 5302198343)) (node (lf 61029942616135) (lf 855785094202769428) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 1433759) (lf 3408249) (lf 8781650087062056714310) (lf 1433759)) (node (lf 3154468903) (lf 954868679756480566) (lf 3154468903) (lf 3154468903)) (node (lf 1495239061920055308) (lf 6124994647185017716744) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 110621361578709332299202606) (lf 999900282413105174) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 2214780937) (lf 126452897726518) (lf 2214780937) (lf 2214780937)) (node (lf 11437260579116744491030) (lf 8855392020763685584954) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 8855446076609906966728) (lf 7453340364479616499720) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 17114800375) (lf 7010510433512864399392) (lf 17114800375) (lf 17114800375))) (node (node (lf 14966595743) (lf 1035944469373550603) (lf 14966595743) (lf 14966595743)) (node (lf 1441187619047604256) (lf 8855446071655795523656) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 6510338139) (lf 7453205258689818394636) (lf 6510338139) (lf 6510338139)) (node (lf 3244315) (lf 7453376408669798318116) (lf 3244315) (lf 3244315)))) (node (node (node (lf 4899020805) (lf 3539285) (lf 936856486981271620) (lf 4899020805)) (node (lf 828759099600830600) (lf 9150620974244193681436) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1646665) (lf 720652914045222924) (lf 1646665) (lf 1646665)) (node (lf 1071983720075411622) (lf 909808495569223700) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 10805715085) (lf 3383707) (lf 10805715085) (lf 10805715085)) (node (lf 1450033) (lf 954875276826345526) (lf 1450033) (lf 1450033)) (node (lf 5436465227) (lf 7305604282303086018568) (lf 5436465227) (lf 5436465227)) (node (lf 9372026984762097385646) (lf 8191246163922941165590) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 102814874558611) (lf 1008908580441292858) (lf 102814874558611) (lf 102814874558611)) (node (lf 1414162721943142426) (lf 8412616123096857378880) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 14698569875) (lf 8191264170624869285896) (lf 14698569875) (lf 14698569875)) (node (lf 1720444884563640414) (lf 909828290536620064) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 87046201075363972919820304) (lf 1080987064931844192) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 869299194036617376) (lf 9371900864724097204300) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 140202833862815) (lf 882806691430170636) (lf 140202833862815) (lf 140202833862815)) (node (lf 3227943) (lf 1071957877524906022) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1138823) (lf 3359035) (lf 909828291207708714) (lf 1138823)) (node (lf 11476967587) (lf 1144040758518464614) (lf 11476967587) (lf 11476967587)) (node (lf 55530505183301) (lf 8855464092651374805076) (lf 55530505183301) (lf 55530505183301)) (node (lf 1859683) (lf 7453160227091591118868) (lf 1859683) (lf 1859683))) (node (node (lf 81000833945388945089052676) (lf 3375461) (lf 8191237178713918963774) (lf 81000833945388945089052676)) (node (lf 26941055131685) (lf 8043681230626878980140) (lf 26941055131685) (lf 26941055131685)) (node (lf 114912455598217) (lf 5534653800828964536328) (lf 114912455598217) (lf 114912455598217)) (node (lf 15906660555) (lf 720658410730946582) (lf 15906660555) (lf 15906660555))) (node (node (lf 12013723795) (lf 1026906486276390940) (lf 12013723795) (lf 12013723795)) (node (lf 1466419) (lf 1080989262411497526) (lf 1466419) (lf 1466419)) (node (lf 8781650092566125297862) (lf 7231871349203642138632) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 974947) (lf 828752501724708890) (lf 974947) (lf 974947))) (node (node (lf 88521223397525) (lf 1144019867529101376) (lf 88521223397525) (lf 88521223397525)) (node (lf 12684992669) (lf 8855464081656258527296) (lf 12684992669) (lf 12684992669)) (node (lf 1540295950055555094) (lf 8191020978444014092300) (lf 1540295950055555094) (lf 1540295950055555094)) (node (lf 3416479) (lf 7674755349754201849888) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1409392645) (lf 3391811) (lf 909828291610361904) (lf 1409392645)) (node (lf 1417381) (lf 9150422815860589019164) (lf 1417381) (lf 1417381)) (node (lf 125908377247941) (lf 9371972930014716657754) (lf 125908377247941) (lf 125908377247941)) (node (lf 13134604255219359170628) (lf 7231844334202947633172) (lf 13134604255219359170628) (lf 13134604255219359170628))) (node (node (lf 81605370723245044590002182) (lf 3408241) (lf 7674737355146901635140) (lf 81605370723245044590002182)) (node (lf 130303739076749) (lf 9150666019036560490540) (lf 130303739076749) (lf 130303739076749)) (node (lf 14698537163) (lf 6124985639985762959368) (lf 14698537163) (lf 14698537163)) (node (lf 16175177933) (lf 828755799991205910) (lf 16175177933) (lf 16175177933))) (node (node (lf 954848892909928580) (lf 105562176487478) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12685090981) (lf 8265042167208377647162) (lf 12685090981) (lf 12685090981)) (node (lf 123709085573321) (lf 7674638242969750470664) (lf 123709085573321) (lf 123709085573321)) (node (lf 958549) (lf 7674755346455666966554) (lf 958549) (lf 958549))) (node (node (lf 2214846487) (lf 981896878281670732) (lf 2214846487) (lf 2214846487)) (node (lf 140200551866543) (lf 8486457146985404858440) (lf 140200551866543) (lf 140200551866543)) (node (lf 1558295504352788506) (lf 828747003226963980) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3326221) (lf 7010555471708161441828) (lf 3326221) (lf 3326221)))) (node (node (node (lf 7231862348606289805445) (lf 3457357) (lf 936845486496284720) (lf 7231862348606289805445)) (node (lf 15503581351) (lf 8412670146501176623132) (lf 15503581351) (lf 15503581351)) (node (lf 6912794691) (lf 9150621013826612281444) (lf 6912794691) (lf 6912794691)) (node (lf 56631493189671) (lf 7453340371076686266388) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 1187857) (lf 3506553) (lf 8781587038866296668234) (lf 1187857)) (node (lf 7449468967) (lf 1035933474257109046) (lf 7449468967) (lf 7449468967)) (node (lf 130305886871749) (lf 7010438362724686807048) (lf 130305886871749) (lf 130305886871749)) (node (lf 16175194319) (lf 7453340372176197894166) (lf 16175194319) (lf 16175194319))) (node (node (lf 153933104447496) (lf 131948911968267) (lf 153933104447496) (lf 153933104447496)) (node (lf 11437512784544503480342) (lf 8855464078357723643962) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 8855446076609906933904) (lf 8781505937789120135176) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 2039929) (lf 8191102054232423186464) (lf 2039929) (lf 2039929))) (node (node (lf 12819095703) (lf 1144030862645379156) (lf 12819095703) (lf 12819095703)) (node (lf 106115691421873) (lf 8855464086054305038408) (lf 106115691421873) (lf 106115691421873)) (node (lf 8523620447) (lf 738667311682322444) (lf 8523620447) (lf 8523620447)) (node (lf 3375389) (lf 8781559996377811468324) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13490069641) (lf 3490135) (lf 936857586492899398) (lf 13490069641)) (node (lf 101166882275464) (lf 9372062967922403770396) (lf 101166882275464) (lf 101166882275464)) (node (lf 57729796874311) (lf 999883787524096026) (lf 57729796874311) (lf 57729796874311)) (node (lf 62129454243941) (lf 5903651740395191353366) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 11879456905) (lf 3539327) (lf 11879456905) (lf 11879456905)) (node (lf 11216124826914795126800) (lf 981901273039798326) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 5302214727) (lf 6493974564656153624584) (lf 5302214727) (lf 5302214727)) (node (lf 62129856716849) (lf 8191264178321450680342) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 120409073901723) (lf 1116994971229945914) (lf 120409073901723) (lf 120409073901723)) (node (lf 105015911276699) (lf 9371846814931498893376) (lf 105015911276699) (lf 105015911276699)) (node (lf 1531287650685304900) (lf 936823496263729160) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 140204310388959) (lf 1071957877122252832) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 123705863938193) (lf 1144037459983581280) (lf 123705863938193) (lf 123705863938193)) (node (lf 5033746499) (lf 8486529206778466173004) (lf 5033746499) (lf 5033746499)) (node (lf 1008928926708908190) (lf 101164465848332) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3195179) (lf 8191210143922015158310) (lf 3195179) (lf 3195179)))))) (node (node (node (node (node (lf 548869) (lf 3506477) (lf 8191246172719034187814) (lf 548869)) (node (lf 1008911880453079196) (lf 1117018060974129252) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 15235326147) (lf 9150621000632472748108) (lf 15235326147) (lf 15235326147)) (node (lf 1843297) (lf 855760901994168332) (lf 1843297) (lf 1843297))) (node (node (lf 352267) (lf 3473755) (lf 999910180299456586) (lf 352267)) (node (lf 90067113590792198824411146) (lf 1116987273641377836) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 57729259970569) (lf 909817292534661156) (lf 57729259970569) (lf 57729259970569)) (node (lf 66527500755017) (lf 7453178242589612261398) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 7674638256168252833928) (lf 126452897726475) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 16174686383) (lf 1117009263874179126) (lf 16174686383) (lf 16174686383)) (node (lf 7449862223) (lf 8191075019440519381000) (lf 7449862223) (lf 7449862223)) (node (lf 1657386792259289136) (lf 999881587628425238) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 8043618171440365453450) (lf 918839886160166976) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 846779546229620890) (lf 8412670166292385923136) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 14295916693) (lf 5903624713299868942348) (lf 14295916693) (lf 14295916693)) (node (lf 140204243271870) (lf 8191210140623480274976) (lf 140204243271870) (lf 140204243271870)))) (node (node (node (lf 1335435) (lf 3211583) (lf 7453340383171314171946) (lf 1335435)) (node (lf 15235113123) (lf 1144050653854679160) (lf 15235113123) (lf 15235113123)) (node (lf 112713432342723) (lf 9371981933915436531796) (lf 112713432342723) (lf 112713432342723)) (node (lf 1876195) (lf 6272586620770541846548) (lf 1876195) (lf 1876195))) (node (node (lf 112710479093893) (lf 3539301) (lf 891817186803892286) (lf 112710479093893)) (node (lf 1351106279510458380) (lf 7822338316140471222316) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 50033081294923) (lf 6272523563778688778248) (lf 50033081294923) (lf 50033081294923)) (node (lf 15235375275) (lf 828752501456273430) (lf 15235375275) (lf 15235375275))) (node (node (lf 1220629) (lf 94567328563244) (lf 1220629) (lf 1220629)) (node (lf 1532083) (lf 1144040757645852726) (lf 1532083) (lf 1532083)) (node (lf 62127843418185) (lf 747672311913824264) (lf 62127843418185) (lf 62127843418185)) (node (lf 679987) (lf 8191102050933888303130) (lf 679987) (lf 679987))) (node (node (lf 88521223348365) (lf 981894678989979720) (lf 88521223348365) (lf 88521223348365)) (node (lf 69823350956079) (lf 9150666030031676768320) (lf 69823350956079) (lf 69823350956079)) (node (lf 136354475966664) (lf 6051207673089068548108) (lf 136354475966664) (lf 136354475966664)) (node (lf 3383707) (lf 8781587015776552484896) (lf 3383707) (lf 3383707)))) (node (node (node (lf 4630814725) (lf 3227975) (lf 7305766433879904206896) (lf 4630814725)) (node (lf 11611185285) (lf 9150449837458353291292) (lf 11611185285) (lf 11611185285)) (node (lf 8412634141899923931268) (lf 9372063002007264231514) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 129757741859012) (lf 7453223277486374420500) (lf 129757741859012) (lf 129757741859012))) (node (node (lf 1695889) (lf 3359091) (lf 999906876395864132) (lf 1695889)) (node (lf 8707709974640019669132) (lf 954865381221548086) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 44535388921869) (lf 7453151213295266594824) (lf 44535388921869) (lf 44535388921869)) (node (lf 1957999) (lf 7453277321781414592534) (lf 1957999) (lf 1957999))) (node (node (lf 450583) (lf 116557292929078) (lf 450583) (lf 450583)) (node (lf 103366442500244) (lf 9371846811632964010042) (lf 103366442500244) (lf 103366442500244)) (node (lf 114912724066449) (lf 909828288926007304) (lf 114912724066449) (lf 114912724066449)) (node (lf 8121147447) (lf 6125057710773940551712) (lf 8121147447) (lf 8121147447))) (node (node (lf 6375596059) (lf 1117004866834595916) (lf 6375596059) (lf 6375596059)) (node (lf 9371810785588751483038) (lf 8412697192288196706376) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 120410684874907) (lf 693631315408535564) (lf 120410684874907) (lf 120410684874907)) (node (lf 3293455) (lf 999900283352629284) (lf 3293455) (lf 3293455)))) (node (node (node (lf 581639) (lf 3293521) (lf 909831590682116158) (lf 581639)) (node (lf 12416589991) (lf 9150593952646429409308) (lf 12416589991) (lf 12416589991)) (node (lf 127007486189767) (lf 9150666050922397696102) (lf 127007486189767) (lf 127007486189767)) (node (lf 127008828350631) (lf 7674728321559367811092) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 2214731785) (lf 3391869) (lf 1071978764487688286) (lf 2214731785)) (node (lf 16040468655) (lf 954873077803057206) (lf 16040468655) (lf 16040468655)) (node (lf 130305886822541) (lf 8191029983444245594120) (lf 130305886822541) (lf 130305886822541)) (node (lf 140203907735727) (lf 7305793441184017317910) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 85231410240267290920763402) (lf 864793392096739386) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1531963) (lf 9150666026733141884986) (lf 1531963) (lf 1531963)) (node (lf 745555) (lf 882780300735184904) (lf 745555) (lf 745555)) (node (lf 16712130745) (lf 7453277327278972731424) (lf 16712130745) (lf 16712130745))) (node (node (lf 4362346527) (lf 1117012563415990362) (lf 4362346527) (lf 4362346527)) (node (lf 106115557171377) (lf 9371981927318366765128) (lf 106115557171377) (lf 106115557171377)) (node (lf 8523604047) (lf 7010528436916257636364) (lf 8523604047) (lf 8523604047)) (node (lf 3211553) (lf 855785095410728998) (lf 3211553) (lf 3211553))))) (node (node (node (node (lf 548899) (lf 3244337) (lf 8781559997477323096102) (lf 548899)) (node (lf 1335331) (lf 1080990361923141643) (lf 1335331) (lf 1335331)) (node (lf 14161633475) (lf 8486484175180238897236) (lf 14161633475) (lf 14161633475)) (node (lf 1585320401457250336) (lf 909804097522712588) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 1400971) (lf 3277151) (lf 114361558171728) (lf 1400971)) (node (lf 11745468587) (lf 9150422824656682041388) (lf 11745468587) (lf 11745468587)) (node (lf 114912455614661) (lf 111063023394890) (lf 114912455614661) (lf 114912455614661)) (node (lf 66528037642313) (lf 6125039690877872898070) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1812127763) (lf 85771235541020) (lf 1812127763) (lf 1812127763)) (node (lf 106114751766673) (lf 1144034160575987766) (lf 106114751766673) (lf 106114751766673)) (node (lf 16040730831) (lf 828752500516749320) (lf 16040730831) (lf 16040730831)) (node (lf 132507124990160) (lf 6272613645666841002010) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 18143888236557) (lf 1026926277217255488) (lf 18143888236557) (lf 18143888236557)) (node (lf 12685107373) (lf 9371900858127027437632) (lf 12685107373) (lf 12685107373)) (node (lf 6376022087) (lf 6493920523659648335884) (lf 6376022087) (lf 6376022087)) (node (lf 3162371) (lf 7674728328156437577760) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1597603) (lf 3350935) (lf 7674755355251759988778) (lf 1597603)) (node (lf 1315075282931302404) (lf 9371720694350722990108) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 125908377182403) (lf 8412724223781565628506) (lf 125908377182403) (lf 125908377182403)) (node (lf 15504007363) (lf 7305604288900155785236) (lf 15504007363) (lf 15504007363))) (node (node (lf 7527046280383705464964) (lf 3309929) (lf 8781560010671462629438) (lf 7527046280383705464964)) (node (lf 97318390292621) (lf 8265123224305089069100) (lf 97318390292621) (lf 97318390292621)) (node (lf 12175256455500754599946) (lf 7305541231908302716936) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 129757540335786) (lf 7010510428015306260502) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 10537312403) (lf 981879286095626284) (lf 10537312403) (lf 10537312403)) (node (lf 12550824083) (lf 7527136375461634375738) (lf 12550824083) (lf 12550824083)) (node (lf 101553310987325458780586000) (lf 7231889363602151653384) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2023603) (lf 909828290133966874) (lf 2023603) (lf 2023603))) (node (node (lf 720662262378037388) (lf 1035937874518523976) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 96114251527134608588390430) (lf 8265060189303468556360) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 16644833480) (lf 828744804203675660) (lf 16644833480) (lf 16644833480)) (node (lf 3293449) (lf 828753601907441700) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13221568645) (lf 3162443) (lf 7453376415266868084784) (lf 13221568645)) (node (lf 56628540203047) (lf 8265042150715703230492) (lf 56628540203047) (lf 56628540203047)) (node (lf 1630279) (lf 9371972933313251541088) (lf 1630279) (lf 1630279)) (node (lf 129757741613220) (lf 7453250299084138692628) (lf 129757741613220) (lf 129757741613220))) (node (node (lf 1302663) (lf 3539315) (lf 8191291226307494019142) (lf 1302663)) (node (lf 3288719399) (lf 1116994970222805046) (lf 3288719399) (lf 3288719399)) (node (lf 12248998395249496195084) (lf 5682272789415183171592) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 69826572574799) (lf 891813891356016662) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 10604437638) (lf 123154362794038) (lf 10604437638) (lf 10604437638)) (node (lf 34638307680295) (lf 9150503897146556252218) (lf 34638307680295) (lf 34638307680295)) (node (lf 123709085524113) (lf 1071957875511640072) (lf 123709085524113) (lf 123709085524113)) (node (lf 974951) (lf 6272640670563140157472) (lf 974951) (lf 974951))) (node (node (lf 10805829787) (lf 1008922873824018516) (lf 10805829787) (lf 10805829787)) (node (lf 35738356162593) (lf 9371927884122838220872) (lf 35738356162593) (lf 35738356162593)) (node (lf 120410617757850) (lf 7010483400919983849484) (lf 120410617757850) (lf 120410617757850)) (node (lf 3522841) (lf 7674701308757696561188) (lf 3522841) (lf 3522841)))) (node (node (node (lf 1630343) (lf 3424597) (lf 1071961177267748926) (lf 1630343)) (node (lf 11879620745) (lf 9150611967044938924060) (lf 11879620745) (lf 11879620745)) (node (lf 1035937878814244998) (lf 675614718748180488) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 135805189808295) (lf 891794097059708948) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 5436088337) (lf 3506557) (lf 5436088337) (lf 5436088337)) (node (lf 12819226791) (lf 1080973869248479286) (lf 12819226791) (lf 12819226791)) (node (lf 1062962225558880396) (lf 6125012661583527231496) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 17114718415) (lf 882787997316579350) (lf 17114718415) (lf 17114718415))) (node (node (lf 87421711769747) (lf 918836587893719098) (lf 87421711769747) (lf 87421711769747)) (node (lf 1414164371814629418) (lf 7822320312737077985344) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 14295916739) (lf 891787499989942280) (lf 14295916739) (lf 14295916739)) (node (lf 1933500) (lf 855785095008075808) (lf 1933500) (lf 1933500))) (node (node (lf 53330676293661) (lf 1026943869403299936) (lf 53330676293661) (lf 53330676293661)) (node (lf 869299194305118384) (lf 8412670172889455689804) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 140202833862875) (lf 7453277316283856453644) (lf 140202833862875) (lf 140202833862875)) (node (lf 3227941) (lf 936849888703545382) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1204357) (lf 3408183) (lf 7010555475006696325162) (lf 1204357)) (node (lf 3422871587) (lf 1117019160754192486) (lf 3422871587) (lf 3422871587)) (node (lf 42336097181763) (lf 9150593983432754987092) (lf 42336097181763) (lf 42336097181763)) (node (lf 123710025113761) (lf 6493929535256949604372) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 42334217707533) (lf 3440993) (lf 7305793463174249873470) (lf 42334217707533)) (node (lf 12550758563) (lf 9371810775139363586092) (lf 12550758563) (lf 12550758563)) (node (lf 114912455614601) (lf 111058526994506) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040960227) (lf 7305631311597431685142) (lf 16040960227) (lf 16040960227))) (node (node (lf 12013707411) (lf 954848891969896476) (lf 12013707411) (lf 12013707411)) (node (lf 16174817457) (lf 1117015860944044086) (lf 16174817457) (lf 16174817457)) (node (lf 14966972615) (lf 6272640657369000624136) (lf 14966972615) (lf 14966972615)) (node (lf 132506990543024) (lf 7305631313796454940698) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 1279039888305635340) (lf 1080969472745799744) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 12953559197) (lf 9150593972437638709312) (lf 12953559197) (lf 12953559197)) (node (lf 1540295950055653446) (lf 7305577262904345001996) (lf 1540295950055653446) (lf 1540295950055653446)) (node (lf 3252619) (lf 7674737335355692335136) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1409359877) (lf 3473729) (lf 936842187961401386) (lf 1409359877)) (node (lf 1351843) (lf 1116978477548355612) (lf 1351843) (lf 1351843)) (node (lf 125908377215173) (lf 8486529214475047567450) (lf 125908377215173) (lf 125908377215173)) (node (lf 1876069) (lf 6493974571253223391252) (lf 1876069) (lf 1876069))) (node (node (lf 647185) (lf 3285391) (lf 999903577860980798) (lf 647185)) (node (lf 103915728511117) (lf 9371972904725949218860) (lf 103915728511117) (lf 103915728511117)) (node (lf 14698520779) (lf 5534689829625983565832) (lf 14698520779) (lf 14698520779)) (node (lf 1941709) (lf 8191102048734865047574) (lf 1941709) (lf 1941709))) (node (node (lf 117108525670533) (lf 1116987274916986924) (lf 117108525670533) (lf 117108525670533)) (node (lf 12685041829) (lf 9150449853951027707962) (lf 12685041829) (lf 12685041829)) (node (lf 101553901350691461164236816) (lf 765686710423339016) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 135255098540210) (lf 8191210137324945391642) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 846764701413179532) (lf 1117002668079775816) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 140200686117051) (lf 9150503904843137646664) (lf 140200686117051) (lf 140200686117051)) (node (lf 50033349713947) (lf 675616916899020812) (lf 50033349713947) (lf 50033349713947)) (node (lf 3244301) (lf 7010528450110397169700) (lf 3244301) (lf 3244301)))) (node (node (node (lf 11074183301) (lf 3342667) (lf 909823888732012592) (lf 11074183301)) (node (lf 88859811120685952352403462) (lf 9150485866255372320796) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 6912811079) (lf 9372026976508780085344) (lf 6912811079) (lf 6912811079)) (node (lf 61029942616103) (lf 909828289731313684) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 1695903) (lf 3424633) (lf 1071965570348154950) (lf 1695903)) (node (lf 4228243499) (lf 981890277923356726) (lf 4228243499) (lf 4228243499)) (node (lf 114912724082885) (lf 6272568599774962565128) (lf 114912724082885) (lf 114912724082885)) (node (lf 13503584176538181550126) (lf 101165136936982) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 2214764553) (lf 126450682740747) (lf 2214764553) (lf 2214764553)) (node (lf 11437512784544503578662) (lf 9150539925943575281722) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 8265082710607389065360) (lf 7674701293364533772296) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 16712130791) (lf 7305658338692754096160) (lf 16712130791) (lf 16712130791))) (node (node (lf 10671579287) (lf 1080980467862077524) (lf 10671579287) (lf 10671579287)) (node (lf 1441187619047604256) (lf 9150593976835685220424) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 53332690034767) (lf 720652913172807692) (lf 53332690034767) (lf 53332690034767)) (node (lf 3277083) (lf 7674755351953225105444) (lf 3277083) (lf 3277083)))) (node (node (node (lf 9740205138888510980100) (lf 3359063) (lf 999906881764573252) (lf 9740205138888510980100)) (node (lf 101166882275492) (lf 9371981903129110954012) (lf 101166882275492) (lf 101166882275492)) (node (lf 44535120453701) (lf 765688910319009804) (lf 44535120453701) (lf 44535120453701)) (node (lf 1108012517094375590) (lf 8781559987581718446100) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 11879456909) (lf 3408255) (lf 11879456909) (lf 11879456909)) (node (lf 62126769446959) (lf 1035940071326974006) (lf 62126769446959) (lf 62126769446959)) (node (lf 5436465223) (lf 7453178234893030866952) (lf 5436465223) (lf 5436465223)) (node (lf 1974385) (lf 891795196571336726) (lf 1974385) (lf 1974385))) (node (node (lf 120407060603027) (lf 1035930177937129530) (lf 120407060603027) (lf 120407060603027)) (node (lf 105016045559979) (lf 8486403099391829803072) (lf 105016045559979) (lf 105016045559979)) (node (lf 981901281160872082) (lf 909801898499457032) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 1720444884563640382) (lf 936849888300892192) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 106113677910173) (lf 1117015861950873696) (lf 106113677910173) (lf 106113677910173)) (node (lf 869298094524989600) (lf 9150566957436944203852) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 140202699612367) (lf 909828289194442764) (lf 140202699612367) (lf 140202699612367)) (node (lf 3309863) (lf 7231979452087373643814) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1204359) (lf 3391803) (lf 999900283755282474) (lf 1204359)) (node (lf 11476983971) (lf 1117024658043895920) (lf 11476983971) (lf 11476983971)) (node (lf 55531042054213) (lf 9150611997831264501844) (lf 55531042054213) (lf 55531042054213)) (node (lf 6913040483) (lf 7674521155976508391444) (lf 6913040483) (lf 6913040483))) (node (node (lf 81000834017446539126980612) (lf 3391845) (lf 882809987549134910) (lf 81000834017446539126980612)) (node (lf 26941055131661) (lf 8265042159511796252716) (lf 26941055131661) (lf 26941055131661)) (node (lf 13490495625) (lf 5682227753418909384712) (lf 13490495625) (lf 13490495625)) (node (lf 15906463915) (lf 8781370837496880168982) (lf 15906463915) (lf 15906463915))) (node (node (lf 14161207443) (lf 1035913685262712860) (lf 14161207443) (lf 14161207443)) (node (lf 3959873587) (lf 1117018059967332406) (lf 3959873587) (lf 3959873587)) (node (lf 1712209) (lf 7305658325498614562824) (lf 1712209) (lf 1712209)) (node (lf 974931) (lf 7453223280784909303834) (lf 974931) (lf 974931))) (node (node (lf 88521223397517) (lf 1144019867797536832) (lf 88521223397517) (lf 88521223397517)) (node (lf 1564735) (lf 9150611986836148224064) (lf 1564735) (lf 1564735)) (node (lf 15101239497) (lf 666609717644263436) (lf 15101239497) (lf 15101239497)) (node (lf 3449251) (lf 8191264183819008819232) (lf 3449251) (lf 3449251)))) (node (node (node (lf 2483134469) (lf 3178821) (lf 936849889374634032) (lf 2483134469)) (node (lf 11611185285) (lf 9371783744745506291740) (lf 11611185285) (lf 11611185285)) (node (lf 117111747289221) (lf 9150621008329054142554) (lf 117111747289221) (lf 117111747289221)) (node (lf 13134604255219359170596) (lf 7305631310497920057364) (lf 13134604255219359170596) (lf 13134604255219359170596))) (node (node (lf 1187979) (lf 3441009) (lf 8191246189211708604484) (lf 1187979)) (node (lf 6936768500368374268044) (lf 9372062976718496792620) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14698504387) (lf 6493920521460625080328) (lf 14698504387) (lf 14698504387)) (node (lf 16175177901) (lf 7453250300183650320406) (lf 16175177901) (lf 16175177901))) (node (node (lf 3691175955) (lf 105562444922934) (lf 3691175955) (lf 3691175955)) (node (lf 12685090965) (lf 8412616119798322495546) (lf 12685090965) (lf 12685090965)) (node (lf 132505178595529) (lf 792708308187611144) (lf 132505178595529) (lf 132505178595529)) (node (lf 2023543) (lf 8191264180520473935898) (lf 2023543) (lf 2023543))) (node (node (lf 4228128799) (lf 1026932874287022156) (lf 4228128799) (lf 4228128799)) (node (lf 140200551866527) (lf 8855392028460266979400) (lf 140200551866527) (lf 140200551866527)) (node (lf 12765570287405265141786) (lf 7010456379322219577356) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3162383) (lf 7453277329477995986980) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1105927) (lf 3490125) (lf 999895881279586352) (lf 1105927)) (node (lf 1035923583015338118) (lf 8486457122796149047324) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 6912860231) (lf 9371981942711529554020) (lf 6912860231) (lf 6912860231)) (node (lf 61029808136231) (lf 7674701299961603538964) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1140957193) (lf 3539321) (lf 999910174930747466) (lf 1140957193)) (node (lf 7449600047) (lf 1080969471201902646) (lf 7449600047) (lf 7449600047)) (node (lf 112713566560397) (lf 7231799291609604079624) (lf 112713566560397) (lf 112713566560397)) (node (lf 16175194287) (lf 7674701301061115166742) (lf 16175194287) (lf 16175194287))) (node (node (lf 153933775552520) (lf 136348502523958) (lf 153933775552520) (lf 153933775552520)) (node (lf 1581241) (lf 9150611983537613340730) (lf 1581241) (lf 1581241)) (node (lf 8855446076609772716176) (lf 7305793433487435923464) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 1693419988264583272) (lf 747685506053357600) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 14966579351) (lf 1008926172358901850) (lf 14966579351) (lf 14966579351)) (node (lf 106115691421857) (lf 9150611991234194735176) (lf 106115691421857) (lf 106115691421857)) (node (lf 6510338079) (lf 7010510422517748121612) (lf 6510338079) (lf 6510338079)) (node (lf 3391773) (lf 8781650068370359042084) (lf 3391773) (lf 3391773)))) (node (node (node (lf 900799099506311300) (lf 3539287) (lf 999907981276201030) (lf 900799099506311300)) (node (lf 101166882259080) (lf 837764092583657516) (lf 101166882259080) (lf 101166882259080)) (node (lf 44535120453641) (lf 855771897982861344) (lf 44535120453641) (lf 44535120453641)) (node (lf 66527500755045) (lf 6125012669280108625942) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 14026940553) (lf 85770966892555) (lf 14026940553) (lf 14026940553)) (node (lf 91882494649641645491191824) (lf 1008922871206674486) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 6375989323) (lf 828750301493461000) (lf 6375989323) (lf 6375989323)) (node (lf 62129454063665) (lf 909809595080851478) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 120409073868947) (lf 1116994971498381370) (lf 120409073868947) (lf 120409073868947)) (node (lf 105015911211163) (lf 7822338327135587500096) (lf 105015911211163) (lf 105015911211163)) (node (lf 1531287650685304852) (lf 999873891047030792) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 140204310388927) (lf 7231979448788838760480) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 123708011454621) (lf 1035953267681312868) (lf 123708011454621) (lf 123708011454621)) (node (lf 97322144410151951708749891) (lf 8855464088253328293964) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 1144037465621479582) (lf 1071957875780075532) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3244331) (lf 855775195645329446) (lf 3244331) (lf 3244331)))))))
set_option maxRecDepth 524288 in
private def p39963 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x62c101527d85360bea93dc3fd095d46fe8df80bca4f30b548d25277820a49d2428c8e310a149d604782e101b549ce07b80daa4e3018405e87bf11c21ea403b8005234d49be1f68202a4db01b417180daa4d712142975269806a027a933d1f30ffd499607484fd24a5498627a806107fa4982931c06124c311fc230525f81d2140c32c9252a4bb2184298525b85aa47da3e4c7c9017949663b983b0a4af02f43df88e10f5201da925c0c30192492a92ac609224d494e240879780c21e5a928c29d05f52a5e3df80bc95172a2c54b83a9150146868d08300a34f469c1295245a48a02f2464c8e911921ca2927c5d5163149361b583aaa497138c0565249879e0c02923c6090a6946fe8df8254a48b1f14415c8b7105546c600880bd23621e4a921c89110054906089923f80d6077c0a5523d8226480291dc8910fb148e63e080bca3670dac05e91b302cd449e05e8535224e1efa91bc2e70e1d48d691083d8850f0dac14352338ace17542dd52318baa313a917c087050d487639c921ca45b0e8c1e8522b817a175c0fa481f91d2207a914c8b710011ef6434882f0f79489e04d9225900622443dd5223811603dc15a91e0a443235c41a521f91221e623b0c76111cf1dac46a88e911cd1d8e39c85650ec51e8e3d18872a43b1d043b0518791ee220e4748882903b461c40e48d791b2235a90dc7c70179454e43e889b11f521b6474886c8ff71fec8a982faa43308548eed1dd234920c61e888311039485e0ff83f2a42b1d2c2ee8778a42707641e5521191be43da907c67f2211483690483f6a4170c7c1d48370a41303d48dd52078bca2ac2902c50f01b5471e8e383f6a40703cc3cd519f818603248cf520180d607740a451ff87c603ec10151fd817a46c43fe51fb91c21fea8fcc2150cbe095a8fbc0bd237e46928fac8d10fe947ce46887aca3e3181c0fa51ef91ea20728f6c10323d7186410551e981ae0f2a8e1c7fd23860bf28f3c04b22991ed647187b4a21b1ca43b5910d118d47963d38778a31f1ce48c7489da1f222728f1d1450c7d478602980aaa3bf021c0328215239e477614491db8fe6476647187fca37f46fc3fa51d783fe0fda8eac065239d46f620e9146908f06ec0c780bd013a1efc47087b28f37022c02480aa8f231fc43fb87910f361ea442491bc8f871f0c05e4797817a1efc3e187910f2e1ea442391bda37a01da8e9c8d1108d47463fb88911091473e10a8252a39b07748e5c06b029d47260d38202a38f074c1e551c581360bec3da91c391c620328e0c0910a12036a8dfc8d10f8520463cd8810a37b001c23051bb8116069c8cf51b9916e1f5a8d5d1ab0fe146de47087f0a36b238c3e9484391c2210a8d9c7d32363238c3e051af8fae22dc4294185811a06128d6c113029146ae47087a8a3531e6c3fb51a78fee02f43cd87c6a34b085412851a385f602f48d0c80b11c21efa8cfc0510155467606283ca91831c0c3d0c7a11181466e87d875ea1ff1e9c3bb481b848645620c4c08d03110f163a090fe87870f1406a83c28f4b1b843c342238f4a206a110c22104461cda8ccd18b0c15465e3aa919586ca1da23b1c57f10e61d8c3d1c7a311b9464e03e84a2a32307b4306518f8f4e44528c6c163032944563a087788f3b1e744739114a2d345a440e48f38e7a158c2bf47a791e61e9c472c8e50ed5462e8bc8894a307460c30648318f4e20c28c4c74d0ef1461e3d3883107a546161e9835910df20c440ac8f510291e7e437879f11d723ac3b5518390da23a444a51818e4e0d628bfc1ef22fb0f4c8bdc83322f31e74473876aa2ef1ce43b15175828e0d62465c8cb0e5145ce3f0917191b221ba8b7c7550f0d45b608183f68f9b1e8c3e6516b90d6220647a8880a2d323d446951678f3e20641ac516590d621de47a8876a2c71d4c8b0c1470b31457e1758298912f1adc25b84e88abf1d7c30588d711b2225a2aac555018e157a8aec73d0ac615f28adc017005a1112158c21d05620a62891c409224545661af915787260d125a6cb4d22ae19f43448c06a2af302c33f8c04969b30045ff868317f92d2e5a58b4f0d122d328aac2fd0fe2454e470880aa2a30e3c1c3514f818e035c102446b80de11aa8a6c06901f601fa8a5c38d064e0d128a4c0cd01a600c28a3c73b0c8a45163b588a111b223aa8a1c06f0a2211aa8a0c7550bf544fe0348103094201fa89ec0fb03a2080a89dc51b01b544e608c8576a26f07542fe513581f644ce034849f00fd2236470888c841b044c09e4207841a030c10351318c2e44be286855ca25b0354104512b87d644a6080831aa24f2384430512585ce1bd2891c0910a221302890c2430c9d446e0488403223517fe285806f091e100423645fb8bfe035c2fd511f83aa185c2868600a23b01a4285849708d9127603480ff093a01fa88dc4d70a12130288cc50b092e11aa88bc76b07a2239c4748832a22b1ce43b55113872e1dba888c5b9221f1dac440910d91ea2392885c21f0531442639c87610c7e441e46a889f91d2227a152c2a5220b1dac40288c311d9440e362876ea20319b4876453d8a7a153c06d50ff8ec243f63bb90fb91a643e647a88f2a1ef1ce43a28762a1eb048c0c150f38e721d1c3b150f18ade15c401850ef863e0e841b750ed843e0ba412f50eb8baa159c2dc50e985f20a923afc7390ebd) (ReplayFast.packedGroup 6 0x2b4362829b00d209c4160807f1dfe0e5417e82070dfe150c77d452180923c9429080f101da402489f8f588a433acc08781c51fc60dac04382d10a42062c0b387d7116e20041468213223f3ecc564c2711fd91486024806901e601fc04582d10f3602b48ed829b0ffa238c40682fb05fa0f341e78f59040e40342a186ff20110bfe17f85211ff6412479a90271aaa3b7403282cf010a085407481c302aa054c7c18e5d01ea069c8dd8417053642ac14487fd11c61f04406929705f642a41e68ac18c32081a367c0851581148617f85211fca3f8c6908f251d66021c1b581c5021e1b3c0b681671592447a8f0c7710bf52b260c5808705a203d48ed8ac9082e402a564c7fd11c61f0456451db810e022c146828b04260a6c8f08fb28d9f0dac04382d10d9d447e0aa8f588fa717942f1924507611b3e3eb88b710020a2c0aa815305363d649048e4a8a430bfc045806505b6148495983531d0e3b1c6718ebf010a0714074836b042a0a343ff87fd1006234447188910f5a1fbc3fa87c10fce203441387d904a602f432884f30fa616cc88f8efd23b63a641e79249075a0bec37b86cf0ee20a6c14e8f011d521bd402980c501aa02ac300818b23e1476e0e280f503aa476c1e68203243302140c581a702ce043470e51db83aa0b6c1d687710c2a180288fc0e9017a4a5c2818efb1de217fc774803b00ee121c77f482d8c3215723e9c08502da000c0868e1d06823aa414e822e8a430b6c032852119ee3ca47438087042a05548d28f190fea054c4688e310ffe482414d82888a430b6c03280850fa6022c75f8d3302aa3d8c07a901d02a6393c0d38051241202b43628451867e1dba20bc1d50c2a081217fc4170a4216cc228882d1fca3f8c6908f251bc60b44043836b00c203a40e28035053e0a2c3fe880311c622443e0880d104e1eec05e92690136062c0c78f591592402c17f83cd0fd50bfe16883ad05fe1dc4291911f20112b26074806105a2476a416c35325763a1a228c4171592105c2908085038a11447f28fe31a423acc6f182d106d603a401a829f05161ff440188e31122209c3dd924d0762026c0aa85e5079a062c7ac900b0fd718541034451838a021403282db08a234ec80c8ec71bde0dac10a810f01be00d414687ff0ffa234447187950fea1f040088257017a0fe422d865109e6413c239c06f08e5114616d8065010a11443e9c36b042a1efe14687ff11a21fd48d2445185b6071404285b31d7e34cc6f4815501d23d8c90c87d3038a0b6c07481531c9e40740aa8f63006a0194042903108a220b430c902f252e1efc1a088e11f721fac10882a3045d20b6818882d05b601940e28085040e062c91d524f892a157291dc5e30baa02f43df92c111c22c543d982f90135114607485e5038a0b6c0aa8f6300ca021422889630c3240bc94b84f90f7e46fc47085950ca21ea4816807708ea121423784012055486616d81c5010a16cc1e6882d20621f4e0ea86150fa617f2416c2db00ca071404285e5075e20b444887c723b7178c05e44518bca493a20bcffb20923cd48138d551dba380c03282cf010a085407481c3021e00d414f828923be1ffc3fe88030ca2234447188910f2a1eb43e0880d0f76004403b80bd05fa027c20b84510a4a426485085ff2151148695f852115933c947968dc51e52019416d8083053e4862290d2bf256e02140e292bd038a021416d852120323b1c1b58215021e2b060b68a85a4520a32290c35f0a412a0630a81d50c051f4e03284f30a2e146c8df902d0cbe40d23e8d14f0c05148616d81c5010a2a1429087d110522b2408781551ec6075430a82070416062c06381690c061f4c3b888e3104e0eba3e8cd3319620dac14f8ac115020e3c1c2452185b601940e28085079e2b2408791db1a6637a47b180e9006a075430a82070416062c0818169205e1f543e987d111a2238c47087ad0f821ecc03b80bd0a4202728edc2db00ca0714042836b24752b2616d8065010a3afc6d9836b234a0a7c8ed828a950b2b2495a8ad725822c2c17c8a850d721abc3958788a5831b6c3c552bfa57e3c941a98e86a57f02140e292bb257b3f947f18eb31bc60b441b5810f053e05b41459229a4521f5a95dc1c5010a019416d83531d8e338c75f8db301d20dac10a8035053e0a343ff87fd1006234447188910f5a1f0440687bb00ee02f417e82fb0136027c0f5847509e61bdc29284c31d323bec0818558a56f3cbc83392b3256e3fb295cc891105920a616d8065038a493441491a4a56f0b6c03281c5010a4074768836b021e48ee8d2816d24761fda414c7f511a220a295ac5d1161f1cb43c44ac98b9a2b5c58783a315920e141c4876d0e661aba959cfed25630d4c7684857905e215a957c54509d14ab647087d0a557020c07182a3007e026a954c8d111c61fbc3fa880d0462094c953c67d05f9487e008921f0fed4a96016844aa54719648d352a183a2052294fc1d101b547f68fe828c893b013c24e529d8e9643fa8d0c0bd0dfa46822dbc5b722194a6e15180e323454a660328252a52f03c427c80bca52b09c416047c58f8a02f2949c1050a16036a948c1051477143406d4a3194620e9451d528f84220942946c30501b54a2e18380daa51303641e5528785ca0f2a942c0f9036d4a0e1a991a4a503210c3d448c5918a20ec41c83d8a4ff)) (q (ReplayFast.packedGroup 6 0x1f043ff88d10fea0714032806b198e390407483cf017a473c92483ad09e6194437b86cb0ee239dc37a80c501aa094c0a451dd80d634847ac81571c964716089814c972b13943b7479b81ea022c05680ab04061e6c36283950581148607a808b0fee062c05680ab0a42080a3ebca8505fd1e6e07a808b015a02ac36282bb0edd094e084801706d6021c168808b051a1fdc3fe818b11c602ac406927c829f0bfc1298f2d1fca406404281c506d60b6c10a828d100622443ec814f1bde11642eb8f6701c2063c8ee82a11f7e09c481e45d780d64a8222cc0850212044c0b381911ca1053e80c82db010a08541b5828d0ffa238c3e087ff11a21fd40e284591ece0124079806500d601fc8e790570cb2413c24b905301de02f427c905503be053a22cc049011601ac0e887d70292062c08487f684a70bfc16884590bae3ca404281c5150a3d8c07683cf04a637a40c78b950f3640725cac033009a3ee415191c48f3737a4794808500ca01ac3cd81130292030c0ef807f04e240c47dc845b25351e6e6f48e4f007a3d8c794818f01da02148e282a304e23ee2129cf63079e3ca40e282d1203a01240798f6301da3ca4042806500d601fc1388fb92066084412981130292077c818845b234e196424c902c88b713e4281902f092e40b2129c04900d609c47dc8211206603cc03f8f6301da3ca40428e4f021a010c129829b0f3606c43b68397029e077c250903120663d8c81787170c361bfc3048b9484a7019417d91a3101e23443ca87ef0fea0044118825308b618ec816849320551f9e03287ff25521ff22ebc2d1010e085454285d70fce371478c829f249b0a243fe88e3101a3f623f3c21505a21f9c6fb8f7501c60a7c0c791dca48b0a7c6fb523b8212044c3fb922ba456063c0c68d98a45737540c88e408fcf08543f3829f053a489e1388dda8fcf0b44043836b051a1ff4471880d0ffe23443f78fd91baa038c3f391dd810e0dac146880311221eec3fb800301353f6616892268fcf37540c88e4106823d3401f822e8baf175c7978215010e0b441388f1f053a477414445d7842a021c03282d1038a0dac14687fd1006238c44887c10fce1f6491d87f702d604247ec82d100d63dd407683cf03ea052405e81df0bae421a7ecc7fd11c61f9c3e08215010e0194168806b23ba052414e827103be3d347ec80ed079e48aa91dc0f3042a062c3cd829b23b9489e07683cf05f547763fe88e3101a1ffc46887f5009203cc03282d100d601fc12991dd01e203b47ce91f19f42125c32c8f94a3bb0b4417d82fd079e3e8432c86ff1f2a125c7ce51a585121ff440188e3112220343dd82fb01360f3493f5119853e0a746ed4a8580d607440a747f7810e07141b58a8502cd1f5e07d913d0f3602b41ca86c5252a0fba22cc2d11fc63c940e2836b08b23d641e780ed06d60b447f6808704e23ecc109829d0ff60a3222cc08700d607440a48025002e042408e81131c9611646f180e3053e00f40c887bfa44e0a2a22cc0fb08b244f43cd80ad0a430e548814459810e062c0d581670fae22dc400828d04263ecc138834685ff0bfc22c8ffb2092409c76e90671e6a14847c181c3010a1fc407687be8fe30a741388fcc8f7f0854167806500d20a248ef87fd0ca2238c3e0880d017a0bf422f84f3214211c424b90ad0dfe42a2290c0850a42380c3df87c79f9a09c483347bf859e021410a829f05121ff4471880d0ffe23443f780e3007e477c17e82310cfa42b2290c0fb059e01a4024906704e214847e6807f215a03c414e90a923be125c32c90a08a43012407d8215059e01a41388fcd00fe42b414e91df0cb20a2485087fd092e238c854880d0dfe0bf222cc4591e5a3f9480c8ec7010a07141b5810f05b608541a9828d0d9e1ff440188e31122209c3ec924d0762059c1e681eb0bca062c7b3905501f60754101445985a214848d287bf1e523afc6f48085038a043c1a984591f7209c480e445981c601940348211054600fc12887f70fe2224447087c70f321eec40580bd0022027c17e83f908b2148c8169119205d1efe1688087042a1efc7438db306d60a343ff87fd11a2238c3f787f5101a3b4414f80e3042a01941388ea9007e473c17e82310cfa3bfa3dfc353042a021c03282d10f7e371414f91dc8f7f0d4c10a808700ca0b441b587bea34b0b447f18f251d66378c04381c506d6018c08780e3053e0a2c3fe880311c622443e0880d0fb202f40b3818b031e06447ac8e4b01f6479c17d83cd0406075480592970a06178e804849720051486168806901e601242908065234a3ca475f8085038a0d4c03f85e31ec603b480e8271094212648198fb9205e40b410884f72545178e024901d0bc603c489f902ea3771b1427445e3821e021403291bb20661fdc3f8889111c21f1c3ec880b017a13cc8f8818b02d216cc2f190310c2a44da8f8c04900d203cc03f808b0f3602b414d82fb05fa0f3437f82070a8640ba8ddc06504e24a3c7dc51a585a246ec7438353042a021c03291a50fea23443ff8289053a3c7c1388f2ea3770854043806505a20dac14687ff0ffa200c46888e311221fd440687d9237603c4941821500ca012407982d100d23bec03f8eff092e094c8edc6591de146ee1b581c500ca0b448d292b306a646ec1388e991d520f3c92851bba43203cc3cd80490116) (q (ReplayFast.packedGroup 6 0xa740e98215059a0f8c1388fdb041601fc5ca860708ea3f5c37f853710ca218c8fa91d923aa0a3432b83671fba422e17983c084a7422437f86fb210a094c845511f9fb61bfc32c8fd7092e3f5273ace750dfe196473884971cd1323e1e98c8f22f50a2e43e8812829b0a2c7ac80bd029a34840ab8e4b247a0554759500d84461ca2800c0f909c602ba644c489201905361458f5901da0b3405e814d1bc60a7c0c7880d223d2b2635c82c4901b00fc10982ff81364894144414d9eb2012407980ed037601fc17f8e4b029a3fb22f1c087053a084c0a7414d81e6022c166808704e248f47d9900d1d660a74109806305124764406923905fa053437f81e12012402c24b850320050bfe0768fed059a09c47d9900d053a084c02182890ffe47643f7880d04620bf431d9000851702f417f8de303a60e7c6448fb30516392c56485e31a410a2e1458feca0031bfc800428b873e378c6448fb301c60a7c0e982cd07c648f41388eb31a42070c01a91f9018a040c804900d07820d9c244828b24ce01da8fcc03500c6038c14f82cd010e080c105818b01361edc3d987bb23e6226c408807705fa149430c90089913038c14f81e51912021c10991dfa2fa053a8eec83907a5473e20384050e6d471602982bd237f139c05751a7838e226a8afc053057a1adc05742ff85fe348405e81d322be1164725515f83a6178e0a991cb1d650bfe05e81d30bc6392c17f8feca287175c89ac11d068d44c63f787fe85ff01a407a808b03a60b341388fb3201a0a74109804305fe0a243ff91d90fde203411882fd0c7603c4800d001093a402247ac19111e1115623a84708023019412891a90f5e486c2798077002211d422a83f911e9442e23a85ae952f185430c903109f240ba47ac46b205911660288458904f0a348ec882691e304343fb48efa3a211823e9c1cd0fa5053e166814e91db01948d348e980ca46fa423c0e1108d238e044926491c30b3c92f479180ce1e423fbc2d70fed0a1e043828691b303ac93548d189f2491a467c2d124912336044927a9197019c8fc48c380de4a4a45dc4f724c522e60419268916f0b548ef407780c201da320c73b0c81190e39d864282cf02140b3425180ca094204fc083013d0a26043828882d302140b4416d810a05b2230c06708c1026e041809a89570224255416b810a05aa12bc06504ad095603282548953022425444ad811212b204ec0830139028604180a08b071cf42c145818e7a16022bfc73d0afd0a36043828c895f022425747658e721d922bec73d0af90a2e043828a8c8b1cec322463d8e7618f231fc73b0c7d22ce46c88ca90f7236443d481991b22062450c8d911410ffe47483fe90b323a442c47df91d21f7a3cac8d10f291fbe46887ee9137238454b478f91c21e3a427c8e1116520ee470884e907320ec41c482590762092404c83b10111f9641d87e48f9f20ec3e7489991362262444c89b111121f644d887c90e7226c439485f9136217a426c89b10991f8e44d87e290bb230c42e484b9186212a451c8c311451e6647a8798915323d4454482f905e22ea458c82f116121a641788689123224445c48af912222ba447c8b7111d1fa645b87e8864b238c192479391c61e4a420c8e310811fb647187ec8ed723c43b548c791de1daa41ec8ed0ed51ca64678728902723343944799918e1ca21ffc83d07fd0c96409832480231e6400847958f2a00423c9c79300211e3e3c78010a2030dac0e282d7075543d60329278a1db06ec8e7500f80aa492a401c1d323fd1ff6047915e8563023c15847fb820644c2260c091098102ce04580b2815f022c05747f180da440212fc06d04bd0a6604782988fb3023c885446d80de11b203fc06900fd02b604580ac8157022c05540b1811602c20a5c06b02951f1e04690f4830702340c14181811a06020c3c08d030d11be037846e88e301bc23847c18812450a3dfc04f22691e6e03690ec8bc7012422cc1a70f350bfe37d86ff201e4024129c2f32409053603484f301b60bcc80784fb0a0a178a05ec2ff029a3fec8248f35204e0b3c0428215150a3e0c07680bd1c060a7c0c78289100622443dd809b006a00fc3e38d54817b2a147c180bd1aaa055c3fa8e5c829f1fec14440bd809203cc8248a851f0603b479a81bb204e085404282cf00ca01ac03f91cb03be42ac05e87c111c61ff414487f120cd02f605e92970a0642a424b90a0829b0bfc0a78253029a3cb47f290191bde02140e282db06d60854146880311221f6422c85d723b905361688a85029a3c946e28f291e32020c14f8215249905363df814d238a34ca0a6c2d100d6085491d814c8f7f02141688fe31a423d646f1836b01d2063c01a829f0f7d49460e891ad80d646b2129c2ff04a63cb47f29019010a07141b582db042a0a3440188910fb205248eecf67239e1fd472851cf810a04340c68166829301ac0e88149002e04242904253829e0bfc1298d33150a47167b181570fea393a402c63300611fd608987d780d605323d6c8c31009094e0a782ff0fae01ac8ee825319ee3c640ab91c51c61094e03587ad238a094a3d6c2d1010e08541b5828d0ffa238c3e087ff11a21fd43d68795038a019408687f7031a340c0748037017a473c008807709e619441fc845308ea11b47ca425385a2021c10a836b051a1ff44718827101a) (ReplayFast.packedGroup 6 0xdb61b68c97998e05448e68ce286db0e7c024807f04e20db464ace4702a24734754436d859a1ffc8fa91d5042a09443a8880123721fbc07681bb00ca021c14e85e3238607ac73a810d02a243b4021816906da1f9c118879506b2325c30f856b20190af6055839b03610aee6bc86571aed094e2008472829f053410a8087017a0e7c12980e905764a3c15d8253029a02f415e80c5020603a410a82cd029e42146fb829f006a0a248e187ff248647cc3dd80770a4e22e20a7d1db03a603a410a82cd010e0e7c1f1923d234a1ecc3d48e0d053e00d445c814f238601dc29383d3192a45ea706c1d3042a01947058db30386043c88c8087051a20048ec91b92472059c27c818b0fd638328edc215059a477c6fb829f23b647ec14451df83a6085416683e3234a476c6cc8153239636ca8edc7a90f6603a414f80351172026c8e180770322149c73851a5842a47ec8c0c28d22330d9c1e042bd8576094c0a680bd057a074c0748215059a38246fb81d3042a019404383e3247a082c6d981c30c3218547058e0d09f2486c8d48fdd828e094215ec14d042a094c05e81d31c120aec15e8df69c1303a41668087053e00d48d242bd83a60f8c101839b03690aee12980e9029a02f415d8e091c823dd47ee80c5018603e47ce923d1d32070c15e829d06823d3215ec21500ca0b340438289029e470c8ec83cd0dfa48e415e83c89fbb0aec05e814d04a63824720923d1d32070c88c80d703c23e7c02880e91fba06b48c080af23b62e547ce51db81d2085403282cd010e13e490d87c3248647cc144829d1e9a1dbc8e28f8d0076121403b5181842a01941668087053602a414491c323b21bdc91c850309f23e547ce84950ab1446691e8e9900a2022c0748fdd031606b488c829b248e02ba88cc10f0386085403282cd010e22dc144814f238620048ec83cd237248e40b3926306ce03441e04fdd80a203a410a82cd01560d0414d8f4d051200e492f4e0982a6473474c4c818ca211ca638c16724520a32161cf9d09f60af627c8fa30f063e7a15dc25301d2053410a8087017a074c07a82bd24ce395c0a98ed11fba3f140e982bb226a052a15ec0f503a603a403282cd010e0f8c1058203034e06ac16191cb18e2014c15e4c7181ea00dc0a986190c2a3bec77e876f038e13e48e28ee90f861214456d1f300ed0af607a8e1d0c3239c43b782bd0986181c0e186151ce61dbc27c84e71136399443088d887ff070c91c84f90c2a39ca161c1d301ea0f8c10181a7042a0b3416187a923f60a2414e8e4702a622b2161c1d301ea0f8c10181a704161864074839f0586043401b815300ee31c424283ff053a22b68e58ea887ff085403282cd010e22dc14491c30ffe1a148fa879504a2188422987510dfa198445588ad07fe088c8c04c719fba3f5a161c0e9042a391c738829d007222dc8e180770ca21bf423a848508fe39dc7328e690a3210042364253829a085404380bd073e094c1618c811baa0a7c07191de85870b0c07880e31962382c24e8e091bee085416682712232376c14480470ffe1fbc118863b1c1d0b0e10a8087073e0b0c6588c7125050b0e1cf80fb23b60b0c026807f24f6421424b9245252b437445b527ba48a08548e191f18dfe42228edc0fb042a0b3413888032232062c14492430f76436c019804b013636647ee8ddaa1b749ec03f4253829a0b341298d0301e6012403f847521b602dc0788f9d093a125c7c68fa11f2a0fec477c65911de475286dcf7501e608541388f4d1f420a7445b91c323e21bfc7ce4253829a02f412980f121b635cc6a380f503a60f8c8f5514385e61e1286dc0f101ea02f40e9808b009201fc86d827122860a6c90180af25764ada8a1c07f00d2074c45b8533092e4376844865920f5436e02480f101ea436c14d829d252a02ba86dc0f503a6012403f806901e2022c10a82cd116e0a243ff91f504a214cc24b91cb028e476c77f4533a1b6196432b90cd24d64372129c0f5017a074c0a6825308b2331c7ee8d1100a6450c14d80af1a8e130c15d80f503a60f8c1058b951ae614cc924d1cb19c514ce3038065059a021c0e186151aea13e444d8861249214ca8a1c2bb00a603d410a91c3249235cc3b78b95057b0af40574fdd842a0b3414e804305124a8c3ff425381ea02f40e9808b029a01a4024807f1fba09c4129829b240602bc8a192bb8a861394889820aa287012407a827100fe0b3495a9209057609c48a152b784e2421295ac215010e42148448ed10386126483d8659255313dc4764253842a094c8e14fdd84ee03d4024807f042a0b344018fdd034e22dc14491c31cea1ffc88f804325471fbc11752a18cb24a6e1fd8460a3e301248f8807ea52f2e5405652958536480c0d58b951fad4a4e27280aea51f32046ea9283853e477a93ec61f221149ee10a911923860b3414488b7223e203470787e70dfe011c705849d1c1149e62a68716a4d70bcc647c51901b50b0e10a8c8f010e178c0a7829f1bb50afe161876d057d49a60798051015a1b141cc82c0a4cf48240d3829b029e0f3410152658a8a1c5a8e1c2cd23860a22931c4f30d96036c1798fa2a4bf1f9c7d042bb80a603d415d924d835602aa925c7830c05492637f8d76a48f1adc3b752258f060bcc1e451ff972a3bea8fcc2f301b53f7602480f5053602bc26192030356)))) (q (q (ReplayFast.packedGroup 6 0x3b41678065042a43340198003190e133473a4c87a19a03b41678151190e32c4663829f031e20347ed4c87800600cc10a81bb010a03b41678065099b403414f818f00820a248ec923901da0a7c10a82cf0512490c3dd80a1101a470c29184cd10ba20f41388c86a19b08541678e09196243348e68db2a19b0b3c10a8e0902a23664025810f201b489c10a81bb01da0b3c11585e3079a07ac63890db06ce031406183c09ceb32c4671803d247a331a704c0ed031e0db614f82fe85fb05341678043017a0bf47948dc51e32085414f80e303a60a243ff924323e61eec1b68cf7006a01dc45c91c30a4e38240818f3c86db09c44018f1f0316203217ec14d059e019402180bd029e37a47b180e303a60bf4699836d08b30f8c0e98085038647b46f48035205e116429bc89b0f5214dc03b445983a613cc54b84fb09f240d4925903086db472c75f42fd81c60b3c13888031f72062c10882a3007e026c3db87bb0fde47d4408823125320bf433e9032829b3c940a68fe2808702f4021836d1a7611642928f66992f142c235452582ae0554728923d1d8d116622d84591d8e054c728436d808602f41b68d330a4a393c91e8ebf08b205547b14c8b8b9e181229bc489206511660e984588a4b14940ab8f628a4b116c0a98ebe88b7074c8e5436d808602f429b8e750a4a14dc076845b017a0db4645923d02aa3bfc91e805101f2147c64b829b015602bc0d691fe992f08541668289116e470c3ff86510cb21a148f98ef100ee17fc01d8ee88a4b325c07a8043017a40342928e74a11747bc4724525992e03d4806845b017a14941b65057880211aa292c1bb01ba08540329057247a055477d852506823aa282cc02f088d415e061815702aa472c70e500d829e3c6264bc043017a14dc64b8e7599ee055c718923d02aa3a1a64bc53708b602f41b68c97002e0144900815702aa3872292c2cd010e0a7401c828923861ffc8ec91f32472149403b4c97991648f464b81551dfd325e91e81bb01da085403282cd010e022c0aa8efb09121bfc8e1829b015e130c2b584f309ee13ec27c8ef11e02325c77e4c8b82ae05548e68e1c8a6f010c05e814f19ee3c640e984591c62472c0a98e868087010c02480f30a6d219e16786570df6455494c4537894201fa296c659116d116e0a68f24808702f40218fe520a6022c03480f30a6e3cb4042901905aa0854032804900fe11d482b852d1ece06ec0778867053602bc26188ed1136116c43081e10a5e182482a453789f214dc0f0905490cf0b5410a8065051222dc8ec845b2472078427c90548a5b03cc024905700fe11d480c82d5042a3cb4034808b03a60f8c401820b034e062c30391cb1ca23b1c08681c318e20d9c22d88b723aa0a6c3fc80af10d2130c29b852d0df2422c82c453789e613ec06d82f320b1116e32b865920b249ac8274043817a39d47f1902f01e23ca404282cf00ca01240798069011601fc138847520663ee437f900d053602ac05784c300863d8c0dd856b08b614dc0f090308ad7226c92e453789e613ec06d82f32069010e0c582110dfe03c47948085059e019464581d307c6082c90486072396393c29b8ebf021a010c432886310ce070c3ca91f5236a20440b38251253205a4180831f0ea2194c2b590ef205b2094394500d84220b3c17e880f0fde47d494c8659205a124c81580470c7608c273ad00d1e4a3cf410a80f104e23d0478f86ff1ce94036038836c8a67012403f806901160854299849704ee4a5414d80ab015e1394357863317293f5e17986f48a67012403f80690a660a6c13b80ab015e022c7eb915f09d13f5e2138b95825e08dc018453381da470c8f89084857b05340a781e5009201fc2998497252a0a6c15e4533809201fc0a780ed037607940a6821500ca0b340438533243623b49218289053602ac05781b10eda13a424990dc8a67012403f908509ee126483d436d829e053405e836d0a66031406180f301f235cc07681bb042a01941668087172a486c9218289053a3f6a5cac4f909f635d46bc878307960f241c586cb864e0e1a299c0bd029a053c1b6853300a203b40dd821500ca0b340438fd71ae61b2c90d924305120a6c05580af035a2e52365cfd71ae648f4671810f0d963f6e1a08d108d9713cc10a8065059a021c14e88b70512470c32887ff0dee1b2c6bc82f30dea1e0c6ba85031ad217fc24a8d6108da011c1fc87949faf0144045821500ca0b340438fd52436226c921886105120a6c14e80ab015e34440d684c30ede47146b08d770dfe120c2984fd589e613e427b84fb1aea35a46bc8c9783c201bc8fc4533a47a014407681bb042a0b3403f8271192e062c8768c7106ce128423a808b01da085403282cd010e3f548ea85332436226c921886105120a6c14e80af1fae447c8064fd581da0b343f987f9236e4764434880b05120a6c14e80af1fb63f5c26186ff0a6e07cc1804533a19a01a407682cd23aa14cc27b84fb21be12647ea50df842a0a742f191c3079a437c1e150cd89f2140c24c90cca1bf14cc37f90e10f06437a876c215059a000c0878ea91dfe0a743f38288a01b130c2984e75853a470a299c53303c2436264bd2692405325630984950bfa11ac20585ce86db0db406180f3198e0544924436d842a0b341b68289053a325464b4e0da2860f0264ac2711929) (q (ReplayFast.packedGroup 6 0x3eca560cac11a8d3fb689881011fda062c13990e105ca0f940e9820b257a01a404580490a7a01fa7f6c10104e63fb4101820703a64adc02480ad0a8601fa7f6c3e5219a4ada249c0030202010c16a821500ca40242498cf71ae63fb481e911f8406062c0d38cb106da34441368d46a07b0f946aa882786d6209c81e449380860b54001826f23ce447c78f8f4125aa371401f82a11ca222dc31d86591e72124c79d511f800609cc137804305aa3d9c0c581a71f8b37dc1b68fc4a1db0b5488f4f67a3ce09cc137810125aa43b47b390a0a1db0b5410a836b22560a341e687ff227a47d487650a185aa380c7e690ad007e0a8472888b70c76196484c8493214144ae92e92b31051402600180432012351c001804320123cbc001804320124b7495a92b705ca0f940e983c9036a1db41ce912b0db61c3a95ac0030086402496e818b02020b54045804900fe4ad40e892df05ca0f941e4926f041613cc2f991df23014b7e8708042a5bb040496e8f67256d4b7608082d50092433403f913d2569402680492db84e633da804c3ed1c96040410a806504e63fb4101820b03164a9c17291cd19c6070c30a8d7509f246027f6c1b903a607546aa92dd1ae93ace701836d1f99376e3fb8ddb021a0db46cc4e4b9ae609cc8424c898d7a0c6a021c0431a4232247ac815702aa392c3fa8eb29bc7103420587369913010c6908003191203ac06f90091bc63fb47048e4a9fdb04040a98fed1d660fb4792c1d123d532267f680030086348496d8e4b02020fb47048de319124024560818b1e4a3fec7d9c1d323d53c9616b836d1f652b061f68ac09913010c69080031e4a018496d8e4b1c12378c1f6810125be074c101818b1f6600d4150809b0f6e47cc6448076a5bf38246f183ed02023fec7d981c505ae084c1b691fd031613e410181d5201538267049208a5bb13e48fe52db82a62a1475951b3810e0b5c8d952d987360d128fec08705ae0dac8fe52d7a3b20a3296ad2c51bde4822969d1ab25310ade15b876ea5a349446d952cf8536194445b52cda566419a807c08b090e12047c68f95201e230a88cc18b22310fae1f5876e829308540a452cb83561dba964c63b1ca14b1e24a8470a393074c8e452c5856e06b4901529385724a4a961c0e11bed4afe6fb80e11ee94af60da839107814aee7ba80ef2109447e10a836b051a1ffc8fa9251223d4ade833821524954aa613992a79aaa23c466352a3998e0634681529f87c2062c0c78f6302023cb294bc72b0ed14a4624c807ea51f09cc80e528385ca49ee0e983c0a4df01ac0ee80daa4d3122477f43e787ce1dba933ca851d0d492e9258df69c8f07449374ddb9bb623d472352639b6623d470e4fe585ce3f9292fc6b70d5d497610a8df724a2492e47a8e56a4931bbc3c24f438a0e13e47a1870b1e7931c66718d47247a489c6638367021a31c2922c18f06da09b46885229a52e0adc055522783ba0b941f083c0a3ff1acc8fdc6db0d5947e60dd81c31d3147c60d581d30782175c08e8386a3030b5410a808700ca486c9219180a3bf071c84351db842a457e0e19155821e446688c8c70a28744c467b513b87da3cba898c2731e5d447e13990eda56643d2870d067042a437e3fb810d1cad436e16a82731f8a4224839863b008e3942866c309240541ee035929ea0af07140e18edca0ab07140dd8f82a0a70354101504f8e1a1dba81ec3cd07da440492892b2a03306b43b7500d83c20f027f2c31b1fb71af43b74fb384da3eca7dfc36b038a059a7b3c3e51e5b074c101404380863fb2763c3b501b539d617281e125210bfe0f082fe9ca3084c14491310461382615b8def85721dba69dc13d022e0d12406c6f5100718b4357404384e6000e001804320791f9e28188ec8f2b052c016846a8087000c021901c8a67473c2244525a532003c23042bd8a360af2291c51708e5114e16786570df61b4217fc2f32275053e28b8470829b189c35740bd8c5a19da050c6b30d5d010e0018f2f029a08541678043053e0a2492187bb01c6021c0328003029e06ec0c78e0924360bfc05080411a8e41cc24e90850a46470a021c0031e5e000c6fb814f000602f40218d4702ae055472b923d1da10bf610a80870932128486e907b2552421215ec7831fad010e15e8003029a010c0a742bd81e6000c15e404381e614ca001c0bd0086000c7f2901905fa3d9c22985251a75114e6f78fe505aa3cb47b3818f01c20db41388fbe86db0a8440642fda0320854796808505aa37bc1f182fd1a76037c01a836d1ca248f476381c3021e114c0c582ff05420d047df445383a6085416a8065040e080c30c8615018a031c8299055234a13e43d487c311da01dc3ca865108ea114c1fc846d209d0db60e9815323963b1a17fc03501be0bfa17ec3e303a6406416a8def01f609c4401820b1f7e062c150880d01ca18648294003808602f40a682cf05fa000c7948dc5042a0db4718923d1d0e1f9c0aa8cf68fcf03b47948215059e371414f828904e23c7c01f87e71e810db60768193007a0db2001c0031cea055c0aa8e4f247a3afa73ac2cf042a39d401a8e089ceb055c6cc923d02aa36ca266c50b20ad000e07680031bd234cc0c78271099a00fc7dc4c8789960272266c2cf04e240cc7dc82110546026c3db87bb0fde47d44088231254e4a62001c1bb010a) (ReplayFast.packedGroup 6 0x3a6430285b302da05ac2e781090316063c2b6813d00a236ca1ffc36d07fe47341b682d5042a01942eb836b051a1ffc8f9879501aa077c6bb810d02ae00dc47a87f71f4237540c5900f00ed35de10a82d50bae0dac14687ff23ea415403291fd09e6395c8ea84950ca211c23cad0550bae47f4279836b020a0db4035879502ae23d46ea8d7701163e7c06d850705ce3e8a3cad0550bae47f4279836b06da35dc72b84950f2935de309923f0bfa0424413c5b30d9d0ffe032821505aa0db48e6836d20aa175c8fe882703be0ffc0ab88d99f3a13e47cf482789e60db4035882702ae23d47ce8dd509f6022c07b8fa305ce036a413c4f306da01ac73883ff09f639dc91f82e7004a49cc91d43ff87fe39c22ebce5d02ae3e0a1b6c36d1d32055c70e436d82a6055472042fd835a010c16a800305fa175c71888d91e7a44ec1b6810101ae074c0e881d51e6a3a1c79f88271e86140c30c855d092a3cea46cc5d71c620b5489d88d91e6a074c1b648d9a2760b5446c836d86da3cba46cc1d51e7e13e441381d11d0d209e16a8065010e07241a991f686db0404101818b034e09b46e2836d1e3d175e0a992668517159c145859a85fb000c08081ad00860bf446c88271f66000c02181ad05fa209c46c85d71cd206e40e881d520ce0b5410a8065010e0dac95990871d663b422ebc10105aa39a406a81b903a207546bb8619040e062c0d385d69aef0b5410a806506d647f414687ff23ea124c77e8eff0a0e140c7808ef123aa1c2c328831b0bfe0a6c1368ee91d5200ec9644493842a0b541b5828d0ffe47d4249482785aa08541f2882691b3000c02181ad05fa0b5410a88d903a635dc6ed91ad1da139ce384831a9bb704041f281d30406062c172915e9aef0bf40e983e505ca0b5408082030316069c91e91db1aed236608088d91bb63d040dc81d103aa39cc8334f418406062c83382150fee0424087814b1da1376e16a821500ca021c6ed81b903a2075473990a9215613e490d924305120a6c9048e0304da0a847e64e7385aa0854032836b23fa0a343ff91f5092634426edc10105aa080c0c581a70bae0b5410a87f7021e49446bbcdb306da09b47544c899df613ec78048d985aa0854413c3ed104e419a17ec1011ce635e40e882fd05ca0f94101820b0792376c95e42fd9ce635e40e88c8905fa040416a821500ca419c1b581c523fa0a342798801237214846bb88d92495148610a8521249539ce17e810107da3ecc1f68e69042a06e40e881d51ce604340a98edd0fee18640c582069ce70b5410a8065010e397470e90091ce53ace0878f409cd304048f54e579cba39cc73481c50a0647f26bbc10101aa47aa17ec10105aa0bf46bb82e507ca074c10583c91bb637dc01a91a50f5201dc84284892111376e6bc82e5011649bc27985f323be0b948c04d7999123b426bbc2fd042a419c92582fd20ce04042908d7901aa35da6bcc2fd20ce148410a81010406062c86f4521842a0b541b5828d100220ac0e283cd07564ac472b81d10296043400b85209913054c72b42fd82020fb417e81d304160b9416a845b19123bec70e8037234a1ea493480769913074c0e181531ce218548c083ff89f239ca17ec2d5042a019417e83ff1cba380c0c885d784da3aca1ffc3ed02020dac14691d907fe498c723818b04da376a1ffc08702a60aec738818b07fe081a17ec3ed02020bf400b8c891cba054c2eb8edc99130b5410a836b038a35dc14680d50ffe200410191f52372124c0a4921885fb0fb408082d5042a019417e8d771cba054c76e8e4703561dbc15c8c89015d35de16a821500ca0dac0e291fd051a13cc3ff880123ea46e424988d903a20754688cefb09f23bf246cc08b0406036c035921889270d4c87a42fd8202021c06a82e70406082c0d5860705fa42a485784fb0c2a1dbc85582b9038e02bc44d84c309ce218446c909885fb07148fe8521021a39c427d8e768577043c0a987f71cb906b602182d5042a000c24982fd19ee340c6388d4719ee06b416a8d1103763f146aa82bb07c235dc08282d5042a021c9498fd511da195c15b8d789fab13cc15b8d790a0e14146ba8d6903c2325215bc2e5020a1c2c15b831a9f8b40f43fa8ce2835b351c6b990db1aaa0b540d680f7057506b616a8d11037606b415dd245196106b61f082d5042a0194043808b1faa48e490d91d923520a2414d80ab015e06b47f282bb25313446028805719623f1468850db8376085403291fd09f235d481e924119c540f610a82d506d60a34400882b021e0d4c3fb81eb220131c668181bb198e4a8c0a88c71254d14b66ea8f4d1f423e54150852c8fcf3e847ca8f9f0cb2071c3f34ac185aa085486e906723aa0dac96b87f285fb000c1398f2f0006010c07e8ac104e6012c03f82d505f93f160c7836c958344c413780fd05aa09cc560922b1f892b0616a804900fe0bf67ba81bb05f9124e02182d5042a000c080849315823ce467b903d21b6447a870c2e50635436e16a821500ca021c0dc81d303a207546aa8ce31aea40261b58fed821e0d4c7a0c7d30d9d3ce6021800304de09cc8f3849d092e3ce40d38f41214243b486d8f1f054237127a0c10105ca0f940e9820b0a9a0c6c14d92949e7309bc16a92d51ece371478f8f391e8200fc15092c89583040410a8fed19ee2b040c592a707ca))) (q (ReplayFast.packedGroup 6 0x409c7dc8ebf20ae0b6c1088039021e00461a9801082234a3c6998e4f02a63afc794810107da074410586152062071c30c902f01d6391c54b8e4f006e02140328111036a0e44913902705b614da088c0eb0202391c794808500ca116c0d590270ede0b6c15c889b0f5201dc242902b00e701548df40438006010c08880dd035a039c075807301be05247ce8dd51eea0b5410a828900a24a4c16a826d1f423d3480c80ab015a0a6c2718e510c763e32144cf1906da39041448f832402489c00b811d22a20e1c1c880aa851304341b587f7051a062c3ff92230fde3d34117829b0156005c3eb414982920a247978289056e38246fb42b7851235e46fb81d1056e419c29091ea856f022c0e882e507ca49bc101820b0a8206ac6f7831a85130fb41448dc51c1238c40a98f251d0d0a261f6821505123824968810f0c32082c10381d303161fdc7014289842a3c9430c820b040e074c0c582bb1c3a23c476e41499c16052477d81531c1239c20a4cf3d05aa116c0a490a8835b000c8a181ad0222010c0018289056e0bf46a3811101ba010c001826f009601fc24b83ad258614b21d6c11101ba012c00192c525261dba17ec0dd04e6340c0708cb100a24a4c80c9228856f0b5410a8c7104e6128406e807f00924afa144c1ad0222000c95d82b704e603bc6b941ad8222000c14481ad19ee4b5479c8dc501ca3cf20d6c289035a0bf479c8d4685fb000c0218289035a0ffc0e991ad05f90a260d68f2f035a044406e804300060a2430c83ad07ca074c10543ad9a8e44fc02492b6851306b4088800305fa0a2406e845503a20f9417291f104050a2608881ad08aa000c0d68d4705fa0a240c592de8513433489e41ad80064b6c0d692510006044402181ad03a2473414441ad85fa044405a80dd00860b5410a800307da06b479c8ce3021e0eb417281d32232080a1d6c10f042a35541d887f703aa49fa0d6c3ed0c32082c10381d303590bf6088800305fa03bc72542fd80061eec17e811101ba010c0018795016a037413983ed19c635cc08780e51962069c8e4841707610bf600187bb022202d406e804305aa085400182fd075a0b941f28ed103a6080c0c59154875b351c06e8455009201fc24c8ac085fb02d417e83ad021a1f4c0e981d504e60ec616a82151aaa35d41b58353051a1b3c400882b0bca0ec23e9c2fd021a0fb405a80dd05aa0854144820305ca44623ddc2b71ee91e561ff83e503a6080c0d38455a10a03946fb43ff9a8e09bc7b391e7034e43b485043ad84e6338a17ec273198d0ade1398d028513037410a83ed040606b60c592a8822306b417e81111e32055c71881550fea3a1a088c2fd035a010c00183ff02220a241d6923d05aa085404391f908aa035c3ca81551da23bf41f08eff0f7623b432c8657056d1eee2838503056f3c0415b8ef08f2b115406b91f905aa08540438f9f1eea0f847d087e7056e3e8c283865711d90ade24a82e5020a1c2c18d855905361b1445b82b70ca217fc2774455a3f20b9408282d508aa05547688efd07c246948c087b309e6141c2818f011de21c2c461849506361564045829b098622e46d94455a3f20b9408282d5042a021c7cf8f7507c246043f384f30a0e230c24a8fa300521c2c23692cf06350eb6920850d03c20b948fc83ad02aa3b441f0918108aa1e0c7808505192a3bc21d6c1e10fa6184c28681e10c061e0c7d18505192a3e52144c003008606b417e811107fe0a241d687f503c50eb68d69055020a0b5410a80650f2a0dac8fe828d09e6490c3dd83ad02aa3bf428385031e023bc4173870b1186125404585591b66130c01a818f01390eb61b582d5042a01940438e991fda3e7a144c2fd20aa000c02181ad02220ffc1d681df0f2a209c14448d1817a1bd2413c15503be085416a836b051a1ffc8fa850d1dfe47543288659258e3bc2402c63510090eb68d6850d20aa0b5410a879506d60a3440091b910560a2430984550ee20eb40f5816b0baf16cc2fe44558c260b0e28686028513085416a836b051a20044158e99021e0d4c36783b10b66184c8f0411185aa0854032808702220b9416180c3037207740f0845502aa3bec7688d111dfa0f8490d889b24862184144829b06361bdc77f848911a111560438f9d11b23dd43e191f304da3d347d08039091201da161c11107fe0b0c8d682e523f2175c0aa8ed11a2211522ebc2e511b2175a161c3ff2482044417282d5042a47e416187d302aa115476847d385ca175e7ba845587c24602161c2e5058605547688c8907c21e0c1e442c389e647e41728e990586043c7ba83e1078e18141b3882682230ffc3fa83ff0222035c82a82d5042a019417a879503c60dac8fe85d3051a1ffc8f991f50bae055477d84f71de2475422a8651007611cc2008ee888ab0b548ea80770ca21152331c6630cd21cda2ebc21505aa0dac146880110563e7474c84f7021e0d4c367910107621d2c2b3859707b220e443f4111a35a415416a821500ca021c3ca836b23fa0444688810f02aa0d4c36787d31f3d044610a82d50f2a0dac14688012372415403291fd0ba6175c47a815503d631ec3fb816b0222444247ac21505aa0dac1468801105613cc74c810f06a61b3c1d885b30ee218123cacf8302aa3b722ebc2d5042a01941b591fd051a13cc40091b9105644041d683530ee2) (q (ReplayFast.packedGroup 6 0x23ee30f863e91eb177490a88f18c1a226447d48078afe45c447c44d186c60d1a124c23d0689068608a8180833309243f1808309a224840428197033206840f689f28343134449081a1142a168409589d48fbf1f7c44a4249918e23c44038083010e1cec50086270c9208ac12482a9126123c635a88f11401200617583c889a30e6c2688c77141d13463b788f509a220044f944d191ea068450a808901061adc4e184d10a4e16944d84d7781f2156a6a3c40908d92b0639e8a1b8f3e15fa226c79f0b05110e221801b0899278e41e87a10e0d264e07c80ae8343068450d879d8f3a23542df497990da227c31e87230af9255e2b1886d0af9241e2b6858c91af0e4c121834c91170e4c1a3464d887a1932443c29122a1216e8b8882090b307fc1f847e7873e0e0a3f0c1790b951f763b6870e8d9f22148b8857e8b7f1d048bb45bd862e0fda269c8d70afe1c7c8bb43758e3a18f2189c1370b190a9e2b685c8834306844438313141e1eb415383750d7224c2153c083010e1dbc1cc8931054e0be41c9899286eb068444588250fca221c3d6837513e602140418087054e0bd417c89931582134c0f281ff032e2482269c1a1110a235c1fa83650d9d0c4e36d84d303420c4c3aa8a150e72443a189c787073e0dd44f985f30bea068444386b3111620943d6890701020214041808706e625e41de87e701b61c4c18982f5054e24c2269c6db0342221446b89570f09133e1c7876e834306841ba89f309a6133c39687dc899f06841ba89f309a6241c0408085011221644ea84cf12421f4c4f185cb0b7e05cc2de878a8b7f0e7c267892103420dd44f984d3120e020404280870b9605e40b989790b7a1e142df83728b7b1b9c37280db10be154c30d44cf90b227540d0837513e6022404185bd0a3e15342a489b11386106c267885b22e245722dec37513e6134c0d080850106186c0f286b3032e16f43f0878911ae255e3aa86ce8fbb1b6c3c245bd873e0dd44f984d30b7a278c2e580850106021c3b7819706f21f744bc91ef06e521660d0837513e6134c42c8789073e1acc3b789570c3607941ef85a113262854688c74522ee331e91083d292af06841ba89f309a621643c286e50dce1e2448380810aa6036c0ec85cb0b7a278a42fc1fd03f2036a42cc755142a255c0d0837513e6134c42c86b30ede1b6c3c58cc710be216c46b90f2998f186c38981d307be0404101485f8112020c28f854909a2270a42cc85910be31de359876e952f04e41a5485f872e0e4454b8993074225e242cc82111ae43da2dfc1a10d66207c419839f0efe1dbc388839705ea0f444c944d3810a02242e985ef13c6159c2df41a186ea27cc2de89e30bde31dc4ea873d198e270c0d085cd0b921cb43c484d30f091b3e87b8a1489a70764179837513e6241c04080890106021c37780db09a61a6c6f480f90d9e186a269c39f06ea134c4f941a1998e270c63b89d50e7a0dd44f985ef03421e243c2839f0d32134e3b780850112020c463876b0fc6217c41284d1152e147c490861b03ca065a0d0c37513e617bc04480830e5a1cfc3aa85cb142a158c8bb88d510b221b426884d30afe147c210861b14021ad43b7812b03422482663c37513e617bc6638d03896e1722663c4b706ea27cc2f7890701021734396878903b21e1417986b70dde1dbc06d83790a96010c0fe861a98ef0dd44f985ef141e15b42e48c770e7e1d5450a8cc70ebe235442c8d03096e270a663c68f198d340e044808309a2149c663c59f136131de1ba89f30bde15b42e585c9010a020c04387890f0a0e7c0ec86a10d321a9439b876f06fa04844bc818106e606944128c770ed516f604280890ace16f264ad1ef0fb928ee14886aa86eb28ec64a899306ea25e4411c38d0edd1fde3f2876a86eb0214043876f198e1c6c1ba882307361f8c3fb8920998f1dac3f287f70736248264aca3b19130e4c3b74c7b87161dba638c7450d121d82560c085010e0e7c1b983b712f12a5e042808707220dcc4bc4a3b94761acc5074a3b91ea200640086b7138520060448083100123d647a86b5140123d642f88f18e76231a46cc7390e7e22e64739176904f0c241f748018a5213423ffc78107051fde042808303de065a3f3c50d0aa6036a3e9c5650b791eee175837f24251e56032884923a646a43e1800925311b3e04580f501b51506200849108d514de02a80ac8a5b14dc0e1852c8a6f14dc74181cb1e6d14de0e481c5039a3a2a296c1c7038a3b82290c7b51089116e1fe848108b31184940807688ab145c0e782b70b8607f42fe43ff83aa040c51d43b1807603a42438076875b18b435443ab85a20f3c90d92b907550db602480ac85fb02342f985ef01b6007c0c142bb8d8a13ba15bc5c30f8d0a2637c86550da106b60908327030106a608a81cf033a06020a6c6b50299010e0c0818502461722008c29d0426470a001c00300863f8c9478d3300223d8c0ab81551c9e1fd475f414981b21562088c7a900ed004680e928f1a66044400880df1c1237a2008c1110022494475f4011a51e34cc7948111029237a401a83ed0202021403281c3021e06b4008902705ca074c22c929f0406082c16e81a9206a1dbc384831b20660a6c04d87b723e6186403b8489205d004616d8010835b08441368fb882930fb408080852412069c8e482b51c8e) (ReplayFast.packedGroup 6 0x485a70ec1d31bb515ee391857b0c85384e3b681b3036201440574e01896e13ba6dec099107a217426a443b865604cc1a5442b885610ec01849e1833645cc2c049cd802e4a924e4c0550165200e048808f100525361f782f50e05252645088be925f0c44045808f061224b611e82be923b08f41a649198122023c0a64915a5a601da188c311122a25fc720893a922b0d7c485c9bd0ed1222643588770b310c4679f888912923e8c4e48311121602440128015011a168409e892d0ac604ac0a38f9d1c2638742e985b50b9a24ba188c35f1f463cfc188809100520054047814d123a16842d28919122a11240a3841f1d990c461af89e11f463cfc18885b302c6023401280150b42169409e8e290c32185479880bf002a01fc0488029011e02340a68e7d000611240a3894c86230d7c4f08fa30b4239f418849bd819a032c048808f0e561d5c3aa8fe286233cfc0458025002a04f418889cd137a026409581471b050c4679f80cb019202440468dcb0b9a0f2c30a831093b704ac47949c992923e8c4448fd506be24dc49290190122022c047808d139202640a689db1b7a27a24edca091392032c064808b005200547c68dcb13b6112c1e58a2908420ea470049499faa25241af8e8520323e344f48937011602347608925072e4072760c9c90116023404c8dbd82c636f2742cfd51292222418f89db0e7a3a147608091011e1adc357861d0c5a44343a88a168f4b1d643d24ec1812202342b085650b9e27a2742cfd5129224dc4448e85019a02fc2ad89c913b6032c0648091011600a400a808f029a3e0c3598a0908960f2c51486ad08420ea438590251c020a7c8224e8586be3f544a489f91d0a288c18b8e898d661c5a742c9c913b602440148015011e14a40a68a090896108483a4db5824e15fa6d8c61f0e7644324a6c08b011a27f44de89a30b6a333c74484851d0925261af894d0ba631f44f6894898fb024404685cc93fb27f46da84c51b6127f626384c91dd525361af8889129a27b63aa8768929b0d7c79f80cd019603241e5860312992786065802704be25463ab8768929b023c0468f3120d60dac0a38ec0929325244f085dd13d925262ea85e513f9249e0a38ed4921f14a48cc488986be0244046892712a222244a68f8d1292243c2e985cc921f1cf44638873011602342b18f1903ca15fc09381af121e0634714488981160234444890f072e31f480ec13903693c668c5860c98fb22244878397011602344a4873d036a049c4a2c79f11e522260b189510b660334064808d0bfa48cc2ea888918fa231a493c35f1e323e8c4878163128a249a78cc35f019a032c0648091011e02344a68dcb0b9a173c1e587311e320fc43b686ae928b022c0468dbd0132251480cc6b7191139f6048808f029a022c01480150d6e39f27c1c6b31f05403e210863ca013204c439857c9fdb21cc4094fe58d761dba7f1c6af0d621acc37a4fd58e723cde8bc88d521ed22e639c88b89c6b1af471a4e7d89de13b42a1844892cb1c0c36387868623259479b836b1cf90b161ca808b011e0c441624fcd811602340da4fa3872e022c0468fa29f8b224490d4fbd8e720ea41e24fb99c0e0a847e94dbf9b4636e41a98dbe9cfb022c0468e7d1e6d3ece150829d1bd937666ec829f1f7938d6048808b0a9213b26e5c091011a17bc2e64965811e25946e5818f032238d26e5c9650116023c6c6818d1b953e8e0ff81b289a71ce446388eb10e6134a7d0c5650afd3e36048808d1f193e7e3a991749f3b1d4c0a3812b0b3245942bf4f95811602340d94f8d8ada173a73ecf8d06a6384c73e81931b453dd61cc8f749f1b022c0468f0d1c4a064c6dc4f0f907a1e8438042c58d7e0b12460c8c11079389e20a899f907a228c31e49658116023c0468dbb1e1e064c713493f933e25941d1893e933f0e841d4899e88b713f422d4f838122023c8fd4f75847a0b1a79bc08b011a38ae7158e3b9e6e38ec0c88dce9ecf207c40b4f13a2ce23e2715ce2b1e253d8e88785ba9e233d8c1ac4e29811602347888dbd032638a27b1c22311bd3d3613783f69e8715742764f418e8e0c7c1d091849e7f0094064814a9e7b1e8c2bf4f3b8f3e15f279cc7390ec138ae71581931b7d3cde0c6818f1b2525c62ec89709e6b015405745978e3a1c8c2cb4225844a089c39b4f2f910622543064f29810e0b3490d4f2593260e740564f1f8c06030c2ad4f198c2a180a780c1050ab51e3e03282110f1d3b7604484ff11353b4616d81cd0f853afe02880f7055e02ba759c7490eed3aa60808e9983a6036a745c4dd0edd3a1e2e5911a9d0704040ea80da9cef146423842ad85c20ab4734c21d053139761f683e3208d395e026807e97c71a343448be29ca31a0c343867f17b9393e883875e9c97376c06d808d070d26fe72589a1083e26fa725c421083626aa723c4c7098a3652720c73911ce43ca718c2f9222d382e3818e098f42236a701ccc721e537be8c385ba8e431ac435b84c086bb040c07a8d9a86ab0d54390835c9bd319b412f41678386043c0b34ddb811e0bac06d4dd58d6e1aaa6e2c121031135e605786c30895351e3c987aa942b016c0184a0f84260a849174a018a0a195423049f38dfa0c0208dc1d70236052a4eac5111a8d270e0ec837f05d60f024d8c37f0ff90ae615c893181ee02ba490d0f90ee9))))) (q (q (q (ReplayFast.packedGroup 6 0x32ce33c8e7b1f2242fc0348d7c93a335cc2648cb2937726fc4dd841d13a142fe23a80690046004c23e84791dd6358a7c8ce7b0cf211d403780690046004c6b58f9109063bac6af4f978b2e19827c8ce7b00d201bc6b74e7b9d3e39ec23d8487090a01bc7c8861321a53e46037806b219e3bcc30a8f969cf719e473d8e9e9f1f12248604eed8046004c22486c108893bae2c58449088a1b048fe4e7b88ea008c00f80131cf6162c2248445027a1b0488f4e7b80de01ac73d847f217e3b9c30a912a9cf739ec8618eeb0c2a05547c74e7b8c26186477681551f21204e6a684791a8519e603780691026331433c8e6b1cdb12247374cc991aa21b42c146799026485c0378e6d08ea034c06780c11cde184c3c889f70aba1a1c33c89f09027485c23a80d30182204c23f84811cf239ec309855d2332450c4f891550edd204e0348ccb08ea442c0348812842f086410b87989027184c4098cc8a42f181c74f521388f2358a8fec01f0026447c09e51eb924607bc4cc4847810a211a8c1c8510fe5459e8e1876ea2ab45548e18e44a287034c067867999da180a33ac6790e5619d27b8c0cf0182082a78bcecd02aa3dc26e9c48708f642026e1cdc31e2e06446e94dc3832606346e1512b82aa3e2a88dc06f00d644f474b51198e821dd2885c7910b5d41fe10890ec9d3f1e448854e958046004c35e86bb088d33b63ac912a99770e8c88a4cb991ce1d92650c391078d224e1fe84a89113222465d8c9b031e32e2444c8891942064467648898326063464f487d80de01a46a2847d1a99204e0378069199a11f46624791a3fa1e440a388130b462502409c791028e204c0a981551126147c03780690b52128c20a894f128e158c8c185808f23204c8fe80cf20fe030410588930a3e01bc0348e950f22450c0ab85a30946446c20a87530ac622242c0479181d6034c067806f00da01ac74d8e9d1d2e3a3c30184f70cb21e4422c887d25311166007800508b13a56449881301d647f4067907f0182082c069806f00da01ac8b38e9b1d3a3a5c747860309ee19643c8825510fb0b7416d8e9f0f063a52409d1fd019e41fc060820b1126147c037806b00d2484c6738cd123d6450c2d184a3223610542b1916700d601a4674806f19c201b466a8659019e034c673860318de1d4c88c85990cee19e443e861d0f06204c1a78cdca427051c067907f0182082c03492131a0e47ac90ac3630ed1484e83f9166a3fb033c83f80c10416224c8fe91f72402051c8b3520180de01ac0348ce908fa33828fec06f00d6122423f8ef723f705547cd51f780de01a4684847d1a0145d61c891748c8f1aec32351f18c3e18f28efc06b00d2477a8dfc74b23c91486290809ca0ff224c28f806f00d247dc2d184a3082a0d943b4873f0eae47ac83f91bf23e244664aa89d30ac6051c88c51f7a3ee0d9444980690ed247ac83f91f988fe11f46bf51f79282051c035919506ca3b548f5c0d3019e47aa8f8c659212147ae3aa86029127034c06791650c06224a8efce3923be3304035806923c3054466d51df80d638e40348cfea3b7007c009839b027938e671c815502ae386271cce3902a63a4a7ccd11f123d3c0e67281511991249e0a98ed29127033c0608f03234a224c7818f9900d2249c6bd8fa9a3321dba7ccd1c3124e0cfc49049279f320d944934f9980de05547d48f990902051c4a04f03912601ac84691990ede470c7818ed5239305547bc51c3819e030410583970409466606980c10aba1af42ab4f0380d2352a493c06f00d63c1c77a8e9b0902450a490c06b00d2339c4908d0691270d8c449492182a2332a449c893019e45940698603237e01bc036806912a2249c49091870e1609f2493c0cf01a6180c03589269127033c8b280d30c0601ac8cc889312a2249e49389549127459406780d30c0646642d18069018201bc035801f0026224c6738f071dea3c0c24d855b1dda00ec1b2820b1d36039c0ab845b1c423bf409e84d9223d224e3b39165019e034c3019199028e224a8dfc0cf018201b403580691a4a3adc0aa8ff11eba46961b0820aa333034c068806f00da194437a91872026401c32a9014a30f461c869865721a9461e32c865f21cd2486037806d21c6433c32c9010912701bc036894f12c625543a586790c161b1c4908892a0ff01bc83f5185907223f28bac1790361459e4a781f3127945961b189eca2bf08ac17a8278a2ab01bc036806b02aa055c70a8e1b0cb2388a8a1c9a903e6261270fc15502ae387a7d2cf8f090e3e9289ec1531c7d44ee0a391319d1e3a7432c8e96a25701bc03686e10cf13e5e0aa8f96a23f0e6c3b7511b939e07cc4c451198b3245942be5111828e25527b9c06f00d601a47678d4502aa3dca887c06f00da441e3128676a1db0b3c47650df8f224a62437c86f07a5437610890db85ba4a62456c52f115a2192866c04901e601fa857c51908d942ae31686b0a153035c063820aa1431bac84cc62d0ce1421e20184c08b87170c0c4506789561b444488854a0af0e443b750558b6a05b2822c1cd05be496281ec0630396486a208c4110e6d095e16a8256a06b01642c5844aa067047c0a55031905e1b427e2cfc50da140be6638764a057217c30d502782c20dc2812c8d5113e18f24f0c09913c140763ac87849d831d0c3af4e85883a1a3431e4e298eda) (ReplayFast.packedGroup 6 0x1d048cd87748e530f2c1e4838b070d164e02384830c761092270c5130b8a1802255c6b70c6612d435444518436097a1f3c29105810dee16880f10dfe449a111c055015507d6042810f038646c20d5c7430c3e40943af41a58cbe436a085c06b00d21d9c0858475034a06ac6688d731f1506ae23a848100d6249c6b98e9c834b06ac0d2806b0ece042c23a81f508fe12047d48f0483eb11443b3806b00d207d464e819303ca06ac0d2812708ea06dc4158fa919c907d6034876700d6042c7c5806900d611d46578ee683571d9c085806b00d206ac23d8e7a835706948e1806b00d21d9c085845108ea034c06081f519a2337c1118ce50aae32bc26184d7193a338c01e84fd07fa06ac3d9883b0955088e3b3920083eb01ac23f848103ea3c1210cc1931ce507d6240806b08ea35cc0fa41a58ece042c2288cb7034a120430c806b03eb055c74e41a5996e184c30c806b00d21d9c085845108ea33446738e1b09c21dbc0d2837b03ea32720d2c50300d601a40608013195e3c940d28cdf0986136c66783fb19c604340c685b5095246bc0b441f580d601a43b38cb7021613843b786190c26339c70d8cd10c0e1144070819319d20e64034876700d601b466a810b0cb2140c43e80d1018207d4669821120fe23b466c82dd07ce0c6c3858cea83eb01a43b3806b00da335408586590a0631bc43e805f04da336416790ed0b26163c3e288e90642086439487e9044607d41e7835889c311d42708eea996f01ac0348767196e3e2e9008ce49aff1edc3f78230996f042c3b3892780d611fc2408f048ecf042c65b847b08fe12043b390c5021611d46bf8cb70216120423d87670c26249a0cfc19f015932de0858475196e35fe8a185ae996f1d9c0858069196e184c2ca8d6508f235fa776c5650af91d9e7c7887d02161144895815308ea1d9c8aa80691dda138468285af0c2a16546bd4eed88ea054c3b3876f22aa049c06780c10b5e3e2c0348d050c26165449047678046004c2248eed1f32443c3b385ac9f3301b403491671f3219646918d7319f53e664e9812b1f31459e0348d7d1ae634228aac5a1228716543c8512b82a2114288dc77521f645da7c7c45102a23e3a885c7f325313e3e085847f10fa3e3c8858f7186be3dc2885c47f23ed1376011801309ba411635a84469f1f01a48fb86150b2a47e27c5c3e9223e080a308d18b0c21175e30985d69def1b6433a4e9f8b8a060a662c37705610dee0428083010e03440678069003e00846628c9f194e0dec14c839d030133160428089018201a400981a51e4a136c67b49278b2a431a43ec451024e477c034810b08ea01ac43e8cdb08fe35cc493487d80d211440a9812723be11d46b9887d1a9132be27080c10026138c792876e821711d4228810b195e35cc6624e738546026a662c15300de01ac6624e5d85f20f626b9cf8f0c32459a6b8cf8b090a121c8684caf88a232bc093911b0215331677984891ded32ce037806b1ded20ae415891a86f3034406783790781069606780c1003e004c0d28cb3015532be085815708a120ae3048e9e8357064c0d54813810e08543c941ab81c20272085c06900de33146b58d7308a201ac670810b1a8a11d40118013028e05440a28d010c2a35b427c81ab0ede20ac36286c3088e204a415c4f900da01bc0348d1f01a20304657882b059e0b6c16e8d391cba39cc6b8482ba21601b403780691a3e034402f80210f8a1f0c8dc882b23ea43d4698829906ce1a7c34d8d691ae241548228cf506fe354a885c06f00d2021c0448d310d3e35a2657c0d1018201bc034801301ca03c46578d39015e1af41f6831a835701b403780691a3e034406780c100be00841f4820303560e441ce8caf0532020c072925b1a6133166b9806900de01ac67084510c323312861c7310b1935ce034806f08a23514034806f00d6338423a80cf018216bc0a891a51a0133160a88d00902701bc0348cb71026357a65bd0bd1ace11dc6be48139ad6120c6b744519ae632dc037806908a219e64098d4488a335cc65b806f00d219e46af8cc51ade01a403784831ad611d422886b301a6030435b8558a17b11f490949bb88ea26ea33cc679196e35cc2ca8eeb80d601a4773ccdf1cf711e46744d739dce121c6b990c31cf618647754e7ba17a3b9c2438d7300de39ec8b38f9a9cf73b9c2438d731cf5430e7738487090a35cc03790d0a17b3b9c24384851ae611d4037806b1dee43448fd8f8f8c324662773cd73196e01bc7738f8b9f1e42f2773c06f196e35cc0358ee708ea430c8cc815522ce3e2a861c06f196e35cc0358ee70c3244aa736c8db0ec939ae0aa8eee9ae7120423d8679196e01ac2ca8eee996f11d46b98cb69c3701ac03481c10396334265bc0691c3619e40358595196e12047114e1b80de01a470d90c31cd639b466250c388ea35ca860c6c9074a3aca70dc475218635cc03780690c3201ac66290c11c35430e23a8d7309c201bc0358e1b00d233143b791c32183055471f50bf842a23b27c8c2d523a93bae0378f9b1cf701ac03781551ded138606980c109c23a542ac4cb3871e060233cce9f0cf211d403780690046004c73d8cb30c2635b46bf84791dd635926b9c58b218132ce33c8e7b1f2242fc23a8cb308ee35ca860d0c123f935ce0348d731ace43062c58eec9ae701a46b3858b23f9)) (q (ReplayFast.packedGroup 6 0x4e2e20f8baca6230ef49888380a7131cec78c46318ade4c2a317c62f0c614abe35e8431255d4e1e0bc83828fcf17943f35167885a16328a9c74b028e459c8a98598a70b1c9c2dd47e791aa234c44190f90fce16ea736ce6d0c7d4e0e2e98f18a703051c749537f885216ba9bec237048200c29bdc3c905e60bbc33a53798d7a13c29bbc35f068d3cf638e863e9cdb228c73647659e7a1d929bac3190aa21c5279bc73b1e6d4dce0f9917ca35f1d4c0a391af0b754dc63a585670bca37bc3bc536f90da23ca9b6c73b1c614dae8cd935b0bf923c64788778a1d717540f98f2f9e5e43aa9b4c1f326cf14a4308517b85f245ea9b2d179106639729b1c73b22f14d868668278918b051c2ce4707918a1c1a9afc391064e04e4268535d906e0f428bdc1f322f54d6e8b7851b23354d6618d8278a35f46bc2cc45478a2617f229cc5390a8d323e0378c8ea60b1a0447d460d8baa1832919c5670baa4c1491953578e2e09bc25153559bc611ca9a9c4211dda497432252e18d76191c324849b25c14d4699085cea69f1cb43b4534d8ba6166287ed0fd22ed20de3d08836a697035c2ab53498e8e049c3b153478486192a9a2c73923f5230617c88c0a68707cc78c534186ca16f299fc5d3073e466a99ed32d00aa06d28b1c5670baa458a99dc72f0ed120061c3880107054ce617c8702a66f15842e7533585c20e02999c0c70c054cc6093932ca65f1aec327532d836206d407a80ae888b00640178444a657013c13c4245848a193a994c7470e862c0a876c65f21d93d0e0458091017e03347a15327811a007498c532588d619d2991c7471e714c862898602a63f0fc413683f2a63b0e4498983832637074c0d8531987060e14047832ca62f023404783849f2b02fc064820b1f290cb6196832f00614c561db83f0a62706c40da80f504154c461768786a61f0edc3c4524191ca2204920530d8bca4462985c6770ce64c2628c846aa483159c92053078c4a192a8bdd17b07b13d2617c81eb1e914c16442887b22c546be43d8884a04b0e2c8d79024a60706740c153018d1a3ce297fc1471b492c365868b91074a311a97ec05101ee02aa97dc4f12406128a11cc62b0472192297cc7c10ce94bde2b6805b00ae16323f3d11502c21f9a97ac3c907014bce21087d2a5e3224442446398c724432977c4211e754bb62b28f3a8f3f10843cf52eb8e5e1ccc33852e98b2a3672812c3b720494b9e4578848a56f4adc452444d8e7a1132972c5dd0ee94b8e0be83bf161e172a970c26d0e2d483e30f8743241d4b7e18c8716a5bb0c5c1f75237a46e1c5a79dc73d1e754b6e2a4861aa5170c6494552d78a8a1c3a96ac7550f094b4e39d867f0ec14b4602980b2a24f0e4489352cf881e1042964c54d0e1d4b1e3638674a58b145406d52c38ac215fa154c09905514afe36382f50e214af61d2917ca5770bd41604ec18cfe3b02056c0f901594ade4398582a433142490c52b58aea05fc2e547f78fee0652959c22b228d4ac6210844ca55331941d28b1ea54f10848ae52a58bba3c628eed1dd11f940968128788a31f17948c752a38e9617948f2529f83da290a94ac0d707914a4e0f59272862710fc189528f83de4a061d08e02a4ff042c4da498582162612939c3a51c05289651285dd13e949be01581888a8f151c06d5269a46a45da933c74d074a1dda932c1710365498e2a4870ea4bb21cc452525b8eb219ea92cc6831d8149361cf90fea2d743ac8b588f2a35f0edc8d7524b8d121c0a922c5430c3549062f285b883371fdc0cd523f8c3e19f44cf479f8f3e160291dc7490d921dd2917c25f04f948ae12f827aa4531d5c3385227a2721cda3e9c5650fa645ac2be456b81e215aa912c12b0ec5486628a8712a42f107c8ae49458e7a2512909c5490e2d22ce18f88b2a403150c27851fd8a8e10d42784eb38d923aca8fdd17911aa48728fbca570d1229528eac8d50ebd470e0858912a367042c4d251af8d4a1e2a8d2c4950ce9466e3aa8788a26b07bc5d34209839e0822456c0eb1159419e2809066972b09045ca41c5838a46ca089c11322693ece33f81aa843303b410c4dd99f6637624f9c0f113e53b460328ed09e3f143478f42898a0a0a2217ec1db05f9337e3a28cde996f147c65b43e78d720f9a409c065102542f624090bca0ab071c82a4be38cfe2f8a643c0e5190d3aa61728ea89f3b158c7ce51998d7a4992143c2d7050d233e07688cea32b13f446648cb85b2232a1e2c739078913860ed84e09d3f076c74f518b8cfa23ea6f4c2f11bd1459e1d29188a2ab078491248d786be235a792c3271e49170e0ed85c2998b0bac66242b783b60ada3ecc2e90fb10aa688282a8a287197c672512b82f21732893c1790b961cd41c350df8a2e150286dc5290c1541fe34f8386a04b1cbc1c04fd98f4643da7d4c7451e713e660ff861a9f1f05e44154f8b8eae4652792c38d07013bae07a924c9dcf1ccc33b4e7b8c4e1ad432447218e421aaa704c7071c121d92739c0e919c93946193838d0705386e07c80b09ae70a747ec4ce588b2437a12bc21504ad337e2b1859a99a71a2c342868f18b932de23f8d70995f30942108c0698df19f4345868917c9249e5ef8e5117b521f632289490e05170e09185c29077084416d825086db03cc1b6482b8ada172a3f4c1db034118c631880308ecf) (q (ReplayFast.packedGroup 6 0x1b4034827a93d703a403b49df9faa2662490c06b1242277c72181551c41277e0a981571d351ffe397872d02f21f841c887fe935302f44cc87910eaa17744ce49678fc2259a4c6c5cb063e409a4b9ced52392352a4a7c17907220e0a4a1c06d00de4b1a48dc95b0a52250a2f3c5e7143d0d6e464881706b5241623d90c48f1f02f42ee89ea8c8f17744dc464188ba117c8d845e78a52271a2cec06f00da01ac7728eaf0cbe3b6a2b4c14712bd0f160368069062e09f21a7c5dd12c502f6a1a80bc8223054c0a88d08817b253c036806f022227c433a86c7286616ac4fb874522ee234c43b90f902163dc406980cf018201ac0348013017a0f143ac8ecf19b609f44fd860324ce458487e91190752179c4c689df05b625cc67283091f1e037c07380ab040a3732088d43313ee1d148bb88d310ee23544368111021626a47b8806f00d619fc34186570cb227bc4fa8ef90b36167432385610ace174c350834e878b50cc4fb874522ee234c87c806f00da19d436380bd0eb227ec933835f13190d3e2e489de822350cc4fb87450ebe237c41c88dd0f9a234c43b8f7100d601a42d5894f1f7a27c41268cb30cbe1174a1c81110e4e0d3c18f83230b320f144b985d313f64c3c4c68ce902162414035805f0ad2351c01b815b03d6246c09c8e228ad303a407383d682233ef44f88cb308ba3dc432e894f049a50cc2d589f70e8a1d7c46e87cd11aa227c08589a90e7201ac46485610ad250f43c7811101ce056c093858d09363c12088c10b120a01ac02f81111a8e00ec32089ef04863aaa3c7c10b13522414037806900be147ca1d81111a8e00ec32089ef086e128a088c0390f1e0442a1ec06b00d233a2a1dc0eb01de057aa1ccfbd13e232cc7b8865f0cba253ca1989f70e8a1d7c46a873900d61d6c785877f0efa3b8c783834f0b1e23227dec94f286627dc3a2875f11a621dc87c80d3019e01bc03686750d8e02f4396872f0eb227ec301926722c23ef41e2898d13be25cc1cf85c907161a941c040bd80da01bc05e54378a0617aa7b8c06b00d201b466a94330b563ab4a1b81571ee23a3aa1bc06d00d6033c0608e1506be04e44c6820b123607ac7474d479a8e01daa19c363286a01b403594331d5950d60a3894ea867253c0a3836300de01ac76b8ecf0cb225444f85431863e0e841ab49cf8e6e161c1a546478c8e105421b915d139d255e4ab88d49def01bc0368ef6a7ff01bc036867494771ae451d521f8422487c41d4219807a08624f9c2d313e50aee35993fe815302a415d53a987264ea2326c6c10c990f9e1c783e69c031adc70053ed871a4fb21d5c1bf075550be0958a1aa2b701648ad813ca85b07ac8b9542b809601fa124c399049150a61cc876ea84f040c902542584561912a11c20128315086663875ea83f0be41ea52598e72239c92c51738aca04ac2bf9173231950761f7941b85ce3a0aa0cc3bb0772036a714c3b90f0e0b9c71454178bde186a98ac38b262950562ec9188a8271aac3ec867aa823022c04884eea81f023404885cea81b12dc2e7540b860e1b8c38a54098e5a1cbc09253278722032406583c9264d03ce07980ae8b7b0e5c0ff85bc8883055c0a88cd8848b1aec2208244a80f032430154058cd61cdaa01c39703fe06da98ec32d26394f4622093d0a7fb15b42b88188a63b4c7401851e1839e062256ccad917514086018817526313f261cd81b7036604bc9fe4cff9f9237f41509020998338e467f91e11981500614e83d0a7ff1b6435553fd811a00c29fdc7d925f149be35d86489f6f49bc14c4de79bb2405c6f382a31f6d4fe60c481b2a7d302449f453f783c20e0a53fc3a5074629fa9dfc177277d4fd630185cca7e70b8417386aaa7e30b8414c534b81864d2a9f7d03b1be60a8c7e14c878082321a9f6c327068d4fae0ec8188a7d3100c01852198806486426053e781b20a62207c40f098130d62f285dd18694ec639a873327614f963bc918927994e6e061939a95b32dac1d08b2a87a70e8c1e94ad795ae176456c53d382e6172a98ec13102ea4c72788c7411e2216fa9e4d3c927a54f8e1d18ac2a7c310049ed50d3a1a647e48714d4588fa12246a253df8d5e1b7c14c53dd825e00c29edc329065600c29e8c39b085e4f42800c05520014f662868556a7af33a42ca8d6ea1fb1d0487e511b8e82446a9eac2f104bd4f4609c93d0a78b4f1498953d3966e0ea457053d188760d2c1948030a79f04e41a649eb93f617544f553cd8e922c929e5cd411caa055c7b74b318eb61cda56acb3107522b529e4c3a507462b3a9e3c11702321cda9e2c1d503614f0e1d4906aa7830e8c75953bf8aea172a763c3b31d8d47ee39d91faa77b159c7b153bb82f2173a9dcc1f9033a20029dbc2e104e94ed606280c307914ece03f8274a763104c19653af880211ba9d6c27d1cae09da9d5c68118cd45862f29160a7530d7c2de4f3d91d63ce44508f3ca74f4df41a253a58e7631c28b0c56722c14e8e20a8fb2a71f10849c753a189ca186a8d7cabf175238c46364db58ac61d4c0a391af0b32058443c81b110da36d29cfc36107e146168c28776a73b0e948ee92669bdf1d2c2f285671bde1dd29cdc0c70c094e661d287a78f4e3aca9cbc3a51c614e563d39266a727174c30d539187220efc0b88382a71f107c5db538b88424e2a9c6c5f30f15) (ReplayFast.packedGroup 6 0x94087828682d7009406480cb004e097c0b58287829633520b5c0cb004e097c0488d2107fa13f40458ca5011a33bc0478d1700ce0334064810f0386165469287831a360dac0b585fd0b6605b43ed8857095d05ae30986151a4633ec072818f0389059e06680cb0122023c7f1400d801a025663d80cb01921b2c1e5403d8b161122006cc7b099e019c048808b0102023c04688271e7e34e40b3852d007a333c64e8cd719ce338c2da850307fa12bc16b85b506d621544298857248646e43e4905502d60254006828682cf3cfc69c80cd0192524c7c68167108e180c04780911a66022c6538029002a16942248613108a34ba423d4931f1a02440458029002a02341b58c9f19ee342c2d284490c2633cc422c4eb217a268a0b3d493019a03243018f8d012200a400a808f011a169422485cf0c261cd485e838912d900f64a88f3f1a721944045808f011a165465a8cf91a6a0dac16b803d108a47648da8a0f02ce344c0c88341199500f60488d7507fa13f40468cf9011632d403380cd019202fc014801508c211d423c847d1aca35ec2238449098616842c5855d199634ac01e820b108e341a69ccd3919ba16546ac4d39812235540458cab0052005468585a50b42112430990bd1aa213ac4d1c4c91345342e0669406904f209c63d8d0b145134ae1c2948a9a1725841af899b074a258479f814719b9209e63d8a2912c2209c1ca899a904f0e946a04395870a0e541884385811e02341c24395872a209a1c2c38b0709204e16a8215007e204a365c08f011a0e343654cf5994e342c1518d2a98f71d643169472899f461490a808d19ea023c69880cb017e35a4a47875921321e0c3708d532632288c1b5876d12fe31ec267899b063624dc17c8d38a91f35a4a47940f292703340648604a91f032c064808f011a1cb439a9099291e1e0c394548f811a33d40478d311aa60e24a474d69811a33d40488d68a633023467a808f1a62007401480151aa64c64a47c36b12fd48563ab9214a30b4614a47890b86c6242aa47ca090d0219f44db8a2329223e0ca475491805200542a68e3528de128aa47ca29019a03244fc86030bba35b26b4c5cd1ad227a28c2c0c9004a052c670814712b1430e21e90c30c9934262e78d090b910b061cc823d05811c063458700906b0e8c8c283d286b31d2c0a383a507a20d6441a5145a28a462aa46c0fb1cad522e1628310a913171489b548789b603e428485588a6f210c41f44e389c614daa42c25f04e9267e30f899ea90708747b85481805211caa10c747284151fe1d08b568dcf1b9c388547d983a19fc61151a181e24682a3dc74d075243fa2afc6b30db61c3c2af8710a83b3fcc76b835320d94d6e1af92dca2df0edc9ad919b22de0e2ca0e9314a5770e8487783d105024aea3b0c73b0ec151e69e38030a8ef1ba431687590ce551d639d9144a3ab0edc1f747e98b9e1fa42e4497992f24752a39c6e90ce1416600c9058a18b149c862547180a202caa0dc51b28354fde25b912aa597076c9fb46c3a596139c3618f34a8df112c2cf8446a8db0184a364d0581d203b40788d04a8db018c0338ce0a8d71db40d954698d1229aa2afd2d51cea45ba079c7450baa157a024c04901e5519e02989929d3f1ae4148838507021ccc0908e9f0d5d0aee31682baa8cb1b043274db9822a04642e541938db20eb20c6c193031a36e2a31d0650cb23f9aa30c2db04a9517e167945d8cb21e528e8d1d11f212cd65d28b3507522b728a1c5052285516e06f80769e2b142c2384831a1de0e844184dd1883a18f21acc81910f60d64393859a9b8337040c8818d1ba137066e081931e2938be7178d969c4b38946c54e2f9c7e063c7174e259c4a063c71954598052111aa2bc3970365515611282989cf307641bf80429ad335b42da8d689cdf39e423f8e6ea8a7144c8435451844a1ff2711c1551c45123e24784cca89f0ff427e8460a89b030c06b8558a8970604a24c0172881411601680170d6e4112a23c31f06e134260ed8180997f077c8e544419a12110465f544583ca33026ddc087010a36ea8d0c2d32341178e6c78d890bc63632a21c14715f151060168446a87f089c356543b82a23642899c04f22653fde7fb86591f9618ec84b5439873a299635c876e948b29940f98a449fef3ec431d8ff6a6274c4c0e881b0a86b03ec1055433a3961f5c061801700fd4f66288840908e5442e32b90dd0ff222c434947958f2a1184005800f11d929a65348b9903da2922534c1f303d629a24fdc6b513f5204e409910aa68317bc2e54fd99fb24572298c4f50a6119261b1824326760d143b692970c91125e33a849704f9495e1938736a3930e341a54cc9999243ca312c2430c4a0d143b686489e7b1a2439d8f3c929b144c26049498d9223ec44e889f073e22f44a647018a4e107438089490c7944661b2831726824b7413f81d301f60812813c55d096213ba7dec4bf0b912276759889d23153dc602d93e89aef136c6bb4f13912a23dc30586f90ee9255e4ab85be9df3197c32b90809ce70b3c7394ee58e9a3c4c8c44eab8d6e415a1f5c3eb04053a6e0e781809c87018492b4e21898a164a70bc08f05d2036a113c299044e1aa21efc3df0edd373625080ff0c264f62684c15702aa385a659c6e927fd27ee31386aa93ef1b6c38849f58db61aaa4f8c22b13df)))) (q (q (ReplayFast.packedGroup 6 0x13dc27d84f91b2e36846ce8c9f1b0e05546c181df13e5245600080091229327e0ea851700de367c00686ed193e036a651c08909ea49c264fcd9f01f6326c3368d8b0ca2075464f8d9313e6360c86f83531b2a51848d583b0993f145c64ec783150131ce27a8b8f8f8236624f9c14b2066047433145df8296360a144c7710c0507a65c789f30caa11f416984f703d211844248891051107a600586fd05a603c423e84f700ce31cc144882f109e1f24430853503d2177c78c4b8f85a6202c4278288966b363c16980f108fe450c6c58b3516b3098c6c84b359b1e367c32a847f0dfa03c46c4803900ee1ebc4578fd50d292b6e28286a11b412b660dc91ca873b046c6c2437786ee0e743fe4acd86321c5c07f827e95971afc18682c095132a245458a911f662b62548cb3516ca0e845934a8b96422e841d08b6095134f245148fb314ff29fc56d83a9166529fe1d283a3159528a659a83a507462b32511ca8b14fe2a241d08a90943b114413f4a11a7922b624cac38f1329283e50782a1053a36b2507cda7053e3a92504cf171a85280e7238e6693f327e473884c91b3527e626584c51b3127966578c5c8a63131429849c585ba49c24d1c17d1ca126568a881d9070125ee20e8dbc8d9f159436785b88b6f18042db80da87d3184c08183e903aa082a4b6c121030125a607f942a92b30e949f1493b96122d641d08b8e92671acc9f986df0e2124be07e804f00fd24b623f84771acd24666bd8481219d157e3598f830db6157c96a870f0ba6184c3c8490b862e09fa429c13910a522d639c911690ab20e49164395872a09f2429c39b1f991b0639c8f18827f1b0409f48478aca04ac2bf4845a1e645a487748358116023c7ba413f887a5042006cfd50019037e3599278812b032c06483cb0129003606f800d027e20d44f4401d9f1a00740458029004a00540138fc9027920d67c685aa902700740458029002a009c7e443118d960c4209fc00d027e249406f86cb125e0e6c7ca413f8b66003406f89f9019a032405f808d031607b41028813145218042ec8f1b02c604fa413c6bd25ad204e00689191f062824511867d142e1ba40fa45b7819a0324048808d27e9003600680cd005248542394395847a0c6a1c4c4210899037e00680cd0052037c2d2846a850b1ae440140df850a258448c81f514121b1c374873b1452037c4b0874d249a0252142c00d019a520206fd3951335003606f86cb01960324013825f01020f04006897f12d225ec1b189ed13060e54a31400d81020034485899a81031b2c497400d81be032c013825f0d963cfc00680c9011a0f341e082851216258418f83a1071216dc40980810cb2051c76d4813801a01c406480bf011602341218341141219f43408a23136e524410581af1c7624922dbc9610ea2032c06486cb079a0f0406f802704be3cfc00680710122023413d92cd0486282439d861f0b6e27a499b910c850b037c4858a1681bf485406f42838e764a8a0fac091011e42aa06fc00d0d96022c04780df073208f435c82c681bf3cfc4b0897f00c2032c05f80910116023c0468311126e0a1c4cd83a11026288c18d82f91e56405c8238ded20923b14142828309fa0ff406f803503e9204e04782ba8daf3dbc0aa8eca8c97054c72a44cf828e3b2a1cac3a3074a24ea1c4cf330cb23c82109c4811ae10206030809101160204047808d1fc23c846ef8ffb1d5e3fe47d8821301be00d4087848107fa351a16bc1911b91003648c800c858b1ccc32542bf9b8638ba0e2ccf5038a328c14e8ca8838b0a7c1508d0c82d709ac33b409586be0e52006c0cb004e00344858a0912c2025450b825f0cfa288c15f82c51a56266c0b5808b011e518c13881c4858b288c06580c90d960f041628286857f242c5048095142e19f451180cb004e097c0648961062e09cc4cd816b28c61b2c1e0416b874204fe365897e812b0324012814b12162584048808b011e0234328809502d60bd4137826904e6038496683950712266c4bf83a1106241947658df31fce3f0c1fe813f102505ae4858a09012a05ac511808b011e24b44b0808b011e24dc365897f0622266c1d082f9202e40ec1388dd8850f032c0648311078105ae0478961011634ac3d2899b14520e940b5826904ca071615f8de7126d05ae39d86750d8e4e52070c72f1dcd025e6c4863b1b29003600684cf02d6025c32c8a1d01c219644ac874d14061cec048808f011a1ab4358876d0e621ccca07838713ca25ec2f281bb87524792070ca1d12b21d34065802704be0334064809101160204047808d0d8e1bd40b380030e6613f43948d2b071226544bd83a5106a32ac6788d2d0376038416a90be812f032c013825f019a0324047808d1a2e33bc04b86f502ce1ccc3948d1b1a560e241b5896912760e944c140978196009c12f80911a4213f40458ca5011a33bc0478d1700ce032469486550d5a1ac435c86b70e6624cc4e28729050e026404b81c51a3505ae065802704be0244047877102d60b5c68b8d211a5213f41fe865505b21b5c50188b523fe474c508868b08c10b5e3b880c9012200940478659140625640a582d7028e335c6718ceb05aa13f41fe86d725e228020b5c16b0cb2280c32c895901920244012808f02960b5c0a38cd719c613f41fe91d108c10b5e3458f8314210a1e0468cef0192) (q (ReplayFast.packedGroup 6 0x6e406b82d9046211b44ea84011b32365404481de85b30b7c6c5823385b635546c942318ca203a46cb81b90922365401d8e4301121e5a0efc03b1c8503a616f8d8b01d2360c0ee8d9305b6025c6cd81d11b0e03bc1188c9b08fe13dc672865f1b42025c6cd80e91b0607446c380ef09ee075c6c2808503720b7c6c5806503ba364c16d889b10c2077c6ce86090462326c23f852f098634b437b87c5111e035c06a86510dea1dc42f585b30b6a3664721908700763652118c0e91b0650cc04b8d9b09ee03a46c181d71b0a02140dc82df1b1601940e88d8701de07746c982db0f86474c11940e9812e366c27b82df1b1601940dc80e91b0e03bc2ca8d9d03c2076c6c98d8505b60d4c04287c323a647d40aa8c9b046208ce23a849f1b3e4a846ca423185be362c0618e5705b103a60ea92e8812f025c6c780e919e2326a04bc0e91936128406b80c30466513416f8d8b059e367c0748c9b093a01fc72b809728ca006c0198d890422202c94c87f30fda08c414e8d8d0d6e13bc3528da1264a1bec62d480b8ca219646b4423381d2326c3488d8701da0b7c6c582cf1b3e01940dc80c30dee329c6c482330422127403f8097265e006c4d6883b101e202c8fa889b2532377c3288d69a23a365a41dcd8701da0b7c6c582cf119e0c046c981eb03b206bc528423381d2326c24e8d9f012e0b7c6c58d89042203a464d82cf1b3e030c6ca804708f2365c03f801b223a194494c87f30fda08ca16cc83b1b1103a66cf8d6901ce361c0e88d8303aa36742ca8d9701d2363c06b80c305b2368424a86190abb1c2c2ae4d699b7a0b7c6c581b91b5a365c32c84810f2a0b6c6b48d929b5b0b7c6c58dbd037236b46cc8089092a0b646d08d551b26379c6c19309005a1f5a6f3c2db06a623a43288e76938b0b744e24dbd9a7236742818d9709fe36f26efc0bb05be362c32c850304aa36740ef81e11b060d4c6c94da78d4a366269cc1df03aa34e23cbd3d91b310b7e0dc87971b0e1a440e781d503a6326c6c28d9d1b260b640428da11b22099c1318d9f1b1e362407482d10072379c24482de8f2f369c0dc815505b2039c6c18da11b2207740eb81df04c6099c6c98d851b3a367c6c48d8f05a2021401c87971bbe379e6cd8de71b2e12042818e429bcf19b424a8f149bbf018424484f906f51e5e0aa8d831b22098c6c4803903ae361404282671b1e07746c982d11b3e077c6ce82d91b42039c0dc80d70186181c3048d9b1bbe35cc4678d8d0dee1e6c3f8855d0ca2365c23a85030f2d377e03081b9101e202c8f98edd076201dc6cc8d9508ea135c9a54dd981da03a46e6cd870d22326a6b4c1dd03c24ba46c144cd8a82365a16fc4f91c850b666e18d9f0372035c06182d91b160b7432b82df1b0605546c381cf03aa074c6c28d9d1b2602143b9835304aa23a43fc80eb105e366c2ca86d50c32365c37b924e85bf0b740dc81d11b0e039c26689c485b3018403881b905be0b646aa8d831b26075c0e88d851b0e0214073889b1b22202c6b44dc38a0a13ec2808d971b3636f66cc8dad892a1f02266c4750902121c2448d971b2a13346cd42df85be074c6c381551b4f118464d42df88c2326c16f80851b0a073c6bdc1551b0d0b7e64d8d9305be06e40aa8d911b0e099c13181d51b1e367c6c48d9d01d21bec01c85070ee640f472188910902121c24486d51b2e36546cd86510bfd35d66c78d7184ce36426b4c2671b1e0f3c37d83009aab074c6aa42d981ae030c0678c9b05b20b7c6c68d931c3a35560ee8d399b0e33d60aa8d8299cf15046ca445380de003406d8ddb05960bbc1728d8d1b16363c10a8d3925321fe441784528bc30b7427985170a16144436a8d9d1b36366424480eb1946178429a48ef8cda22c628c84728d2736541fd8692909309a46738d8e8d230134230c26b1b21013602684611aaa365a230c8ef1b3a1efc6ca804d1b16367c00680fb00d2196423c83fb0a06118442491d3235221947c88d8d05da1a446c181d120f6509c28a8d9b1b3233c46c780f10dfe14c2348c8ef25d101363df8da11ae236546cf8d8b0cae01346c480971ad2437423a84830ff2366c45886190d221d742d7404d9b3e03ec0268e57227e12646cd8cf51b2d35c66cf86fb19e535a66c480972215359623a848708da10046ca4d558932453400d93089a73003432c86571b2e49ac6d0456b8dfa15aa69ac15519350f861f091549a6705542ef4d2f8b2a177a696c4f924a9322e0f087830d4a322a695cca71b11346e03480fd01b5345e27b84f509f213ec6cb8d991b3a368404893d92836327c6c74d13859e0b546c792771b19343628787830c26180a50ad1cf142923be03480fb0f7e075430a84171b2a50d41cb8d0d1a26365c6cd83fb09ee11dc6cf800d19ea146c06d82cb05da0bc46c688ef1b15344e6e684a11fb644ba686c499029e3e2c2d74d0b88fa367a683c46119f319646cf439d8396071c1ce8d8299ef03ac03b4cf58f7e36541fd8da103d21be46c7826f0d2533ce6c78cf184e63642677c0f10dfe14d2673c1e91b3d1a4e32a8d95012e11e450092e70d25338e3e08d96999f021c85f4ccb9b1a270c6c24cb581e20b7423f9142995f00346cf4cab8df6195c1678ca900124a6481887f899530b3c0328fc4938b195c48a89c4994f09c46c849f39b361944167891524e2) (ReplayFast.packedGroup 6 0x365a00bc5411b4217ac6c180b51b2e005c257c51b25d10f6e05a8d970bd616546c14017816a365c2f58d83009a05842a08da11b1e0dac25786671b160d4c6c98d9125d2009400f802d002e1e0c8aa83cb07b60cb42f08386895f363c1fe8d930a8236842f58d83016a365c02685951b3a0af46868e8887fb0dac6ec85411b4217ac6c181c3010a02d46cb8063023a007c012804d0bae48e490d87eb10a24ae42ca8d8d1b3a1f1406d86a51b320ff425785b3273617f43b88615075e0f3c6c345d7816a365c2f58d83003e009402689ac86d737642a08da10cce362c2f58d83038602d46cb811d0212013406c82f305da364c6c6835306d61f543f5816d0a0616cc6ce86f10c0915063338d8b0bd6360c0e180b51b2e047432f8505119a175c6c78dd9171e0d4c2a08d928baf233406c80b51b2e199c6c585eb1b06070c084804d05c20b946c68d9306d60d4c2ca88cb171e36743f980ef236a366c2eb816c919b23342f58d83028e2e3e05a8d970a0a17ac6c181c3023a02143338d8b0cbe23a2466c0b51b2e17ac6c1801f004a013406e80ef01b6366c28692e88ccf00ac33388cd1bb2363c4f5c2e304bd233633388cd0bd6360c0e18085016a365c08e89eb1b4236441358d9f1936195492949eb8cce00ac9ea48cd816a365c015850527aa3682333c6671b3d1fae05a8d970bd6360c04281c3021204742ca8d9d00c6486c95c9239236a3efc1b5910103160eac1e687eb1b0d199e0b080b51b2e17ac6c1801f004a013446682f10cce26b627984f711df1e5c06d46678bd602d40b088cd05e2199c32885eb1b06070c04280b51b2e04746c8826b24a6326a466d40925d619c43988124907f2454938454185ca0bac6c78d8d1bb2333a230c4611b1514c66c98ddb1b1911562f58d83003e00940268e75020a364c93683531b1502d62f58d83028e17ac6c18063023a00b405a84f30a2e144428585191b3a36646cd8da10396022407787c910d211542378475092236546cf86f90a61115605a85171b3a17ac6c184f30396142c6cd80ef023a14446cc808900c61f24434921b112214646d080c7002e1944233807f1936367c24486f90a6a177436a40b5805a02d4235428993d6001412840b588ea17ac6c1802d009a23bc6c98541016a02e40e581bd038636746c38d850242048c22a8d8b08e60a24331835d08a7114c6d04289907e363c08e802d009a11cc328866304aa36843fc86fd10d220bc29a86d50c0e0a2222ac2ef08a915064778d9308ea17ac6c1811d005a007c012849908e6326c32881550a8212546c38d951b36367c754803b01de345c46648ef88ea17ac6c1811d005a007c0e484730ca2126464d81550a8212546c38d951b36367c68b803b01de20fc466c8bb1b1e362c37f866d1c861c544ae48bb922a23a241fc5eb1b06018c08e802d11760b8c17282e11b16364c6c681c9010e20fc3e180ef1b36125423548bb8bd6360c00f8025009a08ca430c4891b3d1156012801f009a036c2f58d83005a072c0de81c31b3a361c6c2845502422182447cd711b15218616f8472907f47d464082568fab1f548fa821510770d4c128445388a6367a405cd990ca24f623e2c4f30a32146c28a8d971b3a36642da88cc8ccf007c012804d01ba03bc06d850f1b35182632b8d9e8bd701348e542df8cce19bc39b411d80560b2c16f85eb1b42097c3048d83023a047c1874609804a0b2c00f804d0bd6368401582df04be1bac06d86e90c12365c3e2804d0b2a367430186150c2635c408347c58d2209aca1d8d868f2f366c1ae80ff0ccb34d46c3460985be18242f58da08c1300b447745eb85be0b4c6ba459384be0c3e332940485bf362c16a8d8d05b6364c187837f0b260b746d0804d05be36742f0c783191615d430242df9b160b546c682dd1b421a946cc82db1b260c3c1bf8d8506ce164c00f82df1b3602ec08485b520aa1f6c42b84af095a0ff42668e46861f362c1678d8f009a0094165859305b6364c00f80db05aa363401587fd061e0f022c9cd8b05b6364c165804d0b260f2c16e8da10a2a366428c8d9707fa146c6ce801f05be366c16a8d8d05b6364c05d810906ce0dfc6c290550faa474c6858d068b270b743778da085bf0b746d0804d0a1e344a16cc7850e561aa20efc65705ba4a643fc8869105e17820ebc02b009a177c32881d704b6362a0ebc1d7004e008402681df010e02246c68d9905c21444119cd1b01b6326c118c1011af5077e16e84fb01de083c47641d7804e00840e581bd039236746c38d930a2e3aa20dcc6510cda22ec6cb40e9859e1a446c380ed0a3206f4032849901d2194423689d5029e0fe42008d991b3a365476e8e47107e164c6cf40e9859e03b410892990fe646a442080e91b3a13e481e8089171d03a628c87c121be11ac6cc8d9507f238846cf409785ce4812026c1b9009a025c6cd80e91b2e035c2428ce6809b025c6cd804d09f236740eb8d391935075e04b8d9b009a13d46cc80e91b2e12643e0404d809a06e664d80e91b2e035c061849908d6006c03f404d809a361c0dc80851b0a075c67a41b9812e366c07781df05be362c0dc823324e1013604b8d9b01de077c16f8d8b037201340e781d3193636146c9808505b649c2077c0eb01de37320efc65101d2365c0ef8c9b093203a46cb80d708e1077e32880e91b2e))) (q (ReplayFast.packedGroup 6 0x13dc67c8ce483af075c1748d8d05e236840078dd91b3e1bec5ac80111b11075e036804d03ae366c8e08d9903d2077c6cb41e983ae366c036804d0a1607a20efc1d71b3601b402681df1b3a14340f4ccaf01b5077e0eb8d9b00da367c00780e91936013400680db0a1e368432a82d3073a238a0ebc06d001e0bd40268d9f001a036c10f80e91936367c0078dd9002e01340ef8d970cda145c2888da11b3a366412d814b03ae0a6a0efc00f03d21bac6d041d78396360a007c00f1b1d05b623f8cf6801f003c6cf40ef9a66361a007c88f001e003402686570cb236846cb82e7191d003e0748c9b01de01ac036806f1b0608246c58d97090205b44aa83531b2636441368d89007201dc3d4800f03ae36820b6cd9101de05b4037806d0cea365c0358d8303af0f84974416d81d2326c0368d8b00de365c1048017009a364c16d845509ee34cc6c88d9b02da361a077c2cb1b4200340748c9b009a0ffc0778d8b0cea0b740ef927501b6363411982e5010e3e446c991f503ae17ac6c181c906a6370c45d41d781d2326c2438d9521be370c7688d9c81df0ffc1658da1001a03a464d804d24da03bc6cb82611b12082422d40ef89e60b8c0068017009a230c23484671b3603bc01981d7229103be0748c9b05c6003402688c31b36122437c80ef19ee1ebc3d888af10d21a5429a875d0c0e16ba1ffc3ff111d116e0748c9b0072005c026845b1b32144c6978d9c87ff0b2c6d080e91936013416e81df24ea36341198f91236e1ea41ff8d970a0a11521ffc0e9193635940748c9b00ee00ec1298d9483bf0b7400680e91936013406c84f307fe11546cb88c30a2e14446cd8d9d1b321be42448ca303be071c0e682151b0a364c6c6837f055a08446c44455890233921ffc0e904650b2e00680e91936013404b82e71b36036c07784f30a32145428d8d971b323674930808923a6116c01c8d8904c2362c37780e91936005c0268ed11b2634cc1e483e51b0d03a66798ca71b3e11546d0800d00d203a46cd80ff009a0ffc28580db1b1211846cf86fb059637643488d870cae084494c886723ea0a744078d8d119e0bac6c944559b3e003403480e91b3603fc02683ff0a16036c6ec82f50d22361c17682f31b260f3c65385e288170d4c2ef43ff81d2366c07f8d9f001a1a446c38069009a365c1ff840b1b42143c06d82f105da0bcc6c58d8d1b263e448fa880f1ae634aa205cd9701d2366c6cf86fb194e127434943ff81fe367c0068069009a196432a8d8b1b420bc490240e988c2005c02680e90bbd0fb616784f708fa1964677886523a647d429240e9859e37646cf86911b0e06f40748d9709ee11f4a2e40e98d22361c0de8d9f1bb212646398d91195609c46d080e91b110f6e205858c875f13dc23b929a843f363c37f8dd904be086c10f8d890022363214dc48900c2022416984f30ad6390c723803308024522007d1b7108606940078a0084af147c6ec89f28467326c104c0e71b0e37646c780ef1b3601346c8816d87da47b208ec6b9059104260c48d84816b072456c8d82812f041404b4017816a365c00b8d850242048c08485050a0613f427b8da11b3a36646cd86a10e6e1df430984e0821308cc6c583db1b3a02d46cb804d021203bc6ec816d1b36363c06c861308aa0b9c17085fd1b42363432f825723061502084c0b51b2e17ac6c182331b160f6c6ce80171b0a007c0128109037a07246c38d930d2218541fe8c9b1b4204741ff8d9b196a363c74183e52151047630a80c501b22a0489b83b902ee0822084c2331b1602d46cb83af1b26042417282eb05e6363c6c68da1010e08548764109823a04242578da0823b08cc6c583af1b2602d46cb8cf90466362c00b8d850bd6360c031811d0056333c4768d8d04220dfc4d889c31b120ab414d83cd2346363a1d7c0b51b2e17ac6c182331b160d4c1d78da1021233e408e823311d2362a1d7c3af0466362c05a8d97023a197c47484af816a365c1198d8b0cbe1b1c1ed8d9d002e361400f8025009a021c04481991b1a366428985c501b64e6c353925a875f08cc6c583db1b3a005c6c280b51b2e013406c83af010e02246c68d9905da17146d086050d4e197c92d8198875f08cc6c585eb1b06018c08e87c323ea0ebc6d082ed21ea36321d7c0b51b2e047432f825484670f6c6ce823305d23634043811d05c6363c6ec85eb1b06018c1778d9303921f2442b854124364ae406c804d095e361c1e781c90c0a1dc40a383ae8a83005c6c280b51b2e16cc2e291951b3112be11982e91b1a021c08e82e31b1e37642f58d8300c60bbc6c981c90f92215c06c83db1b3a005c6c280b51b2e18541b591371b3216cc8ca4233802e361409181210056150411984af193602d46cb8d71166915062c98da0895f02d44248d9687fb146c64e436b8a265222119c3db1b3a17ac6c1801f004a01346cd850d11dd05b600f8025009a037407780db0a1a366a084c0870112369c6c64017816a365c2f58d8325d208cc00b86670bd60584a0480b51b2e042427e8d9915b619da084c5411b420ff46c98783004a08cc6c7836b003e01346ec84af01b617ac6c181c3010a018c08e8109247246d41e5836702da16cc9cd43fd8466363c3338d8b0bd6360c1a983fc846715046d085eb1b06007c012804d05ce08cc257c5411b4217ac6c180b5095e) (q (ReplayFast.packedGroup 6 0xbc4962428d8baa3cba01dc03b1be2377414e8dea85131db41f742579da639640a98d4884a7094c87186fb20b5094e37c86fd20bd09462ee8c30848f30cc2ee8c448467076c2a34231872e21620cdcc750335087e35f86c50ab1087616a8cce843716fc2b387e6842b0e6c54b420f8d721aa20e4c391039108261d4831f028e3c420f4c39b0e5e1cb409c858d06961054a1241df882a255a0ebc49b0b1907263f093bb25964c820dfc68d0c8906e6397937682db078430141659c0210b40a1c0310c6a0a5c077410982764bdc00440ef896e497a074c24702760d2a06ec0ab01f2225a05cc0f9015502d60e78fb727da0454981409d85e63a62043ce81031e36ba03ac39707e501360259290800f13e407284c70b6a05a43ed91b910ae1ee42548007013900ee01d901b05423f0201dc2a3053e3eea00bc2e70e160c6a007c92717c631bc5f4400b8dea145435740058d6e0eb2000c5eb1b0603a464d8d7b0002003c0808d8f05a2364c1698da10bd6360c0028d970b2a0ff46ce400580020b346c682d31b420b3c3f88d8a8003003c0608001000a345c1ae40058bd6360c0748664800300146c580010bd6360c00780c501d2326c02681551b22361c13183e30782002619391c8800b17ac6c180051b12084400587a9236e09446c88001001e03740748c9b00c205540a18d8711360f8c004400b800a36240748c9b007217ac6c1800f018e05546c3835d021205b42668d94800b17ac6c1800f018203a464d801702aa361c1ae800b0f5204246ca800523ea00ec04380891b1a520c6cc403b81d2326c00780dd00c207a43e14005801e17ac6c180e9193605546c3835d00161ea40848d9500b63f740748c9b0212365400780c1017e005c1078005006205b42008d96801700040748c9b0bd6360c6c881551b0e0f8c00780dd00c246dc004889b0286070c12890f51b0a083c6c689b1198a0acc3b74009810e021466540018bd6360c00780e9193600041188d8e8003003c06e80e9193601842f58d831b26072400087c323ea226c3d480c7001636540048d8b06a623a4144803b0ca201d40b682531b2d00262f58d831b2607240748c9b00c2003c06e800111361ea40058d95001200cc01c8d890436003c06280c1017e03a464d801704be194401893e9080236646cb88e31b3d00262f58d831b2607240748c9b00c2003c06e800111361ea400b804d1a66361c05a835c8003364c2f58d83001e030400b8087011200246c68d990002362410e8f711b2a002c3d491b710762d646c5400b801e03a464d8017009a04241ae80ee80030bd4074822b04f2003c05c8d8706ba040c0748c9b010e3634005800105ea03743cd86511b3e1bfc24480770f521ebc421884f102222bc0dc83010d2a368438a86d524e6257205cc0e9193617ac67a40b581d2326c00780dd10c201da01dc5eb1b061e5c007c1df1b2e003c01d8517073a367201dc1df1b2e003c2f58d830392364c05c804d03863614046806f0396367417f8452801f02d46cd80b903be365c00781d71b160b3c0748c9b1bb205946ca803b090a390c48a8089101505960df8d8d011e02e40ef8d9700de003c0eb8d8b059e03a464d8dd900c2013420081650f8602246cc851101b60bb46d082090ca2245423a87c08413075c6c58609033105960ef8d9702ca11ac0b280b51b3602e40ef8d97001e075c6c58dd90a3214446d08d990dfa02242378651195106fe05a8d9b0172077c6cb800f03ae362c16780e919363764030804d010e08546678f290f861944921889123e604246ca840102ca42bc2368da101b21bf48d0828d0da60f341d191811b2505960748c9b016a366c8f981091b2a077c2488d96821300ec2428cf6816b02e40ef8d9700de003c0eb8d8b059e03a464d8dd900c2013428581091b3e003406d82ed1b1a021c05a87c3199e47cc32883b10bfe365205ac10903be365c037850b009a367c00680db05e602d46c94109843e077c6cb8257041236646d081df1b2e142c026806f043e08cc0df8ddb1b1a075c6c582150172003c16780171f221fcc3fc91d910a220bc14686d106ce1bdc2ac84c3095a16cc0b28108846708246cc808903be365c28580b900de003c0eb8d8b059e3764026829b199e08cc298429b83be365c10f82578ca23c52119c0b9001e075c6c582cf1bb2005c026840b11d106fe6c9850b009a07340df8d9d1b0e053c3fd86170f4a180a10fc1df092a365a104c1df1b2e4f640eb91a503be338a05cc5eb1b0613cc0ef8d9700de03a464d804d1b86368405c8d9d09f213fc6cd8d99092a47044ea81550dc620b46c340b99b8636842f58d8303be365c00780e921be365405c8d9b092a199464f8e76817303a464d80b903be365c00781d71b1613d42428d9904ae4f620efc017009a082405c814b03bd050e00b804d0286177a104c0e91936003c6ec81d71b160b3c67c84551b3d07a600b804d028a177a0efc00f03ae362c16780e9193637646c18d9103d219446cf845511c6140c6cc8d9d0cca077c6cd861706d60fa40da841683d3360c00781d71b160b3c6ec81e91b42197c2828199028e23a20f4cd8303be366c00781d71b160b3c0748c9b1b3e143c32c819911c623846cc8d9d0cca185c3528d8d1f2246dc3d483b11b2a126c26b855683bf003c0eb8d8b059e03a464d8dd908fe) (ReplayFast.packedGroup 6 0x144c20747bd9ef237ec0c78f30878f032436583c689eb1cec39e8c1e813f13d4263852f0f7a027a669c6bf24f1333e878858c9997119497544ff9d3a3b8c1e78ec889fb13f477884ff1de913f628184fd1df9331e39b85758aea15cc01849fd96522e9c1d08b668b6b27f42da8db309963bea1d5c089075533163c38604997704041f2831a8cbf3eb47cd865f1ebd32d606b84c0995f2d745ce8cbb18c5312e62585dd18c532ae22b82be99532de452a81ef17a9329e27b945e9947328c69f86fd1af9328e37c86fb1a7932863cd86aa993f184c2aa464b8c96350248ec399123932768e281b697fb05fc5f8c5750249021604291a692db00e4456437d83b20df44b64a3397662fc420f8bfc847f08fc5198a3e993717946274c95876e323e1c58380991743cc87d92669903018c0328eb898f301a4025947898eb013c2254c73a12a3be47f94c6f956a2af455f889d1571316e31984bf0d6117b625e85ec8d3b1cc434e85ce98b315b42ba813c980f40dc708829f20b92f8e6358c6d0cfa3192196c3c3065a20022f6c5ed0b9901d61db8074979f152438b84ed01ee088a5e2c7350ade15c49be8214971f108495b900e96fb47747594b598e5e1ccc339422389da088c2744b478c362cd606380d704052b6e340861f1ba12b663a485d90ef120760b183a1103a2a02219c43311d92a8e4ac8b468e3b1a3438e4a9d802a516253fc163151529260e984ae94631bb41d6423f946628c211ac235047e00c2519ca7f14920ea45194a9b94de1a2c53c4a9983d6331a54bc68f1f5115962b2882e916f3ffc45b90289517422c9054a818742511a53fc3a3074228e250ece4502223a7250dca1b1ed21bec7d34a1b8dfe1be47b64a0fa0d240ec37e906e940312dc27649f59caa3dbc0a88eca93e7315489a8a7893c329040f98a4e936329fc54541218242061a4d6c74b0ea62caa4bccc35188d1f6e31687da858b090c162483b85b620ea4aec74b25c924b623e892c92af0e3c74f489389fa224a2aec1050ab9138603484e08d8b1b14a1440e9873203a200bc105002d24ae01a945a925314246bb49278d6627d248ac06d1c2d22ee01488ba91df12844b441cf833a073a476c6b52241064e359819289c7020c6dd40f981f2138a474c73d2011238e1c89020919f44549f248cd8d664f7a1d5c0ed0755232e3a591609177005499348af8bf24b8a052c0a523f90f6e20083da91532f3c2ee8bc4833f287413e40f581ea067a119c5c50465137e02a840309be111a1eec3dd0edd102e39587330815224621089788e3b1ce44758f3911421c7474245bf8032090403d870904f10f4e1e992210b7d223e17b86cd0e0521fe1d08860837717740dd48678e8622e23e8c74325a507560ea87d090c30c7c7cf48119022485a42cc1631ec5215e705875e909f1b249ce48498ac620be39e942e905b1cec168481b8b36057c3e7887e9023497431e44d38256134a405c2f104f91fee2108563025627823fcc5ef25a91fc6384879b07011fb68118dff053e410a36bc6d71a811fae7be8ed902aa353a2aec50f0ab91f9e10882a3007e1fcc3f6822e8fbf12dc0c242ab8132441415547db8dd20eb435886b90fb11f561c8817926591f2639d873d17751f1625b87e90aea04f402c80511c011f0e35786a905da1bd201ec0590079164e2c98a0f1b551ee614b82288f4b3d4c75681551a311c26177825e8a57049c2958a9b0ac62a6c3848a1a8a57049c384892b125204ec09c8a2b0f4a1db43dc8a9306c2452c1a285a1151a4f6c54f81ed22322a8c3cb8f190c222a742e9852b09660a9a3dcc3cd027216841038a2b03d60d8c54187f527011e962d087a48f5f058c0f583a1231a3254a2347a5827228ac0938709153e07b43b7838d151a1e5c54e87a50fca06540b0938310551e96384876a8f2f46343ef860c8ecb051c63c47098e762a8439c864915491c1e30f900e8bc7178c3c446f3876e178c987464f8d6a193a373c38b23a914ae295852915311b5640280a08da73ebc7e183531d4d1b46345868917d91a4e18a83f68d230bcc0f087830d261a4234ac5630ec91a4e3c181e105e6146c302817907951a460d994571941199e384876e8ccb15b425b87e90b190fae08083ea8c2f0e4c9cf46098eb217cc37987848bd71d3c43b88a91f2d178e1f883ef28361e1a2f0c8f7103e220c9c283708bbf01bc9f045d79ac6131c6b045b593fa3ba22c9c093141e3a8c1518eba8a43039401a852124c115ae6f1846a8a8f0064015813c8a830bbc8064531818a414a292c135025e18ba286c0f50161138607d8e1c899b1d643c444af9c1a1e22150cf471b920a847a744ad87420ea45be44a98a121302230c1b300a206c222dc05700a606d222ac115030502b602880ac839f04540e7818288a74cec1a3440b9bc611ba1ffc76906661cda1fed3db0e6d0fce35986b906350fa661a8c58873b301c60690c115f1003e0078cd3073a1a343438c5a873b334c1ce8c6087c7149c38343e182f245d475f9456876317c49e9439d8c6e334c9d541bf837e1a34727436b805e0a6417684aa858f1ae4148838f058d0d7636d878686030e8417fc1eb28410ba618386e6858b0b1440d42d58eda0d2a169c43f0b190b460f5917c859b09e41158e6c85970be4a0f88370e050ace55e8ab30a522aa214dc09100da)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1dd610a86c38e6a16322f4c1df02160d8c4da894121e6235444f872f0bd226cc2d682150456090c8c589aa8bd31cb41ebc39b0b5a04e42c68e950edd06be05781ae859b01b403781df059a19d436380e101e60344067806b00d20d8c4848cb3144e1d2c4af83c9028e0e949338ee319ba3abc76d88f911fa206443d88391f3e232c393831f13ce16644be85e911c20e349c383d703d6248a30ec23d04290b36085806f00da01a487b88db0f4219d436386c30f4626e467687591366443c33b89ab0c3a492c34482f505991b0e659806d00de19d436380f321ee234c87c88d510da1d1447a86c3120625746458775074602f42e985e51272167c4a589470fc2276c48649039c82258a47ac06d00de19d436380f321ee237c41c88d310ee20543a2865102160344067806b00d243f41e48963028e3e7c66e83551db61c9c2cc85031ce60f42468c2431cf51e8e036806f0cea1b1c08580f3191625023b8c3a1280243ba3a0c68313fd1c36344867d14251b0e398872d00de01b433b4639874a23d231bc22b001115a631c8f3a87a7090c13d42fd81a203043b782fd072b1a6c3c54379855e0c6a1a8c61522e9077e1a881df01e60344067806b00d20de41e986370ad21b0c4ee894707920e52361c94721e6236c3d086c31ee6140c2e9890300d601b403487a508ea16ac30d85950a3e153466d8e9313ae3b5c07381e711c2271438246c380d601a487988d310ee1d1c4b985ab0bde051c4e585670b3119ee19393868c6f077c1bc89d90ad30f4c8ef812712890f4e0ef83790c6e27641e981270ad207940ad936f0f9518de1e9812703ca18dc3a3917711ba1f340a3815a8c6f0f4c09383790e8a251c267c63722ed0f4e06780c104060e6c10581e503be03cc06893ed068e18541e0872f095e133c33d893907a6258a33dc0f303be033c06883c1099e051c0358f411d960e944c044cf80d625f44af8a270746133a1bcc351019e03041bc859f04150de61a881df01e601ac8ef859f027202f40f98e930ad201ac05e81f31d2601a47b9806d0f4a19ec3a2917711ba2264486859523210d460ef80f300da01ac034810b24fe0d4420a83790b5a189c8e181eb0f4a3a4c4a0867b86a6380a31bc7a311e50de61a8841503be49fc07980cf0182080c1bc862782720e6c2c8c58d0e6a0d1a1bcc1e5021646cc1bc8940887b08ac90789aa86f3042c8798e0311aa0e84436896b27da049c479435183be16b42c880cf0182082c30a91ed040607940858351135625040ef927f01e6034c036806b0046051c7668f411da6162c21e86c312d60de44d08daf1f1e131c26092cc8b2301ac03491df0b2246cc2c58a088b23477c09381df24fe042c6648940872b0e9436b4351821625040ef927f01e601ac03480230c6e0d4401e944502164fb4940896a86f3034406793ed07810d460ef927f021625043a380d1019e01b47f4806b1d9a0d4c83183c922ee234c1a8806f20e21ce42ca859120ee1e647d991550f02187433d89ae869f26fc4dd89a483bf03cc06880cf018201b4035806913da0f240ef85a5017a1e441a7820b03e61e9436b83531d25077e06880cf13da0f2407989ed00de01b4085894113720e941bc87690eae518c4d740f383be03cc06880c100da01a41ca862683bf077c77b89908c4f03cc4f7460b8d7e50a20efc60b01e601b4034827b03be01bc0368c7283bf077c33f86268e170e7c1bc460b927a077c079806d00d2182c33f827b0c4f090c4c7460b81e60344067806f00d6182c1e487830a0d182e079837980da01aca0e41df930a266407985a513521da2079c98503be26743a0899719da2644313874f01e602f4677859f133226243af88d510da33c44ed891081e7077c4ce8741132e33b44c88771130a01bc03488d1131e187c07993a3094503ce468898f0e82265c4c290f711ba226446a886d0e8a189c0ef899d00da01a428f8545130e4a9c884898901e6182c115898b0ba609e4415870b0e1a1dbc1bc878a91a31d044cb898521ee235443686bb19f24482313c741132e077c4ce898519da264431380bd11a2168c4cc867f131e1aec21b91208c4f1d044cb81df133a33b44c8898519de266433f898f0c4e4b82468c7710c0e1d742d547418e821dc61b189988e8349644c881df133a1d643a0806f00da01a433a91070cee1b1c4c7861d0e8a44248af88568e8301bc0368689220e263a0efc9df03be33bc4cc874122ee234c87c8cf5130a167c4c481df19de26643a0917711aa21b44ed891111a643e42e985e51316341c4c8877112861dda3b8c1df0dee1dc406980d100de01b49ff88d1127a1cb41d489669a0f1bdc3b880d301a201ac32886c90d061bd468385951e15341e03790d699f3105421b915d131133d691d87750d8e4ffc4c84cf38c3e19f431e4cf1930a167c4c4839b1fb63f944c392a7131d077e4cb89df03be33be2d2898483bf26142a6806f00d226642cf84a303be2622673c38d1fb5277e05e85dd0f22277a672c7350aea0a5c1c347c78e7648fa379c56d0f8d0e2e1c583b7262e1bca671cbd70d163152496d4190bc524164968d7d120a434265bc6a90d5e0bb4a2a492d996e24b46b74537882a451a283d0912102165476b450196ce1a2c5a244fb89f6141c28090d8884b1e141e540418996010423b83fb075e14dc21245c18b82) (ReplayFast.packedGroup 6 0x20e401b8145019e03041058039021601a427b83d91a0a517c0888e44810b17f42ca8920807300dc126875d069e03cc06780c100da01a401c80bd041607cc67d81531c6601de09c85aa807300dc067806f00da00e48f6861300ee05547ab80b71eb901de037806d00d2347c2ca8d24807300e40f2939300d201b401b803902aa0bf42cf8151197a476c69180f303e2079403b834f0c0e093406980c1004634943b780851a42026c26184c10d721714709409b80da01a4166876f1a421a64694806f1a3e181c085852f10ca474c04d89c1075e3a2c68e409b80da01bc0348d1f0caa349a042c06d00de01a468f810b010a14bc432886323a62144a2788930e86051c3b18946810b030403680690046004c26184c5098e34746bc8ca4807300dc03b834f05fa167c303824d03be042c079806d013602dc05d8153010a3d6c71980eb23b60d043b78f47007233dc3d487b1108621a429a810f1eb2051407a410f81a2030403686991ec20fcc37e8f5081eb0224a278e430e861a0c17b86cd10ad0216303818b01a601b40118615202239340ce81a71e4e37940e1810f006a24ac45687a90986131c9568085201502ee036806919f6185469240b78b2a00da04dc6070316034c037806d00d2008c8028d1f1eae054c30a8e49200e06740d381cb1e46378408780351256001c45687a92006130c9568085898216cc0b4407780de01b40348077010a13dc27c8d1f200e055430a8f56810b01bc03680691a4640140aa85031eb618548084077819e01bc03691ed0c2601dc0aa8f570a063d7203bc06f00da01a469285031a3d00de079806f00da01ac05b8eb1006e07cc05e80770a0613dc75b86131d6901de036806b00d202dc66a81df021603cc01b81f105fa07cc05e81571c2a0d04750803900ee1ec4434824d01761d0c8bb88d510da021475a85350d063ae2042c59f00da01ac2a68eb90d0623cc4eb4037849a03cc05d874322ee237c41c88dd0f9a236c3d0806d00d601a405b8cd500de3ac41a7818b0216033c060805f00263a3c0ad820b23da185401b86071d6a3adc67b80eb09ee1ea43d587b1115a1ed443484c30a6a1a0c72e809b111e36a404280f51cfd02ee036806b00d202dc66a806f1d620bf4166810b019e030402f819901760b7474788d511ba082c8f6861510da1f342cf8eb51d6e056c4e980eb09ee163c01b812908b2351c1fd857c81770b34036806b00d202dc66a806f1d6203cc12682fd03be042c0f981f103ce055c05e8e150b3e0d044e98ea121ee1d142b1803912aa234c3b18077102a21dc3d483550b3222341d29436816f03cc12682fd059a093c16d80b703e602f42cf89d321ee1d142b188d310ee337c2818598816f0b6c05b80bb02be0b3412780f3049a042c16e88d511ba1f340ad8127006e01dc3d491b704aa3d044bb800904864d8c4ff42dda1ee093216dc15f049e093408580cf018201bc03582db05ba082c74b8e7321ee48d407942dd849e057c16d82cd01e6093417e810b0b3e274c87b874511a621dc66f8e7324d10b6e079824d021607c40f3883f05b60b3c45a415f849e03cc12682fd059a01bc035806919c2057c0f980bd0b3e274c87b87450ac6237c46987cf10ee05742cc81270a060b720afc24d02be1f3c90842dd80d601a40378ce1049e0d3c08580f301a2030401081e503e2079c3ca821d05b60b3c16e8cd719ba336467583770cce0de40db424f90ce093617e82cd03be03cc06780c100de01b4035843d08be09342cf80bd041607cc89d895e849b077c166843d08be03cc06780c100de01b403483d713b204b4094895f049e0934105835b02a6340467d865902210d6e037806d00d644c2126c0f303be0b3421e845f07ae2764096812912be093c3a8873d1212042c067806f00da01ac034805f0ac6051c1268eb11d1e335422e91ed1d6a03ac6a3862306420d6a126c1df059a10f422f89d907ae257c0a385630c0e03cc0968129049e1d44484810b019e01bc035805f049a176c74b881b0b3647b430a88791de63bd443680eb09f222b46a3841922b9176e0ef82cd087a117c4ec83d712be09340a380f3025a04a412789090216033c035805f08ba19643c987ab287a33dc74e91ed1e09093e484806f00da01ac034805f02ae05440f881e719c23354126824f0c81117e1b181de887b0d8c50943d783be0d8c4a289d8869f077c1eb834f06c6248a1a7c3d7059a247c1a780cf0182080c037806d00d643dc469845f087a44ec486445f87ae43dc46a886d069e23cc48b443d81e6079c0f889170ac61d3c39e88ff00de01b4035806900be04b4094815702a2338466a890d08be117410b824f23610f5e1a780cf0182080c07982cd00de01b403581eb1092274c8988147128d0d3e06780c104060bf4166810b01e601bc036806b00d2168c2cf80bd069e25545098747028e07cc7478cd11d2e49a436085db1ce50d3e17e859f017a168c06780c1040601bc036806b10ce257c8f5913a85fb077c08580f306c625044da834f238607ac7019273073e0e844dc896b071a3c9472882fd0b5d0d3e0ef810b06c626d416689af073617a43d1834f07ae1cc439a8fe5087a273a1a7c10b136a3f6c7f289ab069e3eca3d1c10b059a26bc0ef810b12820d8c4da90f31366235444f85ad0f4623444d547a38272462c7d9822b082a)) (q (ReplayFast.packedGroup 6 0x4c1fe45e7802647022edc0131429175e0098f70813b004c04e45b7802616da2e0c013251916f600994188b67004ca11459d8026238a2ccc0132761163e009931c8afb004c9f4457980263b1a2b5c01327b514f600993d08a73004c29c453580264df2215c013085514be0098e4a8a07004c42f44fd80262e5227cc0131ce9036e00980da89ef004c29e4031802600c226ec01321e1130e1c88c7688bf0c9c1c683bf2596466a22dd1650b59116636585ef02d110f61688a50884708f4004934915d510662f78d0287f70c9c3ac86090ad631ea1f0c42114950f76435831f0f310f6636d92c10f0a1cb439585cb1386249a1ebc39b18ed0f4e36d85ef021e057c960872d124e270c9a040438086173204bc0131f32025c07a43cd8026035ca26902a878b218457543af9e6e0d6a1bcd3a506b50dde30f831f0ea240b454043698e5e1ccc194835d0ffa249a1adcfd517bd0d460098e350a921af436d871306a217d42f9928a86ab18b4a0943518c364a0c960434f872e491a192c163108e216ca2342fd9b8a06c217bc6b7223d0b7659f868916850b6e2f98f98859b3ea45ef42c595de1a2457842bd96f21a245bd425785d6089c1269450818347fc060892684ab004c35986db0e1e02f47c182d90d5239d4395835c849f31eca3b91230fb50936396840f0b824922119c39914c908761c78a6482cb004c0b2843f1c01085e9f980f70635079e0f3837f2819079e35b84b701de1ab431682bc83bf340c9fb87310381070e09c835082d3004c1c6817902d21f8409a8ce4838312dc0778e790b9906665e0938f17bd05fe00985751f7a00c20b4c009064e0e340bc93f708b6221c996415f8bde1cc439585c90d42043a0a2d12b20ae1a7c89341438026111ca06817f028504b639b812980262012087c5ef0f09042e00993a681cf004c11b937d0c66331a069c2330d51034699c82f926b9033e72e883726710306319894c817b1acc4fb406fa61e1cb481285c880db32fc08d882a80d71ba480e4069a3c206da01bc013026a4f72010c5d71959004e010803706c2004c01ac39300474cec1a24013806e00841b28012803f19f44a44013806e004c01080cf018216842d180bd0f22007c9f68139040a042c98a8646803f004c01085a1017a1e442ea85d3006e0e4c2d180cf0182007c09c8627111632248e284dd036a0a9c6e2401f80421e442e980cf003e0604085882b134d004e011803700420344067801f00260e4c01a87910ba601a430b83f723be04f4035878f07963aac1f0912680d727b40104069817a00843c885dd00d200848b2896280d3008405e87910bba051c8b280210f2200dc4a880d301a228641e28649021e289437a8a0b07ca19f4385859c806b16940104023845600dc010801f002616a408589a50ac6008c30b91df073e04f44f68951137226bc2de8649136622744d54023934a00dc0ff882f12250086035806d006e00d41cb931f006e0084009812d004601a4225810f0d6e0f72036c03706be27ba034c03706be01b403483d280d704b401b803503fe16aa010c03706be0514037806d00d601a44f880210946057c7678ead1dae196409493ff00de01ac767806d1d5a3b5c32c806919b604b401a80370b5607fc64486131d261a6c34c897309fa039c75e81c1043904a608781291425057e037814500d2128c28f8037058a051c0878037062e0bd44af895312b61a247044021806e00d41cb810f06120f34068806d00d601a4010834d22963a9c7d78d0f053205547da8f4b07ca06747e186d310523c72096c03502be04b4313415f806e0d7c0a28431021e00dc1848013018202bc01a8397062e034c037806d00d601a409c834d111606dca0180e107ca02f478082571236179c087806d00d604a4a0e4145806e00d41cb80c10b5a16bc0ff876f025a04e43138c9d069904b61af8036806b043c01b831700de01b4035835f006a235c44580e1025a287c4af8a0723be051c38683e50e163b8a096c10f006e0d7c1c98035069a01b4037888b01c208ac46b87450252477c1f2906d0e16254c93e8954806b007c009813d0af200dc1af80c1021e0c24055806f00d601a40858fd5126a248c4af927f028e3b3c66d8daf006a24ac04c87ab138e21042188ecd07f6108a094c243006e0c5c09681290e8204b633f8689141904a601b831704862812087c03700da01a41af827c81eb0e5c8eb40f3898a132c70740bb8d860d2a05bc1390ee9026e0a385b4810b107c30f881080ef13e44b6405f864e325201cc1390b1900de01b82fd00ee167c0a38947049a43dc46a886d006e00e40a888f280730bf403b859f006e051c4a380370282051c1268745010a0b3487b88d510da234c1a780390e72017c2b188f302a604b41cd91110176085c41d87f3016e24043c9845d0ede026c1b380d100de01a418e8369069634c435c8e68816f20ec3f9832500de01ac03488c90cb6194c32e80b6817703cc688824c816f4f5c2f5409b8c422322042c24d006e0bf403b859f024e43dc46a886d028e23cc4a34077813603cc05e81f3019e03041058037049a1d741a782fd01a616ac03b81d7016e15b4042409b81e602f40f980cf0182082c01b824d0eba0d3c03b90f711ba226405b85950136183a05bc06f00d244f4680409b849a02f407981f3069e1d7403b90f711be) (q (ReplayFast.packedGroup 6 0x1cec0dc8073059a131416e82c507420d960f587a2860301cc05a82cd887a2cfa0dccb7918e22dea05ac73b016904c62b6934080eb4594039807503720b740988bdf16ea29445e8928f15d504c639d82c5057a04c41d082cc837301d403981b90e763ea409841b9967e2dd45288bd115d60e840f7870c80eb01d4262800f0c121ba40dc4235824a0b4c018407586c601d2098cb7b17ae295c098917e81a30e642c680bb0ae215bc11a407580ea01cc06882dd087a1cec16282bd07421e64166ce030d1232a2068c2cd0e761e5203ac07300ea08cc1b2873f0eb2003c16683010e76139409380d10b3217bc45c84e68b33186c3c5944d078203140a444e580e61d6400782cd0e76116c180873f0e561cbc39680750b1a4164a2480d1082a13942f794530d521ac43b68281069608ac32288a71146202446d875f16f643a45f444e58c361e2ca2687fd03023a1c35840d18d8e32e45bd8be9026203421b2c45b09ca0d942c3813b02660cd4096436580ea0d942f782330b3217043c344c580e61312180ca8d152628ac55283011505170636385d300e6116c374800f0eea1cec2e085610e46389c2c645c18e7632e45a28a5710b22f322ccc45b00e6139403a8365197e17d42f781850b321e0c2a083c1018a0bac17285ef0be609e4899807f0b1a006c39887208b330ccc120823709ba194c09285da89cf2d145bd8af114ae1ebc5e644e5801a3ea44db443d97be2dd45758739074210f2262c2cd0e7613145bd8a5702620b42262c7450ec10d9630d944d095d01d60398075040d06e6255846b18f504c65a28b7b07422bc203ac07308b62cd430a81b9026e01d4266800f08e204c20dcc45b037201cc09b81e5040e14c430a84c5225249ec3c484cd0e5a003c35b876f067a0cfc169914d1dd609e43ec803b15262a9454183652841131636281b980e606e410343b7818a44b21c2d129033d06e603986150a620b2c0dc927b09990b2e93d878a8373116c0398137046618541658531225206e48f3819e8373116c0398137046618541658531225206e43c4872d0b1a41643df922e83731b1c22d8073026e08cc0f2839f03710b2e039853122522cd428681e524f61e24266878b0e5a1cbc395800f0d8e06e4165836523ce0d0401d87d904f10d965468a9307422a0a165c00f0eea116c039858d082a4164a2482991d364d0484386af0eda4acc1a541b9801e139c1658b7b24b22dda09bc5a1040d04c684890810b2a2a1476b40758a6249ea039c07303720edc1c2836503723aac03981b9076e0e141cb845b0ede13942e084c500ea06dca2b8131026e162c2c38171025216643978c8f0b5e1a6c9c686c08b330edc1c2930f0f0e1cdc3748699029e16622e0c3b7070a0e5c3b784c500ea03dc15c8e131e6a04dc0b8858d0b821cb4377878689cb06e403984e5061201d2272c073098b07fc2d741b980e6465c0dc43fb82521ac2189c313079b0f3426384c51be90f3683984cb1bed008601089d1098a132c65843139bf242142649074837301cc1cb876f0d6e06e217ed3eb031217d43c4406980d206d20dcc5af00e6116c1cb813903723e8c1cb876f1c520c4c2f985ef05f90c4e3c283cd0dde139217ec5f505f901ce22d807326be134422d807306262dd45bd8327042a08ac9078b7707f616ba189c0730626170c3d8873b274a2f5c8bd8aa48f632f7c5508bd105f207cc3a292688f5704e49f645c388b60d6c39d832707f6085411593a5228a2f92268cfd517d10c4e039839114c901ce039845b02720e6c2d087ab0e761ec42e993c50b860c4c2688b7916da243c5b944d182c24d0c3da431390a60e6c09c831322ce15ac26847b5967a2ba41d08a811ece21823d8c755233607a425747ab967e2dd45e88aeb0f530e840f987a390de21823cccbe919c64da45db47959f522dec5f48bb726d22f5a3c7c27b0f1e09da3c9c66d04f11e4613d892f04ed1e3e07e807e8eeb2f7c5ee8b7515422f6c3a182f910ad01ce03985ae8e83046c98942dd85ba2d12386cbdf16ea5084575470b85ce202a311c2771a3609ea17ec76f1f9a0bf428193fd036117ae7bd8d4d02aa3b5a273cb79205e2fa2272c5eb0a064a1406d43c58192035406b81d903a60f342f584e528d507a60ec931a80e70f1422d81390736214c3b7807303d217bc2fa862f05fb163430a81b70362139c02a9441031107a622d84cd0f121e2c007872f0e7e1b1c0f482151146227c46d88bd047a1d7c5bd8be926722a92039c45b0c4617bc2fa839b0ede214c09c83c1018a0bf4317858d0c2a01cc0db42fd873604e411e834b0c2a0bf2165d02f05962a92311c45b07361dbc42981390c5e163435c839b0ede214c35b904520b21ff431187850e5e1cac10a85d70d61188e3bf82f3079a12ba1e2cb75167e2f7c87b88d3102a0f141d08aea86cb0d9431146e7a7162f1a36ac5470695017e1db835f00be1b9c98a89a3062a0812360c385062a170205aca5718e22952037c05f0bde01ba02fc3b71ca2017c193835f0dce4c5412483050169197678c933f22fd196e07b80b08027004c67246538026333a323c013125919060098cc68aeb004c2ba438b80260e2a317c013178908d60098234865b004c1964623802645ba2f1c0130bc51886009928a8c1f004c36a45eb802640aa2f4c0130c5d1496009852487fb) (ReplayFast.packedGroup 6 0x1d642fa47bf8e6a15c42b785350691125e96e8317092e1efa488c41f083a2d22053c0a700b92436213843507f917d62f485f492130e6c9e743c781960f1a481c24100b20d32480c7590bde16b419386cb0212170495a85e891ff1cd48b388f491f30ddc29a834c91eb0ca41bb82d30ad520be28f89e28e3f1ce48bc88d5243a3ce438f8747161220bc51c44cd877e4b2c26648e394921e220b5c16b094523861af83930e6a15c42b7810a91930c2413f461d84b609dc13d822905c201f418d44e5a5861cda05bc61d016e10ec194843909c90e5e061839691770c6c0cf48a798c619fc634424b902e159c464423b827202dc2c6824b047522660f0928688571ccc194832b08564d1a029c053056b0ad449845b386be16ca449c5e90b8116ce3ac86090b65223e447868328d1223e539867f14d9223658e867f164521be5828689160121a6250827c90cf11cc9ab48658786081c0f148638cfe14fa42fc5dd08c1216e7288f2502e20a5406d465d82fa19722e6c17d10b2173439a92ca90b305f42e746e5a596200229fca2915210b5e29f86e50e290636712818d05ae3c323a1c8b90e3e1d1c3a1932915ee4bbc58d42518bca0942386c35f10a91af635e854508621c34957432f865e2ff242bc1e107e1215609c839b0c4e0d1c428c439085215aa421cae310c22ce2371c843048208dc3714847863e1084474484387364b641a681350ad51b8e1cd80370ad60d1a24bc31725ba0fdc0e983cb0dc6097424b940a8be307ec2f84087810e056a420c5631fd91b5619486d48f270ed479246bf8f26128a164c3990d7e2b2c11e830d0f364d8416447f381321fca41fc41b146520ee40f88390ee108ee11d84dc905317bc4144837a736186a414c37d0f11206e217832906ed084e10990bd1abe120c6b548119a8a3524240907c900b175461e47f3825600023f0c2fd02e617bc25747db8aea05ec2e745b38bc6191c2d98692843f087c30d47cd8a6a00223dfc3cb0f6b031412e93ac8f63031c18d47a3932651aa3ccc9fb029a1e5637784c08c574f1c09e405380a6015c0db46298c5218ac1bb4783818a03642ad47759e0245b42ad45f18be2186a3b0c1eb148917fe2ff90af0e1d1c369ec92fa8da3176411146c1a4ba190a32ec5750ba1148e29184a288c3326c617439783ee0e5c0b98461015e515a322c02f098118be483944b105517f62b687e88beb137439b45e194e22adc04c8c028bb3030c99945c38d661b6438745c18ada1cda2a8c53f0aa2036a2ccc9cd09450dde09d83768ad31af4931405b80b64caa2afc6050c35139e1868cd289cb10a401844ad822a061a22fd3d90945108e2b1856886ef04cc018417782ee2fc21aec5dd11e621b478942c58ba636e215ec79d06b9080610086928437045409e416986ba05a45ba82bd268905a61ae8169058a1ce4256821b23ee0d460f592bc84370b140b4835d23f612b20b4c13100de22ec1c8832702d204c4193835106ba0e441bb868904362f2a1a8c35d058a2dd41d2813100de108c1a8918f178d108e098832706ba0b145ba83a500de22ec1c88bbb08462f1c0b4c17902d1108e5ee87391c62108c55041698cf620040f0816886a315b47c783270386072216ec3a9282a17640b185e082630b7409881bb88be0d445eb806f17be1cec5f68b4515e21d340dd435188be2f7c16e806f17da2dec5a2873b15e2139452b8a7f09ce2f341a88bc089cf1cec1d4874d257a23ac8f281e522e2174c96d938f22b913961eb82dc840b074c8ce820489a31af490944c587264d6a22fce4108bd12b6528929316e9117e037879d15e5116e2f288a8875f214c31742dd8b5a0b745ef8af100de2fb439d8b45075e2f341a8c8e5075243e48f791890ba60d44a2343af968a0c7c1d48379828e1794772435182c220aa16ec2c505ba0ddc1048350858b01bc5798aeb058a4d121bbd34506bb01bc579835126450b7656182dd26450d6e17c885486a301bc5f086d117d50c0637586ed01b50b36007906c843b0874568821d095a2cb212bc6eb214214441d6421d95460e844ac8af283df046c72841b98132066a060d4490ca501ce36d86b301820d72037c06f0abe01ca09bc5fd095d034e36d86b306ba4b04397872b01a60e0a098c39318ed01ce039839318ee01ba039c5af00de01cc05ac38d18ed01ce1ad83af00de0f4c22d80b5168a01cc5e68567168a2dec39d806f06a2093c5f2837715e102d605a83d700dd030612b80c0816b295c79b8a5080eb058c919406f80ea465c037407382c2058c0988bcc80df0d6c0378f3717d101be1bc806f168a01d4578835b0e76239440a8861073e0d7c03a8393136e2bc42f183f10e5e1d641a39251001e051c76b406f80ea01cc02fc06f00bd01d6039845b00ea02d45ba8b79148204dc2d08b7303da1cec78c93670ba617545b6919b03be2dc209bcb79274a2dea05ac45b00ea04dc05a85a100e61cec0dc82cd03de07ac39d917922fa20cc1cf8e5d2336255c54f41b988b602d42d08073060204da05ac4d1016a04dc03a873b18e245e441981eb1cba0874552413780ea01cc22d8a5106b604dc22d85a117a207ac32e845f23961d94575407580ea27b40dc42cd995219745ea41ef83de0b3221ec1eb27010c0652789e1059b1cec9c4933f22f902d603980b514a106e61808073059a)))) (q (q (ReplayFast.packedGroup 6 0x3ac1c9803512b60c5407d83f6806b0e4c63b80eb072617b401a858b069900d6040839301d617b411b8131006a240c464852d0c66100448287b518f60a242c593ec8f270af45528bdf176e295c39d82a8851339a435791c7051104c64818091080614b201ac261046e0e4c2f68903006a03ac040852d005a10043c98131064e017c461c75b0bb504c6121803501d617b4182831501020e4c11b89030a5a1004216802d02620ab4408944d07f51e4e1c980e1137517b6464803501d60e4c47685ed22ae452c1a6827f04f6020439a8329026204ec18283150a5a097c42b87c1097612d42ac82128bdb0e4c11b8793120a1e4c13e8237048223b4464803501d60e4c3da808111c214b442b84a50f8212ec25a84bf18f617b410982bd17be2f345f6873b2481215e316841305be19bc4c5832728aa1ac23c9c237048223b401a80eb07260984182831510ae02443e088e10a5a18cc25d84b50ab2036c109806f135a4be409886a50f25215e18a830504c2488c11b8241119200d4075839309de0204470852d0c66104c42b89a727e20c9c02f8b3090af18cc2098393118611a406d85af03f6215c30d44ef8d6e13ba464c23d119100d60758393006a16843b48951248e27b44df876f048208dc2aa872d0e5626f44458591135214b40998261060a0c544e287c10d3e12ec25f821301b6450422d879312e6061c1f2906b1daa407c79884931fe127162098471029e453c0bf89c508b625ca4e2c55512a527060fd83f6934f1f044d349bf87261da439789bb8b160d1a4dccae5175e2cec5258075175914a62948ae8936f25dc4b949b5a40e2afa4d9d223241926be5588a87151e2acc03a8a2c935b04c43ad925692d7453c1fb452d8ad625aa075c39306be03ac2969157069a1cbc399804b0c551b5613480e08a5b03ac1af839304de52341fb40eb81d60d7c296827e8087010c18985e515ca292c7ce8baa8bdb155410085588a5b08dc075835f072626a42d640eb86be0e4c18280eb0daa48ac7c585ac882f1f0498486b081d716b40408261244609041218305062a0d7c44583931f161da44f685a90e5a1cbc80c8347088604f4016811508de17b41f2841703f618642968e510ede172c06d8213135e0c4c34c80eb135a352a075c4f3042603aa4d7cae517722cec2f293c281d726b4848908d21263fc407589c4935b26b42f286790f4b1e9432b865921051e967f586551fe919e68479079099637f22f8cf051dde132c6db45ed9f1609041c9835f0ed21cbc1a3813d005a11bc08a82430b524064221872b13da02041309223046e08ac1828309062a0c5c44586170be215e41c385ed0cf2084c3d2851306262ee45da8bb3003e2ec23d2c21312e626b42f283130d4a1e9233cc35f0b520e4c3b4872f068e090409e81150c2e020418a831706120c1411b8f8b13da1cac80c802d0be215e42f6846f0486110c130888b193e143c33c89730f4a26b22f2cbb90bca2eb23d2c7eb1df21e924d6cbe70bca2f2233cc6791ba63c5a2f8d3f112b20f2c2ac8fd70be21c824d5c30104ba0eb425d80da93533e2c48243fb8ab2143c2f380cd07f5230e2ac944d1186143c33a49a79cee1ac24d2c00b0d5507be8e681ee85db0bb414c49a39342449400586332291268635586ad012204a24cec39306c20fda4ccd1e7069900d61b08034932f016431549918efe1d6a4c7c0590891262e3368e76931341ac76a83531fe1261e016801b027922a669d834c89cb049c19a84e488b7116c45485d517b125765ea895d14a9241613e870907dd084e1098904840b0fdc10283ee930b0d042c683db0e5a1cc42378263261526066518d8092a7254c4c084890906350a4c0cd4d090a41e24bec9770d1630ec2f28c6492ef310c2f28c6c92b7395c03f813b06992046408895a8d27482434980aa9247162c216892282171d74085495b9a9a423c23f9080848f256c123496d8e66104a4b5c377068d259e0a38b0692c7473465f8788810f276c09588751c321f3ca38808692bf051c58b424798ae1794123495d96862fac57782dd1795256e2ea824692b303648f4420d83c24a240b64057868a0d1c02b820c92af031c23849559022246a4a9d08f1a92121c83a492192420d324a5c73d107a228c20f863d0e463cea4a4ced91da61bf476149478256250e33e89418c3e2e3a49ec5dd184124e617887868c1320a43ac8609262222bc06d459d8e4616020f4c59d03d200c249aca5f08ae2932498c75910521cda491c75d068d12ce25985ce865b2fbc2948c1283d305d40f4832c91eb2bfc5818b0915b22bf235dc06f1785193635d9120835f472c08d87f5018607440d74629a39632fc0e8861a80730ebc01c423b848608ea09fc64d027e18a48614855924607ac94f8b928ebb1cd447a470d90a61c3215ec75d0579070e0e18f8e8a7b1d144d6423b8a7a08ea414c72f105108ee429823a8cf7214c42a4391872219ea497c54926f124b61728cba8a4301bc5f044f58e7213d2263c56f22cd0196032921e80c301846a341c7898e1482003c1c7000d05967c6816492571fd43a04923948607cc531491ba0f2420423b908e871f0e3c48d492180b234ea445c7f50fae0cac445453d90a614f248fc4130e5a19da48dc99525e9245e8538d5b08f6427a414c73510524d02489c503036118c639686308beb) (q (ReplayFast.packedGroup 6 0x79c12089510bd211942098fd50a0e075425f83b502660e4c24b823706be23e401a833b0bf60fa422a84bb070e15e434f807d07be25ca283c393040907561fa84fd03aa05fa27ec8c907e912e660e8fa1187112ce3d38a75184a159461f449b9816318463389411851124e2108c2883ef23d460a9415181d079e040849704820c1418a81e7025e13f40fb812906ba052c06d8497006a118c25d870d04de0cec121835f072616ac4a887690e5a072420991410936147424984b30d36444a259c387033a2012249c35f0a0d0e5e344868318361d8c61b435d82e21c121a7c57302e612cc1cb41f78102125c0f384fd006a1c3418a830506be16ac3b4872d069e07dc4d680db035212e42e741f783ee4f4c0f08616869f0d7c24b803503ce1c342d587690e7e090c09782ad12a2222c13081272282124c1a792870ba211844c487190cfa2c84580835d16211c665938b1306ba2c0a2e8c24713122514582434f86be125c01a870d0b56090411e8237060a254418a834f0ba2268a249c35f092e00d40f3870d0b561da48a0872b0e5a254444582ad010213f40978261062a0c141378127046e090c11e824104561c6406d846309251c661af81f70bd5124e17a834f1346174494380db031212ec20986b1082a1b1c24982470e0621f445e886d0b0624f46094493a16e3c1c8098f45092640e22e8c1f70c2e07647094411987e3e8461241e7892e0c54137808104860d7c01a8393082214d40898119022a079c4658e5107ca15e428884670a2e17442eec7190bba17aa465c1e708220d7c4658951120611ca465c497010210441af8393046e090429685aa917f119c316872085572d3445f88cb0b322ad41558a6e8b33239c2cc48cb8cfa1a2453a82ab157122fe7ea8a7905562af2382c3b51ca1166634190f3163513e64df8c6483cf125c04084110a6a04641c9823706be0904296826f048600d438281d50bf64c7c10684f903ce1662382c393092e08dc1af82410102104429685ab0a6a045408c824302260c5413787051ca20f942bc88bf097a174245fc9510a0e201638c85dd92e6118623088830cfa1774402488384a21754620446190f619f4230487b84a2314a38cc24712e51c161af8497072608dc1208081082214b42d587690e5600d44a8824304de0ab448191250e0a128c6ea90348e0b449415688ca8dc309445b28c27164e31041928a768823125c120802d027a00d42d1808111c20cec20884c588ca10345984411805a04f42148261062a09bc25184c50eb6104431984128b7326dc43d8704898b00b42f48675123e143c25a855a892f0d7c01a839322960d348ab80810e5e1ccc19488bf18f216e49d48317098a074c13b8709092e1b8466545b986be0e4c1a691570e5e0ca404088bf006a01f48a585b90e32178c32383f712d6069c08e87fd0a251c662dc835f22ae1cbc01a87690e321c342d543e987d217544bc471986be0e4c8a582048dab00ec4d787450ebe235446990f90daa1d9c2ee930d155d1b569b18ab68b7300d42dc870d06be278c8ab45b986be452c8ab8329060a0c2414c83930e5e020445f803500fa16e428986468b7300d41af91570e5e1da404088bf00f60e4c1a68d3b10a20c249018733065231e436a914b060a0a6403e842b0e6a013420984a5134a12fc34c85fb12163f545f180750e9630d42dc839f07e207944ef8c9921923f7c31d89be8b73233c8f288f70e761c6444185b91875242e7d48cff135d01d653c8b2916ce315403a8c428dab119436a48bf86be242c1af88bf04fd279e78c8c5093c71cbc4f0c7690b55277e61a86c918ba4e2462848bf86be455c3978769117e16aa465cdd51e0122fe1af83051246455c194832b0e661cd40408035072623e4428846509464bac209850f096a3c02289c7330e5e1bbc3c285130d6121ee45e88bf26c621ec6328c3b11962c7a4eece5700fe012c1a649db857a2fa45f28bed113a2f7a4ecc42117722cec5458ae493af0dc45b4464b8c963b2a4e9c41d083e2a9a4e8cab50d162af24e5c50116bd26b64d6899c938f107c83149c58d6e3d0c09449bf94de30ec5af8a7f163d26ee769906906a63fba294caef0a522b924d6d2870c2d26663fc82129247455c13d832904bd240e4ac914f0c2d22260c4946a8ff3162c8ad418d831a0d4c715447b943a055c71143c594de30ec5af9173183d03ae1e280eb08f6121485143c5a136354423f9096831f0afc444847b1b8200041e2818f1c591eee84387c2879727e45018e64878b38f423d8e3e853b345469f829d1a6d0d8627489d504250b967c98e6b1acd025ea468998806b406401a405383c20f1201ac03512060d8449180530c92025a029c0f503fe0e4c1a680532805025e01a8135025e240c49185a108860d8411880f505ca3e8c0ff8393012e0cec15a81b303b204a43b489ed12a21cb43dd83cb134e080427e852f0976104a04bc361046203d47d181ff22964b6488f82b928d607646e292870ff217bc04b4923806a240c1b085a9137e189a481c03507260d7c2d781ff1f4603d42d681390c4e06dc481911312460ae24d4c9eb04fd00fe01f82a31afe4aaa4c5d04f04fd00d61af80348223044467448c9839e3942462c6d906a91ed60a3859284132d746318209163917b64628b208513247c34c867481d7354c23b8d56806b) (ReplayFast.packedGroup 6 0xf7a127c01f22ca093c2d542aba48e112a127c497047a0e4c00f835f0482093c39783470d26017c1d98243046e00d40408c7722ca14b421492470eb20aac3bf87fd0aca4f6425d85bd0eea464a155cb4d07e20fbc8a7826f0eea128c2048312849f007c02f849706be00d41c9808122ca0aac2d5823d046e0d7c1c9801f0102178c3fe83b9048200d429688e1085218cc0ea87370676144c48385bd049e0c540cf43b3806a007c8b2835f051a007c8b285ab084a125c11e8393003e0d7c12083b30e5e0d1c02f8127048608dc0408c7722ca14b41fa80750eb208ac27e84b30efe1ff40f2856507ee12ec18a85bc89fb08ac1f881e509670d746268b5f14de1e5c61d442587661cfc79c43f5897e17f21efc6ef097615921d9c01f22ca0ecc2d540f581ea2af21d9c35f092e00d41c98081046e090429688e1085218cc39b833b0b190d7639d835d107a228c47d8c510baa30fa1bec6ef08490d7641e8f1913ce228c184d18b18990c1639981d50ad50aae03e826f12d6191a154c8a70d061a2462f420d981a0aa453e40df848e037c3449231187907fe2308246825b0c0433a40df848e1a2442f40958532269200fc01f006a0c5c06f812c803f0d7c04a891d072604b41a6824127da0d1c18480350e5e1da446b8081069e222c2b5832b0e6a40640ff801f040b12fc684401f8456061c102801f073e31bc2598f4d1981007e11583ef263e09840f281e107de0bd427a82ab283a0834592801f163d08163a284f5040a079479c83f50d121662102c4f504560fdc17a83de83f708041f7931f060a07ec06d41ff8e661cbc10084650ce203841808261138107866148a79188645cc5b340f5981630a453c87fb18c1025604a8237025a02040f0803706be03d418281ff046202041208393040200d480c830922260ad41ae857928d613dc25d837f0c361a442b241e1825a0254040834f067609041c9835f040200d409e811503c209bc1f783f703a608141c383b30af213dc01a84990c2a322434f869b0a3908161be8393025a0d7c04a81e104de0fbc1fb823d069e090c01a85a5073e090409e8119022a08ac80c8205096631ba275d1e50e9a4f32259c4f503ca185418885cb09660f964bb83e4840b0df43a28095048604b41a7839306be078413783f703ca090409e8119022a049c30a85cb040a0fd63ce8b6914f631148b98c2a86fb0e4c096835f012a078413783ef07ee08040408959013a09941be867487cb30a45948f9d14f10df624c8034862330346328c2d0ff629f20f0c095048204b411b8081069e04f408a8393047a0d7c4d9833b00ae090c100803503c20e0c1c3870520320a542bc84f7139a1694251851108ce24141f282ef8bd60c4c5a641e1812a09040968237069e04f408a8393047a0d7c19d81e107de0fdc3fe81d30e520bbc13e41e1812a0c14120812d01020d3c09e8119022a090c11e839306be08040f0837d0b960c421bec61511320fc2188c0350b4a0e4c4d9813d05ea00b419d8057024e0df40fd861901b60fd4251851109d60c4c5a6831087eb4064225437d8b4a13d4115861b0a860df21efc2ab1f510df615585ea83c30254120812d069e04f41c9835f0676015c1be83e5250e07846dc812d006a0d7c13082f50486186c2d2851f234a1b1c1ef437d806a02041af8261060a0e4c100931f03f6036c23386eb0ce90d3e2cf8034812b04b41c9803506be45648a5872f0e66167c184862b00f602541af827e812b0d7c1c9812d229600d48ac87330b3e1cbc184862b00f60c1417a8997069e0df41f2928703c20254491431189ea0c4c7d48c0d0622126a04ac35f111604b48a59159006a0254215872f0ed20fd424a861a87eb1cd425192eb0a3e1b1c2e583df9faa16e21a7c35f072604b48a58095006a4564399859f0e5e0c24315807b060a265c10083f10c3207ec06d834f08ce248a1a7c4a300690c4641e88c70f4221cc38186c908210c2610080f5061208c407a81ff22264a1c0ec81e103664e84709428d8cf616aa096c35f025a125c11e803507260d1c397876906221cd42d588510b1908366238c0d18ca4d4c61641e78c6626848a486f483ab12d492f41c98a0e3152096c39318ee125c11e83110676090411b812d041a07542ba81c883ab125c11e8311046e04b401b820d0c6607541c9833b0fe20d7c09c81e7006a13f42d58769133a2414270872d033a0f7c24c907f0825083624b823d062208dc096803703aa079c19d824106be0a341a78575076a06a41fa899d041a1d6c96785c88acb18cc358428d86be04b409c8497047a0c4411b803703aa079c093824304560e4c01a85ab0ed2267448283ef0e5a1cac39f81e5093e12641cf895908263f5c25284ab0aca17a430b86cf051a30f2367c85f11e1185e6278c13185e217c36745e98e76094478c873b228a220a128c25118322fec4a18c5284a322746188c1504a21b3a2b2c5650ba31cec39e8c1c8acb091c78c8c57254630ca283cc1717f231344a18c5089c3127c13e41d5825a00d438681d4876b4d442e54205872e3ea2096c12d076a125c19d81e7048204f408a85ab092e08dc1af8393133a0fbc1028905229e13841c343b5825a07561af89510b5504b60ea80350b461d6c0998081092e238419d82410259075609983930102125c11b835f11f200d421488e11116))) (q (ReplayFast.packedGroup 6 0x165c31f41cf802a277403280ff017e025c0e78345068e08dc1bb81330b0e009a102c01d20d9073e00a89dd0e6a03fc05f80790ad60cac0328097004f186c102939a803b3ea4508401598ee0054193801f27da452c1208065003a168409e81151002092406a9215004d007600e85ac806b0354013c159033d007663b801f004e4ed47968015064e4fb408b914b0486007c00e816916f6295c21e8af0804f005419393ed022e452c1208243046e019400f8383004e1b5c00e8024804f4fb409986cb0c2a05fc0e7402582d22dec57883a517d9007600a93ed0b16019400e861312a500769f6858b02661b2c8a5823704820c9c00f801d12aa0a84923944c803b4fb409986cb229608dc1bb83270492007c2048de3054e1d6c337814102b209f200ac065003e00d400a8025017e03241018425027a16840328035003e032405f8203084a00740668605004e087c41a4027803e00d406480bf0406109400a8025027a162c0658027070a090c983932f01010e1601a8029019a0054012801f019202fc1018425027a11ac2c58091011606ec63b895509de156201aca65006a0fec90a8c77003e14c41c24035806a0d341a387350e5e1ccc1ff83fa806b491c3fa801f006a0d4e1e18352806b0fec32492150fea007c01a83c30dae10b64d8853f062e51d430f863d15b6107c4888af507422dfa1fdc5ad006b299401a43c787e2296a085c42d021500d6032801f0b4200d41a683470b2208ac121832b082a06ec3eb8c7707860f1c508864a878f1d140df8a97041100d603285a1026604ec2c3858b006a186400f83c30ede14c40948c770d6a44a40dd827f067614d439b873f0eb60f1c07589b12602284201acc770b1623b409980350a6a0cec00f80650b4206ec3fa858b0b0e04ec0938129049e1cdc39f875b078e2554209851f096a0f0c36b823f144626c439d930112f60fc21e3c737081219a416f86b1055b0ab413e403580ca0d142d0813b065200d42b5801f0376162c2c38133060a093c1e383fb020a09fa1fdd44d0ab2036414c83fa878f007c4aa846904fe05642af4065803e081c03280bf0d960f1c4ee8425003a117e79f80cd0192081c30086d712e624fc4ba89711305109679f8cc087df0fbc4d843f7862e17aa1f8cb4f15f22fdc3d78b8287df0c5c8a343dfa0da07fc83543bb8c3e0c521dcca0f048e41aa1d9c0c504bd0e5e1e1820706a50e4e5ba8b6d16ee29045bc894716dd0d7e4ee90cd01fa0472032c23300ca16a21a9c21d0dad0c16193856b06d60c121a7cf6518fe3e147c08f551e320fb218bc53f0d0226c218ac73b23c50b6e23690af13aa0364a1f41938576064c36c93fa8227044c3eb4231846241b416bd06508fa41a2118c53f13621a0448d406598ee0192098c6b3119a1aa2032c065046e09042968633005a137400f8131064e4fb439b823113ba030c2ec82a182fe0502118c02d0c66137411884bf10b205fc30185170a36104c25587f8846300b40a080d502b216bc3ab819e8263090c11b801f049e08c44ee90cd04de099407f80c5018e16bc90a86330532075401687d70dea11c42b284a5026217ec1e181e10542087422d89b921623814265909c854317ec103891b03fe1a1450d89890ec22b72118c02d0fae081c1188cc0849f00b41024231805a1f5c319820706760fd439b85af041f1d5c2fd85dc84032e742938b8082b30354061831a8283060c4004117823648f41c1406580ca16a2040c31b290901961a2834d00ca206c3274065868a0d3408b914b06520ddc1fa818702761ccc3978735003e01943598cb7097612d489188c50fea17ec43286210102031436f895b0d56021e3ec82748103097c3c74065868a0d3408b914b06520ddc1fa818702761cd404080c50186031c14c814b060a452c14c813b0166138c2aa801f0786081c1bb83f50c020fe42c5815904be1bd42388565010e129468d81e1141e08fc51180651e921b4c7e38ad715c50196103853f1362288c2c9806514d21b243f64065845a0a841a9814100c90786123898915be2c548758b0a82b302cc2aa801f22960f0c103878f10ae1f04043826902b23f1c22d824703c23f3c7e9847d1f9505662aa83c3040e05640f0906d03f62154345863b08b642720fdcf650dfe3e120f0c9b1043a288c345803a82b30f0c123906b0f7a08fa043c97312aa116a040c95b068a0d348a5832906ee0fd400f82070fea17ec4b985af048e485423085ea80bf11c49f389a6806b26a43c7401f803e0e4c01a835f0102093c100805f04620ee41dd85bd09ee0b6a02fc01f06be0e4c040824f040216cc02f8315048609041078535046e0d3c2b58347062e1cfc3958119022a4d04093823d022602ac115803505ae459480c89cd03f60ee41dd877f0f021ff427b86b10c36079422f8071010e07841e2838b0ac615fc438887511461f3c8c58159028e2c92043cf39111e0e5c446947d028e021a1c5ca6116ae2ab45f98c1112ce0df604c81631b4507ee0fd85f30dde1e2a18bc5e30c8e0ee41dd85f306f90c56107801f06be0e4c040824f0b660d348ac872f0e660ca42f18c790772248a107c01f06be0e4c040824f040200b400d834f027a0d1c397820e85af0c5c96e82d70b79083e319802f0c8e0c5437784bb041d093e00f803522ca0d7c146824e862b0e2c2f186470ffa) (q (ReplayFast.packedGroup 6 0x17ec1f2845b21624624294451384fe27ac13d442d885a087220dc72b02610fb625f857308250f964ae8bd908b6436c5dc42ed8bf618ec0ff909c841b1adc92f82ed0d51073e20d841f1801066e20e841f17e5037e3e8853e80af3e3412788f8807b1d1439c8f3922f21a3406f868f11ee32ba00ac01f002a00f40cd8057064e452c9f681170482086c0e78383070e035c96583ed003e0c9c12481590b4a452c12093ed027a4ad414081d3073e467c12181271faa08342a186b703ee13b424f86a50bd626dc50d89490fd60554651420d8b4a13d41f2822b041a144c94e843d04ca1264963420d841a2afa289c973136a083494e82a50df617aa1f6d14b04824fb44c3813d0486153467386b30b8627344334057833600542d28a6500ad0f5627a84b322f21d2c8f2929d1066174c36387150c360bd40f283d5148e21245c6405798ee015a171d03b20da3f9c83483ed20c9015e00a803d003e0b8c1158243091a13d402b8fd504ca12648bc88f709664a74363867509de3acc53a8849184913be614884914f112ce616884914f9015e00f82e30456090c01e819b091a0f0c7ea84f500ae079429886192252491c07a84b3253a0c4455f44b38d8e283a246c4f5047e26c45088f3d09190aa61548be2892f26c4508920f0a7d0b8e00f8015007a22a403d845f069a0d143998921268e0f0c3fa82e30dad117e298912904fd0b8e27a823f1362284413f827b05c644a42f5834f8d1212320fbc5430d6e13c20efc207092d066e277801509660904121823d046e08ac00f803d069e0c9c9f681cf0fe2086c9658383070e31dc06b8fd7003e00d40ac8281073e4fb44c38473233e049c3658207094207dc32e81df0d4e18ac39f845f10aa066c289865f1436174462591e48a272c6c62486391735144653b8abb18121fec613445f8e7623ac450845f0f4a23ea22fc73b0ed62024463887311e6308c55590e9171107de250898708e6049c10381f710aa144c6318c5f1436197a0fbc20703ee117c534831503fe286c2888f5c83ef1cec391861f22f22b0447b81f7184d066e2f0819b14e1144e3a5885f19064792288d18718d1117e39d831503fe46fa1a7c45f08a613bc00a84b3007a31dc120813d0232086c00f8243047a08dc1a745078c3e19f418a434f878608ac1a784fd076a17ec1ef434f8fea261c1e1820701aa035c0ac803510ca097c23984a10ba613f4836834f14d2215439d91be89fb08fc4d8853f0e76187c18a867d091913be90a845e89c7126407044c5a1fa308461e922514e1015e36b805706764f2a0f6c1ed03d62e5a259c03d13c60d1224bc73b10aa31fa246d1791092205c5aa8b8b10fe2c12230c7f5095a17ec432445f807a16aa21ed17911d623dc8b88eb308210ffe00b84a287f703540618080807b00542cf803c87f31cc40b384dc853f40a4825829f1c0d0a6e4d888631421081609486d9166108063fa84ad0bf621941fc403d98ee00f41208237002a007c2d18201068e04cc2c3858b053601f424c8265040a1b2c3b7837702521cdc144875a840b0d1c09982051f1a342425f8376840b0f0c1a387f5095a17ec43283f9001a08121fcc377077318cc0968b30853708041a3858b0b0e04cc00f80150b4600f411b829b0d960ddc92384c50c66128c1d3c4130a1212fc2ad80c302810e1606280aa8537005410083470b16161c00f85a3007a090c11b806506ee491c1e187f5040e13142518f1f049e1b5c1038a11003a037c4b94201802a007c193820110a2127c0324201807a0cec36141ad8bf60fa44af8ee080cb0f0c7c6845e807b0d14399834d0b164d1c119801500ca12844c5827f020a00f2032d14b069a0d14194813b087608040d6829b0fb209a438a82f100c90c1e1038855189a319463f92a485370d14194914b04ee4fc433386b3134106b600a8201093201f4901834d003e167c2c585a322960d1419487330e5e1cd421d876f060e1f641348385035a0ed41d386c70536104c36a800d11f10e9e2fd83c30ce20ee41c9c9b1142214fc33f801c870b0ca43998735019203541bb825f08261a646654307868a0d3400a85a30b3e007c100849900fa452c3fa858b06521ccc39a80e104ee056418d81ad019603641da83770c06104c25283c307be0784508853f0d060072100c34d002a162c1a28329040202fc0628377094609ec232825e8403452c1a28329007a09ec13f87d9060e019615d825e807b007c13d827f05c60c6a00ac01513ba01e403288a9047a00544ee80c3003e01e403281cf1152099412180ff018e4ed406280fd012e39a42d692150ed21cbc395873f068e04f44c3803d18ee08021acc477213d08c623e84792135080623886f5046208748369247043a1f2423883930e4236e42e991e5069e07ac52c41cf864e4fb4038c21b1001019600a89dd01fe007c9da90cd00f2030c05f80fd012e01c403285a12866073c193914b27da20041c08249045608dc12183770266161c2c5818305020fe40b2863318ee039c25f817f0f261cfc3ad84130ba61944227866301360804836409b8136087c2da82a10d16286c5cf81eb14dd0a860a38b2881371a343478bff01362c72100c2010cf2087e6058af9155230345c182f906b108063af88d511b6234c44f884b10ee123410f82010bda0e9c3b383cd2082422437e9066843f) (ReplayFast.packedGroup 6 0x128c3ec84030ac905b690a8113003e0f0c0ff86d6819b0cac1948735002a007c3eb816d0dc603240668fcd281e0cec3028251019602fc0fa82851bd20c6c13b4251801a033406580bf0122022c04792eb101a0a141f9859482db48540b6825108ca0f6c2d6425182da008c00a834d01c2099497582f100520cac3eb86eb0a063302123cd5b1f120554771416da42a005409c816d041711942d6416d802a4bac09c92150b5a05b424f81030d321dba0ffcfd5142105b619d827f003e0cac07080150272008c90a92eb05e200a437585030b5a049c11987d7002e128c20a816c838f356c85690a72166071c703416d878614a436b4023802a0f5c01140f182f215cc25f85ce8047008c00a832704921b2c371820b095618cc9f68117024e452c1208243046e08ac3d5801f0b5616a423a82c90fe20bb49da828f015e43840b6827d09c2051424c80f103a650d2078c4ab051e05b49da855b21c20e7c0de84a501e207fc848824704a6418437f90e4848f30ac62b916b188907fe123863d03fe197c14682510c2e07cc5d0425184a2250c0f98b84851b2fd458481470be106f631985650d52270ca3540f1851a4b3c39f877911ee0c3412980f11e1206f47d5430d90da4d8c25c428d848e18f444e885e81e31ddc47b889f051a418487390d5202a43940788ca685db008c8a58327002a1b2c371863304161eac2d582c90b524fb408b824307220e0c0ce82ed0932083c6f142ed872217ec19387ab0b5216ac36586e30956452c12182ed00fa128442d82f389761472176c249003e0bb410791ce85930d7c914428f81b24a52105cc7700460c9c00f820b00ce020a146c2470c7a462c42f420ba42a0a32041c3810d361dba033cfd705e64a52011c015003e1464011801500ce020c9ba801b005a00bc00f84ab0d6618cc35489a1097e082c124823d061a0a3c665825f04ed082e057829901aa082a041c06700461acc31980830d5209241ba82c88107006c016802f09561acc28a89a109760a649f880c50aae1c4a033c0230956008c00f801500ce1024206835908c6020a1acc46900ce103400a8409005e008c1ac446980ce103400a84090046007c234808286bf11942bd43598d521ae402f4083803600b4014802f0d52159435c8299018a035404142ed89461e0c2f1819e855f03140cf41cb8e5a1cac20941038e6a25b2033c01b005a00a40178023002a007c31980670d52159435c8299018a035406c8083815e082c301817e80cf005401186330d0248a41ac8103097e17ec23a840311da189c00d802d003e0f0c0c587d70942020c124823d123a1ae418e812713421e6c13b82af0396019c0ff90b121723f447fe86f905da442a0e5c9b10a2e14fc39d861f0ac61d3c7f688f2810717ec00f83c30316012403481270a0e019c0ff90a52162427485c8e050caa1be42658c0480cf17ec85d90a72166427c70390b71dc6019c282808301ca321c31e824703961ecc366889a8207100c01784a30a2608f408143598aaa008c3198681245200542018627097e1a441ac823d06bd0d662aa88ed003e00b41e18049085a08c42f6812700d108c61ac8231212e120c8514359a14e0d64859469191da189c00d802d005e007c1098513047a00d42f68189266117b63e485e9118e21cc2f64681802a100c31385aa8cf3381c85984cb213d040e25d84bf0c6600b401789290f06156c04a80c302062222011c015003e008c28ccf950dc5008e00a8023081200bc2068de90a3204c411e830d04ed1466011802f1bd2005428c857b08ca449424c827c8af7100433c440981221024371444d907a113479d88a30af502a635b941101521b8c0f0c63303ab0dac0ea4023a48e00540f0828d00461da4397872b04924b6411b813088a726c428b853f0ac6187c360858080470a3400f81e1002a114c3408023047a485424f83de8047008c146468596b62e641d08b188d034cec94b934f0d011a0e3e180d901291a062098737137a1b8a229c28d0c92005433c84430272114a33cc6270b51199e06280c70de9079e09486a30d2e032c0f346478e6a1ccc20981670dc51456319813085cf0b9c18d43df8e161bd43d8819e851b005414685ae83c308cc00a80910dc6100c313801f0c8e4b6412192cf003606bc115802f080616a42d5875707be0782283c9450a2d0f7e34c86df26ae097c00b886883c3145425283c30dea035417884bf0c060f7c1e189b10a7e141c0f0465d8ef6446c50846478e5e005404886e30806189c4f0420b84164fe22cac3c30076288c77190a70b2a42da31fc97d0d1e1a3458e8c8b173918f6441887a8913246424491f91ad918e66158f3d18411806343868d183514865ed8bdd0a422bac9cc8b748bdb18cc560844d1f42158420984bf0dcd17a63e48bbd177e1aec5b7939915cd178e082831a8bc312fc20945dd804a276a2ead14718c116f64378b068b7315cc62d829510b2036a2d9cd5b216611fc85340859362145c10e853f062e02122ccc00f21750dd620492ea839f26c450885170d1a107c2c1887110e6228c46e83750ebd066e0cd81cf183d165e5a98b87108a2c022c8c44d253a30b22bcc86f16aa20c45c54529889a145a28fc6b303261b64964451b96be31845cf8c652782317228bc93b15aa0e8c1d28ac688b70ca4289432d8e7a0cb464843e58aaa))))) (q (q (q (ReplayFast.packedGroup 6 0x3fc0cf420f94d629c451a8a4314da1cf49cc40e7843a26c428b841f07dd023600a876d071a0e6403c8237010e00f402f8f430482090c1a1822b003e0e6c26383f9034e14d420a80e7011a0a7c10387690e56025406280d51cae472c107429f896e340c3ed82c30da1039e11f821d136214fc18b9305114a081c4268457091638e408d91cb057e030c055403d846e0e341cc92150c5a083425b85a70bf61f0400f838d048606ec3b68f43066e090411b834304560f0c32984dd082a135c39b873f012e039c01e83e881cf42c4852847d216d025e4d881bf1421021e00a839900f2090c1cd8555048208dc1a1822b003e0e341e1876d010e02a40d3842d01ce23948bc90f9112a017c11880970a4217a43b4872d0e5602541f2844d01aa0ed40b089d880bf0b6c319805e834f0fe42c640a9888e51242be86330d05021e1218241046e0d0c1c6876d242a200c31685a70ca651242be86af14620ac203cc1a706920ca439980150eda02a47a1839907360e3400f830500f20a7c17180951baa4fcc043429f802a02a43b68f43034e0d2447f92150b6101e6901804f00f2062213ece5b1cbe11fc66141bd93620c5c4a58516834f16a40d38015015204ec09981bd0f1d094e9f980ea83cf480c4b484f0837b1e6c3b689c513420bc44d241a7a42a16ba0c4c76d204e13c2075d2fd06360414278408181d611c423780d9018e00bc04040a98b5e02a40b3d33b0691039e39d832d0ba102a62d48015003e1db41c6839b073216bc324921501520f0c09d82070fea02cc073852b0dae03f603f80fd27dd039e2aa80e7005e4164237823081cf04cc09d80cd02ce017c04a8377018a03641fa807f0f7603aa066c12903ce023c4d040a9847e087429f845701520d2439983290656017c04a80c501aa0edc0588181057d02a610e853f08ae26c430f873b0e9e0c5c2aa8085027604cc9b188eb1156228433091f10d8e10544d0808f02521aa43e0895500fe031406180c70bb202540d0882b0c89025e0dd8443046102361e182cc802b31dc00a40678a9a018c25191cf28dd018e6f1914926a9014e137829e804709f40344015811a0c9c00a86cb0dc6008c02985a5019a1d6c8e792cf1bc6007c8a582370fe24fb49dc824104860924129806707060e040b8829509ee0e0c0d18171022e0d9c251807d04de036c279806320d241b41e68b4c80c7025c5a685b500c60f3484289bb207e0eac7bb409799024224a0e8f7b07564102033d3b500ce02bc0de4053811a0c9c9f68015022e007c01193b90d961b8c07880a90ede3aac04b86d7276a0a3c02985590abd02a600a808d27da04bc8a582410d9604a437180f1019a0c9c00f8023048609243d5839f07020a54054876f1d56025c34f84430ed2067c396831b12ae104a054c08d002a1eac2d6408d803e0f0c0668023002a0abc96c8347045608dc1218241024e04bc09c80a90ede169435b87d70886039c0c486e3229211b40468091017e059c4ee869d034d062600a82af068e04e401180a90b4a4b64121876f0d6e110c11b8249019a18cc02f83ed003e005415783470272008c05485a525b2090c3b786b70886033411b82490c66017c04b8241025e00d40c4835f0d21025e4ee809712d220da0d3c6d7034e185430c906b01d60c4c2f240e78a2e26c410e841f08a502a600a82af068e04e409792d90482090c11b822b0492007c1e180cd004602a43719149011e022c05f80c90196003473e816706361cc424b940f0c0a1d0c10540a9825e1d6c09c92d9048613d400f8127048208ac01491cf259e039c0548743118e239441e887321f2228c28d825123161042157c015019a1ccc0b386e300360d641648329065605fc066873302ce0054371801b047a0c1419d8023055e18540db42af856a02bc02482ae86b31cbc3b4835886bf18643d14359802a2424066873302ce0d6421585ac86b30054066873302ce1b8c00d832904c2144c03e8359097e44cc24c864686b3005401180cd0e66059c3718329003609841298909003e0d343a18a1109ea049c1e1825120da10f4154430d85ce4f5413b42e38cce0b8a176cae10f6a2a52171c2e701020bc413a42c9867608f4152c32b00d20c14996827d815e030c0c442618a261e3c1d989dc819b007c00a8023019a0c9c9f693b90f56485431284f50fea049c8a5824104921b2c37180f11faa09f425585ad08ca19d40b6825d04ca09841c1838102c205c40d184f70946041c20189150bd614742e9828d188e2c348df428d8ace16ec44291710afe16f46169153171909f600f8023242a005406687ab22960c9c124862527da4ee436586e31faa090414685ad04a609f4232816c84fb1fd413e428d8dda1bac3fa93b901e213d4115839f07060e040b881a305020c0430285ad09ee01f408382f512e60a1615289b484fb0e0c36b817100fa0c02129c4270d6e12d42a184e882db4ed49bd80af24c9033600f8023242a00541e180cd04920d1c312813902da1b8c047808b017e032c0068e7d0636094c508829f126d094e00683c320da1d14006893f0a2e26c4448896e84a32514614420b853e26d485b416d802a03341a38139242a082c00a80cd068e4b6400f8023242a181c0b6826504de23bc0ff83c305c505b60148015019a0d1c09c8249004648542d6816d03f207f430c812d0602) (q (ReplayFast.packedGroup 6 0x2c21c876d067204cc2c480a881d716ac00a83990086002c2188429003e0e6c103838d0eda200c316885101d60d0c0c4849f198201b48e580d7210d03ae00f83490c3a0dda04ac23f1092145a021c043001600542d187690e561cbc00f839b0b4a0e6410392150eda44841c683c3019a01f4075822b068608dc04a80d5239613f44fa40eb803e03ac1a48547061903361ef86ab0fb20ab413d4043819a007c00a876d22420e341cd804304560d0c0a784f522f223dc4758819107a228c24b8fd50a3613bc8c58b6310c22c92040c22b0686125c0404043819a059c0668043003e002c00a876d22420e341cc839b041e480c03d92010b3e04f427a812701fa1d0c09384ef096610f416284ea841f0054066839b044e010c0dec59f00150336021800b002a1db48908803037a0ad4066820f003e00541c6839b0016099424c82010ce9083e00a839900161db489080430736033400f862d00fa200c0de82b5071a03ac100c6c7040213d47ea929d0965080611f851709a62842066c0150eda200c0058043037a0ad4890839907360e3400f80cd03c30624115848d03a20f0c32541d182361f5c65f91cb005a047c2e580d703a2491426041bd8c5a1db41cc839b071a007c19c83430b3e033403d807d027a014c0758119061e09da066c62d100609ec13f825d0fb2056427b86ab0cda128a021c043019a053c2d541a79cc23e1c0ab8d5882cf0b241a4414f857e163411b824107f1033600a8043019a16aa07ec51705361a5450840eb80a61aac3ec8276819b0ce43b6813b0266161c054c75b0e6e18d40664043802a1db44018043015208dc12086530b5502a602182bf0b55014e9f9831a808716ac00a83990686007c00583390c5a18743b6880307360e3409d84dd06ee11941fa81d50826118425d804300fa26ac100404389463c0413f403d91722842005c015007a014c021800b04a619241cc838d003e168422180a90692090407340a987320e6c1c6876d0e6a1cbc399832903c1002e021801f002a0e3400581bb04860b32021c01f002a0e34005805307321db40548043068608dc0758e570ed20314395809481d70874040c3c30c9600d48e540438152007c00a838d0016087402983c307320e6c3b68043286602041a487330652025429889f48103480c295804b01f9010e01e80a90b42002c029801507320e6c1c6876d003e010c1a48733065202549f98080808708741e185470fea0fec0d080eb0562010a075c54706a6185429885cb0e620252021c7f5130e08741e186d72412185459a84f10982010a054c01f002a0e34005876d224206ea02fc14f1e2a2d1c238400b803e00541c683c300161db41cc823700a6017c1218241066e02a407381bd0462059c00f8015071a0f0c005876d073208dc029805f0486090419b80a901ce0e6c01e8343037a08c405c82b1037a017c1e1811b01d6069c1078a5c834f41944e3893481cf14cc073844282cf03fc72b40a9807a0054005834300a6007c1c68399046e09040d393af066e090c1cd876d01520fe42d0875b03c203340b392031cae50cc24e80c3024a1f7c2764167806a472c09281851a06184c408400b8586002c0b341e1996e025426b84b1096e0a7a005c03d0586002c32481e100290b6e4c3898e84a719240f0c399071a16840f08442844f151c289400b85861924029801f002a0e341e1839907361db40058349057e1ccc194832b037a025406280d50296080c4fa408185c6328413a400b807a0b0c3248053003e00541c683c307320e6c3b683390b4206f4005808111de479c025861b027a01fc08c87e92735020647789d50461002e0de83c30102002c12986ad0fb24edc113425385c6143c31a87c280170f0c0de80810016142494b86ab04a61f642ac810504e9094e35587d904a609d2005c6a100160b8a161c2c3059b39ec16642d7a25220da005c6a50016096411442cd859a014c00a8399071a110c164834903c307844c742cd80a60b242c5834885870b0c029801507320e343b6801f11da003c1648349039e0b6c017805e859300541cc838d0eda007c3998329012a03149f9830d194209da0e7c3c3024e073c11888ef122d0b0e00a82bf026604ec02983990eda007c3c7879b1342199c03f83de857f1b0c1a442b58f7e1632158c6190dad03ae30c818e80a7234402992150b59037611f85170256073a03cc0eb04fd014e01e80150eda200c316801f242a0e341e18399073606ec03c87bf0b1a105406e822b046e0cdc39b873f012e06242eb87c109be512425884b709ae0a7c73486ab061e0b5c02942af8e761a34280868b18da2ca453f8c42853f0354298855e80a719442d98053116d06263168a311cd21aba06ec01500f21db440187bf0b1a007c1c6862d07320d243978329065632dc3eb857d0f82013c1aa827f0dda44a46604079802a1db41a1813b071a0e6419c807904b61e3a046cc0114de318455a8b9f03d60be41f14087810e0ea41d28b2e810f2b141d18ad280f318b440184dd00f21aac3ec829927e203149d94079861e1e3a01ec087002a01e419b8241048608dc1cc839b071a007c01e808d01ba14cc073c4490e56075206ec22b01ce1f24290883d1146062406e8e00831325748c58a5316822bb45e48be705ba2f4a073c22b01ce1db402f83c3046202e40c480c5020a) (ReplayFast.packedGroup 6 0x59e347868d0411053e0988119823209e2098c62d04b61f64335857d0d61046600b8674822310043e08663000a111a081c62d003e084c4e785870f82198c33785fd0d521ac413c86b905c20b5c18d40fd883a0b92072c00306c616b2066c73b26c645f440b8ae110c22cda054cb6714f22ca461483251885028660f8c3b16be29bca168b9e812b00945f48bdf16f64db45524091828e2caa043d3b5051e1562042c47b02223332034c39b054a0154034408180060d8c2d740778d960ddc3e64067871a491a023c45510010056472917d23de0dc459b400b81ca245a001c00b003e00541c683c307320e6c3b680cd0006020420a8067008e01dc2a29199086a109c21887dd246e0c6411180910ad60d2425b822b08a209bc04285a50ed2450410380a1010e41b40d394630dc1021e11f85170256114a042c431071a0f0c1cd8085010e07443254087886216aa03bc08100060334005801507320e6c3b680870b5201dc05480fc810f002c0018067008e0204066801f002a0e341e1839b0eda131c04385a100ee17fc103813101fa488c08c823f043a14fc1fb811b1955021e040800b0006019c023843f098e033400a839907361db42d78e350a921d6c3df856b0e6e1c3c3508bce80cf090c93787330691011e0058047002a0e641cd80810006033400f838d010e273403385a5040e127c21280fd0a6a08dc2eb851480cf020404389cd0016011c00180cd002a025424f80fd046e090419b875b00cd02560438081139a002c00a8399071a025463a802f0806145204ac01f002a0e6c10380810006033421280fd046e025207ec45b0691021e0238081093e011c2d180150006007c1cd859f010e081c1c683c32795011e04080cd001600543b68077008e110c22282430a25011e00a876d00160334040807702620e641c68047153a4164a24851327e209042eb860e812b0cdc4614047848609140234087810210540668015071a007c4688a888103000c066800b002a0e641cd838d0102040c07e87690e5e0d2404a84a1010d04c6388880b033d02563b687dd01424d5a043c01f002a0e6c1c683c30006002c0408399019a040c07e85a5012a1da4326872f069208ac0438119840e4f2a043c23f0a2e26c409584530842021c3428b5115f61ea45c241038a8a46649bc83192406488c05580190a2503f600a839b071a007c1e18399019a000c005864d01020254042876d0b5649e4964854d0d8e18a405084a326ae01ec134834920da00342b58103097e418c1e189f503ca03f44f28ff7078903f63a290fd098a518c28840a1a7b222c4017840d0261021611f8517025603f2040c00b0c9a000c066801507320e6c1c6876d003e02843b4872d0e5e16341a485a900be021404081190a9213c491184d082330f0c96881188103395c1378080823341b407290630232192c08d86290c3238aa08cca4d07c22942072c0e51aa2120484b40e5890e11e46a940a1803e00541c6839b0732002c06680950b5206ec3b680a10a9213c49018360814306ec04f83c30142418c0cd86010d0e20fa050c1bb013e0f0c84f81bb0e3e066a04fc3170a2e26c420f8040812b000c066814e800700541cd80030686025406681890b16000a04ac00300b200541a180cd00160e6c3b6804700cb162c16d404784722b3403f8512808314fc50881ab1361000e00a8343024e0334005801f071a0f0c1cc839b0eda4cbc03285470082181c04a84750b4a49e4964854d0a264bf413493f10d8e01ec24c821b0eb618ac350800301fa011c49783c307aa41a487e9463079a3022023d09f1fa642cc7039029008e03947dc809e812b00541a1800b0eda02540258acd00fd025600a8343073601942a380cd0a25010600a839b00ca151c1a1800b019a007c1c683990b52144c901876d265e0f0c2d587690932128439f87dd246e4de4363825f012a41b40ef906900823fdc87f8a690a21010610388551efe373c7aa8f810cb20102032c0150686002c066876d027601942cf85a10eb62b343c7807f0a26161c1104065802a0e6c09d839900161db41a18acd015604cc9978339019a0e3400f811900ca059c2d183930141059e3b688ef0e1d02861e18587040a0034836406580ca09fc13d81290f3602844d093d907fd04663c7807f0f36019413f85131342183c2ae802f0dba27549bc8213098201b41cb40cd819a0054005838d07321b6415d85c30fb24692066c01500160e341cc81928153090c12084430892100c5e740818aa61c5a03bc04f093a4b7c03f40439aba42d403b90b88017033400f80150016010c054849f0b4a0e641c688d10102002c08c80cd002a0e6c021818902cd0466005859f0151033605481bd003e00541cd800b0086127c2d28399071a1db446880cd06860782066c8d10c5a00543b68803015206f40058043003e0e341cc839b019a0d2439a872f065632dc486840318ea09fc22f815902963302066c8d10c5a1db4401839907360e3400f833900b2261c2a3813d089604642a187c5041a12c414f82990d560c3c13b81590c4502a6021800b002a0e641c6876d003e02a490a87690e56127c06641898a8e03aa054c0a90b5503ae24f85128153007c00a838d07360e64021841501d6002c21b8a89040e0f0c05489f5003e3cfc8e5885101aa05641a4845109c102a600a804301d6))) (q (ReplayFast.packedGroup 6 0x427c02282a301c60844167822f0fde1edc407821922fa0bea005c01f00060d8c0028027004a002c04080650482022a04dc33d248d022e032833d06661d6c8e7924728dd019620a8025001e00241e180411ab6398c9d785b30c32055a012c5dd0c6e06ea005c0250116009c0018363000a003c00f809b047a0e6435c800906960f0c39980d101ba002c03289d50a161f0a04dc025004e000c1b180050102007c04d8e1b0172521c35b853b003609043e1846d00121cc41e1858d01ba002a04dc00f01c24b44004809a81c31adc1b04025800a000c1b1801f004a009c0018363000a020400f80e101ce0e3419382050b59039e1e18f150016186406e823f0b1a241c0c78571030d03860078213013600244c285ac81370f0c00e80659ab6427c24290b2804f000c1b18005003e0d0419a833f004e012c03f80bf0186031c012806505b6162421d807182522cc2032c00f08e2019421d81290eb6273a032c071039d009e001833f066a0d041b18005003e009c133879b00ca01440438025015602cc05c86670d6e0d8426f86ac810f1ae416040658f36003c564803b004a01943cd92470136266404383811446002a04dc79b0816269a013c00306c600141a08279067e007c5328027004b0af40128be916f62fb45f28a57012f07ac5be4027a48e009c4cc876f020a05241f9402792ae2754173831b01b20b842b2846c800b02040018363000a09c41358027073643340c981b706963f340fc81fd06022d62013c003000a09ac138827301020d8c00f8026812b2be45c183a51819020e33c90b3209642ec37e8c0a804f4334013805587320472013c62d004e002402a87350e5e0ca41958b5901c21bb4a2a8083009e15f4200925f088d020e316930b0052006c32985ac80ab0024866834b0eda0154027849d01ce01fc07d85850c364e6c1278a01088d015631685ad0c621632013d0cd0096479c19a833f12d201fc05f80c3276a0154013858b01cd009e0dd93b50b5a10ec2c3802703fe08c2013c0c7004e11aa02ad1ad0c5a1ee4400821b08aa04541bb86f302ca12fc2c583770c5a104c227866300aa02540418053043e107404d85f1218a0a82041c21f013619e202ac16901363ea2002c0f9003e000c1b18005037a02041d7839b033e3f3404184150c5a040c1e181bb00aa08ac11b824104c60ccc08886750e6e1b1c37686eb0e7e244c281809702c2046c0db824709be40040b3820d1396186c2e981891042209440c88fd0cba2ea443f8b2a83130dc4a23872516522c7c3808af880ab007c0018363020606ec00281bd01020e6c0cf8fcd01060d2c21d831d0e5e0ca40a780690fae4cf40b080550bbe05fc97585d30c2a1b1c04281671422272c1b88821104a206447e865d1f3e2caa02ac62d1f9a006c02a930b036e09743ec8503082e4282081c62d003e000c1b18005037a02041d7839b033e3f340418415064e070c00481ef0e6e08dc12082630e7e07a40888675098e1b1c37686eb267a140c0b881b70c0a519c08182bd004a2f7c5f682831799040e081822b037e02143478188837b020c22182f70009067e0018363000a064e09c85ac829f0cac194873307363f3410684b700d103e6a1c800481df04148709335063503a655a80530379027601c80e48107000c1b18005007216b2029d2a9173d0016119800500a603e40408fd500060d8c00f809501060f0c508848f013a1cd4195833101c24bac3b782670fb2184c34c8d0901dd0276002805301020394001808301d2123c00f83631faa28441e1809501f21614309809d046e09041368263067a19d43b79247208a1a6c54e817f01df064c105409d803e0d2c3b6809d023103a6316801f06820cd409d81330b1204440a787368107014c0028003003e0e34193848f0106002413186750ede1adc34d80870701020e072858b0009014e11980050c5a02040728fd500060d8c00f809501060f0c508858b00a61cbc1958333033e1f5c33b85b304fa099c3ec800d13a223fc4e4859302a60712029c0e5000a000c040801f06c63f5431680950b1616140418a11078603a42d98a9b00a6090413682630cea1bb47348193049e03bc22341939536274450883c3055e318427c8b9f05f23232029c62d003e0d2c3b6809d04f219d402993f322521bac07b861b1c564e6c2e2880d00571a949f8802b1a11027631687d9061e1aaa041c00301ca0c9c36581ef071a00147ea8363003e162c004824104c6161408886750dd6020c9da937b22aa02740ec882b020702144be8488800b18b404080e51faa000c1b1801f000a0f0c0dd8a110326002c1a08335067e040c64b87c1005e15bc3b7866305be1ae4107c6b127e209e2002c08101ca007c1c6832703c20814002420984b61ee2102c76f0c261adc043944d07060e04379869f0b1a172422a41e1864e1b2c316823d07ce28ec148830b132a0c02002c0e51faa000c1b1801f012a000c0f78327071a18b41b1801f0426113c4c287c1139e19a433780050d6209e432d82952252087c2da8021054205542938fa4837b31847188b9e835729bc1688b9e82af055c7c4419f8802437c5a3846a81d318b4200811108d6105c00c80e927cd064e31689070b1a1cb42b7930b04b6098c12e80bb0eda0e6440182570fb2194c23586ab101a017410984db081d0626244863f18c5) (q (ReplayFast.packedGroup 6 0x14d419791231172087c1e5802102a616d2019c38103b20e1a014cba926e22e42005c233001500768bc929d102e21845b5400b8086000c1b1800b02720cfc19a862d000a007c00e807d04d6012424f84a1093205ac33a85ab0e5a1cfc3638029006607fc01bc8b900c900ce1d8940f025900a636593b924ca0c0200ec043001604bc09a813900060cd41a0800506c6007c014825b04ce097402a801d053201dc09c84f5026a049c25189930fea3f5450882ed04a238c45548aad07122ad200ec005001600a412d805504ba000c133804306c604e427a813503160cfc19a8341024e194400f86cb003a03c42d593b902da0e0c0b081a302e213dc08384a30602036c8e784030a3a1cfc2e988b900664ef4586403389ea071c14691bf188d00a6021800306c6002c09c84f5026a0cfc19a8341024e001400f827905ea00cc0ac85ab006e10542258405239e124401483b90e7e19d40fe80f70d8e06cc0b0803f009a28442c8404d8a52013a01fc94f007e22e458692ed008b37bc616403f807e13d42c8403fa2ee43f446a886d0b064d8c61040378016000c1b18139000a0cd42d58341009a09e4021801f0946119400e8045007e00dc63e8615102501163fa803305ea04e419f83350682049c316822905260a0475f91290366058404f8669008a284428b874522ee235443684e4808b13d4123808b0e8a011204fc6730e7e027c50884cf0a2d027e27a8247008a022a04ecd571dbe05547c2408b8ed6445c4128373166d01168bb88d511be207c4368839008a0dcc1e88b4b254e2cca00ec6cb003a00da03bc44b0262473a02ac4651bd207d401b404d803e09e408c8017020a11940fa808b006d010e02880028017000c19f8335068218b40028363001601f4139826b008604cc923836d00aa167c24f804d0cea1dbc36382890d321a6c114807706ee17f400686d481231a94114406580ca319455f8c6d010f4db45d44065a53a1cec38d8c3b06f22c7a021c003001609ac139800500fa01ec19f8335068218b41b1801f0c56086c39f804306da015427a8127009a19d43638065010e28444d8823f069e3ea2043c4f5117243fc020406589ea0e0c1cf88b90082011c3bb8563100d010e002800b09420014005849f00060014005807b04d609cc03e83630086021c02686750d4a46ea021c0ab03ee16aa005c043003e000c1b18005067e019492380ad0c5a0cd43fa813b0266002c1e183410b3e12544e78f1f0e7e1dbc35c811904b6099c3ec866b03ea05fc01e88b9060e06b417681f30199022e316825b04520a4c9ac406580060d8c27a801f024e3f544a280468087010c2c58064810345e488b91e5102e210a032c0030c5a0cd402187f50266007c00583c3067e0d0400283630946113c2cf8587139e0b7c39f876f248e09e435c815903020ed401e81df117206b41f48075121e087a021c065008501fe28b8fd914210196001898700b2112c028c33f248d013e8bb88d311be205441c90fd07a2210a021c003067e29940214047804e30b2022c5970d1215e2021c00306c60014251800b067e007c92380451faa28440218040808b0014001833f09460d8c9239471089e007c00583c30e3e284433c821e807f18b489c912305be198c107400b80060cfc19a8341000a1b2c0058059003a00944c382aa804b10a41bb401d8c5a0822005c1e10d96000c19f83350682049c3168005003e0d8c005801d094604642cf876f0a86097427a898709ee009489c87370e7e22e402080270ac600fa012c17d20fe173200ec005092a0014232844f00160784093801f00060d8c2cf84f5003a225c0128fd5043e010402180530712009a021c003066a0d04093801f06c6010c16f827905ea1d2c27a803f222e1c9c5c68423173d010e27a81270ac200fa020ca7d157e2ea40f58310807f2b04013ca61160e0d445c6402583c2001400584650b3e007444b844f00060cfc19a81170682007c1b1802505be09e497e803307020a54894871f043e19e42f88053004e0b92019d3b521c100960f08005001611942cf801d112e000c1b1833f066a045c00f8c5900a200941cf838307020adc7d480950be202440298897012a1dbc34d89670842432c3b990c6804b00140f0800b08ca167c00e84750049009e2108966804b000c62c80510066181c0f0833f066a0d0400f876f004a0e0c1c08fd31ab642cc33c82b70b8e1a6c02184fb115900969da90e104f209741e492cb03a6186a00ec003067e0cd41a0801f22720b7c13c8159008d002e0f086cb00060cfc19a83410c5a00141b1801f001603bc13c825b003a16ac099858706ee491c1d3401d892a002e365862d094611942d5858706ee0b7c3dc40058102002c1cd818b00060d8c002800f003e0074866827304e209ac02a8193004a06dc0da8009069607e40fe83c31b8a01fc02780391c02027c7e9909f20963ffc70382a30422274c01f401d8102002c1cd800306c6001400f801d004a3f340138045046e08f41208333008207a43ad91ce808b00941cd8009046601061e18415001e01049d785b3200218640db4027813a002a00ec00b02720392005c00306c60014007801f004e002c866827304e209ac00483c3003a105402793af008201fc8538fd31c0e412c7ff866704221f9c0d28598803b0f0c00e8fd31926398c703904b1ffe) (ReplayFast.packedGroup 6 0x13d4014402b956a4ce45cf4029942203a4023917911d61dac3a48817106623dc450882521fe3acc55e8ba716522d9ca1887710cae23ea013c005003e1b2c193802b004e00a42cf8039042a10a421c82370b1d00a6005800306c63f5401b82a918d630b4632861f062a00a431b40378056009c00f80411faa000c1b184f50016011401b80470cfa1d245d38b29074a25dc8f240479746319c5929397157100de00f800306c600ac7ea804509ea0e3419380370016011c0148009045609c404281e507762e8c95e8b248053007c00183630056009c7ea804509ea002c0938eab0051011e5568c29160e4e5c5c6404589ea03a2020c327071a05e4372814480570c9c00f823d05220f9c181838e804f007c001838d064e00dc005800506c6009c020802b1faa0024138859f040e021415480450e7600f433e8042808b215462e8c61163e213c5cf4041803e0e3419380370d9601040048907065e10a429a40418ada042419386cb00060d8c099807080570c9c1c686cb026604ec0a0812900660a5c0154027803e000c1c68327006e002c1b184f5004e002411582711faa011c02082a918d60eec632404181d20104021867d14f22e9c1a88b2880872e8c53a835116490106074808503ca010409592470051010651b92bd148d00fe1548f38807b2e9c59489f3257900de08d880103ba0e0a013c00b00060d8c00f8067004e3f540204027824e13d47ea802701d2158c014879f169900ae26e8b30805323ac01488a118ce1c1c605402991ca23ac87c88a122e200741ce84210b3a403a00ecba31706108491f401583d628b2005c233001600541cd8fcd0c5a00140018363003e011400e82370482098c19980290b3e00e41d7892b08521cdc01e85350e7e1b1c0bb803711b22842014c01d00060ccc005801507363f34120826d04e208ac0228005003e0d8c2d58043035e4cb401486c70dda1bac01f8503036e519c251841500fe13d41e18247009a00ac630844d185100ae0fd80550055013687e8fd90c7100a600a839b00060d8c00e833300163f3412085ab00864cb40b081af04c60114002801f0cea469423284670a6a05dc0b786050c3607940ff84f51faa45f4014404385ee005200ec00b002a0e6c7e68005069600744288038803b00541cd800b06960014001801d04d6138a00ec00b002a0e6c7e6834b06561cbc18e8735000a18b4022804d003e000c1b180430ad6119466590a10d8e1bb43eb85ab1226140c1528161036e12fc4c98413082a01fc27a83c3013a091c29e804f003901560fd86ff0881007600e929d1655013e87e90f7009e235437f881f13ad010e005801507363f341a58735000a011400f800306c6015436386ed0dd616ac28181b70146036c1d8804280ab006c3978fcd0c5a19cc97585ab04ba1f642338491122622fc02e81730146036a026c39b06960cac19481d51f9a053c018807b014d011600a800b000a007c3658009046e0904022859f007210a42c74045803e000c1b18005001600541cd86cb001208dc1208eab0faa0c9c0f7826304da09c4115862d08ea13d42d5860703d24cb4232816102e219d433b946d26f604b4363873f070207f42a781070502128c0498415006e22e4586809500a6159c02287d31dda4d4c04484a710e221ac42e888109aa16ec0e6837b050900ae70f8d56804328f41688b36802b08cc005862d000a000c1b1801f002a0134010859f040e00ac11b824104e209b4131833d06664b4401e86c70dda1bac0218f8d0ada093c03685c10ede075c29a94090d32041c0bd85b7054d00f60fa867509ba0152015c015000a000c00f8021001618b41b180650d8e00ac33580431f1a15b4127890708720ff2015c0050016005401080650d8e167c001801f0c5a0d8c040827905ea0b9c05f80770ada241c015843910a208a4320873f007a0f0c0ef804f003a445c5704077803e000c1b181ff00ed020624f84990cee1cb42c640778bf6007c001820707860d8c13c82f5034e0fa43a2804e80cb18b40fa80650fb21aac3b6834b10a202ea032c6730cea1cb402ac4910b19010e0ff8042809b18b400f84310d6e131c2cf89070b1a200c3ae82070bf61cb42b892470fae14d41c683c3030e078c02686ed060214e403e80a5094613a4329866d012101363168dd50fb219ca021cfd500c9005600a801f0042000c1b18200802b007c010800306c613d4005862d000a07d42d58043009a08ac1368263091a19d433991a508ca1244396873f0a6a015445f88b9008247942e9861b0b9607940b0917d002a2b8418f8b3680ab1cfc96883c30456123427a82811cd203548e5940902c222e402080830ed6022c87f88250df60dcc5b3404d800a008400183630c5a16ac02181f5003e002c02686ab0eda0d2c19592eb199615ac3eb84910932125402e850d0c36174c02a84f51faa46fc020404d800a008400183630c5a16ac00f800b0fb22d6433a8673234a0d2c24c873f0eda09e41d682f527e644a40e8861b0ba6013402ac9b100fe021431d848c809b13d404040438c5a007c35b8dd50fb219d4248849903ee085c13c8241070a39a2010c01f071a0c9c01086ed00861a6c4114043870200cc1e4403f88ca198c09185348043007c001836300160024138862d0d9607bc03392d104c6001433a8673234a113c23284910e7e)))) (q (q (ReplayFast.packedGroup 6 0x35c1cf88bd079e259200dc72d0e56006c2c6859f0d5e111c25d90868017047406e8635044a158412686a90d8e1cec0058ae117462cdc47587510c3e22ca005c00b0e7648fc4608f0f01e62aa208ec72d0e56006c2c6859f289241642be82990de21aa208cc01f06c63f54046859f17bd04564a28c1e82231cb49a04107802245e408287cb0542056a082c01122f245f43e5839f02b60e0ca21816126ce1fdc533410394f202646d240ff80224d9207dca6f03d603e661d8a6f16be207458f402180422e7a071c0e316cd03de396940f0e561dbc2f785c902fe1a7c11440d181a22a52078c7e1268103be5548ab9155a250c55a40ed8ed6184441c8e5d056500ae093849b024e036c27a9179117a00541cf8383022a060c965878b0d8e002c01588c1133e2aa42108aac802b38c400a917c819b45e4066887915c22e448b18b9681d3081c39d88550eca2c7a066c76b22f220e443c80cd150e2ac48b18ab281cf10bc47640e596ce2e9c071cb290f52315206ec2990ffa035406c86f101b903867e682a4803b2e7c00e8b8c81bf004406b40dd998a1e32051ca7916ce028c5d340a993fa02a206dcb9f17462e0c4a18b8c81af1dac8be88391cba2a3c1d08a8681a724944bf896113361ebc4f440d1948e2e0c01481b8819f2a545478a87145a1ebc55840cd80223972010c021189902d655c87c71569028e59487af1885006e00d872b014602ec16c86ab016a1e2a05dc01b00321bc4377829909821aba05bc18503b2076c3c440b58ffa0bac1e0802f1969029e0538a95151e2a1c516881d1561029e0538c0b019e2e0a053c0a7019e29e462182a106fa2d9a053ca4715c22cdc5c88099014d02b644381a3058d02ae2208e3719fa054c74840a782c636fa052c7350e5e32dc20188290982514c06b84ae81471df44a686a8812f15d42f0407f80f608dc002807300fe025a04fc6b305d239a204ec6b30db63e0c09d813302521aa44d0914b003e0fd41ec84bd06ee17e4149862101b61c4c07f8274812f1acc36d809700e61c4c39593f1124d01367c1804c80ff1cac28a807f124d025e03984a90835025636580f10dc5024e0948031259e1aa435786f1053101e60f38078806f3e3401b40918b16017c209408b8bde372c9df86e3005e006c0bf405b80e2016a035c7590dd218b433986e90eb201ac2a0878681131acc00286db003e0f4c63b92c90ad20e3419f80730e5a1cac2c689270d5241649f89218810f01ec00286db0106209c2d740838d661b6c039872b0103249c354807f8d661b6c05e870f27e200bc254407b800a3e0c00f804d87b217e42fb804c80ef214c01c8139073610a442885350695016e2f7815f0ada093c2e589310b3e016c0d081a9289a505a02dc9070c5e416422380d502b2097c02d40738db601cc3c240718bde057c20c81c1161d01962f792b502fd01761ca838080ab18b49134053800a0e3406983bf0d960ef436d86b30e1e15442d3404f84da02f2026c6210179011e31987590dd2378c3384045848208dc365801f00724dfc2c740138ffe05e40098736808707ac0ca402784c651da002c8d1000900460f981eb14cd0016008860b0009004600f8003004e010c1b18a1113620014008851f01bd010e002860b008e0114002800306c6010c63283d700060d8c4168a7c808700141eb804500060d8c0238043163e20b451b4043808a000c0138047000a00441b1851f009a0d945168a6f008629d2026cb5f105a28f2023c045000a0044013800306c6007c359911f008e2b2c27386c5050206ec3ce804d16421c7457d404d9c0621140f58a3e808f001400886b3223e0114013851f008e01345908b2714722a64760404d809a014c0278a2f14ee3b0490788d51076237a029ca71009f07ac701404d96ca2d8451f867f05fd011e00280450e8a1acc39c88b5257e43fa022c0050c160014359911f008a007c0018363148e2e7c0138b3717522b8400280110a3e2e8c39d8a7f17220c7c3a6873b0ed647946d888250ba615844c640458022009c002801f0f3a2e843058ae30e8e147c9698ba48087187c39d874d22f21dac87f881710662094a188771009900f63d48a8e80432c7c3d48b5e802300141eb800306c6007c01383c3000a1bdc7ea8a1103be00f401091790ed6205c4128045063e0dbc14082bb0086187c3a88357008e45f488b8a6901da004487f804d8cae0c52023c207175200a487f86571f1101165709373162d010e0218c6a808339bc666403f9f42160c2108bf6807b014c0d5403782521702019c38700661152014c1ed148d009e05a800480172ae40058a74800b2344002400b83d6033a002c00b000a007c0018363004e0f0c01b803f142200a411e83990d7220d405b859f03be0084026803d008a011c027873b22f2010447b8eb31649013e62e809714dd011e5678b5f147a1cec1a8404597462e7c5708b370d921ceca3d4029808a3184636873b00510116508804518ca021c55f404580521cec28d8b5f156a2e7c1ad88fc807f000c1b1800b0f3a1d1401f4037804e002c00f800306c613d401b823d07321ae47ea8045008e2dac026cba900822caa023ca1107321ae427a8047174e2ca40208b66808f13d43d340458d7213d45d18b2516c601068bc876b1066209495d403780060d8c27a80270016007c7ea8a11235e) (q (ReplayFast.packedGroup 6 0xe24058cb0716ae1ea460b407789ea039404781c926d20312031c007004604bc09a8139066a0d041cd800506c6007c3b7806300ee505c1af81730fc2372c2f785ad02fe13dc12c80f680ef17bc0ce811111c5018e00280831faa0d8c00380230272049c00f8045011e018c6058b2918ce2d9c6308c290ea2187c2b1884680c713d407789451c6251fc5834045820a008a016c8f31719008e003839b14ca001c011801f073601143a0836300c60ccc0bb802c80c7001c1cd804506c6018a022c023000e0e6c002801f008a002401c834a808b001c01180050bde4efc1cd8fcd046e09040bf40398bde4efc39a872f01e1008e0038363004601dc01c80450b5500e603b8363048608ac01185ab003e3f541b18007000a00e420a808301570084058914680ef001c01183630736018e1a5832b005b16ac1b180770b5d008e00383d706c6008c004802d000e0e6c7e68241265a05d429a826d04e208dc0f78327000a3f542d680c1036e519c30d85d301b2128c055806281b30014003802307363f340048241265a05d429a8fd506c600b42d680c1036e519c30d85d304da09c411b81ef064e176c055c77d010a02ac5948c431b6a30a2055c0ab14361bfc70f8f0281830c9c9c8839b1f9a07f406083bd0a5e13dc37784630be60bca060c32707361dbc30a805c805b001c1cd8fcd00460024120932d02ea14d41388243046e07bc19380050ede0d8c03b80390806176c2038089001e00b402e8615010900b61bf89910d61008e003839b1f9a00141b1801f01f208dc121824104e24cb4011802d0182112c2d680d9036e519c06d40d98c32185425184731162036416540f9800e0e6c002801f06961cbc19582fd01aa06c204cc25f0e1224e2003c233000d00ae1038a95148e2b8404c8b82800f00ac19f8c77000d0266014809925fd00f6543803d1565038e1e38207019a013e00881b88057001c002802b009e002206dc5230c3503062cf80c080570d8c003801f000a00ac04183d30b55021e3958926800304ac00080cf01320fc2015c363000e00ac04340cd946e28f43d48a66818b2fe45a787a915f100ae4688089000d00660f5800a800f007c1b18fd5000e0334093833f066a043427a808f0032041c015801f1faa0d8c00380cd024e043404780190d960cd419f80050b5a17bc3b788af256a017409e83bd0b7e13dc49694168057007c7ea8363000e0334093810d011e006407a8335067e001401580ff01f1023e06d8ba68033007c7ea83630032033408680c5000e13d4093800501c603d407782f90206023c4179416821b0334082c3411cf503361b180070b5623440038019003e0d8c7ea8005014e03d406686cb001207bc11b824104e209b403280f903d6110417c8a2c81f313d400a917911d61dac1cf883311421f947288e5d02c22aa455c8a2d15622ad455692f3032e132467940cd803e3f541b18019000e029c46880f5000a03e408d87d7023e4d0406640f594f207ac07a40f9803e3f541b18019000e029c46880f9020703f407fc1eb14ea19f453740fd89ea035a07cc01f1faa0d8c05384f5011e0214066800506c616b42509416814f2a545238b830fe62e32003c0070fea0cd419f8341024e006400f83631faa39ec07c820701d20344071801101fa2d3405382a102062af2053c363068239ec00f8fd50fea029a07ec011020a0a8474e40e381be038a068c20701a103e600383411cf604ec09987f5066a006400f83631faa001407c8f8d02be17bc02d817f0b16167c02f82970f72003c037826704d6023401d89991552186407e40f9800e0cfc3b783411cf604ec099833500320d8c7ea801f018a1b2c0198129052e1a7c1bb84dd0b3e0242062c127095a028c07c80ff0cfa03145d140ff94de2e7c58f8c3b0f5e2d7a07cc123019b03ec062c73b01ae4d8c0f58817001728dc43f8a3c800f001c005408f83ca035a005c8d106c63f5400f82070016241c7c685af00da127c2148085011e02c603a80e4811f0024197853480eb008433e8b63174631443d48b248017007c1b182071faa00640058b4d011e0a8455e8a7913e601d404c81ef1b49023e00f83631faa023c0f780a781d2029c33e8ba301fe2ae2053cb9f01fe2ad2047c08f0e7619f406f8ba2811f2e7c42a80f88017081c00580cd18162af453c89f30132375a005c2070e762154642400791a2001400f8007120e3e342b685ef00b6167c1538109097e050a003c8d106c6001c2cf800e800f00641b18fd5003e001c6058ba705422af453c81eb0132375c5428db6800f00144688019003e0464005808f064e00240f7800704e2167c02f808500de1864020408f800a1dbc08c873b1faa0d8c00f808f06961cbc090812c80334b4432d9203016202cc13c80c50032097a003c8d1023200141b1801f00160d2c3b78237048209c4136808f0d9607bc329859f010a017ca3786190c2a411403791cf0806434c02e8991077e26040c181531b6e3a3477f8f05021a0644003408f84c609c41208237000a0d8c7ea801f011e029c4b1808501ab185447140a78e5a16342cf9045088e1f5c2be81870aca0214363877f03ca029a047c08f1cd2194c2cf80d50a6241140a5808480171cec0028fd506c6007c3b6838d0016006c05b812d81e6048e54a8a4717062e4459b81630132371a079c01522f2) (ReplayFast.packedGroup 6 0x5447b5400784f21e6c17c829d0076414423f80b920b9000e523812b171900060038003005e001c0018001001a0c9c00382490736452c9f68fd50486049c3d5801f012a130c047876f007e16b2008c03d06890036003800300020e6c63b88d1001a00447ea801f002a049c8b28076802b2344006801100020e6c0038fd5003e0d341159165003a008406280b1084202aa006c00700060004003808b07361dbc35c8015025e04d409386b518ee004400f800d068a1cbc19482fd0132006c06a81b28037012415c8274801b3f54115916509ea20f400688a313ca045400d88fa801b13d40068114802b0e6c1a3834d04820382008c0010736001c00f89090272189c33d88530476001411e8347289201a401c89ed0002001c33d85ae8003001c001800713da009400a80070002452c12082370d9601940298001002a001c8a58241046e1b2c0328025003e3f5400380012296090c00e84f5064e09249f6812701ea072400880ec804b459400f800700020c9c124914b04864fb4968802b040e0e341208133022e08dc365852d002a31dc01b817f025212fc3be85f70b7216bc012807d012e1254177402b800e00048a58241046e1b2c03280158096001c4f68001000e452c193824927da0e3463b802b0482090c7ea801f09ea049c10d808f070603d41cf80148057010c7ea800700020c9c124914b0486007c1c693ed024e167c9688c77022603a4083802a80870004193838d000e4fb4019828122960924093824304563f5400f804518ee13d4021800f003a003441e85d5156a1eb4874404b800e000a022c001064e001c8a582410d9608dc26e93ed071a04cc094852d0066007c2d7876f0d3e0242000c0070002000a021c19b033100be00389ec803727945a6867d09250036463883d10e6228c32187230c3e1604612400b86920afc397832901d602643c84001801a001c000833b06520cac00d80428003006c0068001105245942d54001800e247400d800122ca01fa000c007123a0034194872f01ba0114005812100360cac3eb87331faa007c1a6876d0d5600bc05d80af22ca0002022c8ed0f32100c0a6400b800e247400d800b13da01fa005c00d06521cbc003891d01ba048400d832b0fae1ccc7ea801f069a1db405286ab0c9e02ec05989ed000313d4053838b11d6000440c800a8037003419583290e5e1cd4003801b00ae3e3419b8339057e02644288790805f030c06381368037001c4f6800d005e0ce4532802f003e3f54006812706760ce409d800728e2033c00d803d86520982017cfd5001a0cac3eb83290e661cbc39a8007003e24741b480dd005e00f4115804b01d20084072883d00ea228c1ae80450051012e2cf800f00de163429b808c807b0d343b68cb70d560afc3779086805f039c3cc400d800e27b4017801f001a234401e804d0096090462c821b268216aa025c01f1faa001c093808f00960304010404b8a8e17bc6dc8043827a012c289403da2ca003403d801f1faa001c124834925a200bc05388d109ea090411b800d0b5601746e5857522f2231c4729341102e1f8c8f7816100162a04021812b160d00be006800704923f5400f856d049e3e34468802f024e51c4099813b0a6a00dc0948755007a249c3cd809c807b016c10380d1007a033402780c4805f23440068007069227b4483856d049e0904223849f003e51bc1038fd500f601b4072807501090036006802f11a2001c12484ad28e2049c7ea801f0fea27b427a80a107164ac41e3402f801a04ec0998007049200bc3aa85870b421cdc09480c9050e4daa017c8d1001a001c124802f0456018c00f8fd5024e033ca3880610037167c00d4061801e01bc04691bd078d00be00681330276007c7ea812701a604a40038249068a1db401786db010100be00f8fd5001a049c06980070492033c46894710036001c1a28133027604a4003802f0b3e144c3c7800f04d21e6c01d402f8eda00bc030879b0b3e1e3a030c9a10f2a1aba00dc0e301a100360038349048608ac00f82491faa27b4041807f001a039403a8060801b001c124834913da01fc04183470eda4b4412182371faa007c00d80b70132258c03980bf0192032c0068287124a25844cd831b0406063427f407fa5a2090c00f8fd500fe029c27a80a911d6206400581eb01f901ce1a3876d0692090411b82490f7e04940494061800e0182031c073013e021a030c01f1faa00840558315082a187c50b82b48037047400d405d96c62d3c5ab8b5f147a251c5b3404583e631441848c54804745f406b89fc803b13d400e8ba6800f001c0118341066a018c0568005000e008c19a806327221b2c09781350252011435980bd04aa1b6c49983190bce1c3a022c007008a008c7ea8363068239ec09c8127003e023c0e481f304a2072427a80ec808b001c1cd876f0d720014003806308b2001c1eb8fd506c6001c0118139008a00141cd876f00c60cd4093801f0b5a023c01fc47500ba302c5108b2918ce0a8455e8c6118521d4430f8563007e1084474887110d621d41908323114621dc3e786430b36056c0ae822d08ba07c4030405d89ea03bc718894522f20e7c6088967184a21e402e85670e9e4d32031c0072872001c01181390682049c1b18fd5003e018c73d84f5004203045708ba3171a2cdc016831f0ea2187c42040c1818a))) (q (ReplayFast.packedGroup 4 0x16ac000801f1faa000c00c80150b5d000e7ea8019003e00040018019003e167c02d800b046e000400c80071faa007c037800f001a006c00e8011024e04cc1a183770146033c085876f06d6017c17c80210426480c1379051209a11dc60340218c2613640e584ae80231efc47f8010803b02fc0658e571175006e0618e570069004626391cb030a08d2005c0070b3e002c09d801102761e3c000801f0eda162c0f3807904b2144a00cc0010866090c09f85ac800f001c1cc91030001001e000809b1cf6001c00f80011faa16ac00180178db615a2001c07109ea028400b8ae117462cdc5c68563000600b43a8861f07b9005e01188e5102a0062003c007000239ec35e80890b5d001e73d801f00023f5400380158862167c01080e50e7619948bc80df112a00a45cb860d1721001e00085af00e2001c1989246800f007c00085af00be39ec007806f1faa003400380a3019e0be40288e5304e601042a58613002e43843c54007803e3f5473d806f001a000409382d5000d00365cf8ae117462cdc5c8873b0ea2187c0a38457063e0a2a003c00718ce2d9c6308b291886187c43f8753063e1cec1254007824e003c003827302b20fac8e58084800f16bc02f800f00de001c39680fb0e7603ca003c1270b1a0b4c20a80b505f2001ca19914d1d92) (q (ReplayFast.packedGroup 3 0xc9c1c686cb000e002429281350026000c00080050eb20c9c00386cb0012149439b812f027215dc0018327008e0002004c001000a1d640038009001616ac00087590016151c4c38003064e0e34365810f0bde240498884cd256a182427b80310a6a01f4a0b805902021afa005c003064e1b2c00081090266224a004c003064e001c0048001000a1d644c380548013000400186cb071a0c9c0028007027604cc2fa82970065001e000800500064fb4013800880070014000801f00d50006000836313da0012000c00100ce000417b800500021b1400385ab0006001c00086bd0b5d001e00180170001000e00086c50006) (ReplayFast.packedGroup 0 0xa459400080050006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39963 : (runProg 6 (evenMask 217) (s39963,get4 s39963 0) p39963).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1.H4 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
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
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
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
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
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
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5961 := (m.poolC false [3, 10] [57] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6053 := (m.poolC false [5, 20] [57] 0 0 (by decide))
  have Z6173 := (m.poolC false [10, 15] [57] 0 0 (by decide))
  have Z6209 := (m.poolC false [10, 36] [57] 0 0 (by decide))
  have Z6281 := (m.poolC false [12, 46] [57] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 51] [57] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 36] [57] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 36] [57] 0 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6545 := (m.poolC false [27, 36] [57] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6593 := (m.poolC false [30, 51] [57] 0 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6665 := (m.poolC false [36, 51] [57] 0 0 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h43 h46 h54 h61 h64 h76 h84 h90 h91 h107 h108 h110 h116 h117 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u26 := (R u90 Z1288 90)
  have u44 := (R u108 Z2242 108)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s39963 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3522,Z7606,(R u1 Z4 1)⟩,⟨Z804,Z4675,Z804,Z804⟩,⟨(R u65 Z1689 65),Z5741,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2451,Z7001,Z2451,Z2451⟩⟩,⟨⟨Z194,Z3733,(R (R Z7752 u28 28) u116 116),Z194⟩,⟨Z1023,(R Z5209 u91 91),Z1023,Z1023⟩,⟨Z1828,Z6325,Z1828,Z1828⟩,⟨Z2669,(R Z7178 u28 28),Z2669,Z2669⟩⟩,⟨⟨(R u71 Z368 71),(R Z3915 u91 91),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1207 u20 20),(R Z5467 u91 91),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u7 Z1993 7),Z6786,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R Z2899 u54 54) u64 64),Z7282,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨Z646,Z4418,Z646,Z646⟩,⟨(R Z1495 u125 125),Z5602,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R Z2161 u46 46),(R Z6883 u116 116),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3256,Z7454,Z3256,Z3256⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3593,(R (R Z7650 u28 28) u116 116),(R u65 Z26 65)⟩,⟨(R u65 Z851 65),Z4723,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1729,Z5778,Z1729,Z1729⟩,⟨(R u57 Z2521 57),Z7050,(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨Z271,Z3778,Z7776,Z271⟩,⟨Z1082,Z5252,Z1082,Z1082⟩,⟨(R u108 Z1862 108),Z6716,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u117 Z2757 117),Z7202,(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u65 Z430 65),Z4103,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u57 Z1250 57),(R Z5498 u91 91),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2031,Z6812,Z2031,Z2031⟩,⟨(R u57 Z2941 57),Z7323,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z681,Z4470,Z681,Z681⟩,⟨Z1554,Z5642,Z1554,Z1554⟩,⟨(R u108 Z2280 108),Z6900,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3335,(R Z7477 u116 116),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3633,(R (R Z7695 u28 28) u116 116),(R u1 Z42 1)⟩,⟨(R u90 (R u84 Z904 84) 90),Z4979,(R u90 (R u84 Z904 84) 90),(R u90 (R u84 Z904 84) 90)⟩,⟨Z1758,Z5831,Z1758,Z1758⟩,⟨Z2584,Z7076,Z2584,Z2584⟩⟩,⟨⟨(R u71 Z319 71),Z3829,(R Z7801 u116 116),(R u71 Z319 71)⟩,⟨Z1124,(R Z5418 u91 91),Z1124,Z1124⟩,⟨Z1919,(R Z6738 u28 28),Z1919,Z1919⟩,⟨(R u126 Z2815 126),Z7235,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u43 (R u12 Z497 12) 43),(R Z4322 u91 91),(R u43 (R u12 Z497 12) 43),(R u43 (R u12 Z497 12) 43)⟩,⟨(R u90 Z1328 90),Z5527,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2064,(R Z6839 u28 28),Z2064,Z2064⟩,⟨(R u57 Z3019 57),(R Z7386 u116 116),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z714 7),Z4534,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1600 u91 91),Z5670,(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨Z2332,Z6924,Z2332,Z2332⟩,⟨Z3384,(R Z7520 u116 116),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3689,Z7731,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z997 84),Z5019,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1788,Z5860,Z1788,Z1788⟩,⟨Z2634,Z7142,Z2634,Z2634⟩⟩,⟨⟨(R u7 Z336 7),Z3866,(R Z7842 u116 116),(R u7 Z336 7)⟩,⟨(R u71 Z1158 71),(R Z5441 u91 91),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1962,Z6757,Z1962,Z1962⟩,⟨Z2856,Z7262,Z2856,Z2856⟩⟩,⟨⟨Z599,(R Z4364 u91 91),Z599,Z599⟩,⟨(R u90 Z1433 90),Z5576,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2083,Z6857,Z2083,Z2083⟩,⟨(R (R Z3093 u28 28) u64 64),Z7422,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z751 71),Z4624,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1637,Z5697,Z1637,Z1637⟩,⟨Z2411,Z6964,Z2411,Z2411⟩,⟨Z3454,Z7569,Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3534,Z7618,(R u1 Z13 1)⟩,⟨Z808,Z4688,Z808,Z808⟩,⟨(R u65 Z1698 65),Z5746,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2463,Z7010,Z2463,Z2463⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3739,(R (R Z7757 u28 28) u116 116),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1046 u53 53),(R Z5221 u91 91),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1837,Z6425,Z1837,Z1837⟩,⟨Z2677,Z7183,Z2677,Z2677⟩⟩,⟨⟨Z387,Z3967,Z387,Z387⟩,⟨(R u84 Z1219 84),(R Z5472 u91 91),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u71 Z2007 71),(R Z6791 u116 116),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2908,Z7291,Z2908,Z2908⟩⟩,⟨⟨Z651,Z4430,Z651,Z651⟩,⟨(R Z1499 u125 125),Z5612,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2171,Z6887,Z2171,Z2171⟩,⟨(R (R Z3260 u125 125) u128 128),(R Z7459 u116 116),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3609,(R Z7658 u116 116),(R u65 Z30 65)⟩,⟨Z859,Z4732,Z859,Z859⟩,⟨Z1740,Z5786,Z1740,Z1740⟩,⟨(R u121 Z2541 121),(R Z7058 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨Z293,Z3784,Z7782,Z293⟩,⟨(R (R Z1101 u30 30) u54 54),Z5266,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1893,Z6720,Z1893,Z1893⟩,⟨(R (R u117 Z2766 117) u125 125),Z7209,(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨(R u12 Z444 12),Z4206,(R u12 Z444 12),(R u12 Z444 12)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z5506 u91 91),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2044,Z6817,Z2044,Z2044⟩,⟨(R (R u57 Z2948 57) u61 61),Z7337,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨Z690,Z4486,Z690,Z690⟩,⟨Z1566,Z5652,Z1566,Z1566⟩,⟨(R u108 (R (R Z2290 u76 76) u107 107) 108),Z6904,(R u108 (R (R Z2290 u76 76) u107 107) 108),(R u108 (R (R Z2290 u76 76) u107 107) 108)⟩,⟨Z3351,(R Z7486 u116 116),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3649,Z7699,(R u65 Z62 65)⟩,⟨(R u90 Z908 90),Z4990,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1762,Z5838,Z1762,Z1762⟩,⟨(R (R Z2608 u116 116) u122 122),Z7100,(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩⟩,⟨⟨(R u71 Z324 71),Z3835,Z7816,(R u71 Z324 71)⟩,⟨Z1128,(R Z5423 u91 91),Z1128,Z1128⟩,⟨Z1931,Z6743,Z1931,Z1931⟩,⟨Z2830,(R Z7246 u116 116),Z2830,Z2830⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),(R Z4332 u91 91),(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨(R (R u90 Z1338 90) u122 122),Z5532,(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨Z2070,(R Z6843 u28 28),Z2070,Z2070⟩,⟨(R u57 Z3029 57),Z7400,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u7 Z722 7),Z4548,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1604 u91 91),Z5682,(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨(R (R Z2342 u110 110) u125 125),Z6933,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3390,(R (R Z7529 u28 28) u116 116),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3696,(R Z7736 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z1002 84),Z5041,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1803,Z5867,Z1803,Z1803⟩,⟨Z2656,Z7152,Z2656,Z2656⟩⟩,⟨⟨(R u7 Z340 7),Z3875,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1167 71),(R Z5447 u91 91),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z1971 u110 110),(R Z6762 u116 116),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u117 Z2862 117),Z7266,(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨Z621,Z4372,Z621,Z621⟩,⟨Z1458,Z5585,Z1458,Z1458⟩,⟨(R u57 (R u43 Z2099 43) 57),Z6863,(R u57 (R u43 Z2099 43) 57),(R u57 (R u43 Z2099 43) 57)⟩,⟨(R (R (R Z3119 u116 116) u122 122) u128 128),Z7439,(R (R (R Z3119 u116 116) u122 122) u128 128),(R (R (R Z3119 u116 116) u122 122) u128 128)⟩⟩,⟨⟨Z768,Z4644,Z768,Z768⟩,⟨Z1644,Z5705,Z1644,Z1644⟩,⟨(R u43 Z2420 43),Z6976,(R u43 Z2420 43),(R u43 Z2420 43)⟩,⟨Z3472,(R Z7589 u28 28),Z3472,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3550,Z7624,(R u1 Z18 1)⟩,⟨(R u1 Z814 1),Z4700,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1704 65),Z5766,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),(R Z7029 u116 116),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3756,(R (R Z7766 u28 28) u116 116),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u117 Z1058 117),Z5234,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u108 Z1846 108),Z6581,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R Z2688 u20 20),Z7191,(R Z2688 u20 20),(R Z2688 u20 20)⟩⟩,⟨⟨(R u1 Z405 1),Z4070,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1223,(R Z5488 u91 91),Z1223,Z1223⟩,⟨(R u71 Z2016 71),Z6800,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R Z2926 u116 116) u128 128),(R Z7297 u28 28),(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨Z657,Z4450,Z657,Z657⟩,⟨(R u126 Z1536 126),Z5630,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u43 Z2204 43),(R Z6891 u28 28),(R u43 Z2204 43),(R u43 Z2204 43)⟩,⟨Z3318,Z7465,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3614,Z7675,(R u65 Z34 65)⟩,⟨(R Z887 u20 20),(R Z4952 u91 91),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1749,Z5818,Z1749,Z1749⟩,⟨(R u121 Z2548 121),Z7062,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z297,Z3800,Z7788,Z297⟩,⟨Z1107,Z5290,Z1107,Z1107⟩,⟨(R u117 Z1900 117),Z6725,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R (R u117 Z2771 117) u125 125),Z7220,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨Z473,Z4235,Z473,Z473⟩,⟨(R u90 Z1315 90),Z5511,(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨Z2053,Z6822,Z2053,Z2053⟩,⟨(R u121 Z2961 121),(R Z7359 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z701 u110 110),Z4495,(R Z701 u110 110),(R Z701 u110 110)⟩,⟨Z1579,Z5657,Z1579,Z1579⟩,⟨(R u108 (R Z2294 u76 76) 108),Z6909,(R u108 (R Z2294 u76 76) 108),(R u108 (R Z2294 u76 76) 108)⟩,⟨Z3359,Z7492,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3663,(R Z7716 u116 116),(R u65 Z66 65)⟩,⟨(R Z938 u20 20),Z4996,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1766,Z5845,Z1766,Z1766⟩,⟨Z2613,Z7122,Z2613,Z2613⟩⟩,⟨⟨(R u71 Z328 71),Z3854,(R Z7825 u116 116),(R u71 Z328 71)⟩,⟨(R u7 Z1137 7),(R Z5431 u91 91),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z1948 u46 46) u54 54),Z6749,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R Z2848 u53 53),(R Z7251 u28 28),(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨(R u12 Z547 12),(R Z4344 u91 91),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨Z1355,Z5541,Z1355,Z1355⟩,⟨Z2075,Z6848,Z2075,Z2075⟩,⟨(R u57 Z3033 57),Z7412,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z736 71),Z4566,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5687,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2347 u125 125),Z6938,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3441,Z7536,Z3441,Z3441⟩⟩⟩,⟨⟨⟨Z141,Z3712,(R Z7741 u28 28),Z141⟩,⟨(R u84 Z1010 84),Z5046,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R Z1816 u107 107),Z6005,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R Z2660 u116 116),Z7158,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u7 Z344 7),Z3879,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1174 71),(R Z5452 u91 91),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z1976 u110 110),Z6770,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u117 Z2866 117),Z7272,(R u117 Z2866 117),(R u117 Z2866 117)⟩⟩,⟨⟨Z628,Z4392,Z628,Z628⟩,⟨(R (R Z1470 u30 30) u61 61),Z5590,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u121 Z2119 121),Z6868,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3211,(R Z7445 u28 28),Z3211,Z3211⟩⟩,⟨⟨(R u12 Z775 12),Z4654,(R u12 Z775 12),(R u12 Z775 12)⟩,⟨(R Z1655 u128 128),Z5712,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨Z2431,(R Z6990 u116 116),Z2431,Z2431⟩,⟨Z3498,(R Z7594 u28 28),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3575,Z7637,(R u65 Z22 65)⟩,⟨(R u1 Z827 1),Z4706,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1717,Z5773,Z1717,Z1717⟩,⟨(R u108 Z2498 108),(R Z7043 u28 28),(R u108 Z2498 108),(R u108 Z2498 108)⟩⟩,⟨⟨Z267,Z3762,Z7770,Z267⟩,⟨Z1070,Z5247,Z1070,Z1070⟩,⟨(R u108 Z1853 108),Z6705,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u117 Z2748 117),Z7196,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u65 Z422 65),Z4084,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u84 Z1227 84),(R Z5493 u91 91),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u71 Z2022 71),(R Z6808 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z2936 57),Z7301,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4462,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u126 (R u90 Z1544 90) 126),Z5637,(R u126 (R u90 Z1544 90) 126),(R u126 (R u90 Z1544 90) 126)⟩,⟨(R (R u43 Z2212 43) u44 44),Z6895,(R (R u43 Z2212 43) u44 44),(R (R u43 Z2212 43) u44 44)⟩,⟨Z3325,Z7471,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3619,(R Z7685 u116 116),(R u1 Z38 1)⟩,⟨(R u84 Z894 84),(R Z4965 u91 91),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1753,Z5825,Z1753,Z1753⟩,⟨Z2563,(R Z7072 u28 28),Z2563,Z2563⟩⟩,⟨⟨(R u7 Z315 7),Z3824,Z7795,(R u7 Z315 7)⟩,⟨Z1118,Z5305,Z1118,Z1118⟩,⟨Z1908,Z6732,Z1908,Z1908⟩,⟨(R u126 (R u117 Z2807 117) 126),(R Z7225 u116 116),(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨(R u90 Z485 90),(R Z4314 u91 91),(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R u90 Z1320 90),Z5520,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2057,Z6832,Z2057,Z2057⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7371,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z705,Z4510,Z705,Z705⟩,⟨Z1588,Z5662,Z1588,Z1588⟩,⟨(R (R Z2316 u46 46) u61 61),Z6919,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3376,Z7506,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3672,Z7722,(R u65 Z70 65)⟩,⟨(R u84 Z944 84),Z5001,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R u43 Z1776 43),Z5852,(R u43 Z1776 43),(R u43 Z1776 43)⟩,⟨Z2623,(R Z7132 u28 28),Z2623,Z2623⟩⟩,⟨⟨(R u71 Z332 71),Z3861,Z7834,(R u71 Z332 71)⟩,⟨(R u7 Z1145 7),(R Z5436 u91 91),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1953,Z6753,Z1953,Z1953⟩,⟨(R u117 Z2852 117),(R Z7256 u28 28),(R u117 Z2852 117),(R u117 Z2852 117)⟩⟩,⟨⟨(R (R u12 Z568 12) u44 44),(R Z4352 u91 91),(R (R u12 Z568 12) u44 44),(R (R u12 Z568 12) u44 44)⟩,⟨(R Z1364 u28 28),Z5550,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2079,Z6853,Z2079,Z2079⟩,⟨(R u121 Z3055 121),Z7417,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u71 Z745 71),Z4582,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5692,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2404,Z6950,Z2404,Z2404⟩,⟨Z3447,Z7554,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3718,(R (R Z7746 u28 28) u116 116),(R u84 Z179 84)⟩,⟨(R (R u84 Z1019 84) u116 116),Z5054,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1821,Z6173,Z1821,Z1821⟩,⟨(R Z2664 u116 116),(R Z7165 u116 116),(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u71 Z364 71),Z3883,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1197,(R Z5462 u91 91),Z1197,Z1197⟩,⟨(R u7 Z1986 7),Z6776,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2884,Z7277,Z2884,Z2884⟩⟩,⟨⟨Z635,Z4403,Z635,Z635⟩,⟨Z1476,Z5595,Z1476,Z1476⟩,⟨Z2136,Z6873,Z2136,Z2136⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7450 u28 28),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z788,Z4668,Z788,Z788⟩,⟨Z1659,Z5736,Z1659,Z1659⟩,⟨Z2443,(R Z6996 u28 28),Z2443,Z2443⟩,⟨Z3506,Z7598,Z3506,Z3506⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3524,Z7612,(R u1 Z5 1)⟩,⟨(R Z805 u76 76),Z4676,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R u65 Z1692 65),Z5742,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2452 u107 107),Z7003,(R Z2452 u107 107),(R Z2452 u107 107)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3735,(R Z7753 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1025,(R Z5210 u91 91),Z1025,Z1025⟩,⟨Z1830,Z6337,Z1830,Z1830⟩,⟨Z2671,Z7179,Z2671,Z2671⟩⟩,⟨⟨(R u71 Z369 71),Z3935,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u84 Z1209 84),(R Z5468 u91 91),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u7 Z1995 7),Z6787,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R Z2900 u54 54) u64 64),Z7284,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨Z647,Z4420,Z647,Z647⟩,⟨(R Z1496 u125 125),Z5606,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R (R Z2162 u44 44) u46 46),Z6884,(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨Z3257,Z7455,Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3595,(R Z7651 u28 28),(R u65 Z27 65)⟩,⟨(R u65 Z853 65),Z4724,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1734,Z5780,Z1734,Z1734⟩,⟨(R u57 Z2522 57),(R Z7051 u116 116),(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨Z284,Z3780,Z7777,Z284⟩,⟨Z1088,Z5255,Z1088,Z1088⟩,⟨(R Z1867 u116 116),Z6717,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u117 Z2758 117),Z7203,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u65 Z431 65),Z4114,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u57 Z1251 57),(R Z5500 u91 91),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2033,Z6813,Z2033,Z2033⟩,⟨(R u57 Z2945 57),Z7325,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z683,Z4472,Z683,Z683⟩,⟨Z1557,Z5645,Z1557,Z1557⟩,⟨(R u108 Z2282 108),Z6901,(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨Z3337,Z7478,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3642,(R Z7696 u28 28),(R u1 Z43 1)⟩,⟨(R u90 (R u84 Z905 84) 90),Z4985,(R u90 (R u84 Z905 84) 90),(R u90 (R u84 Z905 84) 90)⟩,⟨Z1759,Z5835,Z1759,Z1759⟩,⟨(R Z2585 u54 54),Z7079,(R Z2585 u54 54),(R Z2585 u54 54)⟩⟩,⟨⟨(R u71 Z320 71),Z3830,Z7809,(R u71 Z320 71)⟩,⟨Z1125,(R Z5419 u91 91),Z1125,Z1125⟩,⟨Z1924,Z6739,Z1924,Z1924⟩,⟨(R u126 Z2816 126),(R Z7238 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u12 Z499 12),(R Z4326 u91 91),(R u12 Z499 12),(R u12 Z499 12)⟩,⟨(R u90 Z1331 90),Z5529,(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨Z2067,(R Z6840 u28 28),Z2067,Z2067⟩,⟨(R u57 Z3020 57),Z7387,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z716 7),Z4535,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1601 u91 91),Z5671,(R Z1601 u91 91),(R Z1601 u91 91)⟩,⟨Z2334,Z6925,Z2334,Z2334⟩,⟨Z3385,(R Z7522 u28 28),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3690,(R Z7733 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z998 84),Z5036,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1792,Z5861,Z1792,Z1792⟩,⟨Z2651,(R Z7143 u116 116),Z2651,Z2651⟩⟩,⟨⟨(R u7 Z337 7),Z3868,(R Z7846 u116 116),(R u7 Z337 7)⟩,⟨(R u71 Z1161 71),(R Z5442 u91 91),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1963,Z6758,Z1963,Z1963⟩,⟨Z2858,(R Z7263 u116 116),Z2858,Z2858⟩⟩,⟨⟨Z609,(R Z4366 u91 91),Z609,Z609⟩,⟨(R u90 (R u84 Z1435 84) 90),Z5579,(R u90 (R u84 Z1435 84) 90),(R u90 (R u84 Z1435 84) 90)⟩,⟨(R u57 (R u43 Z2086 43) 57),Z6858,(R u57 (R u43 Z2086 43) 57),(R u57 (R u43 Z2086 43) 57)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),Z7428,(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z754,Z4631,Z754,Z754⟩,⟨Z1638,Z5699,Z1638,Z1638⟩,⟨(R u43 Z2412 43),Z6965,(R u43 Z2412 43),(R u43 Z2412 43)⟩,⟨Z3456,Z7572,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3545,Z7620,(R u1 Z14 1)⟩,⟨(R Z809 u76 76),Z4690,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u65 Z1700 65),Z5750,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z7022,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3741,(R Z7758 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1047 u53 53),Z5222,(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨(R Z1842 u44 44),Z6469,(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨Z2678,Z7185,Z2678,Z2678⟩⟩,⟨⟨(R u1 Z389 1),Z4056,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u84 Z1220 84),(R Z5485 u91 91),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u71 Z2010 71),Z6794,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2914,(R Z7292 u116 116),Z2914,Z2914⟩⟩,⟨⟨Z652,Z4438,Z652,Z652⟩,⟨(R u126 Z1530 126),Z5614,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u108 Z2177 108),Z6888,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R (R Z3261 u125 125) u128 128),Z7461,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3610,Z7661,(R u65 Z31 65)⟩,⟨Z864,Z4925,Z864,Z864⟩,⟨Z1741,Z5787,Z1741,Z1741⟩,⟨(R u121 Z2542 121),Z7059,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨Z294,Z3786,Z7784,Z294⟩,⟨(R (R Z1102 u30 30) u54 54),Z5272,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R Z1894 u53 53),Z6722,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R (R u117 Z2767 117) u125 125),(R Z7213 u116 116),(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨(R u12 Z453 12),Z4208,(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z5508 u91 91),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2047,Z6818,Z2047,Z2047⟩,⟨(R u121 Z2955 121),Z7344,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z692,Z4490,Z692,Z692⟩,⟨Z1574,Z5653,Z1574,Z1574⟩,⟨(R u108 (R (R Z2291 u76 76) u107 107) 108),Z6905,(R u108 (R (R Z2291 u76 76) u107 107) 108),(R u108 (R (R Z2291 u76 76) u107 107) 108)⟩,⟨Z3352,Z7487,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3656,(R Z7703 u116 116),(R u65 Z63 65)⟩,⟨(R u90 Z910 90),Z4991,(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1763,Z5840,Z1763,Z1763⟩,⟨(R (R Z2610 u116 116) u122 122),Z7101,(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩⟩,⟨⟨(R u71 Z325 71),Z3837,(R Z7817 u116 116),(R u71 Z325 71)⟩,⟨Z1129,(R Z5425 u91 91),Z1129,Z1129⟩,⟨Z1937,Z6745,Z1937,Z1937⟩,⟨Z2831,(R Z7248 u28 28),Z2831,Z2831⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z4338 u91 91),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R (R u90 Z1339 90) u122 122),Z5536,(R (R u90 Z1339 90) u122 122),(R (R u90 Z1339 90) u122 122)⟩,⟨Z2071,(R Z6845 u28 28),Z2071,Z2071⟩,⟨(R u57 (R u43 Z3030 43) 57),(R Z7401 u28 28),(R u57 (R u43 Z3030 43) 57),(R u57 (R u43 Z3030 43) 57)⟩⟩,⟨⟨(R u7 Z723 7),Z4558,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1605 u91 91),Z5684,(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨(R (R Z2344 u110 110) u125 125),Z6934,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3433,Z7532,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3707,(R Z7738 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z1004 84),Z5042,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R Z1813 u107 107),Z5868,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2657,Z7153,Z2657,Z2657⟩⟩,⟨⟨(R u7 Z341 7),Z3876,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1169 71),(R Z5448 u91 91),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z1972 u110 110),Z6763,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u117 Z2863 117),Z7267,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨Z623,Z4374,Z623,Z623⟩,⟨Z1461,Z5586,Z1461,Z1461⟩,⟨(R u57 Z2100 57),Z6864,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R Z7442 u116 116),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u12 Z770 12),Z4646,(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1646,Z5706,Z1646,Z1646⟩,⟨Z2425,(R Z6980 u116 116),Z2425,Z2425⟩,⟨Z3488,(R Z7590 u28 28),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3555,(R Z7630 u116 116),(R u65 Z19 65)⟩,⟨(R u1 Z817 1),Z4702,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1706,Z5768,Z1706,Z1706⟩,⟨(R u108 Z2485 108),Z7037,(R u108 Z2485 108),(R u108 Z2485 108)⟩⟩,⟨⟨Z247,Z3758,(R Z7767 u28 28),Z247⟩,⟨(R u117 Z1062 117),Z5235,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1848,(R Z6593 u116 116),Z1848,Z1848⟩,⟨(R Z2689 u20 20),(R Z7192 u28 28),(R Z2689 u20 20),(R Z2689 u20 20)⟩⟩,⟨⟨(R u65 Z415 65),Z4074,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1224,(R Z5489 u91 91),Z1224,Z1224⟩,⟨(R u71 Z2018 71),Z6803,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R Z2928 u128 128),Z7298,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨Z663,Z4451,Z663,Z663⟩,⟨(R u126 (R u90 Z1539 90) 126),Z5632,(R u126 (R u90 Z1539 90) 126),(R u126 (R u90 Z1539 90) 126)⟩,⟨(R u43 Z2206 43),Z6892,(R u43 Z2206 43),(R u43 Z2206 43)⟩,⟨Z3319,(R Z7466 u116 116),Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z35,Z3615,(R Z7676 u116 116),Z35⟩,⟨(R (R Z888 u20 20) u26 26),(R Z4953 u91 91),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨Z1750,Z5820,Z1750,Z1750⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7069,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨Z298,Z3818,(R Z7789 u116 116),Z298⟩,⟨Z1109,Z5296,Z1109,Z1109⟩,⟨Z1902,Z6726,Z1902,Z1902⟩,⟨(R u126 (R u117 Z2800 117) 126),Z7221,(R u126 (R u117 Z2800 117) 126),(R u126 (R u117 Z2800 117) 126)⟩⟩,⟨⟨(R u90 Z476 90),Z4236,(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R u90 Z1316 90),Z5515,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2054,Z6823,Z2054,Z2054⟩,⟨(R u121 Z2962 121),Z7363,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z702 u110 110),Z4502,(R Z702 u110 110),(R Z702 u110 110)⟩,⟨Z1581,Z5658,Z1581,Z1581⟩,⟨Z2295,Z6911,Z2295,Z2295⟩,⟨Z3372,Z7495,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3666,Z7718,(R u65 Z67 65)⟩,⟨(R Z940 u20 20),Z4997,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1768,Z5846,Z1768,Z1768⟩,⟨Z2617,(R Z7126 u116 116),Z2617,Z2617⟩⟩,⟨⟨(R u71 Z329 71),Z3858,(R Z7830 u116 116),(R u71 Z329 71)⟩,⟨(R u7 Z1139 7),(R Z5432 u91 91),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z1949 u46 46) u54 54),Z6750,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R Z2849 u53 53),(R Z7252 u28 28),(R Z2849 u53 53),(R Z2849 u53 53)⟩⟩,⟨⟨(R u12 Z548 12),(R Z4346 u91 91),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨Z1358,Z5545,Z1358,Z1358⟩,⟨Z2076,Z6849,Z2076,Z2076⟩,⟨(R u57 (R u43 Z3034 43) 57),(R Z7413 u28 28),(R u57 (R u43 Z3034 43) 57),(R u57 (R u43 Z3034 43) 57)⟩⟩,⟨⟨(R u71 Z739 71),Z4570,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5688,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2401,Z6939,Z2401,Z2401⟩,⟨Z3443,(R Z7537 u116 116),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u12 Z152 12),Z3713,(R Z7742 u28 28),(R u12 Z152 12)⟩,⟨(R u84 Z1013 84),Z5048,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R Z1817 u107 107),Z6029,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R Z2661 u116 116),Z7160,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u71 Z361 71),Z3880,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1175 71),(R Z5453 u91 91),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z1977,Z6771,Z1977,Z1977⟩,⟨Z2868,Z7273,Z2868,Z2868⟩⟩,⟨⟨Z629,Z4394,Z629,Z629⟩,⟨(R (R Z1471 u30 30) u61 61),Z5591,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u121 Z2126 121),Z6869,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3231,(R Z7446 u28 28),Z3231,Z3231⟩⟩,⟨⟨(R u12 Z777 12),Z4655,(R u12 Z777 12),(R u12 Z777 12)⟩,⟨(R Z1656 u128 128),Z5715,(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨Z2435,(R Z6992 u28 28),Z2435,Z2435⟩,⟨Z3500,(R (R Z7595 u28 28) u116 116),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3579,(R Z7641 u116 116),(R u65 Z23 65)⟩,⟨(R u65 Z840 65),Z4707,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1723,Z5774,Z1723,Z1723⟩,⟨(R (R Z2504 u110 110) u128 128),Z7046,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩⟩,⟨⟨Z268,Z3763,Z7771,Z268⟩,⟨Z1076,Z5248,Z1076,Z1076⟩,⟨(R u108 Z1855 108),Z6713,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u117 Z2749 117),Z7199,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u65 Z424 65),Z4094,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1232,(R Z5494 u91 91),Z1232,Z1232⟩,⟨(R u71 Z2023 71),Z6809,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z2937 57),Z7304,(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4464,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u126 (R u90 Z1545 90) 126),Z5638,(R u126 (R u90 Z1545 90) 126),(R u126 (R u90 Z1545 90) 126)⟩,⟨(R (R u43 Z2213 43) u44 44),Z6896,(R (R u43 Z2213 43) u44 44),(R (R u43 Z2213 43) u44 44)⟩,⟨Z3326,(R Z7472 u116 116),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3620,(R Z7688 u28 28),(R u1 Z39 1)⟩,⟨(R u90 Z899 90),Z4966,(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1754,Z5826,Z1754,Z1754⟩,⟨Z2576,Z7073,Z2576,Z2576⟩⟩,⟨⟨(R u7 Z316 7),Z3825,(R Z7796 u116 116),(R u7 Z316 7)⟩,⟨Z1119,Z5306,Z1119,Z1119⟩,⟨(R u117 Z1909 117),Z6733,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u126 Z2809 126),Z7227,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u90 Z486 90),(R Z4316 u91 91),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R u90 Z1322 90),Z5521,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2058,Z6833,Z2058,Z2058⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7377,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u7 Z707 7),Z4514,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1589,Z5666,Z1589,Z1589⟩,⟨(R (R Z2318 u46 46) u61 61),Z6920,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3378,(R Z7510 u116 116),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3674,Z7724,(R u65 Z71 65)⟩,⟨(R u84 Z947 84),Z5010,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1777,Z5854,Z1777,Z1777⟩,⟨Z2626,Z7138,Z2626,Z2626⟩⟩,⟨⟨(R u71 Z333 71),Z3862,(R Z7835 u116 116),(R u71 Z333 71)⟩,⟨(R u7 Z1146 7),(R Z5437 u91 91),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1954,(R Z6754 u28 28),Z1954,Z1954⟩,⟨(R u117 Z2853 117),Z7258,(R u117 Z2853 117),(R u117 Z2853 117)⟩⟩,⟨⟨(R (R (R u12 Z569 12) u28 28) u44 44),(R Z4358 u91 91),(R (R (R u12 Z569 12) u28 28) u44 44),(R (R (R u12 Z569 12) u28 28) u44 44)⟩,⟨(R Z1365 u28 28),Z5571,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2080,(R Z6854 u116 116),Z2080,Z2080⟩,⟨(R (R Z3069 u91 91) u107 107),Z7418,(R (R Z3069 u91 91) u107 107),(R (R Z3069 u91 91) u107 107)⟩⟩,⟨⟨(R u71 Z746 71),Z4584,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1633,Z5693,Z1633,Z1633⟩,⟨(R u43 Z2406 43),Z6953,(R u43 Z2406 43),(R u43 Z2406 43)⟩,⟨Z3449,(R Z7555 u116 116),Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3719,(R Z7748 u28 28),(R u84 Z183 84)⟩,⟨(R (R u84 Z1020 84) u116 116),Z5055,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1822,Z6209,Z1822,Z1822⟩,⟨Z2665,(R Z7170 u116 116),Z2665,Z2665⟩⟩,⟨⟨(R u71 Z365 71),Z3885,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1203 u20 20),(R Z5463 u91 91),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u7 Z1987 7),Z6780,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2885,Z7278,Z2885,Z2885⟩⟩,⟨⟨Z638,Z4404,Z638,Z638⟩,⟨Z1481,Z5596,Z1481,Z1481⟩,⟨Z2145,Z6875,Z2145,Z2145⟩,⟨(R (R Z3235 u61 61) u64 64),(R (R Z7451 u28 28) u116 116),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z794,Z4670,Z794,Z794⟩,⟨(R u1 Z1663 1),Z5737,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2448 u107 107),(R Z6998 u28 28),(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3517,Z7599,Z3517,Z3517⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3531,Z7613,(R u1 Z6 1)⟩,⟨(R Z806 u76 76),Z4682,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u65 Z1694 65),Z5744,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2453 u107 107),Z7006,(R Z2453 u107 107),(R Z2453 u107 107)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3737,(R Z7754 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1028,(R Z5214 u91 91),Z1028,Z1028⟩,⟨Z1831,(R Z6341 u116 116),Z1831,Z1831⟩,⟨Z2672,Z7180,Z2672,Z2672⟩⟩,⟨⟨(R u71 Z370 71),Z3947,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u84 Z1213 84),(R Z5470 u91 91),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u7 Z1996 7),Z6788,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R Z2902 u54 54) u64 64),(R Z7285 u116 116),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨Z649,Z4422,Z649,Z649⟩,⟨(R Z1497 u125 125),Z5607,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u108 Z2164 108),Z6885,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R (R Z3258 u125 125) u128 128),Z7456,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3596,Z7652,(R u65 Z28 65)⟩,⟨(R u65 Z854 65),Z4726,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1735,Z5781,Z1735,Z1735⟩,⟨(R u121 Z2535 121),Z7055,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨Z286,Z3782,Z7779,Z286⟩,⟨(R (R Z1098 u30 30) u54 54),Z5256,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1871,Z6718,Z1871,Z1871⟩,⟨(R u117 Z2761 117),Z7204,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨Z436,Z4116,Z436,Z436⟩,⟨(R Z1256 u26 26),(R Z5501 u91 91),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2036,Z6815,Z2036,Z2036⟩,⟨(R u57 Z2946 57),Z7326,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z686,Z4474,Z686,Z686⟩,⟨Z1560,Z5646,Z1560,Z1560⟩,⟨(R u108 Z2285 108),Z6902,(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨Z3339,(R Z7481 u116 116),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3644,Z7697,(R u1 Z44 1)⟩,⟨(R u84 Z906 84),Z4986,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1760,Z5836,Z1760,Z1760⟩,⟨(R Z2586 u54 54),(R Z7080 u116 116),(R Z2586 u54 54),(R Z2586 u54 54)⟩⟩,⟨⟨(R u71 Z321 71),Z3832,(R Z7810 u116 116),(R u71 Z321 71)⟩,⟨Z1126,(R Z5420 u91 91),Z1126,Z1126⟩,⟨Z1925,Z6741,Z1925,Z1925⟩,⟨(R u126 Z2818 126),Z7239,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u43 (R u12 Z500 12) 43),(R Z4328 u91 91),(R u43 (R u12 Z500 12) 43),(R u43 (R u12 Z500 12) 43)⟩,⟨(R (R u90 Z1336 90) u122 122),Z5530,(R (R u90 Z1336 90) u122 122),(R (R u90 Z1336 90) u122 122)⟩,⟨Z2068,(R Z6841 u28 28),Z2068,Z2068⟩,⟨(R u57 (R u43 Z3021 43) 57),(R Z7395 u116 116),(R u57 (R u43 Z3021 43) 57),(R u57 (R u43 Z3021 43) 57)⟩⟩,⟨⟨(R u7 Z719 7),Z4536,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1602 u91 91),Z5680,(R Z1602 u91 91),(R Z1602 u91 91)⟩,⟨Z2336,Z6926,Z2336,Z2336⟩,⟨Z3386,(R Z7525 u28 28),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3691,(R Z7734 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z999 84),Z5037,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1794,Z5862,Z1794,Z1794⟩,⟨Z2652,Z7146,Z2652,Z2652⟩⟩,⟨⟨(R u7 Z338 7),Z3873,Z7847,(R u7 Z338 7)⟩,⟨(R u71 Z1163 71),(R Z5443 u91 91),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1966,Z6759,Z1966,Z1966⟩,⟨Z2859,Z7264,Z2859,Z2859⟩⟩,⟨⟨Z615,(R Z4368 u91 91),Z615,Z615⟩,⟨(R u84 Z1438 84),Z5580,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u57 Z2089 57),Z6860,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R (R Z3097 u28 28) u44 44) u64 64),Z7435,(R (R (R Z3097 u28 28) u44 44) u64 64),(R (R (R Z3097 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z758,Z4632,Z758,Z758⟩,⟨Z1640,Z5700,Z1640,Z1640⟩,⟨(R u43 Z2413 43),Z6968,(R u43 Z2413 43),(R u43 Z2413 43)⟩,⟨Z3458,Z7582,Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3546,(R Z7621 u116 116),(R u1 Z15 1)⟩,⟨(R Z810 u76 76),Z4698,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u65 Z1701 65),Z5752,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z7024,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3750,(R Z7760 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1049 u53 53),Z5223,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R Z1843 u44 44),Z6497,(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨Z2680,(R Z7186 u116 116),Z2680,Z2680⟩⟩,⟨⟨(R u1 Z392 1),(R Z4062 u91 91),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u84 Z1221 84),(R Z5486 u91 91),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u71 Z2012 71),Z6795,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2920,Z7294,Z2920,Z2920⟩⟩,⟨⟨Z653,Z4442,Z653,Z653⟩,⟨(R u126 (R u90 Z1533 90) 126),Z5615,(R u126 (R u90 Z1533 90) 126),(R u126 (R u90 Z1533 90) 126)⟩,⟨(R (R Z2187 u110 110) u122 122),Z6889,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨(R Z3263 u125 125),Z7462,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3611,Z7667,(R u65 Z32 65)⟩,⟨Z883,Z4935,Z883,Z883⟩,⟨Z1743,Z5788,Z1743,Z1743⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7060,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨Z295,Z3792,(R Z7785 u116 116),Z295⟩,⟨Z1103,Z5275,Z1103,Z1103⟩,⟨(R Z1895 u53 53),Z6723,(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨(R (R u117 Z2769 117) u125 125),(R Z7217 u28 28),(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨(R u12 Z455 12),Z4216,(R u12 Z455 12),(R u12 Z455 12)⟩,⟨(R u121 Z1279 121),Z5509,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2051,Z6820,Z2051,Z2051⟩,⟨(R u121 Z2956 121),Z7347,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z695,Z4491,Z695,Z695⟩,⟨Z1577,Z5655,Z1577,Z1577⟩,⟨(R u108 (R (R Z2292 u76 76) u107 107) 108),Z6906,(R u108 (R (R Z2292 u76 76) u107 107) 108),(R u108 (R (R Z2292 u76 76) u107 107) 108)⟩,⟨Z3353,(R Z7488 u116 116),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3658,(R Z7710 u116 116),(R u65 Z64 65)⟩,⟨Z932,Z4992,Z932,Z932⟩,⟨Z1764,Z5841,Z1764,Z1764⟩,⟨(R Z2611 u122 122),Z7104,(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨(R u71 Z326 71),Z3840,Z7818,(R u71 Z326 71)⟩,⟨(R u7 Z1132 7),(R Z5426 u91 91),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z6746 u116 116),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2832,(R Z7249 u28 28),Z2832,Z2832⟩⟩,⟨⟨(R (R (R Z543 u76 76) u91 91) u107 107),(R Z4340 u91 91),(R (R (R Z543 u76 76) u91 91) u107 107),(R (R (R Z543 u76 76) u91 91) u107 107)⟩,⟨(R (R u90 Z1340 90) u122 122),Z5539,(R (R u90 Z1340 90) u122 122),(R (R u90 Z1340 90) u122 122)⟩,⟨Z2073,(R (R Z6846 u28 28) u116 116),Z2073,Z2073⟩,⟨(R u57 Z3031 57),Z7405,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u7 Z725 7),Z4560,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1606,Z5685,Z1606,Z1606⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z6936 u28 28),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3437,Z7533,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3708,(R (R Z7739 u28 28) u116 116),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z1007 84),Z5044,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1814,Z5872,Z1814,Z1814⟩,⟨Z2658,Z7155,Z2658,Z2658⟩⟩,⟨⟨(R u7 Z342 7),Z3877,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1171 71),(R Z5449 u91 91),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z1974 u110 110),Z6764,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u117 Z2864 117),Z7269,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨Z625,Z4376,Z625,Z625⟩,⟨Z1464,Z5587,Z1464,Z1464⟩,⟨(R u121 Z2115 121),Z6866,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 Z3208 126),Z7443,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u12 Z771 12),Z4648,(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1649,Z5707,Z1649,Z1649⟩,⟨Z2429,Z6983,Z2429,Z2429⟩,⟨Z3489,(R Z7591 u28 28),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3572,Z7631,(R u65 Z20 65)⟩,⟨(R u1 Z823 1),Z4703,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1712,Z5769,Z1712,Z1712⟩,⟨(R u108 Z2487 108),Z7040,(R u108 Z2487 108),(R u108 Z2487 108)⟩⟩,⟨⟨Z261,Z3759,(R (R Z7768 u28 28) u116 116),Z261⟩,⟨(R u117 Z1064 117),Z5245,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u108 Z1849 108),Z6653,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R Z2691 u20 20),Z7193,(R Z2691 u20 20),(R Z2691 u20 20)⟩⟩,⟨⟨(R u65 Z418 65),Z4076,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u84 Z1225 84),(R Z5491 u91 91),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u71 Z2019 71),(R Z6804 u116 116),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R Z2929 u116 116) u128 128),Z7299,(R (R Z2929 u116 116) u128 128),(R (R Z2929 u116 116) u128 128)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4452,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u126 Z1541 126),Z5635,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u43 Z2207 43),Z6893,(R u43 Z2207 43),(R u43 Z2207 43)⟩,⟨Z3321,Z7468,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3616,Z7677,(R u1 Z36 1)⟩,⟨(R u84 Z891 84),(R Z4960 u91 91),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1751,Z5821,Z1751,Z1751⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7070,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u7 Z304 7),Z3821,Z7790,(R u7 Z304 7)⟩,⟨Z1114,Z5301,Z1114,Z1114⟩,⟨(R u117 Z1903 117),Z6728,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u126 (R u117 Z2803 117) 126),Z7222,(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩⟩,⟨⟨(R u90 Z483 90),Z4246,(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R u90 Z1317 90),Z5516,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2055,Z6826,Z2055,Z2055⟩,⟨(R u121 Z2963 121),Z7364,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z703 u110 110),Z4506,(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1582,Z5660,Z1582,Z1582⟩,⟨Z2310,Z6912,Z2310,Z2310⟩,⟨Z3373,(R Z7502 u28 28),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3668,Z7720,(R u65 Z68 65)⟩,⟨(R Z942 u20 20),Z4999,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u43 Z1770 43),Z5850,(R u43 Z1770 43),(R u43 Z1770 43)⟩,⟨Z2619,(R Z7128 u28 28),Z2619,Z2619⟩⟩,⟨⟨(R u71 Z330 71),Z3859,Z7831,(R u71 Z330 71)⟩,⟨(R u7 Z1141 7),(R Z5433 u91 91),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z1950 u46 46) u54 54),Z6751,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z2850,(R Z7254 u28 28),Z2850,Z2850⟩⟩,⟨⟨(R u12 Z551 12),(R Z4350 u91 91),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R Z1362 u28 28),Z5548,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2077,Z6850,Z2077,Z2077⟩,⟨(R u121 Z3045 121),Z7414,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u71 Z740 71),Z4571,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R Z1630 u30 30) u64 64),Z5690,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R u43 Z2402 43),Z6940,(R u43 Z2402 43),(R u43 Z2402 43)⟩,⟨Z3445,Z7546,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u12 Z156 12),Z3715,(R Z7743 u28 28),(R u12 Z156 12)⟩,⟨(R u84 Z1017 84),Z5049,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1818,Z6041,Z1818,Z1818⟩,⟨(R Z2662 u116 116),(R Z7161 u116 116),(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u71 Z362 71),Z3881,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1182,(R Z5454 u91 91),Z1182,Z1182⟩,⟨(R u7 Z1981 7),Z6772,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2876,Z7275,Z2876,Z2876⟩⟩,⟨⟨Z631,Z4396,Z631,Z631⟩,⟨(R (R Z1472 u30 30) u61 61),Z5592,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u121 Z2128 121),Z6871,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7447 u28 28),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z782,Z4662,Z782,Z782⟩,⟨(R Z1657 u128 128),Z5716,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2437,(R Z6993 u28 28),Z2437,Z2437⟩,⟨Z3501,(R Z7596 u28 28),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3589,(R Z7646 u28 28),(R u65 Z24 65)⟩,⟨(R u65 Z843 65),Z4708,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1724,Z5776,Z1724,Z1724⟩,⟨Z2507,Z7047,Z2507,Z2507⟩⟩,⟨⟨Z269,Z3775,Z7773,Z269⟩,⟨Z1077,Z5250,Z1077,Z1077⟩,⟨Z1857,Z6714,Z1857,Z1857⟩,⟨(R u117 Z2751 117),(R Z7200 u116 116),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u65 Z427 65),Z4100,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1235,(R Z5496 u91 91),Z1235,Z1235⟩,⟨Z2024,Z6810,Z2024,Z2024⟩,⟨(R u57 Z2939 57),(R Z7310 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z679,Z4466,Z679,Z679⟩,⟨(R u126 Z1546 126),Z5640,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R u43 Z2214 43) u44 44),Z6898,(R (R u43 Z2214 43) u44 44),(R (R u43 Z2214 43) u44 44)⟩,⟨Z3331,Z7474,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3623,(R Z7691 u28 28),(R u1 Z40 1)⟩,⟨(R u90 (R u84 Z901 84) 90),Z4977,(R u90 (R u84 Z901 84) 90),(R u90 (R u84 Z901 84) 90)⟩,⟨Z1755,Z5827,Z1755,Z1755⟩,⟨(R Z2581 u54 54),Z7074,(R Z2581 u54 54),(R Z2581 u54 54)⟩⟩,⟨⟨(R u7 Z317 7),Z3827,Z7798,(R u7 Z317 7)⟩,⟨Z1121,Z5310,Z1121,Z1121⟩,⟨(R u117 Z1911 117),Z6735,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u126 Z2812 126),(R Z7228 u28 28),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R Z488 u76 76),(R Z4318 u91 91),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u90 Z1325 90),Z5525,(R u90 Z1325 90),(R u90 Z1325 90)⟩,⟨Z2061,Z6834,Z2061,Z2061⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7383,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u7 Z710 7),Z4524,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1594,Z5667,Z1594,Z1594⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6922 u28 28),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3380,Z7513,Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z87,Z3675,(R Z7725 u116 116),Z87⟩,⟨(R u84 Z950 84),Z5015,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u43 Z1779 43),Z5855,(R u43 Z1779 43),(R u43 Z1779 43)⟩,⟨Z2629,Z7139,Z2629,Z2629⟩⟩,⟨⟨Z334,Z3863,Z7836,Z334⟩,⟨(R u7 Z1148 7),(R Z5438 u91 91),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1956,Z6755,Z1956,Z1956⟩,⟨(R u117 Z2854 117),Z7259,(R u117 Z2854 117),(R u117 Z2854 117)⟩⟩,⟨⟨(R (R (R u12 Z570 12) u28 28) u44 44),(R Z4359 u91 91),(R (R (R u12 Z570 12) u28 28) u44 44),(R (R (R u12 Z570 12) u28 28) u44 44)⟩,⟨(R Z1366 u28 28),Z5574,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2081,Z6855,Z2081,Z2081⟩,⟨Z3071,Z7420,Z3071,Z3071⟩⟩,⟨⟨(R u71 Z748 71),Z4586,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1634,Z5695,Z1634,Z1634⟩,⟨(R u43 Z2407 43),(R Z6957 u116 116),(R u43 Z2407 43),(R u43 Z2407 43)⟩,⟨Z3451,Z7556,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3722,(R Z7749 u28 28),(R u84 Z186 84)⟩,⟨(R (R u84 Z1021 84) u116 116),Z5056,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1824,Z6281,Z1824,Z1824⟩,⟨Z2667,Z7173,Z2667,Z2667⟩⟩,⟨⟨(R u71 Z366 71),Z3886,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1205 u20 20),(R Z5465 u91 91),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u7 Z1990 7),Z6782,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2888,Z7280,Z2888,Z2888⟩⟩,⟨⟨Z641,Z4414,Z641,Z641⟩,⟨Z1485,Z5597,Z1485,Z1485⟩,⟨(R (R Z2157 u44 44) u46 46),(R Z6876 u116 116),(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨Z3254,(R Z7452 u28 28),Z3254,Z3254⟩⟩,⟨⟨Z799,Z4672,Z799,Z799⟩,⟨(R u1 Z1672 1),Z5738,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2449 u107 107),(R (R Z6999 u28 28) u116 116),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3519,Z7602,Z3519,Z3519⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3533,Z7615,(R u1 Z7 1)⟩,⟨(R Z807 u76 76),Z4686,(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R u65 Z1695 65),Z5745,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2454,(R Z7007 u116 116),Z2454,Z2454⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3738,(R Z7756 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1044,(R Z5220 u91 91),Z1044,Z1044⟩,⟨Z1834,Z6377,Z1834,Z1834⟩,⟨Z2674,Z7182,Z2674,Z2674⟩⟩,⟨⟨Z386,Z3955,Z386,Z386⟩,⟨(R u84 Z1215 84),(R Z5471 u91 91),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u7 Z1997 7),Z6790,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R Z2904 u54 54) u64 64),(R Z7290 u116 116),(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨Z650,Z4426,Z650,Z650⟩,⟨(R Z1498 u125 125),Z5611,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u108 Z2166 108),Z6886,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R (R Z3259 u125 125) u128 128),Z7458,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3608,Z7654,(R u65 Z29 65)⟩,⟨(R u65 Z856 65),Z4730,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1739,Z5782,Z1739,Z1739⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7056,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨Z291,Z3783,(R Z7780 u116 116),Z291⟩,⟨(R (R Z1100 u30 30) u54 54),Z5258,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1873,Z6719,Z1873,Z1873⟩,⟨(R u117 Z2764 117),(R Z7205 u28 28),(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨Z440,(R Z4196 u91 91),Z440,Z440⟩,⟨(R u121 (R u90 Z1268 90) 121),(R Z5502 u91 91),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨Z2042,(R Z6816 u116 116),Z2042,Z2042⟩,⟨(R u57 Z2947 57),Z7329,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z689,Z4482,Z689,Z689⟩,⟨Z1562,Z5650,Z1562,Z1562⟩,⟨(R u108 (R Z2289 u107 107) 108),Z6903,(R u108 (R Z2289 u107 107) 108),(R u108 (R Z2289 u107 107) 108)⟩,⟨Z3341,Z7482,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3645,Z7698,(R u1 Z45 1)⟩,⟨(R u90 Z907 90),Z4989,(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1761,Z5837,Z1761,Z1761⟩,⟨(R (R Z2607 u116 116) u122 122),Z7089,(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩⟩,⟨⟨(R u71 Z322 71),Z3833,(R Z7815 u116 116),(R u71 Z322 71)⟩,⟨Z1127,(R Z5421 u91 91),Z1127,Z1127⟩,⟨Z1928,Z6742,Z1928,Z1928⟩,⟨Z2825,Z7242,Z2825,Z2825⟩⟩,⟨⟨(R u43 (R u12 Z503 12) 43),(R Z4330 u91 91),(R u43 (R u12 Z503 12) 43),(R u43 (R u12 Z503 12) 43)⟩,⟨(R (R u90 Z1337 90) u122 122),Z5531,(R (R u90 Z1337 90) u122 122),(R (R u90 Z1337 90) u122 122)⟩,⟨Z2069,(R Z6842 u28 28),Z2069,Z2069⟩,⟨(R u57 Z3022 57),Z7398,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z720 7),Z4546,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1603,Z5681,Z1603,Z1603⟩,⟨Z2339,(R Z6930 u116 116),Z2339,Z2339⟩,⟨Z3388,(R Z7528 u28 28),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3694,(R Z7735 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z1001 84),Z5040,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1797,Z5866,Z1797,Z1797⟩,⟨Z2655,Z7147,Z2655,Z2655⟩⟩,⟨⟨(R u7 Z339 7),Z3874,(R Z7852 u116 116),(R u7 Z339 7)⟩,⟨(R u71 Z1165 71),(R Z5444 u91 91),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1969,Z6761,Z1969,Z1969⟩,⟨Z2860,Z7265,Z2860,Z2860⟩⟩,⟨⟨Z620,Z4370,Z620,Z620⟩,⟨Z1447,Z5584,Z1447,Z1447⟩,⟨(R u57 (R u43 Z2095 43) 57),(R Z6861 u116 116),(R u57 (R u43 Z2095 43) 57),(R u57 (R u43 Z2095 43) 57)⟩,⟨(R u108 Z3107 108),Z7438,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u12 Z764 12),Z4642,(R u12 Z764 12),(R u12 Z764 12)⟩,⟨Z1643,Z5701,Z1643,Z1643⟩,⟨(R u43 Z2418 43),Z6973,(R u43 Z2418 43),(R u43 Z2418 43)⟩,⟨Z3470,(R Z7588 u28 28),Z3470,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3547,Z7622,(R u1 Z17 1)⟩,⟨Z811,Z4699,Z811,Z811⟩,⟨(R u65 Z1703 65),Z5763,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2479 u44 44) u64 64),(R Z7025 u116 116),(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3754,(R (R Z7761 u28 28) u116 116),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u117 Z1053 117),Z5233,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1845,(R Z6545 u28 28),Z1845,Z1845⟩,⟨Z2683,Z7189,Z2683,Z2683⟩⟩,⟨⟨(R u1 Z398 1),(R Z4064 u91 91),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1222,(R Z5487 u91 91),Z1222,Z1222⟩,⟨(R u71 Z2013 71),(R Z6796 u28 28),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R Z2925 u116 116) u128 128),Z7295,(R (R Z2925 u116 116) u128 128),(R (R Z2925 u116 116) u128 128)⟩⟩,⟨⟨Z654,Z4446,Z654,Z654⟩,⟨(R u126 Z1535 126),Z5616,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u43 Z2200 43),Z6890,(R u43 Z2200 43),(R u43 Z2200 43)⟩,⟨Z3317,Z7463,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3613,Z7673,(R u65 Z33 65)⟩,⟨(R (R Z885 u20 20) u26 26),Z4936,(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨Z1746,Z5817,Z1746,Z1746⟩,⟨(R u121 Z2547 121),Z7061,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z296,Z3799,Z7786,Z296⟩,⟨Z1105,Z5285,Z1105,Z1105⟩,⟨(R Z1897 u53 53),Z6724,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R (R u117 Z2770 117) u125 125),Z7218,(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨(R u90 Z472 90),Z4224,(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R u121 Z1280 121),Z5510,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2052,Z6821,Z2052,Z2052⟩,⟨(R u121 Z2957 121),(R Z7356 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z700 u110 110),Z4494,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1578,Z5656,Z1578,Z1578⟩,⟨(R u108 (R (R Z2293 u76 76) u107 107) 108),(R Z6907 u28 28),(R u108 (R (R Z2293 u76 76) u107 107) 108),(R u108 (R (R Z2293 u76 76) u107 107) 108)⟩,⟨Z3357,(R Z7491 u28 28),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3661,Z7712,(R u65 Z65 65)⟩,⟨Z935,Z4995,Z935,Z935⟩,⟨Z1765,Z5842,Z1765,Z1765⟩,⟨(R (R Z2612 u116 116) u122 122),Z7112,(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩⟩,⟨⟨(R u71 Z327 71),Z3841,Z7824,(R u71 Z327 71)⟩,⟨(R u7 Z1135 7),(R Z5429 u91 91),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z1946 u46 46),Z6748,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨Z2833,(R Z7250 u28 28),Z2833,Z2833⟩⟩,⟨⟨(R (R (R Z544 u76 76) u91 91) u107 107),(R Z4342 u91 91),(R (R (R Z544 u76 76) u91 91) u107 107),(R (R (R Z544 u76 76) u91 91) u107 107)⟩,⟨Z1352,Z5540,Z1352,Z1352⟩,⟨Z2074,(R Z6847 u28 28),Z2074,Z2074⟩,⟨(R u57 (R u43 Z3032 43) 57),Z7411,(R u57 (R u43 Z3032 43) 57),(R u57 (R u43 Z3032 43) 57)⟩⟩,⟨⟨(R u71 Z733 71),Z4562,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1614,Z5686,Z1614,Z1614⟩,⟨(R (R Z2346 u110 110) u125 125),Z6937,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3439,Z7534,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3710,(R Z7740 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z1008 84),Z5045,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R Z1815 u107 107),Z5961,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2659,(R Z7156 u116 116),Z2659,Z2659⟩⟩,⟨⟨(R u7 Z343 7),Z3878,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1172 71),(R Z5451 u91 91),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z1975 u110 110),Z6766,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u117 Z2865 117),(R Z7270 u116 116),(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨Z626,Z4380,Z626,Z626⟩,⟨(R (R Z1469 u30 30) u61 61),Z5588,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u121 Z2117 121),(R Z6867 u116 116),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126) u128 128),(R Z7444 u28 28),(R (R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126) u128 128)⟩⟩,⟨⟨Z774,Z4650,Z774,Z774⟩,⟨(R Z1654 u128 128),Z5711,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2430,Z6986,Z2430,Z2430⟩,⟨Z3491,(R Z7592 u28 28),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3574,Z7634,(R u65 Z21 65)⟩,⟨(R u1 Z825 1),Z4704,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1713,Z5772,Z1713,Z1713⟩,⟨Z2489,Z7042,Z2489,Z2489⟩⟩,⟨⟨Z263,Z3760,Z7769,Z263⟩,⟨(R u117 Z1067 117),Z5246,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1851,(R Z6665 u116 116),Z1851,Z1851⟩,⟨(R u117 Z2746 117),Z7195,(R u117 Z2746 117),(R u117 Z2746 117)⟩⟩,⟨⟨(R u65 Z421 65),Z4082,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u84 Z1226 84),(R Z5492 u91 91),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u71 Z2021 71),Z6806,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R Z2930 u116 116) u128 128),Z7300,(R (R Z2930 u116 116) u128 128),(R (R Z2930 u116 116) u128 128)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4458,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u126 Z1542 126),Z5636,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R (R u43 Z2210 43) u44 44),Z6894,(R (R u43 Z2210 43) u44 44),(R (R u43 Z2210 43) u44 44)⟩,⟨Z3322,Z7469,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3617,(R Z7680 u116 116),(R u1 Z37 1)⟩,⟨(R u90 (R u84 Z892 84) 90),(R Z4964 u91 91),(R u90 (R u84 Z892 84) 90),(R u90 (R u84 Z892 84) 90)⟩,⟨Z1752,Z5823,Z1752,Z1752⟩,⟨Z2560,Z7071,Z2560,Z2560⟩⟩,⟨⟨(R u7 Z306 7),Z3823,(R Z7794 u116 116),(R u7 Z306 7)⟩,⟨Z1116,Z5302,Z1116,Z1116⟩,⟨(R u117 Z1905 117),Z6731,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u126 (R u117 Z2806 117) 126),Z7224,(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨Z484,Z4248,Z484,Z484⟩,⟨(R u90 Z1319 90),Z5519,(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨Z2056,(R Z6827 u116 116),Z2056,Z2056⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7367,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R Z704 u110 110),Z4508,(R Z704 u110 110),(R Z704 u110 110)⟩,⟨Z1583,Z5661,Z1583,Z1583⟩,⟨Z2313,(R Z6915 u116 116),Z2313,Z2313⟩,⟨Z3375,Z7503,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3670,(R Z7721 u116 116),(R u65 Z69 65)⟩,⟨Z943,Z5000,Z943,Z943⟩,⟨(R u43 Z1773 43),Z5851,(R u43 Z1773 43),(R u43 Z1773 43)⟩,⟨Z2620,(R Z7131 u28 28),Z2620,Z2620⟩⟩,⟨⟨(R u71 Z331 71),Z3860,(R Z7832 u116 116),(R u71 Z331 71)⟩,⟨(R u7 Z1143 7),(R Z5435 u91 91),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1951,Z6752,Z1951,Z1951⟩,⟨(R Z2851 u53 53),(R (R Z7255 u28 28) u116 116),(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨(R u12 Z557 12),(R Z4351 u91 91),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R Z1363 u28 28),Z5549,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2078,Z6851,Z2078,Z2078⟩,⟨(R u121 Z3046 121),Z7416,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z742 71),Z4578,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R Z1631 u28 28) u64 64),Z5691,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2403,(R Z6944 u116 116),Z2403,Z2403⟩,⟨Z3446,Z7552,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3716,(R Z7745 u28 28),(R Z164 u20 20)⟩,⟨(R (R u84 Z1018 84) u116 116),Z5050,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1819,Z6053,Z1819,Z1819⟩,⟨(R Z2663 u116 116),Z7162,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u71 Z363 71),Z3882,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1191,(R Z5459 u91 91),Z1191,Z1191⟩,⟨(R u7 Z1984 7),Z6773,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2878,(R Z7276 u116 116),Z2878,Z2878⟩⟩,⟨⟨Z632,Z4402,Z632,Z632⟩,⟨Z1475,Z5593,Z1475,Z1475⟩,⟨(R Z2131 u107 107),(R Z6872 u116 116),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7448 u28 28),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z787,Z4666,Z787,Z787⟩,⟨(R Z1658 u128 128),Z5730,(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨Z2441,(R Z6995 u28 28),Z2441,Z2441⟩,⟨Z3505,Z7597,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3591,(R Z7649 u28 28),(R u65 Z25 65)⟩,⟨(R u65 Z849 65),Z4722,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1726,Z5777,Z1726,Z1726⟩,⟨(R u57 Z2509 57),Z7048,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨Z270,Z3776,(R Z7774 u116 116),Z270⟩,⟨Z1079,Z5251,Z1079,Z1079⟩,⟨(R u108 Z1859 108),Z6715,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u117 Z2755 117),Z7201,(R u117 Z2755 117),(R u117 Z2755 117)⟩⟩,⟨⟨(R u65 Z428 65),Z4102,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u57 Z1248 57),(R Z5497 u91 91),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2030,Z6811,Z2030,Z2030⟩,⟨(R u57 Z2940 57),Z7314,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z680,Z4468,Z680,Z680⟩,⟨Z1553,Z5641,Z1553,Z1553⟩,⟨(R u108 Z2279 108),(R Z6899 u116 116),(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z3333,Z7476,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3632,(R Z7692 u28 28),(R u1 Z41 1)⟩,⟨(R u84 Z902 84),Z4978,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1756,Z5830,Z1756,Z1756⟩,⟨(R Z2582 u54 54),Z7075,(R Z2582 u54 54),(R Z2582 u54 54)⟩⟩,⟨⟨(R u71 Z318 71),Z3828,Z7800,(R u71 Z318 71)⟩,⟨Z1123,Z5312,Z1123,Z1123⟩,⟨(R u117 Z1914 117),Z6737,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u126 Z2813 126),Z7232,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u12 Z496 12),(R Z4320 u91 91),(R u12 Z496 12),(R u12 Z496 12)⟩,⟨(R u90 Z1326 90),Z5526,(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨Z2062,(R Z6837 u116 116),Z2062,Z2062⟩,⟨Z3018,Z7385,Z3018,Z3018⟩⟩,⟨⟨(R u7 Z713 7),Z4530,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1595,Z5669,Z1595,Z1595⟩,⟨(R Z2321 u61 61),Z6923,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3382,Z7516,Z3382,Z3382⟩⟩⟩,⟨⟨⟨Z88,Z3677,(R Z7730 u116 116),Z88⟩,⟨(R Z969 u91 91),Z5016,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u43 Z1782 43),Z5856,(R u43 Z1782 43),(R u43 Z1782 43)⟩,⟨Z2632,Z7140,Z2632,Z2632⟩⟩,⟨⟨(R u7 Z335 7),Z3864,(R Z7840 u116 116),(R u7 Z335 7)⟩,⟨(R u7 Z1149 7),(R Z5440 u91 91),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1957,Z6756,Z1957,Z1957⟩,⟨(R u117 Z2855 117),Z7260,(R u117 Z2855 117),(R u117 Z2855 117)⟩⟩,⟨⟨(R (R (R u12 Z571 12) u28 28) u44 44),(R Z4362 u91 91),(R (R (R u12 Z571 12) u28 28) u44 44),(R (R (R u12 Z571 12) u28 28) u44 44)⟩,⟨(R u90 (R u84 Z1431 84) 90),Z5575,(R u90 (R u84 Z1431 84) 90),(R u90 (R u84 Z1431 84) 90)⟩,⟨Z2082,Z6856,Z2082,Z2082⟩,⟨(R (R Z3092 u44 44) u64 64),(R Z7421 u116 116),(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩⟩,⟨⟨(R u71 Z749 71),Z4622,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1635,Z5696,Z1635,Z1635⟩,⟨(R u43 Z2408 43),Z6962,(R u43 Z2408 43),(R u43 Z2408 43)⟩,⟨Z3452,Z7565,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3724,(R Z7751 u28 28),(R Z189 u76 76)⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z5208 u91 91),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1825,Z6313,Z1825,Z1825⟩,⟨Z2668,Z7175,Z2668,Z2668⟩⟩,⟨⟨(R u71 Z367 71),Z3899,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1206,(R Z5466 u91 91),Z1206,Z1206⟩,⟨(R u7 Z1992 7),(R Z6783 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2897,(R Z7281 u116 116),Z2897,Z2897⟩⟩,⟨⟨Z644,Z4416,Z644,Z644⟩,⟨Z1487,Z5598,Z1487,Z1487⟩,⟨(R (R Z2159 u44 44) u46 46),(R Z6881 u116 116),(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨Z3255,Z7453,Z3255,Z3255⟩⟩,⟨⟨Z800,Z4674,Z800,Z800⟩,⟨Z1680,Z5740,Z1680,Z1680⟩,⟨(R Z2450 u107 107),(R Z7000 u28 28),(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3521,(R Z7603 u116 116),Z3521,Z3521⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39963 ok39963)
