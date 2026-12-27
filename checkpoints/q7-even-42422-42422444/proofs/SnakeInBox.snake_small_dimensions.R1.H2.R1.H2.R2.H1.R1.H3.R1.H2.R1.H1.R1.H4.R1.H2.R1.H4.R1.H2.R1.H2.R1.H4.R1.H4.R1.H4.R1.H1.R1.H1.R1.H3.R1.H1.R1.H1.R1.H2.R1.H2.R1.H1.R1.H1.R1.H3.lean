import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s39436 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309867) (lf 57349) (lf 57349)) (node (lf 103914654638229) (lf 1053941275965358132) (lf 103914654638229) (lf 103914654638229)) (node (lf 16711622837) (lf 7305658325498614562824) (lf 16711622837) (lf 16711622837)) (node (lf 14698569931) (lf 936839988938145830) (lf 14698569931) (lf 14698569931))) (node (node (lf 1188989884648439812) (lf 136349911932956) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 11476983971) (lf 1026940568519524424) (lf 11476983971) (lf 11476983971)) (node (lf 106115557105825) (lf 6272568601973985820684) (lf 106115557105825) (lf 106115557105825)) (node (lf 1892455) (lf 7969885257028256448574) (lf 1892455) (lf 1892455))) (node (node (lf 5436088337) (lf 136352327884864) (lf 5436088337) (lf 5436088337)) (node (lf 90067113590792198824411146) (lf 1103490769484300296) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 57729259986953) (lf 828747003763834900) (lf 57729259986953) (lf 57729259986953)) (lf 132507192058031)) (node (node (lf 12416376981) (lf 136354743771236) (lf 12416376981) (lf 12416376981)) (node (lf 35737416622125) (lf 1103500669115629636) (lf 35737416622125) (lf 35737416622125)) (node (lf 101553901350691461164236816) (lf 828753601639006240) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 2023663))) (node (node (node (lf 1335429) (lf 3211591) (lf 1335429) (lf 1335429)) (node (lf 4228112407) (lf 1008922871206674486) (lf 4228112407) (lf 4228112407)) (node (lf 105015911276715) (lf 7969786148149640167432) (lf 105015911276715) (lf 105015911276715)) (node (lf 1794207) (lf 882798992432857130) (lf 1794207) (lf 1794207))) (node (node (lf 42334217674757) (lf 1035922481355735084) (lf 42334217674757) (lf 42334217674757)) (node (lf 15369281699) (lf 136354475016268) (lf 15369281699) (lf 15369281699)) (node (lf 14161600707) (lf 6272613637970259607564) (lf 14161600707) (lf 14161600707)) (node (lf 1108016365720617126) (lf 972886378143219782) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 1812127763) (lf 119852807847947) (lf 1812127763) (lf 1812127763)) (node (lf 1417261) (lf 1103472078591655956) (lf 1417261) (lf 1417261)) (node (lf 58829040083011) (lf 7305631311597431685142) (lf 58829040083011) (lf 58829040083011)) (lf 62129789796432)) (node (node (lf 14564139169) (lf 136355549077616) (lf 14564139169) (lf 14564139169)) (node (lf 12953460909) (lf 6493884492663606050824) (lf 12953460909) (lf 12953460909)) (node (lf 14698569923) (lf 7969885240535582031904) (lf 14698569923) (lf 14698569923)) (lf 3293449))) (node (node (node (lf 2483101701) (lf 3277145) (lf 2483101701) (lf 2483101701)) (node (lf 53330676293649) (lf 1117018064396517434) (lf 53330676293649) (lf 53330676293649)) (node (lf 12685058221) (lf 7969876220142187741192) (lf 12685058221) (lf 12685058221)) (node (lf 1013430876934635680) (lf 7969885249331675054128) (lf 1013430876934635680) (lf 1013430876934635680))) (node (node (lf 385041) (lf 1080962874132037643) (lf 385041) (lf 385041)) (node (lf 56628540203047) (lf 136354072313942) (lf 56628540203047) (lf 56628540203047)) (node (lf 125908377182403) (lf 7674593209172499939340) (lf 125908377182403) (lf 125908377182403)) (lf 130307900334283)) (node (node (lf 46732801187861) (lf 1053958868151468043) (lf 46732801187861) (lf 46732801187861)) (node (lf 103915728511117) (lf 1103478676735262756) (lf 103915728511117) (lf 103915728511117)) (node (lf 44535388872717) (lf 972859989864153110) (lf 44535388872717) (lf 44535388872717)) (lf 64877763379250)) (node (node (lf 85232590957989897410068490) (lf 1117009266290098204) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 3959873587) (lf 7969660047360073564168) (lf 3959873587) (lf 3959873587)) (node (lf 9003002018649834406084) (lf 792723701350400036) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3227925))) (node (node (node (lf 13221666949) (lf 85765531074571) (lf 13221666949) (lf 13221666949)) (node (lf 123705863938193) (lf 1117018064799170624) (lf 123705863938193) (lf 123705863938193)) (node (lf 12953575599) (lf 5903624713299868942348) (lf 12953575599) (lf 12953575599)) (node (lf 8634112179769926238370) (lf 972886383511928902) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 1302663) (lf 16644137014) (lf 1302663) (lf 1302663)) (node (lf 12416491657) (lf 1117019166726733924) (lf 12416491657) (lf 12416491657)) (node (lf 98531217821735768159698950) (lf 101164465848332) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 15906676909)) (node (node (lf 14295670933) (lf 136354072715354) (lf 14295670933) (lf 14295670933)) (node (lf 4228243499) (lf 1103489672657010736) (lf 4228243499) (lf 4228243499)) (node (lf 13893198023) (lf 7453250302382673575962) (lf 13893198023) (lf 13893198023)) (lf 7986798679)) (node (node (lf 18143888236565) (lf 136350985191468) (lf 18143888236565) (lf 18143888236565)) (node (lf 103916265447573) (lf 693629116385280008) (lf 103916265447573) (lf 103916265447573)) (node (lf 1549291054346977352) (lf 855785095410728998) (lf 1549291054346977352) (lf 1549291054346977352)) (lf 3244321)))) (node (node (node (node (lf 548869) (lf 3260721) (lf 548869) (lf 548869)) (node (lf 6936696433977169445004) (lf 136351522144308) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 16711688377) (lf 747672311913824264) (lf 16711688377) (lf 16711688377)) (node (lf 990912328639266970) (lf 7231916403891613597738) (lf 990912328639266970) (lf 990912328639266970))) (node (node (lf 1138699) (lf 94567328563244) (lf 1138699) (lf 1138699)) (node (lf 15235113123) (lf 1035953265466703944) (lf 15235113123) (lf 15235113123)) (node (lf 869299194036617376) (lf 8781325796003048243212) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 61029808136231) (lf 7969885260326791331908) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 11879456909) (lf 9060401224) (lf 11879456909) (lf 11879456909)) (node (lf 129204361732267) (lf 134699302060040) (lf 129204361732267) (lf 129204361732267)) (node (lf 57730333745221) (lf 7231844334202947633172) (lf 57730333745221) (lf 57730333745221)) (lf 131407411994831)) (node (node (lf 14563942551) (lf 1053968765970890854) (lf 14563942551) (lf 14563942551)) (node (lf 62125695672337) (lf 134703462809670) (lf 62125695672337) (lf 62125695672337)) (node (lf 131955422773392) (lf 7674611234566125731872) (lf 131955422773392) (lf 131955422773392)) (lf 16510730430))) (node (node (node (lf 1335431) (lf 3342663) (lf 1335431) (lf 1335431)) (node (lf 1319071) (lf 136354475016246) (lf 1319071) (lf 1319071)) (node (lf 855787295844221098) (lf 891813890416492552) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 6510280784) (lf 8781541985277836836906) (lf 6510280784) (lf 6510280784))) (node (node (lf 81000834017446539126980612) (lf 1080958476085461003) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11611185285) (lf 136355146186828) (lf 11611185285) (lf 11611185285)) (node (lf 8338874188302428700867) (lf 7453205258689818394636) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 62129454243913) (lf 1071967769371410506) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 12013707411) (lf 126452897726540) (lf 12013707411) (lf 12013707411)) (node (lf 26941055082509) (lf 1103500665894404116) (lf 26941055082509) (lf 26941055082509)) (node (lf 99740291179273090748661770) (lf 828753600967917590) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 62129386946608)) (node (node (lf 972878685320429716) (lf 6862963500321660567580) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 132504104607917) (lf 7305541231908302716936) (lf 132504104607917) (lf 132504104607917)) (node (lf 46734814781461) (lf 8781587015776552484896) (lf 46734814781461) (lf 46734814781461)) (lf 3244301))) (node (node (node (lf 4630618117) (lf 3162479) (lf 4630618117) (lf 4630618117)) (node (lf 87046201075363972919820304) (lf 1008911876090298432) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 1564735) (lf 7969885227341442498568) (lf 1564735) (lf 1564735)) (node (lf 6778806339) (lf 972874283515314224) (lf 6778806339) (lf 6778806339))) (node (node (lf 385055) (lf 105557411676171) (lf 385055) (lf 385055)) (node (lf 88859811120685952352403462) (lf 136354877718614) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 125357547602052) (lf 7453250294686092181516) (lf 125357547602052) (lf 125357547602052)) (lf 131407411765419)) (node (node (lf 10182981059645083369476) (lf 119852807929867) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 6936768500368374268044) (lf 134701181108260) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 43985633050636) (lf 7305631313796454940698) (lf 43985633050636) (lf 43985633050636)) (lf 2023651)) (node (node (lf 102814874558611) (lf 8486529180390187106332) (lf 102814874558611) (lf 102814874558611)) (node (lf 12148170915) (lf 7010438362724686807048) (lf 12148170915) (lf 12148170915)) (node (lf 9003002018649834291348) (lf 101166076461092) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3211543))) (node (node (node (lf 73735) (lf 85766739034123) (lf 73735) (lf 73735)) (node (lf 15101075617) (lf 116553870311496) (lf 15101075617) (lf 15101075617)) (node (lf 864796144299262110) (lf 6493920523659648335884) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 57181383442500) (lf 972888582535184458) (lf 57181383442500) (lf 57181383442500))) (node (node (lf 1695903) (lf 981886979388424203) (lf 1695903) (lf 1695903)) (node (lf 96768164659336) (lf 1117024664419172454) (lf 96768164659336) (lf 96768164659336)) (node (lf 126457193447558) (lf 7453367388276404027404) (lf 126457193447558) (lf 126457193447558)) (lf 62129856929871)) (node (node (lf 117110136283269) (lf 1053965465221333003) (lf 117110136283269) (lf 117110136283269)) (node (lf 7449600047) (lf 134702926594110) (lf 7449600047) (lf 7449600047)) (node (lf 16040714439) (lf 7010555466210603302938) (lf 16040714439) (lf 16040714439)) (lf 16712130791)) (node (node (lf 17594132414484) (lf 1117012565898772524) (lf 17594132414484) (lf 17594132414484)) (node (lf 9002857884217955877012) (lf 7969714090555602108424) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16711885013) (lf 936849888703545382) (lf 16711885013) (lf 16711885013)) (lf 3227941)))) (node (node (node (node (lf 548875) (lf 3277119) (lf 548875) (lf 548875)) (node (lf 8117414155484147122316) (lf 1117019163505508404) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 34088820293674) (lf 7010528434717234380808) (lf 34088820293674) (lf 34088820293674)) (node (lf 15101305045) (lf 909828291207708714) (lf 15101305045) (lf 15101305045))) (node (node (lf 614411) (lf 94563100622859) (lf 614411) (lf 614411)) (node (lf 55528894275619) (lf 1080990361923141704) (lf 55528894275619) (lf 55528894275619)) (node (lf 5033730115) (lf 828747003226963980) (lf 5033730115) (lf 5033730115)) (node (lf 135805726941383) (lf 936856481612562500) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 14026940553) (lf 125353386082376) (lf 14026940553) (lf 14026940553)) (node (lf 129204361715875) (lf 1103472078054785036) (lf 129204361715875) (lf 129204361715875)) (node (lf 48933703852041) (lf 882786897804951572) (lf 48933703852041) (lf 48933703852041)) (lf 16040911055)) (node (node (lf 10805747849) (lf 136354877718535) (lf 10805747849) (lf 10805747849)) (node (lf 91882494649641645491191824) (lf 134704670769240) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 1728595) (lf 936849888300892192) (lf 1728595) (lf 1728595)) (lf 3227907))) (node (node (node (lf 1597579) (lf 3342667) (lf 1597579) (lf 1597579)) (node (lf 12819095703) (lf 136355548889142) (lf 12819095703) (lf 12819095703)) (node (lf 855786745484361882) (lf 101164197412872) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 53332220182560) (lf 936849889374634032) (lf 53332220182560) (lf 53332220182560))) (node (node (lf 95118293049477) (lf 98960878764043) (lf 95118293049477) (lf 95118293049477)) (node (lf 15369281669) (lf 1117012568583127124) (lf 15369281669) (lf 15369281669)) (node (lf 55531042021443) (lf 828752500785184780) (lf 55531042021443) (lf 55531042021443)) (lf 1925227)) (node (node (lf 14161207443) (lf 16643620871) (lf 14161207443) (lf 14161207443)) (node (lf 26391299260428) (lf 134700241584150) (lf 26391299260428) (lf 26391299260428)) (node (lf 129207314768067) (lf 936849887629803542) (lf 129207314768067) (lf 129207314768067)) (lf 132507124990160)) (node (node (lf 1269787) (lf 8486313007608072929308) (lf 1269787) (lf 1269787)) (node (lf 16174686353) (lf 630578721601978376) (lf 16174686353) (lf 16174686353)) (node (lf 46734747664404) (lf 7010528450110397169700) (lf 46734747664404) (lf 46734747664404)) (lf 3162383))) (node (node (node (lf 9463472261) (lf 3342703) (lf 9463472261) (lf 9463472261)) (node (lf 106113677910173) (lf 136352327368768) (lf 106113677910173) (lf 106113677910173)) (node (lf 35738356211759) (lf 909801898499457032) (lf 35738356211759) (lf 35738356211759)) (node (lf 15772459235) (lf 936853188446388286) (lf 15772459235) (lf 15772459235))) (node (node (lf 1187979) (lf 119856096297014) (lf 1187979) (lf 1187979)) (node (lf 11879637157) (lf 1117018066544001114) (lf 11879637157) (lf 11879637157)) (node (lf 1630279) (lf 7010555458514021908492) (lf 1630279) (lf 1630279)) (lf 1071986469458493610)) (node (node (lf 99516339626131) (lf 16644104278) (lf 99516339626131) (lf 99516339626131)) (node (lf 8707709974640019669132) (lf 1103490771497566246) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 7449747535) (lf 7453223280784909303834) (lf 7449747535) (lf 7449747535)) (lf 1859763)) (node (node (lf 120407194820755) (lf 1117024659453116444) (lf 120407194820755) (lf 120407194820755)) (node (lf 837768498751226002) (lf 675614717875765256) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 47834326425623) (lf 7969885242734605287460) (lf 47834326425623) (lf 47834326425623)) (lf 3162395))) (node (node (node (lf 1122439) (lf 85767678558219) (lf 1122439) (lf 1122439)) (node (lf 2617548835) (lf 116554004594760) (lf 2617548835) (lf 2617548835)) (node (lf 4362584096) (lf 7305577262904345001996) (lf 4362584096) (lf 4362584096)) (node (lf 130307497681093) (lf 114361558171728) (lf 130307497681093) (lf 130307497681093))) (node (node (lf 1140957193) (lf 136351924568075) (lf 1140957193) (lf 1140957193)) (node (lf 1400875) (lf 1103464381204840456) (lf 1400875) (lf 1400875)) (node (lf 48933166964805) (lf 7674737324360576057356) (lf 48933166964805) (lf 48933166964805)) (lf 110620845065368920025317422)) (node (node (lf 47832447049751) (lf 136354475335776) (lf 47832447049751) (lf 47832447049751)) (node (lf 16040468655) (lf 134704671424600) (lf 16040468655) (lf 16040468655)) (node (lf 53331750395977) (lf 7453340374375221149722) (lf 53331750395977) (lf 53331750395977)) (lf 1121531563521802424)) (node (node (lf 88521223397525) (lf 1117021361991925804) (lf 88521223397525) (lf 88521223397525)) (node (lf 34638307581975) (lf 6493992579054663139336) (lf 34638307581975) (lf 34638307581975)) (node (lf 50033349713947) (lf 7674728331454972461094) (lf 50033349713947) (lf 50033349713947)) (lf 3227943)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227973) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 2214846487) (lf 136352327270454) (lf 2214846487) (lf 2214846487)) (node (lf 105016045559979) (lf 765686710423339016) (lf 105016045559979) (lf 105016045559979)) (node (lf 1843419) (lf 7305766430581369323562) (lf 1843419) (lf 1843419))) (node (node (lf 1663115) (lf 981879282806915083) (lf 1663115) (lf 1663115)) (node (lf 10773132750418740527108) (lf 1080980466318344268) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 13624713411) (lf 7674539165976971395084) (lf 13624713411) (lf 13624713411)) (node (lf 1108016365720846534) (lf 909835983359918150) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 7674638256168252833928) (lf 16644104264) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 8633859947400709554314) (lf 1103489670241091596) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1663051) (lf 7674755343157132083220) (lf 1663051) (lf 1663051)) (lf 62129856913489)) (node (node (lf 14563844233) (lf 1080992560946429963) (lf 14563844233) (lf 14563844233)) (node (lf 132503030849709) (lf 5903588682303826657288) (lf 132503030849709) (lf 132503030849709)) (node (lf 5839151171) (lf 7305793446681575456800) (lf 5839151171) (lf 5839151171)) (lf 3178761))) (node (node (node (lf 7158066364012550996100) (lf 3260753) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 35736342749213) (lf 1117009268303364154) (lf 35736342749213) (lf 35736342749213)) (node (lf 12685107357) (lf 7453340364479616499720) (lf 12685107357) (lf 12685107357)) (node (lf 15101272225) (lf 7453340386469849055280) (lf 15101272225) (lf 15101272225))) (node (node (lf 774704907479523466) (lf 1026919677798285323) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 8412526040113556504708) (lf 1117018066141347924) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 55531042054213) (lf 7969732107153134878732) (lf 55531042054213) (lf 55531042054213)) (lf 60480320782378)) (node (node (lf 1220629) (lf 116554004594699) (lf 1220629) (lf 1220629)) (node (lf 103915460059301) (lf 1103490771094913056) (lf 103915460059301) (lf 103915460059301)) (node (lf 8634058124478159274122) (lf 7674737329858134196246) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 132506990543024)) (node (node (lf 50031738707987) (lf 1116998271173656604) (lf 50031738707987) (lf 50031738707987)) (node (lf 3691421747) (lf 5903624711100845686792) (lf 3691421747) (lf 3691421747)) (node (lf 121510599237829) (lf 765702103586127908) (lf 121510599237829) (lf 121510599237829)) (lf 3293455))) (node (node (node (lf 10000375941) (lf 85771235328007) (lf 10000375941) (lf 10000375941)) (node (lf 10805813393) (lf 1117012567240949824) (lf 10805813393) (lf 10805813393)) (node (lf 11732412989545260630046) (lf 8781623031379431981064) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 15504007363) (lf 972885284000301124) (lf 15504007363) (lf 15504007363))) (node (node (lf 1695889) (lf 126453166161974) (lf 1695889) (lf 1695889)) (node (lf 11879637129) (lf 1117018066946654304) (lf 11879637129) (lf 11879637129)) (node (lf 56630687899719) (lf 882806691430170636) (lf 56630687899719) (lf 56630687899719)) (lf 15906726117)) (node (node (lf 12147990677) (lf 1026940568519524363) (lf 12147990677) (lf 12147990677)) (node (lf 3288719399) (lf 1103478677137915946) (lf 3288719399) (lf 3288719399)) (node (lf 14027448523) (lf 6494019610548032061466) (lf 14027448523) (lf 14027448523)) (lf 2007269)) (node (node (lf 8043618172539944263818) (lf 1116998272247398444) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 29140413874196) (lf 7010456377123196321800) (lf 29140413874196) (lf 29140413874196)) (node (lf 48934106603593) (lf 972867686445547556) (lf 48934106603593) (lf 48934106603593)) (lf 3293467))) (node (node (node (lf 1122313) (lf 1035913683047514123) (lf 1122313) (lf 1122313)) (node (lf 11208532131) (lf 1080980466318344264) (lf 11208532131) (lf 11208532131)) (node (lf 106115691389105) (lf 666609717644263436) (lf 106115691389105) (lf 106115691389105)) (node (lf 1099008066820260004) (lf 130854232637544) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 2214731785) (lf 1026926274868150283) (lf 2214731785) (lf 2214731785)) (node (lf 58826892337187) (lf 1103475376321282056) (lf 58826892337187) (lf 58826892337187)) (node (lf 57729796874311) (lf 8781559983183671934988) (lf 57729796874311) (lf 57729796874311)) (lf 132507192090855)) (node (node (lf 10671546515) (lf 1035953267949748324) (lf 10671546515) (lf 10671546515)) (node (lf 12819226791) (lf 1103500668712976446) (lf 12819226791) (lf 12819226791)) (node (lf 101553310987325458780586000) (lf 7674737332057157451802) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 1941725)) (node (node (lf 121506572230805) (lf 1116998272784269364) (lf 121506572230805) (lf 121506572230805)) (node (lf 12953526453) (lf 6272640657369000624136) (lf 12953526453) (lf 12953526453)) (node (lf 50033282596890) (lf 7969885243834116915238) (lf 50033282596890) (lf 50033282596890)) (lf 3162411))))) (node (node (node (node (node (lf 90117) (lf 3178801) (lf 90117) (lf 90117)) (node (lf 103914654638221) (lf 136351522062388) (lf 103914654638221) (lf 103914654638221)) (node (lf 16711622837) (lf 7453232278088559411208) (lf 16711622837) (lf 16711622837)) (node (lf 14698569883) (lf 972868785957175334) (lf 14698569883) (lf 14698569883))) (node (node (lf 1188989885118226438) (lf 136349911056395) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 12013854883) (lf 136354072313928) (lf 12013854883) (lf 12013854883)) (node (lf 869299194305118384) (lf 6493929530858903093260) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 61029942616135) (lf 891817186803892286) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 5436219409) (lf 9060319304) (lf 5436219409) (lf 5436219409)) (node (lf 90068884478223274941366282) (lf 1103492968507588616) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 48933703852101) (lf 7231817312605183361044) (lf 48933703852101) (lf 48933703852101)) (lf 16175194319)) (node (node (lf 14563860629) (lf 136354743484427) (lf 14563860629) (lf 14563860629)) (node (lf 62126769446959) (lf 134703328591940) (lf 62126769446959) (lf 62126769446959)) (node (lf 132506252353681) (lf 7305658338692754096160) (lf 132506252353681) (lf 132506252353681)) (lf 16577847487))) (node (node (node (lf 1597573) (lf 3227975) (lf 1597573) (lf 1597573)) (node (lf 10805829787) (lf 136353669611574) (lf 10805829787) (lf 10805829787)) (node (lf 105015911276699) (lf 792708308187611144) (lf 105015911276699) (lf 105015911276699)) (node (lf 123159933730974) (lf 7674737340853250474026) (lf 123159933730974) (lf 123159933730974))) (node (node (lf 42334217805837) (lf 1035922481624170540) (lf 42334217805837) (lf 42334217805837)) (node (lf 125905692565667) (lf 1080989262411497548) (lf 125905692565667) (lf 125905692565667)) (node (lf 15235342531) (lf 828750301761896460) (lf 15235342531) (lf 15235342531)) (node (lf 9076870067985174806694) (lf 8781623065464292442182) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 5570224147) (lf 123154362794060) (lf 5570224147) (lf 5570224147)) (node (lf 26941055131685) (lf 1103478675661520916) (lf 26941055131685) (lf 26941055131685)) (node (lf 58829979623499) (lf 7674566193072293806102) (lf 58829979623499) (lf 58829979623499)) (lf 62129789796400)) (node (node (lf 14564139145) (lf 136355548889099) (lf 14564139145) (lf 14564139145)) (node (lf 11879686289) (lf 828739306377019400) (lf 11879686289) (lf 11879686289)) (node (lf 14698569875) (lf 891800694129475616) (lf 14698569875) (lf 14698569875)) (lf 3326217))) (node (node (node (lf 4630585349) (lf 3318163) (lf 4630585349) (lf 4630585349)) (node (lf 10625612834976808796176) (lf 1117019163908161594) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 12685058205) (lf 882780300735184904) (lf 12685058205) (lf 12685058205)) (node (lf 1859683) (lf 8781541988576371720240) (lf 1859683) (lf 1859683))) (node (node (lf 647185) (lf 136351521865735) (lf 647185) (lf 647185)) (node (lf 10846928735012479320070) (lf 1053965465221333078) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 125908377182341) (lf 828755799320117260) (lf 125908377182341) (lf 125908377182341)) (lf 130307900137643)) (node (node (lf 46732801122309) (lf 136353669611527) (lf 46732801122309) (lf 46732801122309)) (node (lf 130304007577741) (lf 1103489671851704356) (lf 130304007577741) (lf 130304007577741)) (node (lf 43985633099844) (lf 6272613645666841002010) (lf 43985633099844) (lf 43985633099844)) (lf 2023669)) (node (node (lf 87421711769747) (lf 136349911531548) (lf 87421711769747) (lf 87421711769747)) (node (lf 3691405347) (lf 666607518621007880) (lf 3691405347) (lf 3691405347)) (node (lf 9003002018649834406036) (lf 909828290805055524) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3277077))) (node (node (node (lf 13221798021) (lf 85771235541020) (lf 13221798021) (lf 13221798021)) (node (lf 123708011454621) (lf 1117019164310814784) (lf 123708011454621) (lf 123708011454621)) (node (lf 12953575583) (lf 6051198665889813790732) (lf 12953575583) (lf 12953575583)) (node (lf 1876069) (lf 108864000032838) (lf 1876069) (lf 1876069))) (node (node (lf 1433735) (lf 864793387331960843) (lf 1433735) (lf 1433735)) (node (lf 12416589961) (lf 1117021365750022244) (lf 12416589961) (lf 12416589961)) (node (lf 127007486173379) (lf 7231979437793722482700) (lf 127007486173379) (lf 127007486173379)) (lf 1080994218402152620)) (node (node (lf 99516339626117) (lf 1026943867054456843) (lf 99516339626117) (lf 99516339626117)) (node (lf 7449468971) (lf 1103496269726875696) (lf 7449468971) (lf 7449468971)) (node (lf 1695947) (lf 7674611231267590848538) (lf 1695947) (lf 1695947)) (lf 7986798647)) (node (node (lf 18143888236557) (lf 8265096202707324796972) (lf 18143888236557) (lf 18143888236557)) (node (lf 9002857885867424759972) (lf 6125039683181291503624) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1549291054346960968) (lf 882806693175001126) (lf 1549291054346960968) (lf 1549291054346960968)) (lf 3277089)))) (node (node (node (node (lf 155655) (lf 3309873) (lf 155655) (lf 155655)) (node (lf 8117288054694580748428) (lf 1117012566435643444) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 2039993) (lf 8781397851398063046664) (lf 2039993) (lf 2039993)) (node (lf 15101305051) (lf 7305703380186586021930) (lf 15101305051) (lf 15101305051))) (node (node (lf 106507) (lf 837764098019508268) (lf 106507) (lf 106507)) (node (lf 8338730055520019054755) (lf 1053967664244621384) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 869298094524989600) (lf 5903651734897633214476) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 131407143526599) (lf 891820485338775620) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 14026940557) (lf 9328836680) (lf 14026940557) (lf 14026940557)) (node (lf 102815948431523) (lf 1103463281961631756) (lf 102815948431523) (lf 102815948431523)) (node (lf 48933166948361) (lf 7305631310497920057364) (lf 48933166948361) (lf 48933166948361)) (lf 131407411994799)) (node (node (lf 12416376969) (lf 1080990363466727526) (lf 12416376969) (lf 12416376969)) (node (lf 62126769446929) (lf 1103512763877933126) (lf 62126769446929) (lf 62126769446929)) (node (lf 1080987069898670224) (lf 7305703374689027883040) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 3162371))) (node (node (node (lf 1597575) (lf 3162443) (lf 1597575) (lf 1597575)) (node (lf 10671579287) (lf 136354743484470) (lf 10671579287) (lf 10671579287)) (node (lf 855787295844221082) (lf 909828288926007304) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 6510280736) (lf 7674755355251759988778) (lf 6510280736) (lf 6510280736))) (node (node (lf 81000834017453136398098442) (lf 136350984929291) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 15369347237) (lf 136355548889164) (lf 15369347237) (lf 15369347237)) (node (lf 1613893) (lf 7674566187574735667212) (lf 1613893) (lf 1613893)) (node (lf 62129454227529) (lf 972891875701358672) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 14161191059) (lf 126450682920971) (lf 14161191059) (lf 14161191059)) (node (lf 26391299309604) (lf 134700107366420) (lf 26391299309604) (lf 26391299309604)) (node (lf 99740291233317385788735498) (lf 6494019608349008805910) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 132507192107185)) (node (node (lf 972878684649324680) (lf 7084324429206577840156) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 132503030833297) (lf 7453115184498247565320) (lf 132503030833297) (lf 132503030833297)) (node (lf 48933972254741) (lf 972865487422292000) (lf 48933972254741) (lf 48933972254741)) (lf 3260685))) (node (node (node (lf 2483200005) (lf 3244399) (lf 2483200005) (lf 2483200005)) (node (lf 10625756967207516225552) (lf 1026926274868215872) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 35738356244535) (lf 891787499989942280) (lf 35738356244535) (lf 35738356244535)) (node (lf 7181492323) (lf 8781623053369664536624) (lf 7181492323) (lf 7181492323))) (node (node (lf 647199) (lf 9328754742) (lf 647199) (lf 647199)) (node (lf 15503515811) (lf 136355146186838) (lf 15503515811) (lf 15503515811)) (node (lf 1026937276495052932) (lf 7674611223571009454092) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 129207851638955)) (node (node (lf 10537312403) (lf 123154362794070) (lf 10537312403) (lf 10537312403)) (node (lf 8707709976289488486564) (lf 134702523793446) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1695823) (lf 7453205266386399789082) (lf 1695823) (lf 1695823)) (lf 2023635)) (node (node (lf 120407060603027) (lf 1117018062383251484) (lf 120407060603027) (lf 120407060603027)) (node (lf 12148170899) (lf 7305586267904576503816) (lf 12148170899) (lf 12148170899)) (node (lf 48934106587207) (lf 7305766427282834440228) (lf 48934106587207) (lf 48934106587207)) (lf 3227927))) (node (node (node (lf 188423) (lf 85767007469579) (lf 188423) (lf 188423)) (node (lf 123708011454609) (lf 123151745384520) (lf 123708011454609) (lf 123708011454609)) (node (lf 1581121) (lf 828743704692031500) (lf 1581121) (lf 1581121)) (node (lf 57181383442468) (lf 111063023288394) (lf 57181383442468) (lf 57181383442468))) (node (node (lf 1695919) (lf 1035930175722176523) (lf 1695919) (lf 1695919)) (node (lf 101166211170440) (lf 1117024664687607914) (lf 101166211170440) (lf 101166211170440)) (node (lf 126457663250566) (lf 7674728317161321299980) (lf 126457663250566) (lf 126457663250566)) (lf 62129856929839)) (node (node (lf 7822230220957683957892) (lf 1080987064931844192) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 11879702699) (lf 134703329247300) (lf 11879702699) (lf 11879702699)) (node (lf 1958095) (lf 7453277323980437848090) (lf 1958095) (lf 1958095)) (lf 2023655)) (node (node (lf 17594132414476) (lf 1117015864433705004) (lf 17594132414476) (lf 17594132414476)) (node (lf 9002857885867424645268) (lf 720650714149552136) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 16711950553) (lf 972878685722574886) (lf 16711950553) (lf 16711950553)) (lf 3309861)))) (node (node (node (node (lf 286739) (lf 3350935) (lf 286739) (lf 286739)) (node (lf 8117414157133615890572) (lf 1117021362528796724) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 34088820293658) (lf 7305676339897124077576) (lf 34088820293658) (lf 34088820293658)) (node (lf 15101304989) (lf 936849888971980842) (lf 15101304989) (lf 15101304989))) (node (node (lf 1155211) (lf 954857688331354156) (lf 1155211) (lf 1155211)) (node (lf 29140078338053) (lf 136354877718600) (lf 29140078338053) (lf 29140078338053)) (node (lf 5033746499) (lf 7231817308207136849932) (lf 5033746499) (lf 5033746499)) (node (lf 135805726941351) (lf 972885278631592004) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 11879587985) (lf 125351037042699) (lf 11879587985) (lf 11879587985)) (node (lf 129205167055019) (lf 1103475376589717516) (lf 129205167055019) (lf 129205167055019)) (node (lf 57729796874249) (lf 7674737328758622568468) (lf 57729796874249) (lf 57729796874249)) (lf 16040911023)) (node (node (lf 12416458901) (lf 136354877988966) (lf 12416458901) (lf 12416458901)) (node (lf 11216124835161333678096) (lf 134706147213416) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 5839167571) (lf 101165808025632) (lf 5839167571) (lf 5839167571)) (lf 3252619))) (node (node (node (lf 1335443) (lf 3178833) (lf 1335443) (lf 1335443)) (node (lf 1302679) (lf 1116998273186922554) (lf 1302679) (lf 1302679)) (node (lf 12953559227) (lf 1071957875511640072) (lf 12953559227) (lf 12953559227)) (node (lf 15101305049) (lf 972878686393663536) (lf 15101305049) (lf 15101305049))) (node (node (lf 6346382602072256233604) (lf 98961147199499) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 125906229502117) (lf 8634085149367948017748) (lf 125906229502117) (lf 125906229502117)) (node (lf 46734412161093) (lf 7010501415318493364236) (lf 46734412161093) (lf 46734412161093)) (lf 61030076604459)) (node (node (lf 12013756563) (lf 16644104268) (lf 12013756563) (lf 12013756563)) (node (lf 97318390292645) (lf 1103469879971020826) (lf 97318390292645) (lf 97318390292645)) (node (lf 981897982089117834) (lf 101165136936982) (lf 981897982089117834) (lf 981897982089117834)) (lf 132507124990128)) (node (node (lf 50029859676187) (lf 1116991674103791644) (lf 50029859676187) (lf 50029859676187)) (node (lf 132504104607889) (lf 8781280757807751200776) (lf 132504104607889) (lf 132504104607889)) (node (lf 48384216432660) (lf 7305676355290286866468) (lf 48384216432660) (lf 48384216432660)) (lf 3211535))) (node (node (node (lf 10000343173) (lf 3252619) (lf 10000343173) (lf 10000343173)) (node (lf 123705863954589) (lf 1117009268706017344) (lf 123705863954589) (lf 123705863954589)) (node (lf 35738356211743) (lf 7969930263337716285448) (lf 35738356211743) (lf 35738356211743)) (node (lf 15369789635) (lf 104465953521726) (lf 15369789635) (lf 15369789635))) (node (node (lf 1187975) (lf 123151745204235) (lf 1187975) (lf 1187975)) (node (lf 12416508069) (lf 1117019166055645274) (lf 12416508069) (lf 12416508069)) (node (lf 47833655337027) (lf 7453277316283856453644) (lf 47833655337027) (lf 47833655337027)) (lf 1062978719843958954)) (node (node (lf 117108525670547) (lf 16643702795) (lf 117108525670547) (lf 117108525670547)) (node (lf 8707709976289488437388) (lf 1103500667102363686) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5302214727) (lf 6272640667264605274138) (lf 5302214727) (lf 5302214727)) (lf 1728691)) (node (node (lf 120409073868947) (lf 1116991675177533484) (lf 120409073868947) (lf 120409073868947)) (node (lf 1482805) (lf 5903651732698609958920) (lf 1482805) (lf 1482805)) (node (lf 531473140380483654) (lf 8781541981979301953572) (lf 531473140380483654) (lf 531473140380483654)) (lf 3195163))) (node (node (node (lf 1237127) (lf 981870486713761803) (lf 1237127) (lf 1237127)) (node (lf 2885984291) (lf 981901273039798344) (lf 2885984291) (lf 2885984291)) (node (lf 4362469408) (lf 7453151215494289850380) (lf 4362469408) (lf 4362469408)) (node (lf 125909316706469) (lf 1071971072872398928) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 2214731789) (lf 136351925231674) (lf 2214731789) (lf 2214731789)) (node (lf 32438747504683) (lf 1103469878763061256) (lf 32438747504683) (lf 32438747504683)) (node (lf 57729259987013) (lf 891789699013197836) (lf 57729259987013) (lf 57729259987013)) (lf 13503521126143666798638)) (node (node (lf 10256632915856606773254) (lf 136354475016203) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 11745452199) (lf 16443179112) (lf 11745452199) (lf 11745452199)) (node (lf 62127843418185) (lf 7969876230037792391194) (lf 62127843418185) (lf 62127843418185)) (lf 2007277)) (node (node (lf 88521223397517) (lf 1117024660526858284) (lf 88521223397517) (lf 88521223397517)) (node (lf 65425170161703) (lf 7305649318299359805448) (lf 65425170161703) (lf 65425170161703)) (node (lf 6107578442) (lf 7969876236634862157862) (lf 6107578442) (lf 6107578442)) (lf 3260711)))) (node (node (node (node (lf 1106053) (lf 3260741) (lf 1106053) (lf 1106053)) (node (lf 4228128799) (lf 125351037042742) (lf 4228128799) (lf 4228128799)) (node (lf 105016045559963) (lf 828759097586614280) (lf 105016045559963) (lf 105016045559963)) (node (lf 1843407) (lf 7453340383171314171946) (lf 1843407) (lf 1843407))) (node (node (lf 1155085) (lf 1008900880973791243) (lf 1155085) (lf 1155085)) (node (lf 10773348923200854310916) (lf 136353669611596) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 14161584323) (lf 7969687071156861091852) (lf 14161584323) (lf 14161584323)) (node (lf 1108016365720846502) (lf 8781560015069509140550) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 1204243) (lf 16643588107) (lf 1204243) (lf 1204243)) (node (lf 8633913991695816810634) (lf 1103490769752735756) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 50033081294923) (lf 936830093333495828) (lf 50033081294923) (lf 50033081294923)) (lf 62129856913457)) (node (node (lf 14564139157) (lf 136355146186759) (lf 14564139157) (lf 14564139157)) (node (lf 12953460911) (lf 6051162634893771505672) (lf 12953460911) (lf 12953460911)) (node (lf 14698586323) (lf 7969876233336327274528) (lf 14698586323) (lf 14698586323)) (lf 3211529))) (node (node (node (lf 1089541) (lf 3293521) (lf 1089541) (lf 1089541)) (node (lf 53330676293663) (lf 136351924797498) (lf 53330676293663) (lf 53330676293663)) (node (lf 12953559221) (lf 7969849198544423469064) (lf 12953559221) (lf 12953559221)) (node (lf 15101206689) (lf 7969876242132420296752) (lf 15101206689) (lf 15101206689))) (node (node (lf 774704907278172292) (lf 1035926879402246196) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1368103) (lf 1117019165652992084) (lf 1368103) (lf 1368103)) (node (lf 55531042086981) (lf 738667311682322444) (lf 55531042086981) (lf 55531042086981)) (lf 58830449360938)) (node (node (lf 29139004465171) (lf 981901273039798283) (lf 29139004465171) (lf 29139004465171)) (node (lf 95119232770189) (lf 1103500666699710496) (lf 95119232770189) (lf 95119232770189)) (node (lf 44535388921925) (lf 7969885235038023893014) (lf 44535388921925) (lf 44535388921925)) (lf 811091)) (node (node (lf 85231410240267290920763402) (lf 85767007830044) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 3959857203) (lf 828743704423596040) (lf 3959857203) (lf 3959857203)) (node (lf 121510599237781) (lf 7010555471708161441828) (lf 121510599237781) (lf 121510599237781)) (lf 3326223))) (node (node (node (lf 11074117765) (lf 16644136967) (lf 11074117765) (lf 11074117765)) (node (lf 12953329821) (lf 8634085138372831739968) (lf 12953329821) (lf 12953329821)) (node (lf 106115691405487) (lf 1071931485487693832) (lf 106115691405487) (lf 106115691405487)) (node (lf 15504007331) (lf 107764488405060) (lf 15504007331) (lf 15504007331))) (node (node (lf 1302667) (lf 128652189450294) (lf 1302667) (lf 1302667)) (node (lf 12416508041) (lf 1117019166458298464) (lf 12416508041) (lf 12416508041)) (node (lf 98530627489893313900199942) (lf 909828289194442764) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 15906726061)) (node (node (lf 14295474325) (lf 1035947767908483083) (lf 14295474325) (lf 14295474325)) (node (lf 4228259887) (lf 1103489672254357546) (lf 4228259887) (lf 4228259887)) (node (lf 14027448519) (lf 7010528444612839030810) (lf 14027448519) (lf 14027448519)) (lf 2007253)) (node (node (lf 8043618171440365453450) (lf 1026915279751938092) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 3557064724) (lf 7305604282303086018568) (lf 3557064724) (lf 3557064724)) (node (lf 53332287348809) (lf 828755801064947750) (lf 53332287348809) (lf 53332287348809)) (lf 3326235))) (node (node (node (lf 1188959098322862084) (lf 1053928081825431563) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 11476967587) (lf 136353669611592) (lf 11476967587) (lf 11476967587)) (node (lf 106115691389089) (lf 8781316788803793485836) (lf 106115691389089) (lf 106115691389089)) (node (lf 1099004218327990436) (lf 7305793463174249873470) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 3288473609) (lf 1035933474257109003) (lf 3288473609) (lf 3288473609)) (node (lf 58827831877675) (lf 1103478674856214536) (lf 58827831877675) (lf 58827831877675)) (node (lf 44535120453641) (lf 936825695286984716) (lf 44535120453641) (lf 44535120453641)) (lf 16175194347)) (node (node (lf 86871553228934) (lf 1053967664244621323) (lf 86871553228934) (lf 86871553228934)) (node (lf 16040452263) (lf 134702925938750) (lf 16040452263) (lf 16040452263)) (node (lf 101553901283135817486237712) (lf 909811794104107034) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 1941693)) (node (node (lf 103914386186381) (lf 136351522029620) (lf 103914386186381) (lf 103914386186381)) (node (lf 12953526453) (lf 6494001586253917896712) (lf 12953526453) (lf 12953526453)) (node (lf 14832853195) (lf 891803992664358950) (lf 14832853195) (lf 14832853195)) (lf 3195179))))) (node (node (node (node (node (lf 155653) (lf 3211569) (lf 155653) (lf 155653)) (node (lf 121506840682637) (lf 8265096207105371308084) (lf 121506840682637) (lf 121506840682637)) (node (lf 1581241) (lf 7674593206973476683784) (lf 1581241) (lf 1581241)) (node (lf 14698504347) (lf 828759099868315690) (lf 14698504347) (lf 14698504347))) (node (node (lf 1122437) (lf 136349911965724) (lf 1122437) (lf 1122437)) (node (lf 15235080355) (lf 1053965465221333064) (lf 15235080355) (lf 15235080355)) (node (lf 869299194305118368) (lf 7305586270103599759372) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 61029942616103) (lf 972881980096708670) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 9731940489) (lf 116553870278663) (lf 9731940489) (lf 9731940489)) (node (lf 90068884532267569981440010) (lf 1103496267042521096) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 57729796874309) (lf 7305604288900155785236) (lf 57729796874309) (lf 57729796874309)) (lf 16175194287)) (node (node (lf 10805764233) (lf 136354743804004) (lf 10805764233) (lf 10805764233)) (node (lf 35737416605713) (lf 1103496271203270726) (lf 35737416605713) (lf 35737416605713)) (node (lf 131956429430990) (lf 7674593220167616217120) (lf 131956429430990) (lf 131956429430990)) (lf 2023615))) (node (node (node (lf 1138823) (lf 3260743) (lf 1138823) (lf 1138823)) (node (lf 10805829783) (lf 16643702838) (lf 10805829783) (lf 10805829783)) (node (lf 105015911211163) (lf 8781442887394336833544) (lf 105015911211163) (lf 105015911211163)) (node (lf 1843297) (lf 7969885246033140170794) (lf 1843297) (lf 1843297))) (node (node (lf 80999653353768227677749252) (lf 1053936877918584843) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 125906229436579) (lf 136354743484492) (lf 125906229436579) (lf 125906229436579)) (node (lf 14161633475) (lf 7231844329804901122060) (lf 14161633475) (lf 14161633475)) (node (lf 62129454243941) (lf 1071965570348154950) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 10134659219) (lf 125353386082380) (lf 10134659219) (lf 10134659219)) (node (lf 26941055131661) (lf 1103486372243030036) (lf 26941055131661) (lf 26941055131661)) (node (lf 58829979639883) (lf 6272631657866327261206) (lf 58829979639883) (lf 58829979639883)) (lf 62129789599792)) (node (node (lf 828750302433935496) (lf 136355549110384) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 16174686381) (lf 7010393326728413020168) (lf 16174686381) (lf 16174686381)) (node (lf 1744981) (lf 8781559994178788212768) (lf 1744981) (lf 1744981)) (lf 3178765))) (node (node (node (lf 1409392645) (lf 3228009) (lf 1409392645) (lf 1409392645)) (node (lf 10625756950164884652048) (lf 1117021362931449914) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 12684992669) (lf 7453376393276635529224) (lf 12684992669) (lf 12684992669)) (node (lf 6913040483) (lf 7969930285327948841008) (lf 6913040483) (lf 6913040483))) (node (node (lf 385035) (lf 136351521865739) (lf 385035) (lf 385035)) (node (lf 10847144907794593103878) (lf 136354475016278) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 125358554259650) (lf 7010528436916257636364) (lf 125358554259650) (lf 125358554259650)) (lf 131407411962059)) (node (node (lf 10182836931262867980292) (lf 136353669611531) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 103915460010125) (lf 1103496268921569316) (lf 103915460010125) (lf 103915460010125)) (node (lf 43985633099788) (lf 828750302701420570) (lf 43985633099788) (lf 43985633099788)) (lf 2007267)) (node (node (lf 102815008792731) (lf 1117012564825030684) (lf 102815008792731) (lf 102815008792731)) (node (lf 3691405331) (lf 6124994647185017716744) (lf 3691405331) (lf 3691405331)) (node (lf 9002984002601856041108) (lf 936849888569327652) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3293461))) (node (node (node (lf 7231862348606289805445) (lf 837755296490422283) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 12953329809) (lf 1117021363334103104) (lf 12953329809) (lf 12953329809)) (node (lf 12819325103) (lf 6124985642184786214924) (lf 12819325103) (lf 12819325103)) (node (lf 57731139264581) (lf 1071965575314260038) (lf 57731139264581) (lf 57731139264581))) (node (node (lf 1695879) (lf 102259682131979) (lf 1695879) (lf 1695879)) (node (lf 828759099600830600) (lf 1117024664284954724) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 113263053914246) (lf 7453340366678639755276) (lf 113263053914246) (lf 113263053914246)) (lf 1957999)) (node (node (lf 117108525670533) (lf 1035951068658057312) (lf 117108525670533) (lf 117108525670533)) (node (lf 4228243495) (lf 1103500667773452336) (lf 4228243495) (lf 4228243495)) (node (lf 16040714443) (lf 765696606027989018) (lf 16040714443) (lf 16040714443)) (lf 7986667575)) (node (node (lf 15944730714125) (lf 1117009267363840044) (lf 15944730714125) (lf 15944730714125)) (node (lf 9002857885867424759956) (lf 7305631303900850290696) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 136904298930389) (lf 891813892429758502) (lf 136904298930389) (lf 136904298930389)) (lf 3326241)))) (node (node (node (node (lf 155659) (lf 3326257) (lf 155659) (lf 155659)) (node (lf 8117414157133615939732) (lf 1117015864970575924) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1531963) (lf 6494019600652427411464) (lf 1531963) (lf 1531963)) (node (lf 14832853205) (lf 7969786166841337839658) (lf 14832853205) (lf 14832853205))) (node (node (lf 221195) (lf 864785690750451723) (lf 221195) (lf 221195)) (node (lf 1351717) (lf 136354743484488) (lf 1351717) (lf 1351717)) (node (lf 1597507) (lf 6125012663782550487052) (lf 1597507) (lf 1597507)) (node (lf 131407143526567) (lf 909834883848290372) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 10805715081) (lf 119855827861576) (lf 10805715081) (lf 10805715081)) (node (lf 129204227498147) (lf 1103466580496564236) (lf 129204227498147) (lf 129204227498147)) (node (lf 57729259970569) (lf 828753600833699860) (lf 57729259970569) (lf 57729259970569)) (lf 16040943823)) (node (node (lf 14563860617) (lf 1080990361923141643) (lf 14563860617) (lf 14563860617)) (node (lf 11215908654132681342992) (lf 134703731245130) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1080987069898670224) (lf 891813892027105312) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 3187075))) (node (node (node (lf 1204363) (lf 3195211) (lf 1204363) (lf 1204363)) (node (lf 12819095707) (lf 136354877718582) (lf 12819095707) (lf 12819095707)) (node (lf 855787295844155546) (lf 936849886690279432) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 6510215200) (lf 909820590197129258) (lf 6510215200) (lf 6510215200))) (node (node (lf 86321394720901) (lf 136350985707564) (lf 86321394720901) (lf 86321394720901)) (node (lf 12148056197) (lf 1053958868151484500) (lf 12148056197) (lf 12148056197)) (node (lf 42336097181763) (lf 720652913172807692) (lf 42336097181763) (lf 42336097181763)) (node (lf 1621357445551800392) (lf 8781623070961850581072) (lf 1621357445551800392) (lf 1621357445551800392))) (node (node (lf 10403111059) (lf 128649974611979) (lf 10403111059) (lf 10403111059)) (node (lf 26391299309580) (lf 1103489670912180246) (lf 26391299309580) (lf 26391299309580)) (node (lf 129206509461699) (lf 7010555464011580047382) (lf 129206509461699) (lf 129206509461699)) (lf 132507191877809)) (node (node (lf 972878685320429704) (lf 8486276978811053899804) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 12953460881) (lf 7674476113383164837896) (lf 12953460881) (lf 12953460881)) (node (lf 48384216547396) (lf 828753601907441700) (lf 48384216547396) (lf 48384216547396)) (lf 3293453))) (node (node (node (lf 4630683653) (lf 3285391) (lf 4630683653) (lf 4630683653)) (node (lf 10625756967207516209168) (lf 136352327336000) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 35738356244527) (lf 8781541966586139164680) (lf 35738356244527) (lf 35738356244527)) (node (lf 6913024035) (lf 891817192172601406) (lf 6913024035) (lf 6913024035))) (node (node (lf 647215) (lf 116557561364534) (lf 647215) (lf 647215)) (node (lf 15503581351) (lf 136355548889174) (lf 15503581351) (lf 15503581351)) (node (lf 1026937276495052932) (lf 7969759128750899150860) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 1071986469458690250)) (node (node (lf 12147925139) (lf 125353654517846) (lf 12147925139) (lf 12147925139)) (node (lf 8707655931444491223180) (lf 1103486373450989606) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 5436465227) (lf 7674566195271317061658) (lf 5436465227) (lf 5436465227)) (lf 2023603)) (node (node (lf 120409073885339) (lf 1117019161894895644) (lf 120409073885339) (lf 120409073885339)) (node (lf 12550824099) (lf 7674521149379438624776) (lf 12550824099) (lf 12550824099)) (node (lf 65426915254343) (lf 7453340379872779288612) (lf 65426915254343) (lf 65426915254343)) (lf 3277079))) (node (node (node (lf 319495) (lf 954848888546885643) (lf 319495) (lf 319495)) (node (lf 8265006124671624773776) (lf 131948912148552) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 35738356162593) (lf 7010429357724455305228) (lf 35738356162593) (lf 35738356162593)) (node (lf 55531914428452) (lf 1071967774337515594) (lf 55531914428452) (lf 55531914428452))) (node (node (lf 7600842271574581133446) (lf 1035930178205564986) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 101166882275464) (lf 1103458883646619656) (lf 101166882275464) (lf 101166882275464)) (node (lf 1035941177349128326) (lf 882782499758440460) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 62129856897071)) (node (node (lf 1237015) (lf 1080987063388209163) (lf 1237015) (lf 1237015)) (node (lf 11879702695) (lf 134703463465030) (lf 11879702695) (lf 11879702695)) (node (lf 1712209) (lf 936849887898239002) (lf 1712209) (lf 1712209)) (lf 136905708437720)) (node (node (lf 15944663597068) (lf 1117018063456993324) (lf 15944663597068) (lf 15944663597068)) (node (lf 34638307680295) (lf 6125057697579801018376) (lf 34638307680295) (lf 34638307680295)) (node (lf 136354476007636) (lf 101166210678822) (lf 136354476007636) (lf 136354476007636)) (lf 3162407)))) (node (node (node (node (lf 548883) (lf 3178821) (lf 548883) (lf 548883)) (node (lf 1302559) (lf 1117024661063729204) (lf 1302559) (lf 1302559)) (node (lf 34088820228122) (lf 7453250292487068925960) (lf 34088820228122) (lf 34088820228122)) (node (lf 14832803997) (lf 972878685991010346) (lf 14832803997) (lf 14832803997))) (node (node (lf 1269899) (lf 94567060389932) (lf 1269899) (lf 1269899)) (node (lf 55528894341157) (lf 136355146186824) (lf 55528894341157) (lf 55528894341157)) (node (lf 6644392003) (lf 7305604284502109274124) (lf 6644392003) (lf 6644392003)) (node (lf 131407143297191) (lf 8781623064364780814404) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 14027071633) (lf 128651921014856) (lf 14027071633) (lf 14027071633)) (node (lf 129205167022243) (lf 1103478675124649996) (lf 129205167022243) (lf 129205167022243)) (node (lf 57730333745161) (lf 7969885233938512265236) (lf 57730333745161) (lf 57730333745161)) (lf 8855513644349823500462)) (node (node (lf 14563942549) (lf 136354877718539) (lf 14563942549) (lf 14563942549)) (node (lf 11879702701) (lf 5460866824533992112136) (lf 11879702701) (lf 11879702701)) (node (lf 6107603027) (lf 1071957877122252832) (lf 6107603027) (lf 6107603027)) (lf 3260675))) (node (node (node (lf 1597587) (lf 3211601) (lf 1597587) (lf 1597587)) (node (lf 1564831) (lf 136351924682810) (lf 1564831) (lf 1564831)) (node (lf 12685107381) (lf 7231979435594699227144) (lf 12685107381) (lf 12685107381)) (node (lf 15101305041) (lf 101166881767472) (lf 15101305041) (lf 15101305041))) (node (node (lf 702640716170477700) (lf 954862082686615563) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 125905692565637) (lf 1117015867118059604) (lf 125905692565637) (lf 125905692565637)) (node (lf 55530505183301) (lf 7453223273088327909388) (lf 55530505183301) (lf 55530505183301)) (lf 60480320979018)) (node (node (lf 14161240211) (lf 16643620875) (lf 14161240211) (lf 14161240211)) (node (lf 103915728511147) (lf 1103472079396962336) (lf 103915728511147) (lf 103915728511147)) (node (lf 1053955576127045770) (lf 1071957876451164182) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 1085498367919390896)) (node (node (lf 50031738724379) (lf 136349911269404) (lf 50031738724379) (lf 50031738724379)) (node (lf 8855301943827497320592) (lf 5534689829625983565832) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 119311307530437) (lf 7453250307880231714852) (lf 119311307530437) (lf 119311307530437)) (lf 3244303))) (node (node (node (lf 11074084997) (lf 3187075) (lf 11074084997) (lf 11074084997)) (node (lf 12953329823) (lf 136352327450688) (lf 12953329823) (lf 12953329823)) (node (lf 34638576148527) (lf 936823496263729160) (lf 34638576148527) (lf 34638576148527)) (node (lf 15369789603) (lf 909834889216999492) (lf 15369789603) (lf 15369789603))) (node (node (lf 1302673) (lf 123154631229494) (lf 1302673) (lf 1302673)) (node (lf 11208532105) (lf 1117021365078933594) (lf 11208532105) (lf 11208532105)) (node (lf 56629748359235) (lf 7969786150348663422988) (lf 56629748359235) (lf 56629748359235)) (lf 1071985919098699946)) (node (node (lf 117110136283283) (lf 16644137046) (lf 117110136283283) (lf 117110136283283)) (node (lf 1433647) (lf 134701315325990) (lf 1433647) (lf 1433647)) (node (lf 7449731147) (lf 828753601236353050) (lf 7449731147) (lf 7449731147)) (lf 1108019663920054450)) (node (node (lf 6862900449933387776138) (lf 136350985011244) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 3557179428) (lf 6125012661583527231496) (lf 3557179428) (lf 3557179428)) (node (lf 1777753) (lf 7674755351953225105444) (lf 1777753) (lf 1777753)) (lf 3244315))) (node (node (node (lf 1368199) (lf 1026906483658555403) (lf 1368199) (lf 1368199)) (node (lf 6644080675) (lf 1026937269984591944) (lf 6644080675) (lf 6644080675)) (node (lf 106115691421881) (lf 7674512144379207122956) (lf 106115691421881) (lf 106115691421881)) (node (lf 130307497435301) (lf 118759604682840) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 3288473613) (lf 105558217064459) (lf 3288473613) (lf 3288473613)) (node (lf 58827026571307) (lf 1103472077786349576) (lf 58827026571307) (lf 58827026571307)) (node (lf 40136939708425) (lf 8781541968785162420236) (lf 40136939708425) (lf 40136939708425)) (lf 13503521126143398363182)) (node (node (lf 10256777031044682629126) (lf 136354475368544) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12819226795) (lf 1103489673596534846) (lf 12819226795) (lf 12819226795)) (node (lf 62128917192781) (lf 882790196339834906) (lf 62128917192781) (lf 62128917192781)) (lf 2007261)) (node (node (lf 86322065875085) (lf 136351521882164) (lf 86322065875085) (lf 86322065875085)) (node (lf 531458844581576742) (lf 7969732104954111623176) (lf 531458844581576742) (lf 531458844581576742)) (node (lf 6107578394) (lf 7453376409769309945894) (lf 6107578394) (lf 6107578394)) (lf 3309863)))) (node (node (node (node (lf 1138821) (lf 3342661) (lf 1138821) (lf 1138821)) (node (lf 2080595991) (lf 16643588150) (lf 2080595991) (lf 2080595991)) (node (lf 103916399648923) (lf 7010555456314998652936) (lf 103916399648923) (lf 103916399648923)) (node (lf 1843359) (lf 7453367404769078444074) (lf 1843359) (lf 1843359))) (node (node (lf 42334217707533) (lf 1026915279751708683) (lf 42334217707533) (lf 42334217707533)) (node (lf 11611185315) (lf 16643702860) (lf 11611185315) (lf 11611185315)) (node (lf 15235326147) (lf 693631315408535564) (lf 15235326147) (lf 15235326147)) (node (lf 1071983720075411622) (lf 7969930297422576746566) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 1543675923) (lf 16644137032) (lf 1543675923) (lf 1543675923)) (node (lf 8633913990596238000266) (lf 1103496267310956556) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 58829174317131) (lf 972858890352525332) (lf 58829174317131) (lf 58829174317131)) (lf 62129856716849)) (node (node (lf 12416458889) (lf 136355146186763) (lf 12416458889) (lf 12416458889)) (node (lf 16174686383) (lf 6124949611188743929864) (lf 16174686383) (lf 16174686383)) (node (lf 14295916739) (lf 882793494874718240) (lf 14295916739) (lf 14295916739)) (lf 3227913))) (node (node (node (lf 872488965) (lf 3342673) (lf 872488965) (lf 872488965)) (node (lf 35736342732817) (lf 1117012566838296634) (lf 35736342732817) (lf 35736342732817)) (node (lf 12953559213) (lf 7305793433487435923464) (lf 12953559213) (lf 12953559213)) (node (lf 123709890961617) (lf 7453376415266868084784) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 139275) (lf 1035926877187244043) (lf 139275) (lf 139275)) (node (lf 30239724199971) (lf 1117021364676280404) (lf 30239724199971) (lf 30239724199971)) (node (lf 97926090784102505085681668) (lf 828753600296828940) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 131407546245323)) (node (node (lf 46732801122323) (lf 1026937272333533268) (lf 46732801122323) (lf 46732801122323)) (node (lf 130303739125901) (lf 134700912672800) (lf 130303739125901) (lf 130303739125901)) (node (lf 44535388921869) (lf 891795196571336726) (lf 44535388921869) (lf 44535388921869)) (lf 811059)) (node (node (lf 85232590831888008332066826) (lf 136349911416860) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 3557187619) (lf 7305577260705321746440) (lf 3557187619) (lf 3557187619)) (node (lf 119311307415701) (lf 7453277329477995986980) (lf 119311307415701) (lf 119311307415701)) (lf 3178773))) (node (node (node (lf 13221601413) (lf 774704900767711243) (lf 13221601413) (lf 13221601413)) (node (lf 15100813469) (lf 8855446067257749012544) (lf 15100813469) (lf 15100813469)) (node (lf 106115691405471) (lf 5534689831825006821388) (lf 106115691405471) (lf 106115691405471)) (node (lf 15772442819) (lf 909835988728627270) (lf 15772442819) (lf 15772442819))) (node (node (lf 1433739) (lf 16643440647) (lf 1433739) (lf 1433739)) (node (lf 12416589989) (lf 1117021365481586784) (lf 12416589989) (lf 12416589989)) (node (lf 98531217785703672605851654) (lf 936849886958714892) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 16175177957)) (node (node (lf 12147925125) (lf 1053962166686400523) (lf 12147925125) (lf 12147925125)) (node (lf 7449485359) (lf 1103496269324222506) (lf 7449485359) (lf 7449485359)) (node (lf 1712335) (lf 7231889373497756303386) (lf 1712335) (lf 1712335)) (lf 2007221)) (node (node (lf 8043618172539877081226) (lf 1035922479140896812) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 103915996995749) (lf 7674539163777948139528) (lf 103915996995749) (lf 103915996995749)) (node (lf 53332287332425) (lf 828759099599880230) (lf 53332287332425) (lf 53332287332425)) (lf 3178785))) (node (node (node (lf 9740205138888510980100) (lf 1080949679992307723) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12013838499) (lf 128649974693960) (lf 12013838499) (lf 12013838499)) (node (lf 106115691323553) (lf 5903633720499123699724) (lf 106115691323553) (lf 106115691323553)) (node (lf 9003074083391570215076) (lf 7969876249829001691198) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 5435957257) (lf 1035933476740448320) (lf 5435957257) (lf 5435957257)) (node (lf 58827831894059) (lf 134702523547656) (lf 58827831894059) (lf 58827831894059)) (node (lf 57730333745223) (lf 8781587004781436207116) (lf 57730333745223) (lf 57730333745223)) (lf 132507192090799)) (node (node (lf 10805764245) (lf 1080989262411497483) (lf 10805764245) (lf 10805764245)) (node (lf 16040583343) (lf 1103490773510832196) (lf 16040583343) (lf 16040583343)) (node (lf 101553901350691461298487312) (lf 972862188887408666) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 1810621)) (node (node (lf 121506572230797) (lf 98961818484788) (lf 121506572230797) (lf 121506572230797)) (node (lf 136902151184565) (lf 828753600028393480) (lf 136902151184565) (lf 136902151184565)) (node (lf 14832853147) (lf 909818391173873702) (lf 14832853147) (lf 14832853147)) (lf 3244331))))) (node (node (node (node (node (lf 286725) (lf 3244337) (lf 286725) (lf 286725)) (node (lf 103914386137229) (lf 1117009267900710964) (lf 103914386137229) (lf 103914386137229)) (node (lf 16711688377) (lf 7969741112153366380552) (lf 16711688377) (lf 16711688377)) (node (lf 120410684874907) (lf 7010555475006696325162) (lf 120410684874907) (lf 120410684874907))) (node (node (lf 1187977) (lf 94567060127788) (lf 1187977) (lf 1187977)) (node (lf 12013887651) (lf 136354475016264) (lf 12013887651) (lf 12013887651)) (node (lf 869299194305052832) (lf 675616916899020812) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 57731273252903) (lf 7674737355146901635140) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 10805715085) (lf 116553870278667) (lf 10805715085) (lf 10805715085)) (node (lf 102816082665643) (lf 1103500665089097736) (lf 102816082665643) (lf 102816082665643)) (node (lf 44535120437257) (lf 828750302298767380) (lf 44535120437257) (lf 44535120437257)) (lf 16040943847)) (node (node (lf 12416458903) (lf 1053968763756265483) (lf 12416458903) (lf 12416458903)) (node (lf 62126769446957) (lf 1103500669249847366) (lf 62126769446957) (lf 62126769446957)) (node (lf 123159329751184) (lf 7305676353091263610912) (lf 123159329751184) (lf 123159329751184)) (lf 1958079))) (node (node (node (lf 1204359) (lf 3293511) (lf 1204359) (lf 1204359)) (node (lf 12819112095) (lf 136354072313910) (lf 12819112095) (lf 12819112095)) (node (lf 102816351084699) (lf 855785093397463048) (lf 102816351084699) (lf 102816351084699)) (node (lf 53332287299617) (lf 891806191687614506) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 81000833945388945089052676) (lf 1053936880133685292) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12148121765) (lf 136354877718604) (lf 12148121765) (lf 12148121765)) (node (lf 15235375299) (lf 7305631306099873546252) (lf 15235375299) (lf 15235375299)) (node (lf 57731273498697) (lf 972888577166475338) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 10403094675) (lf 125351037075467) (lf 10403094675) (lf 10403094675)) (node (lf 24741897609229) (lf 1103489670777962516) (lf 24741897609229) (lf 24741897609229)) (node (lf 99739700883462732043010058) (lf 6493992586751244533782) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 508967238012370992)) (node (node (lf 972865490509791368) (lf 774704901438930972) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 106114751766673) (lf 7231754255613330292744) (lf 106114751766673) (lf 106114751766673)) (node (lf 48933972369429) (lf 936836690403262496) (lf 48933972369429) (lf 48933972369429)) (lf 3195149))) (node (node (node (lf 2483134469) (lf 3309929) (lf 2483134469) (lf 2483134469)) (node (lf 10625756967207516225564) (lf 1117024661466382394) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 7084401006900703232156) (lf 7674737322161552801800) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 7181475939) (lf 936845486496284720) (lf 7181475939) (lf 7181475939))) (node (node (lf 647179) (lf 136351522578484) (lf 647179) (lf 647179)) (node (lf 10847144912193109417990) (lf 136354743484502) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 116561454579844) (lf 7231889365801174908940) (lf 116561454579844) (lf 116561454579844)) (lf 131407411962027)) (node (node (lf 10182981046450943836164) (lf 136353670062164) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 130303739076749) (lf 1103500666968145956) (lf 130303739076749) (lf 130303739076749)) (node (lf 42336164282380) (lf 7231844337501482516506) (lf 42336164282380) (lf 42336164282380)) (lf 2007219)) (node (node (lf 120407194837147) (lf 1117015863359963164) (lf 120407194837147) (lf 120407194837147)) (node (lf 12550840499) (lf 828744803935240200) (lf 12550840499) (lf 12550840499)) (node (lf 9003002017000365523092) (lf 972878685588357156) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3162391))) (node (node (node (lf 1105927) (lf 864776894657298443) (lf 1105927) (lf 1105927)) (node (lf 15100813457) (lf 1117024661869035584) (lf 15100813457) (lf 15100813457)) (node (lf 12819325087) (lf 6272559594774731063308) (lf 12819325087) (lf 12819325087)) (node (lf 57731139018789) (lf 936859785516154954) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 1433759) (lf 954865381221548043) (lf 1433759) (lf 1433759)) (node (lf 101166882275492) (lf 1117021365884239974) (lf 101166882275492) (lf 101166882275492)) (node (lf 1035941177349128326) (lf 7674701295563557027852) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 62129856929895)) (node (node (lf 117110136348821) (lf 1035951066443415563) (lf 117110136348821) (lf 117110136348821)) (node (lf 7449468967) (lf 134701986414640) (lf 7449468967) (lf 7449468967)) (node (lf 1695943) (lf 8781415875692177211418) (lf 1695943) (lf 1695943)) (lf 2040055)) (node (node (lf 18143888187405) (lf 136350985273388) (lf 18143888187405) (lf 18143888187405)) (node (lf 9002839869819446395028) (lf 7674566185375712411656) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 15101272277) (lf 909828290939273254) (lf 15101272277) (lf 15101272277)) (lf 3195173)))) (node (node (node (node (lf 286731) (lf 3162431) (lf 286731) (lf 286731)) (node (lf 8117414157133615939724) (lf 1117018063993864244) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 34638576050203) (lf 828755799051681800) (lf 34638576050203) (lf 34638576050203)) (node (lf 14832853149) (lf 792726999885283370) (lf 14832853149) (lf 14832853149))) (node (node (lf 352267) (lf 864785695783780396) (lf 352267) (lf 352267)) (node (lf 29140078338083) (lf 1053968763756265544) (lf 29140078338083) (lf 29140078338083)) (node (lf 4765294659) (lf 6272586616372495335436) (lf 4765294659) (lf 4765294659)) (node (lf 127008828350631) (lf 7969930296323065118788) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 11879456905) (lf 119852807815179) (lf 11879456905) (lf 11879456905)) (node (lf 129205167038635) (lf 1103469879031496716) (lf 129205167038635) (lf 129205167038635)) (node (lf 57730333810761) (lf 936849887495585812) (lf 57730333810761) (lf 57730333810761)) (lf 16040943791)) (node (node (lf 14564139159) (lf 1080990363735162982) (lf 14564139159) (lf 14564139159)) (node (lf 11216124826914795126800) (lf 134704133898320) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 131956429430928) (lf 909828290536620064) (lf 131956429430928) (lf 131956429430928)) (lf 3195139))) (node (node (node (lf 1335435) (lf 3244363) (lf 1335435) (lf 1335435)) (node (lf 1302683) (lf 136355146186806) (lf 1302683) (lf 1302683)) (node (lf 846779546229620890) (lf 972878683709308936) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 53332220182560) (lf 972870984980430890) (lf 53332220182560) (lf 53332220182560))) (node (node (lf 95118293082253) (lf 864790088797028363) (lf 95118293082253) (lf 95118293082253)) (node (lf 15369412773) (lf 136353669627988) (lf 15369412773) (lf 15369412773)) (node (lf 55530505150531) (lf 8781370831999322030092) (lf 55530505150531) (lf 55530505150531)) (node (lf 1621357445551784008) (lf 1071975465952804952) (lf 1621357445551784008) (lf 1621357445551784008))) (node (node (lf 12013723795) (lf 131948912148491) (lf 12013723795) (lf 12013723795)) (node (lf 24741830492172) (lf 1103500666028621846) (lf 24741830492172) (lf 24741830492172)) (node (lf 129207314800843) (lf 909828289865531414) (lf 129207314800843) (lf 129207314800843)) (lf 132507057660081)) (node (node (lf 972878685320413320) (lf 1116987276057215004) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 16174817457) (lf 7969624018563054534664) (lf 16174817457) (lf 16174817457)) (node (lf 48384216547348) (lf 828755800930730020) (lf 48384216547348) (lf 48384216547348)) (lf 3326221))) (node (node (node (lf 4630814725) (lf 3309935) (lf 4630814725) (lf 4630814725)) (node (lf 10805829789) (lf 1008911876090331200) (lf 10805829789) (lf 10805829789)) (node (lf 35738356244511) (lf 7674755336560062316552) (lf 35738356244511) (lf 35738356244511)) (node (lf 15504023779) (lf 909831590682116158) (lf 15504023779) (lf 15504023779))) (node (node (lf 81605370723245044590002182) (lf 9328836662) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1035923583015338118) (lf 1117015867520712794) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 125358554259588) (lf 765688909446594572) (lf 125358554259588) (lf 125358554259588)) (lf 1071986469458690218)) (node (node (lf 14295408787) (lf 126450683002891) (lf 14295408787) (lf 14295408787)) (node (lf 8707709976289488486540) (lf 1103489671985922086) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 5436465223) (lf 828752501724708890) (lf 5436465223) (lf 5436465223)) (lf 1859795)) (node (node (lf 102815008776339) (lf 1117021360918183964) (lf 102815008776339) (lf 102815008776339)) (node (lf 12550824083) (lf 7969669054559328321544) (lf 12550824083) (lf 12550824083)) (node (lf 48934106488855) (lf 7674737337554715590692) (lf 48934106488855) (lf 48934106488855)) (lf 3293463))) (node (node (node (lf 581639) (lf 85770967367708) (lf 581639) (lf 581639)) (node (lf 1335331) (lf 16643620936) (lf 1335331) (lf 1335331)) (node (lf 4362584112) (lf 7231790286609372577804) (lf 4362584112) (lf 4362584112)) (node (lf 57181383196708) (lf 972891881070067792) (lf 57181383196708) (lf 57181383196708))) (node (node (lf 1187857) (lf 1053944576715079738) (lf 1187857) (lf 1187857)) (node (lf 101166882259080) (lf 1103463281693196296) (lf 101166882259080) (lf 101166882259080)) (node (lf 44535120453701) (lf 7453376395475658784780) (lf 44535120453701) (lf 44535120453701)) (lf 13503521126143666995246)) (node (node (lf 47832446984211) (lf 136354475016199) (lf 47832446984211) (lf 47832446984211)) (node (lf 12819243183) (lf 134704134553680) (lf 12819243183) (lf 12819243183)) (node (lf 62128917192783) (lf 101165405372442) (lf 62128917192783) (lf 62128917192783)) (lf 136905708437688)) (node (node (lf 17594132365324) (lf 1117019162968637484) (lf 17594132365324) (lf 17594132365324)) (node (lf 30239992635415) (lf 6272631650169745866760) (lf 30239992635415) (lf 30239992635415)) (node (lf 1794139) (lf 1071957877524906022) (lf 1794139) (lf 1794139)) (lf 3211559)))) (node (node (node (node (lf 548899) (lf 3195205) (lf 548899) (lf 548899)) (node (lf 2214846491) (lf 136351924568118) (lf 2214846491) (lf 2214846491)) (node (lf 32438948806682) (lf 7969759126551875895304) (lf 32438948806682) (lf 32438948806682)) (node (lf 1008927827197329564) (lf 101166479114282) (lf 1008927827197329564) (lf 1008927827197329564))) (node (node (lf 1400971) (lf 94567328825388) (lf 1400971) (lf 1400971)) (node (lf 55528894275589) (lf 136355548889160) (lf 55528894275589) (lf 55528894275589)) (node (lf 13356277955) (lf 7453178237092054122508) (lf 13356277955) (lf 13356277955)) (node (lf 135805189808295) (lf 1071964470836527172) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 14027202705) (lf 128649974579211) (lf 14027202705) (lf 14027202705)) (node (lf 6862972516324592599178) (lf 134702523580428) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 3246987285079943315464) (lf 891794097059708948) (lf 3246987285079943315464) (lf 3246987285079943315464)) (lf 1974385)) (node (node (lf 12416360585) (lf 136354878021734) (lf 12416360585) (lf 12416360585)) (node (lf 106114751783085) (lf 5682227753418909384712) (lf 106114751783085) (lf 106114751783085)) (node (lf 6107619411) (lf 7305766425083811184672) (lf 6107619411) (lf 6107619411)) (lf 3318163))) (node (node (node (lf 1597603) (lf 3244369) (lf 1597603) (lf 1597603)) (node (lf 1318945) (lf 136351924715578) (lf 1318945) (lf 1318945)) (node (lf 12685107373) (lf 7305766411889671651336) (lf 12685107373) (lf 12685107373)) (node (lf 15101272273) (lf 7305766433879904206896) (lf 15101272273) (lf 15101272273))) (node (node (lf 774698310208405636) (lf 981883680853491723) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 125906229436549) (lf 8855464092651374805076) (lf 125906229436549) (lf 125906229436549)) (node (lf 42336097181701) (lf 7674584201973245181964) (lf 42336097181701) (lf 42336097181701)) (lf 60480320978986)) (node (node (lf 7748434236364146507923) (lf 16644137036) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 97318390292621) (lf 1103489671583268896) (lf 97318390292621) (lf 97318390292621)) (node (lf 1053962173398212746) (lf 7969876227838769135638) (lf 1053962173398212746) (lf 1053962173398212746)) (lf 132507124760752)) (node (node (lf 50031738740763) (lf 1116994972638724124) (lf 50031738740763) (lf 50031738740763)) (node (lf 1466419) (lf 5682263782215928414216) (lf 1466419) (lf 1466419)) (node (lf 117112149942421) (lf 7969759141945038684196) (lf 117112149942421) (lf 117112149942421)) (lf 3260687))) (node (node (node (lf 13221568645) (lf 3219847) (lf 13221568645) (lf 13221568645)) (node (lf 15100813471) (lf 8265123235300205346880) (lf 15100813471) (lf 15100813471)) (node (lf 11732417495893935505438) (lf 972852293282758664) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 15772475619) (lf 936856486981271620) (lf 15772475619) (lf 15772475619))) (node (node (lf 1433745) (lf 126452897726518) (lf 1433745) (lf 1433745)) (node (lf 12416589991) (lf 1117024663613866074) (lf 12416589991) (lf 12416589991)) (node (lf 47834058006599) (lf 792710507210866700) (lf 47834058006599) (lf 47834058006599)) (lf 16175177963)) (node (node (lf 10537312389) (lf 1008926169741606923) (lf 10537312389) (lf 10537312389)) (node (lf 3288719403) (lf 1103512761730449446) (lf 3288719403) (lf 3288719403)) (node (lf 7449731143) (lf 7453232287984164061210) (lf 7449731143) (lf 7449731143)) (lf 2040053)) (node (node (lf 8043492070650799079562) (lf 1116994973712465964) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 3557179412) (lf 6272586614173472079880) (lf 3557179412) (lf 3557179412)) (node (lf 53332287348821) (lf 936838889426518052) (lf 53332287348821) (lf 53332287348821)) (lf 3277083))) (node (node (node (lf 1630343) (lf 1035913685262712860) (lf 1630343) (lf 1630343)) (node (lf 2886000675) (lf 1053958868151468104) (lf 2886000675) (lf 2886000675)) (node (lf 106115691421857) (lf 7969660049559096819724) (lf 106115691421857) (lf 106115691421857)) (node (lf 1099008066820260036) (lf 1071975470918910040) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 5435957261) (lf 954868679756480523) (lf 5435957261) (lf 5435957261)) (node (lf 32438613270563) (lf 1103473177297993736) (lf 32438613270563) (lf 32438613270563)) (node (lf 48933703852103) (lf 909804097522712588) (lf 48933703852103) (lf 48933703852103)) (lf 13503516619794991923246)) (node (node (lf 84023517546408279781031942) (lf 1035953265466703883) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 16040452267) (lf 1103490773108179006) (lf 16040452267) (lf 16040452267)) (node (lf 62128917192777) (lf 7453376403172240179226) (lf 62128917192777) (lf 62128917192777)) (lf 2007229)) (node (node (lf 103914386186389) (lf 1116994974249336884) (lf 103914386186389) (lf 103914386186389)) (node (lf 531458844581576726) (lf 8781388844198808289288) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 6107512858) (lf 7674737338654227218470) (lf 6107512858) (lf 6107512858)) (lf 3326247)))) (node (node (node (node (lf 1204357) (lf 3162439) (lf 1204357) (lf 1204357)) (node (lf 4228112411) (lf 16643620918) (lf 4228112411) (lf 4228112411)) (node (lf 103916399583387) (lf 7305703361494888349704) (lf 103916399583387) (lf 103916399583387)) (node (lf 1794255) (lf 7969876238833885413418) (lf 1794255) (lf 1794255))) (node (node (lf 42333143932933) (lf 1026915282369413164) (lf 42333143932933) (lf 42333143932933)) (node (lf 12148056227) (lf 136354072313932) (lf 12148056227) (lf 12148056227)) (node (lf 13624729795) (lf 8781343810401557757964) (lf 13624729795) (lf 13624729795)) (node (lf 1108012517094375590) (lf 936857581124190278) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 1812111379) (lf 116557292929100) (lf 1812111379) (lf 1812111379)) (node (lf 8633913991695749628042) (lf 134699570495500) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 50032947060803) (lf 828747003898052630) (lf 50032947060803) (lf 50032947060803)) (lf 62129454063665)) (node (node (lf 14563942537) (lf 136355146457194) (lf 14563942537) (lf 14563942537)) (node (lf 132504104607919) (lf 6272523563778688778248) (lf 132504104607919) (lf 132504104607919)) (node (lf 14295916691) (lf 7674737335355692335136) (lf 14295916691) (lf 14295916691)) (lf 3260681))) (node (node (node (lf 1409359877) (lf 3227993) (lf 1409359877) (lf 1409359877)) (node (lf 53330676293661) (lf 1117015865373229114) (lf 53330676293661) (lf 53330676293661)) (node (lf 12953559197) (lf 7674728314962298044424) (lf 12953559197) (lf 12953559197)) (node (lf 123709622460577) (lf 7674737344151785357360) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 253969) (lf 1053941275965161483) (lf 253969) (lf 253969)) (node (lf 56628540137507) (lf 1117024663211212884) (lf 56628540137507) (lf 56628540137507)) (node (lf 97926681079912863791333380) (lf 7453232280287582666764) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 131407546245291)) (node (node (lf 29139004465157) (lf 1035944469373550603) (lf 29139004465157) (lf 29139004465157)) (node (lf 97318390243469) (lf 1103475378200330276) (lf 97318390243469) (lf 97318390243469)) (node (lf 42336231399437) (lf 936831192845123606) (lf 42336231399437) (lf 42336231399437)) (lf 679987)) (node (node (lf 85232590957989897477251082) (lf 136349911449628) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 3557187603) (lf 7674512142180183867400) (lf 3557187603) (lf 3557187603)) (node (lf 121510330671253) (lf 7969786163542802956324) (lf 121510330671253) (lf 121510330671253)) (lf 3195157))) (node (node (node (lf 11074183301) (lf 810733698323546123) (lf 11074183301) (lf 11074183301)) (node (lf 106113677893777) (lf 1117015865775882304) (lf 106113677893777) (lf 106113677893777)) (node (lf 12953575611) (lf 5682263784414951669772) (lf 12953575611) (lf 12953575611)) (node (lf 15772442787) (lf 936857586492899398) (lf 15772442787) (lf 15772442787))) (node (node (lf 1695883) (lf 16643440651) (lf 1695883) (lf 1695883)) (node (lf 11879620745) (lf 1117024664016519264) (lf 11879620745) (lf 11879620745)) (node (lf 98531217821732469624815622) (lf 972878683977744396) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 16175177901)) (node (node (lf 14295408773) (lf 136354072313867) (lf 14295408773) (lf 14295408773)) (node (lf 3154468903) (lf 134701583761450) (lf 3154468903) (lf 3154468903)) (node (lf 16040730831) (lf 7305676349792728727578) (lf 16040730831) (lf 16040730831)) (lf 2023543)) (node (node (lf 1286173) (lf 136350985158700) (lf 1286173) (lf 1286173)) (node (lf 99517816152213) (lf 7969687068957837836296) (lf 99517816152213) (lf 99517816152213)) (node (lf 12691792317210438565960) (lf 8781442903887011250214) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 3211553))) (node (node (node (lf 9740205138888510980100) (lf 136349911056391) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 15235063971) (lf 16643702856) (lf 15235063971) (lf 15235063971)) (node (lf 106115557171377) (lf 6051207673089068548108) (lf 106115557171377) (lf 106115557171377)) (node (lf 1099008066820014244) (lf 7674737351848366751806) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 3288604689) (lf 136352327270411) (lf 3288604689) (lf 3288604689)) (node (lf 58827831861283) (lf 1103489669972656136) (lf 58827831861283) (lf 58827831861283)) (node (lf 48933166964745) (lf 972854492306014220) (lf 48933166964745) (lf 48933166964745)) (lf 16175194343)) (node (node (lf 10134659209) (lf 136354743484423) (lf 10134659209) (lf 10134659209)) (node (lf 1450033) (lf 1103496271069052996) (lf 1450033) (lf 1450033)) (node (lf 101553901350691461298454544) (lf 7305649331493499338784) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 134156258083004)) (node (node (lf 88521223348365) (lf 981883680853688372) (lf 88521223348365) (lf 88521223348365)) (node (lf 1515701) (lf 7010510420318724866056) (lf 1515701) (lf 1515701)) (node (lf 121510733373595) (lf 8781559997477323096102) (lf 121510733373595) (lf 121510733373595)) (lf 3260715))))))
set_option maxRecDepth 524288 in
private def p39436 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x75a0eac09503a9076e04a81da89d301dc27444eb80ee13aa778c75d1de13bb624f8eec9d7301d475c47f98ff20c0a7d7c7630e8101ee7d7807a9f67023408f81e103753e2e32e8038841703ec7c5420984161df4104480586b603fc236838c8ff720143fd47cb811a103c1b28277060a1ff442987cb1f53087c03683f11f513b9631d8ee489db01dc27647f59f661fd2807c77d09053d9e6f383f11a5d20c640988308fa321543e84f479e8e0bec7b3500d811603d419480470149402e08e8172a01302541178ffaa00f0eec3a05005844a03b2801c03709993e5e7cb83049d97025c76545f18be21d023dbc5670d450b1603682c4819f1edc067500180da0fc47b94fff822e156c0764ffd8b2e3b3a7fdc1171ff315740764ff7873603b27fac39d01d91f0e42687c29fe71c742bd4ff188da090a7f7c10b04253fb60478f8e9fd7207c3cc4fe9800a3f9e034807a9fcb1e640414fc989263f227b9cf73019d3f8e1af8f469f9b2084416c85710591ec604b836b01d914de04c853680ff01a406787b110aa1e6403f80071e953dd61d580ec9047033c7ba81748f6b033c3d887b510aa214c3cc88231f9a136a29cc0990a713f8603a836d01d93f7e28385789eb70fc47ad4fdd87e23e3a7edc7650e813f6601e80a89faf1e743fe4fd581f6154c7e14fd18a9a01a42498fd09fa701a47e8c4fb09b93f3e419857a9f9b002403e47bb8f76033a7e5c06902e93f26359852a9f8f112c1214fc58f3a20da7e1c5010f2701a43c94fc18f62033a7a5cf4b05893dee1f88f7a9f7701a47dd4fbf8f3a201a7dec0f9010701a40414fbb808201ea7dcc0f906b23d6a7cfc0691f3d3ede23683929ef70d947adc0691ef6210c3fa82c30026001c7ad4f7b80d21e843e78f7a9ee73dcc1634811909a20427dacf770fa93d7e00c80cf1ebe1e3a400c8431001206642988189053204c4144fb390861f623d9c7b3019d3d8620780cf1ec206ea7d8c3710e613ebe7c882429f5b01a407880a500fa3eae3ce87a89f5304840b94301881e0c027d3c08f06013e9641e88130f5d1eb640088430f593e260498109067e3e227a1c0cf1e8601f23dcc7b9019d3e8e1dd83d69dff042c39c47f98ff23bfc1c64fa1880a120a7cfc50d008601fa7a0c1071e811efe3df88570f353e761dd84129f37157c07649ad820a26b27ccc3bb07a93e5e0678f5f0ff53e5642a87f89f2709dc34482c88fe3214c3f84f918fc21e76429879c9f1701b47c54f8f80d6033c7ba81769f1b1fec402838e9f1700fc03d47a790ae1e9a401c803071d3e2602d80b29efb023c03682771efa0c0c3f78f8790ae1fea7b9cf730fe13dbe131848a939301b47be49b1842e078c06780a70f6221543d249ad8126014405947ed935a26c414a89c88f2f014402982108f1b1fb43fa878d0f2e1e644138f6e9f0b1ed40674793819e1ec43da878d0f261e644118f6f9ede01fa7c1c0cf09ba1ed47c0c85310453dfe3fa8843104d3df613b82c49ef701ec002817287230e44067480590ae20127bcc0990ab203b27b8cf71019d3dde42987ca9eeb1f2c7b9c8530f693dc63db8ef302e50e463dc839110171e5c4054f6f801213727a0c09303fe3d023e3c8550f8d3db6035804101f23dae03d8f69819e3d0e7a187988faf21343eb4f679e020e327accf590fd93d9610e81729ec721543f647d390ae1f4a40fc855103d3d863e98f5f90ae1eca7aec7dd0489076604a81d88f9b1f3442687f29eb705cc03d87c71eb321543cc4f57848605147aac7df1ea7215c3df4f49812e3d22775c0991dd53d463cb87f49e9f191c35a4f4d8202090a7a5c7f5019e1e5c3dc4f4986ea0c6a0eec09503b93d1e13b82c283bb04b40ee4f45871a200e06788031e8721543d84f4180b202ca79fc09503b93cf637f87889e770a0c14287549e7315dc3144f378ece1dbe3ab84070edd3cd61bf846e9e6704541364f318b2616ba2e9c76109b2174a797c7570edd3cb613f80389e5709640ad820c9e53165c2fa4f25886a3c92793c23f08e13c961ff8f238eb60f1c0b083e49e431d9c3c4476d8eae1db278fc2630c813c76215842d079a0c621cfc3b3073e03b278dc033006a198278cc28906ee0c6278bc43f0efd3c561ba83168b1f0dcc18c45858b0a03642c74f138bb23c462c985ac9e1f007c01a84c6867309ec19c83169e1b159c7714f0b88be10aa76cc49f1db13c2604c8561093e14e2783c75d07f210ec1f14f059e0a314c27c8c489e0b3bd462a84fd188d3c0e1c78f018fda3bfe42a88029dfb10dc2174efb81aa3be606c8622901f21544074ef7887a1dfa77ac50f09ee312a272c07709c9000600480050002153c27b85cf09b605d44128ef3909a1f32778c435078e0f8a777c0df01ca00e213fc27d04fe1d52776c0770ac21392775c5630a713ba6398873906e23b9e2b580ec9dcb1574771c2290c453b863ab87670ee13b7e2ae858c9dbb120476dc11307693b6604c85610a653b5e31a877e9da7026424c8ed29dab156c273c077092e139a769c5590a653b462ad84e49d9f148c2f94ecd8d7e3b2e1bb831a9d930a0418b4ec78a461ae2762c5230bf13b0e34a8eb89d8304d40eb4ebf8b3a167c01c4ebd870e1ca275dc3c10896104275cc28106e60b3a75bc5970be53ad652a8a5f0bb62932759c38706553ac62b985771541) (ReplayFast.packedGroup 6 0x261c87d808d0122023c47586b90d761b9439d87890bf210544ad88fb0c1e21e2475c8bd130e43b487d808d0122023c35c86bb21fe1b9439e89770f12105c3ac841511d61dfc87888fa917b43b449f892b11f622f447590f10efe1d5c4ca48bda20e22f43bf4879a1e621e245ec08d011e105c87983bb10f2110c45e5107811a023c3ae9106882b02340478449082a117c4755109861e10a249fc08d0122442449f8878a21324ac87988fa931b1bec398492ba1f62634475845f125524fe30a860f127e43a44ad498da1f602340478415089224ae3c486fb12562632883c8bd220b0eec20b50ed925643b44c6510384f60c62495c92b2203024404590f6a1ff024404790eaa1fb0fe41f550fb8ece265287cc3a1090543de2ba8544a1eb1e1421550f3811a022c0f550f1811a022c21c887903d708fc0f550ef8aba160c07650ed8122023c36e86d712ee261c875c6470d7543a62ca85f8a1cf01b44138f811ea243967c2800f0589438e048855510914386049810701d9437e02e80b488b3103c22c50dd8f4e208286dc4930a02432a86cc229022a3fe286bc1e70149435602180fb0a1a01f2869c6570d99434607a853f009202a2867c6130425433602184f521971374864cfeb00f938ee27a84ff1c75431e00f80b4a18b0dc4396855f0e29430e115812d03a9430638c86830de142fe052906f048942f609983c703a901ee236821b00f542ee11083f102e541ae36c906a9f1b0c8c1398f8ca17303ac2c450b7808201f27c5c65f1f1542d62f786228d171a2c3488754a16718543bf50b1894612843aa4f61811e0d847b050af88860f8a7cbc08f06c2103c7cb50ad8a021a1c04090ab9eb20b12854c3f11f521f3416150a787e204747f187cd02e53d9e7b38e4e890312043bf4203840a080c3bf50a5868602da851c36f044e11a2850c059016d427e01e85070a82427603e909b9f56029a84cc01b0169425e3288676a12b1b5c849c6fb0da140f61af8277011e01b43dc8801207940160399004a1231cbc3bf508f86c63e12846c0eb0b0d422e2f781c0a11308d4234508780b202d2842c10900b60cfc05b5083881e087c0dd5081888a1b7c1a8445d88ba03b283fc36f046a3fea83ec2351dcd41ee32b86d2a0f3189c2bc5077891e136a83ac12502f541ce01a84e4a0e30914053906f8f4e1f7a773c37d1dcd41b62b384eaa0d719443695069814a0514833c7c10f5141967c88244a0c7125c830c56709c9417e190905d80a2041405b505b8fa206f2823d047028941662ad904ea0af150405350558c4e0912829c1751de60062828c3bb0821413e24b84e4a09b125c263504b806e1322824c3c108253c0e1ac86850e363c0c16250478f8e1ef27aec8491eb93f3e4248fcea08b199c14d50438b56051a7dac1751f6a06f2820c7c3003140fe36986510cbe0ae281ec305081a11a281dc27f057140e63ce807ca06f15a4273500b81f614448055035891e1372819c051016940c62ae84eca05f1b6c1a5502d86fa0d362b480ec86930d343bd83489f1b0d5c7c68302906720cc2bc434580b6041c1a2902b840602ca814c107016d409e206846b08d1409605290238f5240863ce8fe6a03f042c05b501d892e132a80dcfd71fcd40662ca85f2a02f1b6c1a75015811e0c8c13987f88937127424d8754a027016c1a380b6a0171c742a8857a9fff0ee41ea4fdf822a161a7ecc5730a853f562ca8fd3896616b27bfcf7f09b93d1e0368f468ff30d5c3fc4f4b80da3d2a7b9c06d1ee526c607989b09f9702447ea478d80de1e327b6c2191ed90c0604783009f9303f47ef4fb786b63eda7e0c0911f913e4e0378f929f5b022c7d64fb98432402a7bec0771ffd3bd610c8fca90af08647dc48558a9e3f4a429c08b1fb121461af8f7c909f144477a408180d2020203ec06900f906ee04681ba858701b416140a9811602a2181c08f060506f604681bc838302340e044df80de137a26ec06f09b9029604580a48a53024429444db80de136a270c06f09c106fe04681be859301b416442c780da0b1a0bbc06b02ed05d6035817482e701ac0b945278122149a053c08b014d02ae04580aa909b15d42a14305811e0c12295c0910a551e464298790908b214c422483f90a620fa3f4c8530fd11f0642987c0909321547e0478b90aa1e2a423c855109120ae42a882a9027204c428483d902620f240ec8131039210e421884e9083210c42347eb90861faa40bc84d10811f8e42687e28f1f215c3c747e790ae205a3cac8570fcd00663ca80188f231e4400c478f8f1e00623c5c78b003101ee07c806900f540461ba86fb08be0c7a7f1c06d1fc53d96090806b1ec93cae30a8f2a9f67085c7d94f23886a3c8a78cc0971e31163e04b858e9e2b025c78a4339812e0ce2768c0771da114ce04c85328177024c05d40b7812602da33cc7590cf10f9e3ae83e687d31d741f44ec380ea3b0a29ac0990a690b3e03a82ce863f025c18f4317812e0c5a18cc09706310c6e04b831a9d93025c764431d812e0c722e1c75b0b853b3604b8ecc82f701cc0bd40b5812602d2059c093016502e604980b88cef1d6433b467f8eb219fa33dc7590cf519f63ac867c8b931d6c2e445c58eb617122e0c75b0b81171e3ad85c687cb1d741f243eb8eba0faa1f1c75d07c51dc63ab87709d83025476041d7812a)) (q (ReplayFast.packedGroup 6 0x49c79f52238aca1b142538534a38f06d48e3522180e601c413481a6a43f06d42fa521d8ece1db290dc4330efd48662ce84c8a42f1cf41ec52158972484e3238668a423089c8b750a18ef61de410790a10419483e3278676a41b1a9c905c6450cd1448633c867700c64482904c65106121b3a903c3cb02aa0fa235ac6e70c961ad2902c5e72239480e02e80baa0f7026404b907aa4032ff46f184f51bc947fe6ed8de70d6637ba8fecdc30139384604980970dc20acc1a84dc38126025c1d082a7069136be15383ea9a9f17a43b84cb18126025412d8208813b0274431cf3711e506e6855807c8143385c67083251c690276202809d229a02820dbc4052299028604e91d9080a22b44428093012a24dc051861923fa258204ec4050132025c79b88ad10c647544b08937013a38444cf409d9e6e1014431893723aa2584456885b0132024c044801d012e00bc04a906b130a47fc442843f0c2a08440b388c705720a546a78cb11b8636bc0db81b90142027417982f70a3547fe49b8093012a028c8fec1b5192147b614a832aa3831d8c32587409e7b1124704c76b1e793816224878890c73cdc45688632382037c068858b2126267c17d89370782101470291ed1c120dfc1954e098e661dec70451ed85f61014396832f0146221421f8e09890611242084e059c0a424c4cf4e05926e251c4568405012600c400e809705f6381488986dd0e5e261426684bb1c120ca466351eb88760f8a702c093012e1cb470283291985381604b8e04a38310144318f37115a25d41e091c1134a0ebc20287390ef61b5c24188d5133d470649b8947013200c400e80970aea47044cf906b130a133425d8e56a3830bec70948db827216ba46ac449236123462b98720919f1da479748cd8ece3cba465c5750c51218e20288e123fa235446588d123aa23344678093012a175c2c9862b046e16bc09c820910c607848e048cb812602548f58863087e47b48f58863087e23540498095119a233c465821102724522465c8cd0b2a1de44658f2f0132025c3a486d31d9e236a8fec8e1080a47fc8ec8863036a47f444451ff880a026404a88d10c1618243a585eb0ee147f604980951922028c46551fb84d206a28fcc269091547de1348484a3eb12ec33451f38782471a708c2fb0a4638428f8c4bb0b5947be36e877ea3db185412d820ea3d706d479488cea3d3195c38386d4a1271b5c8494d078df21cca680cd071a02078c63551e78dae1b428f2c2ab0691478e21e8093012e0ea48e451e187720f5a8ecc43f012602548ec51df8272084228fc2951f31146e28d851f1ebd4776193832319a136ee65983251b75476e323866aa3b3184c131820ea3af148c35a51d58132025430691cca3a704e41eb51d18c8e0bec8e7c5230d7547362cd8608a3970e841a451c3887a024c04b91c2a3931b7c1a751c785f6105a64cc0a3193147162558668a1b7154c86d4fab87823eaa849c099012e424a8e1c3a1069d470604980951a8a32440f38d00a37f09dc3c54fab836a104a429c03d00fa3eac42951bd81260254309825d041d46ee2258470a37300b406d817aa36f10f48a151b58b2a16ba8d9c05d016d46c617d8410a35f0a1c1448754a35b1d54144842ea357407c22280b49f9b154c24984e11f9a14aa8d4c1170b15469e03682710f1546962aa84930d1213828d1c121104546860ae83eaa33f042419b80b6a33b08b421281d4a337044c8ccc22701d9465e0899195845203b28c9c56909d50cce1b58333232309ec18b518f844e0dbc23e8468a31b16542fa49258c8e19b2488c911120612e44924911897612cc488518b870e11ba864d0c909b5462608a810718e9461e1918fa6a30b1c748c1c6b31f19460601e917f8a7a029a3d6c325014a1eb47d3517d8fae1eac053517b843a04840dd517986de11a28bbcfc50af545d62ca8ecea2e718ec2c35043809a410a8b8c6b30de545be04b837501d945b607d8fe6a2d3142c2d5916900f945ae08e812118bd45a63df8146a2cf04cc79f51658f1e1e6a411c06b10453f5e7eb8fa6a2c70c948b0c2771f4d457e03180388ff70d5c1c687fb1f4d45761ab827306460c0a8adc5570d0613728acc22b025a05ea896c5612259455e116842506ea11a28aac4251e29454e051854886870d0c8a8c109016d452e8a5848aa29f14ec314514d8bd63b82895c2690c2244aa8a5d07f0c8145262c985d70b5d451e3228740a28b191433551438742122a8a0c40107c9101e2038ee0a27f05641f2513d854e0f8a89dc16107f60f9289cc6110efd44de30885c0a26b049c0ea5133895616b2898c59b0b8144be36b877ea25b127c276512b8c82122c83f8484a253164c2ec85aea24f022c0479125852a0cba891c73d0cd9133e36e8738898b131401184cea2431264263511f8ea219f288ec60d0b36170a88dc3c7085d44662cd85c6a22f07341085115855e0f9a889c3af0e6544461878efca21f1944366510d84c61212885c4490855441e25585c0a1f70edc1eb50f1811a024487450ed875e122a7bac6550ca600e24cac4050911261e1cc8f7492ef10dc3bf49678e0a03b24adc26104a603b24a7c16707d124fe0ad85c2917b0e1c1964415882a259c45e861912b524ae0a081ec91f712ac2a348eb8dca1ae245ec08d012217e42cb894e90f30c3c3674415917a) (q (ReplayFast.packedGroup 6 0x27244c54ba79a2e2e024e4c4ff0a0213d43bf88951d25262e27f89298a0213ec75548a1927a0f8403b8bbd177e24f41f0807700ea01cc31a863b1142398469d8df91b422e1c07c82191d42143474488950efe24a472083591eb63a043c387330d423a8c342871b131524a603b847f05ba3744020807700ea37e407180d31fce1e643cd8f630f2a24a41da872d1d461a14921492984e20c8419a829b1c4a1a9c45dc35f1391228649e83e100ee4a241f085150a162efc31d863500ee01cc6d18d3d1d162e2407c8219112a1dfc45d8e83114218647698e98917701cc03b8d3d043203e403a8f7b1bf5228603a80771bf6038c070847508d21e1c20c8ea51c4e1554359903c912b0394069927d0b1121de1788eba90df01dc5de43e1927a01dc03883e11e0a312c03b8071083f3c1462b807700e23c1427b8c5487c32efc49e807300e218ec0d68bbf176a24f431d8635250a039407080d300ee01d4038802b004e006c2c483e110de13f42848b0118022f9461e929b098e132493e8ba91dae107c39686a1189a1a14494815b10ee028c0f188a117b6221e21b81d4883f01c403b8b011dae18ec5f28075180201cc5e580e1004e1ccc6108895055622ec5ed81f703aa107c20d8c13186e0c941f88886917703cc038807700e62f2c10c80751802078c12287e11eee3ea4941489580ea4a3a437c3e101a603942c4863500ee01c4437889523464a6c5d484f1174d225606980e50b1201c468b929b176121be03a807118120f8403b8071175e312c68b80d301ca162493e8ed7011618ec039807100ce2f445f585cf043203cc437872d18b60d9c2ab8689117521be038863b17d603cc0398bd10b9e49f43998c2310de2f7c60c832511292f7e0718029062e0c6420f86c91a3921be038863b17d601cc5e885cf01c210dc222922717c2078c4374baf80ee01c448fcc4b09e2310a45dc8232526005427043e180ee01c4624928d00e218d406980e50b122c1c94d8baf0056006c2648c570c6a4a741f0863b00e22fa40798073179e086407088bb064210dc9138bdf03c642fc02382ab17e922ee03a8071180e01dc62486870c6a4a7431d8be901e6022c0398bcf0432247c610872d0d42316416e88a111760d9c2ab8bf5051e3d2a48fc07500e2301c03b8c490d0e1dec079808b00e62f3c10c80e300520dfc1ac8733123e0c9460b83170632107c21c86f917be078c43b491f8e2e019c48f8802a53b01c4583807718921dfc62b927d09e6310294dc0d3003646ac80f92998dbe1dfa94bcc49251b31042798c56a34701dc0388b07160213c457f4c2180ee01c46104d1d80ea01cc03884fd17a230245f58c5117c2173c1ac82190122154c8d14c219846307c27e8c209a3710f41a94d178056006c3ad875909952f06015801b0b7e131a49ecbbf0c6e2ed468b8bc11a3601c40cd8c30923f135c44a49119222247c25a893c9a3701c427c928c9783345c5e08bb49a2f2efc5da80770c6e066c68b8e5f0a0239c268bc07709f6144c7314d158a263a2a689c02b0036131a5e1c50d1d412f0603b8071033630a25dfd28517752ef65de85110a263a825dece9d0a2a3a7a5dac07700e22ed45de8bbf1a26144c68b4bbf976a4a140388077177a345c28a8d150c6e2eee9298970976b03940698bb509f6140427f8d1d1a362ee631b8586976b01c40398bb517764a145e18bb903422f0427b85cf177e18ec4a54bc380e201cc11b81a7252e18dc5e1529780e2498c5e1cbc3177d4a4e4128f811de63e140068174a50b494c9429292a52b13cc61f5293926618a2948c64f0cf14a3e03882e8a51b066c61649b1811a26c2945c82d0fdd1a8635087490d394a26944851509fe398a944ce610a0239d2943c1470b4a17b2833c1e720cd24ce9298571126535269438d4903ca329a943c1e703c23252942c5db12a14a0e3c38c36a50309c4925527fa4a617b293ec02b00361b74264525b8ed6496a5e9c4930a4d2ede10e91a2973316542d64b97972e2ee45ca81e3176d2e5e5cb8b9903ca2f4a5cbc1e703c22e5a833c0a720ce051a93dc6d70a6949e603b8071185213e46184bc380ee01c45e184f91779432e00b8007219549de03b807300e22f4427c8bcaa4eb0ee48e0526188724982939c6dd0ced49c6021807d097e1f9c3cd526f887a0ea424550dda1ba029a936c6e11ded49ae370877e85833eec3cc82c11091433624790cca4d33efc1c752678fce12f2932c2c90f9a05da931c0e501a6161a930c60f039a083292fc37f05d149761dc85931fb5496e03b80750dfe1a823dfc7bf1fcd496622f8433090d495e307877ea4ab1b84159911f07c5494e3b3840b1e5d494603b80750c9e1a7a927c761228d493636486cb0d31492e1ac8f4a8f1b1e341625249886e10aa923c60f0425491624784f109b5490e138924186ce0b1281cd039106d48fe011802b006200dc75f85c4a47b153429d8527097a48ee40c882ea47315a427652378cae1b5291ac4990a6548ce08f81e5037920061ae80f51f091f663018f3e8f5b103c19287d90376001400987ac8fb31f643eb88010f560c0400380a48f5b0d5c3d65231843a04840bb522f894e1d52916c6051db148ae1af82c8a45304c40bd4851844205da1c4c68901221acc13b8f4b058a21443fb838910261bc2913c1f722694896222820f219e) (ReplayFast.packedGroup 6 0xac00d89c9098e14cc29a85a50b72179c4918bdd175a02dc05a84450c0a0832491c193129624cc491494b80ee01d42b88573129625ac26c89650df21a825eec0450bde04745f3821903ce051c3de87d1037a18145ee4bdf8c0a075a26bc41b01ca034c5dc84d6922318942c3433988320ce2450c21901fe208a3e2c75b0eae17b226bc3ef17d1135608e88490f7a4a1a1f7c3ef083603940698bb889a7022c0488cbe87df064c071803f08361fac0d084d501f20fbc2698fe709f613d403a8df1007e04743cd8f531141134e269850109f613d401f811d1d22375c13887c489a7019c26984fb0a020b7472344d3843203e408e820b06b21e643ce87c71ec63bd426c84d721c90fbe27d850109a633ec28084fb00ea380414680f9007e0fba269c0f90a0213ec01f811d00ea019c4888e0109a6375a488c0f909f601d46608cb71f761e643e38f631dea42ec26c8ce724861e1c67e43ef9fce079c01f811d00ce1e643cd87c71ea63ee40a283ef07a9134e04584d289ab13ec2808da689a709c426a8fbb09a6459226ac271011603c47dd87990f8e3d8c8d3817509aa0324162441b81c604e40398071034e064c611841a8fd701c448887eb24f230b23f5c0e302720394069807300e2161c60b863f03551f16069802b0036132405b88a10cc60c843e287eb053524460c9850109f603940698077251239c46798c1683273164488807717be064c07280d31cc6144c72f8cf38c7e161a5efcbdf18b3064c62c89109143034c015801b016a131c0ef88a098b301dc5de8c2381ca034c8b94be19da644742634bdf8342064a5e0c38708e52ed65da85070a1a3a7a59cc2dd0cf118f62868b7c832724440718077032636345e08d8b17be368c03b8b3901ca034c28a85131b42367c31e858697bf01dc0398d21023a01d46c1803f00ce00ac00d8ca7011603c45ef8be10f52029c16e8d7f1f7609c43cd878f1ea612b40a38d99184316942634be180ee329c0788be097bf01dc65380f100e6348403a8d83007e077c6a48bdf1b2e2fd61108f7a97bf009c07081d5081a01dc8ce8d8717be0c9c16e8d7e97bf01d403b8d8304ee0d7c078901b1f4d2f06071807700e6064c690811d00ea360c48880e1004e082c1ac87991f2a1f1c85d8d971782077c5ef8ca71a9246740ea8d87081a458a5efc0e31222064c03b8bc103be01cc690811d00ea360c10587990f8e42ec3d0880b06b203ec069801b01660c84238838c978301dc0398d21023a01d46c1820b0f363d4c01f81470b4a344c6cc850d1b4522862d281468327064c49989110a262f7c07180f9007e308403b80731a79064e5ef8bf51222038c03b8e5f00e601dc69c8219023a03e401f81931fce2f043cd86251ea6051c2d288a097bf2fd448880e301f20384069807700ea01cc013801b03be079c0f08bdf1bee34e46788d79043202cc0ea8321081a308c7c483371b9e388c7dd827106be3f5a611c02701c20754206807300ee34e403a8df71c7e308c1058f5b0f3239fc7ca919d22c2388a5efc0e303be244428981e700ee2f7c6794c2380ee009c1ac836506be38dc8ce8e0a984308645e04c1781c604e403980710349221e07080d3004e006c0fd888701652fd603980e300e204e49318637034d2f8601f90208c7b18f45f04bdf81a642624c0c1e713012f2e04782770f1d260607980a6922301c403b8911188e26044278c48934301140f2814693032fd42f389111301264e0f39070930300ac00d84c717d124465fa862500e201dc0398bcb1602038c09c80e50056006c31d8be50432305c31e85e70bd62604263929b187a2ea40268bdf1222079c0798677048a19443ef85350f4e311429f80a6930301dc0388c4b13421aa4355899313021dac9284c178c7601c403981a698130114079906697eb498c5fa4c018e9e171a5fac07100ee311c4b8d253126625c25f4c07700e22fd45f48c3c97eb2f0c62184ef18a92fa6623850518952f8607280d3253616225efc0e501a6162436e8910978713e494a485787e2215a5e0d0651fcd02a619480a8976b34547434ba78dba483a5c3c2fb1d752726931893d8056006c494c5e7098d228620585ec912b00ac00d85b9098d21be11f863088ff03ec1ac884910461e647f444758f323f9a20fc4fd0a1230f220dc07700e2262c20f43e187c23a2428a8e8a87c3142c5e1438986822e1c2858b7c868313d428084ff1d25064e03b80710326213c1a0886f188d0d0627e84ff18a9064e0c9892910dd064e03b80711e0a315a071d285176a2efc49e83e1114213ec27a850109fe0e240c98eab09f613d427f8389174e140403b8e93112a1dfc31d928901c60384069807500e611fc16e8dd91b56380c6a0804101f208647f387990f3e3d8c3f1824506820ed43968eaf0d12490a1a0c4370682489c67f81e31af90e265e086351d1d064e1f088a109fe13ec5da8bbf127a0e2473781930c810e265df893d07c222844e484ff09ea038c070807500e618ec1c48d9b1cb234dc6f98e3b01f208641ac8f5b1cfa11d423487870836106474a8d731c3e155c344808d176309dc7a54389977e24f41f088a109fe272431d850101c6038403b807500e64a246d58e031a82392407c821906b23d6c742847508d218643c384191da63abc7178ea70aae0e225d7c29507b5272627a84ff174e)))) (q (q (ReplayFast.packedGroup 6 0xad433e4e118e7616b2701c9d102822afa700c22301d937ee0a083d69bf3190c35d4df782820f6a6f9c2ab0cf937c6155867e9bb312e44924dd7855619e26e8c2ab06a5373e2ea81a89b771aac90a4dab847e15dc31841e9847e07a26d0c5770e512ab62ed8aac9b370ddc3994d9985020dcc18f4d97874210f47d04d8d847e299a6c3c5dd0bae29fa6c1c1410b6535fe111826c9afb0e9439c4d798e7e0f5a6b9c5dd13f5358e2c991c09abb184c91247ad86b61eb26a7c0f3217d3506119817a9a7f087c7b04d3d843e3e5a3fcc08f0ff1344e0268d1281c703cc0714d3b892248f269cd1dd1b75200604588009a6f12d49064d2181f2091222cc36108b134762ab90c09a2b08848534cfd86ca42a25e5c75119f92ef62b68bbc92e3024c4b844d78db6135a4d0c11f134102a602380a8978701b45e543e18a022f0a1a0c34107c133a607b905699a70dbc8cd4ca9808a435a64fc0f7213d0c061b08300991b03fc7db4bd78aa63f024ccc3631f25260601e8fac929715344a5497d845e2f7a499c443227d24be0228980924f1b6c904491b8812353a48bc43b2275244e3529144920f042c8d548eb82164292460c4331e1522fe1e38d1491631b6488747d9845e1f6219cc375067122a62208e10913b1b1c78c46c386e63b22014c0290dae1b0c36c897d11621b6c4548295113922e602d82b8913b022c047832f1151226618c837706d61cda448c6a108291cbe29b85350b3612642e3469d8d121e32269c73b0bf1031e046808f220900a636188b10116023c014899911321b74892897a805322c4361808b011e2244063802909a60a34197889c89a70244047808b19921b7445c8db509a61cbc08483431c5a38ac8d980511c3a305428386671225134e04780911b6a022c66488b909a6042c475873689a7022c0478091199202f400180b72366014470e8c151fce1e8471688410cce14343574029818e22c436188911172163c01480d706320c6c13d83b10dba1dec04680910116134c64b8cb5084a230408682e889a70414174402991621b0c45c858f018e224436e800f018a024404588bf09a600a4669890704f60ae418c8cf700aa018c1bb8bab19d233e486a8685215500a6046808b0122325c117858f09a61cac1b58cf719f20c643428029051210543d885670d39241e0458091196a023464b822f0dba1dec04482e900e223d439b855d22de45cc46048f58ad623961bb80ec918302440458ce519a632a4243846d11ca223245fc58f016e0084028805b06320dac17440c78d8622e43bd80bd0022000c063808d0122022c04785630a6a14dc01b80230932129c24f8605117e323c6ae8d5f016e407c0828d6317ae13bc03e8799103e137432586ba917f0234045858f063a0c6406b837506ee02dc2158c9f192a32343a686890d461052448c891117222a437180910116023c19785470d760a3425586430cf5227645c88a90dba43fc44e48b98dc21b7c87f897c9167166c452c15b0b8d22664cc86df11491b0e45888b91162224436c808b0122151c2a285730d8622fc48346c38122022c44885450ada151c2558899220222cc36d8779011a023c46086410b9244dc1148f410b3624cc64b86c3191d22e644c88b9112122fe25d88be91cb0a5447c48c19122024404585e51a3a246a45fc0910116347448948b98122022c68e89169167022c04789690db61b6444d912512c5226644888b30122023c87f86bb0e7622647678959220218644b148998dc23b3c44c91010c32226a459c091011e1ae4048808b011e22fc19648918122022c04788b90db21b8436e892d125e224435c86b50d761b9420a873d0ed61e241968449070e23d48d888b29173249c89388910db643fc49648b388be2392458c8b30122022c45888b9118234762b98544917f1c742a248b98dae1b7445f90ff11711dbe3b4876e9a2f117c3c44d15886a10a2689c5ab02911ed63da80030022432267ec42b086210dc78c4cfb820e40aa679c6510db219e2660c0fb0f1932de1e384350855316624784de989f41d40d74c23821602e260bc32310092fa62b283770d921c523c6d0cb0f192f7613b922a97a3017c0b54bcf897624925e6c6110b852efe35586a915c12ef627d8bb49317262c782484f931631544278c569317262c5de49c9957612ec55349938d4a1aac549493d807a24f23ecc1350fb125c603881051dcd25ae082903292cb08bc89a494b892214ec293458f8502163a49ec0f1204924ce0f88ec09253013c2828667097d248e22092548807100c79748958c26111494c4887807e45b23f5c279059d135e187834a89ab096c21f848488370234090821d1ebd0fbe1dc874083271a24920406780e6064c03383ef083613fc2808d40883701cc0388bcf09fa2f421f7cbbf0c6e01cc038806707de49dc5e643ef8326019c03984fb0a0234fa15ec1f30169038e022899281c31fbc162406789ae00ac00d841b1252064c07187eb08360fbc26b892312e200ac00d84c90342047403a807100ce00ac00d80e1011601144e48c4f180a2f9c2a984930432079c07984c70b4a179c2f4814709aa1ef43e3878b057a3ee2070c9c901c1039631b90b481c301c45d6893d112a345c07280e101a6006c31192530bda16d430480b7110e49aa491c4d707de106c3f581a101c604e407280d300e2) (q (ReplayFast.packedGroup 6 0x2a7c2ee92aa934319c44d089030b2a2e6425989fd9d9e2a524d0c595155229bc50f85dd07722e648e084ab154e193c96a44b7954227f45678ecf15b912b63388ab514462ac453d8abd128627944a28a9b077215c429185430a8a12dc25683d707aa0a3c19384d3023e41044d0401983761f5c00c5029841a40a410852f389663c4c56052f1804200dc26352b980ae0ba287dc52309a53cae29185429b0f0ac433f4a018ea2195495649fd959e165455a491593f628342ee8a0692131a2492549039212361c481490992122ad2486c4e50d41242654385d91589240e55785db14f519c633888b38bd24872338c8b31402130c2608615087219c41e3816725fe0fa415292f300ce240c48a890d0a463adc484467191662804338843913fe06c44fe8a1314934ae45054a018c2a29224ffc61502b63cac8d9821093fb27fc4fe8597140122ce96488b29df3158c29b48b3887222cc1e38167055e0fa2459c615116619c45098a0b14bb4ae45014a5b8c961b9c35b4a01940227fc7948ec513f919c630a90fb0ce229262cd81cd0c3e4bdc3044671a1f6130c26084390c2a1d6452487670efe19c490e92e90eaa16f497a83cf261a3bbc7714a57885610b404b9308949f025404b842c94933be421c861523de43ec255815b149e292452c8a6514ce4c4c5284a4f8872117c12d8213090e04248d94a4994b6295c5278a5d25e2292277cd0fb0986130430a8ef90ece233490e92e90b7a4bd40d0930ca5e710e4984803903924ab277cc4390c2a47bc87d815b1df208dc12c91b3042206c497985d50b86164423993110bea0e1c56b52f3a1f618540ad8ef9046e18ac9794ef98872084c10691b3038a3be2979c4390c2a47bc87d84ab15ba4bcc56753138a462132988c9e9261f3ca44f3530d88724bfc109820d236607240698038a6130f341e78038a5ff02540498210a1f710e430a90fb25924bfc30a930ea60710b421580970e9a4c0a97fc4390c2a47bc2c8875325fe112422f930914ca29647678a50a6134c340d89308a61f171c09c873f07ad4c1e22f84848e7f1cfc1dc9306a61b056c30a843904224ab47958021016d4c262379309261a2b5c1c389e8a61b3b14985cf2915394c26575838713e14c1e5138a1f260b3b3c51750fb8b3607342e3861f0c1204e429a803721f64ab2981c45f1e3a10b4980c3770f114bfe3a9874b085608bc31192fd8ad61e2297dc0eb0c454be60a38f55048947be3ac91eea5ef126429a52f58eb20f3432a8754a5e72b7c5508a8725e3148c7ec52c98c2a4b22977c2d31e5d4bb62ed862aa5d7097c243526382b6498a971c5910e7e4b8a974c74b0b6a1db291ed23d07a94b9e34f869b25cb15a427252e3a3a6171a970c1b10bf14b262f492c8a41f0e1c90752df8772477e1ec832f0136477a96ec3b925b70f5c239813925b308dc10652d7870e46aa96acfff051a19ea969c57501461512968c3870e494b3e327867aa59b15d443752cb86520f6a964c15b0b914b1e2f48406a58b04e42f4911ca5871b7c4bb52c18ae2454a95fc9f1257b449c51752bb852a249295ccffd14114ade16c86a0a56b0a5494a52b3944e4ac689389e8a55f3adc56348a58c2a2292956c42f08560dd418c52ab8ae218a2954c50f0a1213f474352a78ea210a294ac3d9252a19b2952c4ab0b8d4a8e2e392a18272478294fc655054219e294ec655054619e294dc0a303d54a66306859b0b82447424c806109914a5625581390b8d4a4e031805f0b8d3a8e36e8ea2a51f1a9c8ed528d8dba1cc2944c74d0d3d4a1e2cb8aaea50b12d433452838b2a49f62c98ac0a4f3210c41352778baa16b2931c25b0425448e89183d4a4ab156429b525180c6132a920c4b30bba2e6291ec3b7085148be25d85b0a4571d0c3a28698a44f1d343a88698a41f11cc9078330a44b112479a520f83ce0f6a904c3af090546ae11f84729f633ec439c51a796723cba8d1c28d0cf1181e3038754a33704744505173876203b2764cec907b145b68a48ac6a2cb08dc23951638d4e48527fac3b11fe9458614a83d4a27f169c1eb513b80b602ea893c2951ffd443e252922ea20f06c40f550e5852a2f3a6cdcd9b0631435e051832ea197028c2a350c980b602d2860c3b920e142fe1d2834aa1570dfc1a550a9a3c228a277fceff0169429e1d2901aa14b12ec84fc1411af14266224846ea0e30a341ea50678ab2159439a50658a3243aa82bc5590a6940f62b687389af335e42d84f979f2e2b62819c23f205715c431850258b2647c2810c49f0ac214d280dc2ab069537ce24c8df29fd30ee42cb874092bb0234045892a9283257487489409c5f10f47174fd78d562a527e0c5e90b853ee62ea91069f6f019c48c4faf82723e8a7d6ceb715913ea61dc83d89f2f175c5634f93849e03b27b0c1b522093d060a08fa29e1715941bb8f0a89a7134c35d4f198ed61a8a751c4a71d45366e1b58d9a9c5b0a247164f0b863e00dc29c4f058bb22b2a77ac4ab0ced3b9e115812d03ad3b2639f85ae9d4f04542c64ea3893219da74ac64507dd3a160a081ef847e07ba741c6450d4a19a273fc5950b6137461d08dd09c8f19144c5c3b91f5d213e4c5884e9c8308fc3154c4f989e06b271fc5db0ba538ee25c8f129c5f0e841a94e2d84f619e2712c5dd0bae29f2711c14123c1387e0a085ae9c3b) (ReplayFast.packedGroup 6 0x385a9d9c5931411383621c93829b7f0c8c2374dbd8df21b3a6dbc095012e10ba6daccb51b7a0c946da4db18dba19e269ccd391c0e33141948db099ab02649d94ccd846a10aa65cccb91c1a33541938dbe997332e41918329199932e665c83251b6d4f061b5831aa77f0dac1b886cea77b0dac18b532981aa4ca2674c04919d10c7613d831ca7770f1c1f253b985f60caa9dbc22d1e7d4ed617d9104a6d32b049b48acaa767126401c5067a0ce14ca9d8c11d02e94ebe1ba831ea75b284c4e953ab8d660c0a252c4a50a654ea63a7867ca6df1d4c3a8936e83e707cc0fa81ae865f0bec19753a7a06248e439b53a58c1e168c0e593a3a62e182293ed28724fa2ac29c2d38502a610e40e48137031208329c8c73927221cca9d0c497272d35066a081a4a73f0eec8d8539d82621d52509c9f705f6284a9cdc4f90a2630a29ccc6d30dfa0c5a0a8c15100714e5e1e483cb00714e3622184c127194e5602e901e8bbb277c4f585dd13c94e4e11981aca723157c2c3538f8aba161a23fc06d08fd4e360b39207a40e0fa41e48038a717059c1f553899c5a0c7a9c3c1c30296093c10453858c2a3afc01c81530b854e0e309877ea703084c108824f1e7d4dfe0ac83ea8f6b01bc3da412b825204ac3aa4f9384b23e4a6ebc6510db6375a69ec2771a794df62b98728a6f315c49bc537b815e083a6aec95b01da02bc6ae4df3888a194436d830f0d9e37cc0e6878708594de625985dd1d1d37ce18786510db61b4c36785651be614ca22ec45b08b94dde8ac820ca6eb0734304537393de0a5450853718c82186c4ad536f89524c229b6c49709d14dae3538ae8a6d3148c54e536787f243b28b9ce0922e6119487751738dfe382430d873708ca45ca9b2d35707c54d8e07c807ca69312ec9a4536188be121c3958788a6bf27cc14a8a14a6bb2b2c8128aa8a2cb0e1c8b2535b8872119c0e2842aa6b312d4492535588ca1c143c45349897229ba9a3c1b10be94c0632383eea57f17ac90e52878b2a4a1a95ac6a50dce4afa4f1c465260210a239fc6150b8512b639f9253095a278c57151df8c961ada52ec59b2569278e39f9253095a29744f18ad11fd22b1a8e9d2a114553fa62cb935493c712b439f9253141e278c30a859b039a4d6430483b723a529761e391de8e7f29747f4925313e2278c30a873f0ea62f3a99fd25314254ad60e6861f0c1e18240ad933e9fd3494c52e86470e7e4ad44ea89e70eca4d1c7f489e8a68f278c30a83b70ea6073430491d38c3e474c99f52b594ba278c30a86470e7e0edc3a992b4a67f18543974a5d93c6185439f83c70ea6494c52e8a0b039a182430f815b0e5d4b7e14a866aa4bb073421551df8872278c0b383ff07c946b69748f28979f0a541ed83d502721cf499f85c68e7f46b4929931f14ba2f3c0d8873e979f17bc92e91df052a279c2cb8bcea4bb1cec323925d1595477e2f78fff26911cfe929931f235a29744f18615087210bc17891df0c8e1cfc14a89d52666279a8efc9f125be28ba39fca5d0bde278c30a92530e7e3ffc4ea473f88721cfc8ef4a5da4a6297450951ada4a64c7c9ad91ad039a4d1a8d6c9e324a646b4959535b93c6494c5059359839a46b621c842b0eb6166c3c291aca6af0a7c1568038a6a71014876525f87ea11bc15d925e93c7278c92984ad157212b49298ad915c64d4c568859526ab3b3c5525353887207343078ac70bae452409c820d26a308dc315534b8dfe1ccc83f8730a68f4acc50552bfa3b61c8c191933aa4bb2f3c3238f2915a92f3e7ed934693c74c845e789e324a62b745628a0d1452164c3238fda979f4d2c990925326a24afc929932126964d443238bcf052a279c92e89d4979f494c9a58bcf1ffe287a9a8ca09269f35cc2c985ad269b12ec501534ba642494c4f28a07052a3ffc5115349944a4d1e7948a26944312ec25c8a6c940b4ce431149e3940a278c8938a20a5bf0a5496f4fdb87723f6a9a2c29512254ba60d8820ca593175c8124fc18c2a4b249748fc0a68715d431853418892462a99fc4ab0cd9477e14a91de9f83056c7e0533da3a608328d6d1ad2559442e3a9910aa677191c35b53398ad63c8299bc5630c454cd62eb8f10869b01dc1a651458d4e45128e6c615039a4732999c3b92663165c7ed532f88022332996d0b109d94cae2559272a65303a42c344ada64212b2993c56b0c454c963b58788a6470ff44665321878e4c7e1ff8932a63b0abc33d4ef59dea2e6298dd0292633017410853038aea1c9296ec74d1e5d4b6e29186b4a3470e1c39144ada4a612b2500c3b720e119c68d18eb2895b19c425693191402280c5038a0d142a15d46b98628940312b40e6843914024b5622f9302940319c4256931908720734500860f25ba4c6c96a92db14a229542ba85d70c514b6e21c84ad039a2804338931925ba183c98d92d5263a15d431485d713ce4b6c512531d93c24b6c50f52d594622b342eb85930b5a12ac96a531b93ca294c55f92db14454b762569319039a183c21c89eb14be2b7c1c392dd14514c66307843923dd4c5e2b18534a5b70ee41c392daa62b12cc789531189562e6296cc1b125b141068208144a27f44fc8e0530d8dba4a427eac6dd0cfd006608f8018895b12b43388915140627ec5038fd51415268620284d4896f17747e944ad8ce212b425b89a11506))) (q (ReplayFast.packedGroup 6 0x1d643ab875d141e05044e554ed84424ec2a75c0fd282153a60a089bca9cf1c045b954e58ee61ccaa71c9c702822ad2a6dc58329b553863ab875b1205537e3ac875b203953763ac87570eb62ae455f86a515753a6e1468f9892a3273435289d08e0304e43ab875b0eba282455781410e02270a1cec39d0e0a1cca380c75712a21d6456389550baa1dd43a287430eb6240c53f825d0d4e1aac3208e9b15922b3411790ef059a1c0434d54db84ce1902a21c04d2885536636d94d78cae1b3a9f9cded1a660fc4729533988be4ce4790843327e64c1aa6ac6570e0e1b3aa69c12712f942ae2258ebb08de0bc485554d1815e0d4aa67c75b088a42caa66c12b0071532e3008622a9931c1c32b876b0d35531e22f84829c0b1b9470254c58e0e1a62825c0212095530e07d8fbaa983016405d4d1b85561b8468d54bf855652f63708678a7e315ac9f84ccd845e33326efc36306be0d5c6ef54bb8ef21dec1074fbf9f7e3eeaa5cc75b0c1a1dfaa5bc5e70b914be608e821925f148ee2488529247612faa03c05b203d181e303842e9c9b1b84a034dbd8db60c3c21684290ea204cc4be86d29a8b195c6de4c919c9a351464846498652005c00487ef0f4e1e54054829b0c9212bc33454b58c2a171a37cc6f921a53aa604b837727f13a6e3bb8775041939360f38c909bff39343438de09bfb0d941634df58d0e51fa6b2c08f011a359234ec5570d39351e078807c9a0b15ac38a4ca586ee0c7a599c55b09d52c3e5878dfd1d321a247544b0f961e37d43418dfe961f1a1c3428e9a961b2c3c59981e716192c3e0f281e1161d324e64981e503c23292649cc9303ce351a651cc711a16078c6824c91994607846484d4583ca3512a59c985115a0a54463506f81e6079c497906f049952c601884c8a95f00f405254ad824205d2a54c6510db252a2a55c121037952a69df8ffaa94f10fc10754a5a35e0c5aa51c5630c0a48d2a50c5632469527e8d78f149f7f3efc1c6549d822e1622a4dc23320e95266249855309b9525e06a80e90b11525630885e7034e170ca49c233245152462ac92f6a91f08dca46c6112919521e00f9486a91b179c320548b811e023464747fb84e60c8c3fd40e186be0382a44cc6918c640546335487806a13223e5cc6d18ba317c63287cb18cd5216047835706463d12a41c357072552060bf8d0c903b20743d7505582024152a3fd0e709ba51f600880171e9541e627b9078a8f7126498b5279a4f21bc2a1dc6dd22252f0e36c943a81c32f0c07050f9887a43e22cccf770f2216649d8547982c20faa934c0fb24d201f2a3bc6ff0d31400e0319003057151d612d843f26a551ce2a6857aa8e3018c15c546f8dae444aa36d397007205341f2546b855e193c1f194698ef619e2a33c74f0c12129c98b54658ac614caa31c2f120a15186219842d090e088c9fc4fa1875e3e82a2fceb905cd51761498f98a8b710f41d484869b6b0bc41938db4a8b31a243428e6299830d64660545786260c1c256545584460752055c4930aa601bc048821d0f761ecc4188f870f4e149c7d381b501553fce0818ff29e8701a47a153d7807e047c0f080f9037a4f5c03e54538a7624a2a28c54f0b9e4912a27c7c91ea605227fcc11100e208d47fc544d812e0dcc076544b8aa6124c26d5449823e085c0de509d8a1614fc84e428986360c5c14486cca88f04b44be5169807e45a2a22c4770efd510e24784f10b5612f2a20c111287f18dc9c7543d8216156405a80230a6550ee32886cea8731bec39954378aea18b2a1ac6fb0d9d3bde36f8ef6a86703ec03e5431889a11baa17c65710f143d63a681cd087243d2a16c28d05d13dfe2ab82711efd50ae28c86cc927f185449f54298d9214d2a13d2c309593e4607c82431f2201f2a12c4f51d21508e30a8f16a84310140d6541f8df622c2a0ec6df07521ccaa0dc0b506a5442621b9108a83317ec3664c018dc2300433e541790f20c3c95348798db621e26e8c43d1ba1116610f84589b7b1b5c6de537f88864dfa9b3c43b26cd4dd630793749e171b2478554158dc237c24b8c23512e1135e21b84d6815303d40544ca981e632a294ec6e125394eee21a93baa263183489842c180da0b0228dc0910a353dc60358f709e8f0bf47a34f7f8d123dfc0c9541384324ec2a08c507008601f25dbc08d176d503e02a8f2ca81b383425652cba59611ca1cbc3a7072e03b2a05c45f090e0e9c96a54098cb21392a03c2ab252144f6220913ca80b1dac3898788a807165c90f5401a802102c5175401a29a28ba9ffc6dd269638229fec4410efd4fee03084c6a7f304547cd53f78f120ddc4f1842d0266075a135c26b27dd4fd62f38bcc92cf1c0c4b353f389064fc61b89196a7df118c23080eca60f10cc98353ed86a60d441cb831ea7d701740308208a7d31b3c36186a2a7cf025404c8608a52f0d0494b53e5889611ba9f1c39d0e021cda9f0c74b0e9a04da9efc653098219da9eec19f04251eb607a87aca7b719fc33c8653098d361e36e84c31b0d4f660d0819f05d54f5e3e9879aa7ab08248ac81a4a7a71a4c3aa53d1887e098c86753cf833606641765385a6124e129c6c4c327194f362cd859f1e7d4f2e30a815b25fd4e1630a8ebf270a00e29e4c2231e7d4f1e1a8835307320c7a9e2c15b04ba179c10487d90b854f0e6e48ce1064e) (q (ReplayFast.packedGroup 6 0x225c46c88ed064e22244458bff111d23b65f9868717d92366609868717f1228e5e2809711da236447e898911460bec2258c10973f14ac06880dd10b600944c783b50dba027c04b8095173e41ec218874d0ea2469a5cfd2530a5600944c78bf7173a0b74224809f11c2265c46389010ec60ee492f4b9d8a56009404f80dd005e0b3c466899717fa1a1c614498f804a25e65e5890a90b714ac37080252a32037c06e80db0126025c04a8dd1297e0e943a887490e2a3bf42348788813f024c04b8095013e1b846e894bf05c61d443a48efd12f1027e16f82e306fe0374068809f076a1b7433c87510e92216c4bccf2f01ba036c234802f059e238448088f3132e112c6ff485b812e02542188449119a11bc480409f97963132012c52b004a027c4bc885b131e2fdc92980dd005e0b3c47088c7115a43040498097012a0b9c48e81a3032e067465c820909fa22145cdcd491945263e04980970dc22f524bcc52b004a027c42d8bf701ba00bc16782e9051a494c5fd88e0912f2ea43438b9c90b7037406d809308d2346c5e242fd877241c4174409f804a14ac04f8c0317c62f1442d8bc508be240444788cd05a60bf242dc64f012e025416a82db0cf21dec21792dd08be240204fc52b0c9e0094224876b0d321a7c37f8be3013e0b6c46689a5231622b204fc52b004a037406d846b0c9e1dac34c86ff0d3e2f8c2348bf70892025c04a809f119a25e4169877b085e0edc17e889711121d9492f42fd8126025c055cb9f01562e6c1918ba081570c941938bf0813f024c04b88e1118e26944568387181a2e841938ffe804b14aca8c80990126022404b809517560094929885b11c2267c480907b131e46e44798bdb08962f646088ba5187230745e482fd05f60bfc07a85530926087409080ab019e3d7c29187d7013e06f24c7d5190126025c04a842d182a263c3bd88ad25220b4c6078ba3064a306a83dc52b1202238406e8097005e02544cb82cf17fe23cc5fb8431085a231c3a8877b1a73430433c4bff97b6112c3438bfe983f1b743994bdb812e0254609952b17b525e632787690d3e4bbc948402592f20092605c093012e34e2603c2e10cf12eae0498097184a0274370843d069d0096a8c899f11c203740128031003a025c0178095121624045f188ad17560b3c16a9291261a1dec4d28a57070e23cc22582fb1c0d2eae48588e11756265c601c64f0ed61a7a5d5c901012e02546018bab089623cc218842d180b1d44a344c03851a0abc5fdcfff118d2f8e049809723c9242e2028c4c8a57242c2954bab8126025c6ff82e117552f5621b834e9797117c1d0809c978b037406d8bc4921725e44c280dd01b6024c04b80951216265c48e86ab134a38243b586ff0d321a843a882d905aa1ccc1a4877b085e2f1604e846897570d2469c88ac931f1a8404b809508622f2c9444979a43a068c466494d98c6199c637490b8d4e2472295cbab183e037401782cf0132025c295890b17f2300c83d8c0b0aa6124c34183630dee25e44c4884b212a3e044c786ab09b914ae295890b8d0e242a295c52b1217494c4cb452b805a036c06e802f059e14ac0bd8bc48a57037401782cf0132300c249855301262e7404a8bd5012e2fe403780df01b60224090821d0f0e2ffc1b0840f1216173c603894d0c4617bc0e087db0fae20c4067852b01ea03dc3588bfb218a30124a6c6370c7230145f180f703c634fa485c90b0d4e253283dcbf90d66302a6dac1e30489313661290f90139309604b809517dd305604b8095086e10b25f7c43308592eae6228bab119a267c04c8097181e30ac5f786b318652fbe5d588cd17de26125fbc097012a10d488d4bab881631144c2899f17562fbe37f89a517671aac48e4bab8126025c35082d305ae0d244568bab17661acc5cfcb9f17de0ca46064bb3976630941948bf6975702640498097175636d460a4c458ed6195ca624c1f8132025c6228c132a42494c60f87790efa41eca94899f0d661e1c6264c1f812a2f6c04b8c1316020374068876b2a4e1e1c37f8c372a522694207877b11e6486c4bb8901076a22b41c38c1eaa57103c61b5529812a2f6c04b8c13004a00c400e8c3714ae103c4795527812e304c04c8c45189a1a643598657133d5486a90925301262ea404c8c45130a1a944d29093133e548c61e95258a7e24daa91c031003a24dc266852323aa2582a90c997081630a2a8fc77b1af9547601b803507a1546e153937eaa33025c04c906a9c3b1b842618e1caa2f0c3c21b84d72a2b0d44a89c1090169544622082a706950efe1df813b07ad54265849509171d4d369a68a06a33713ec283919aaa1f478c04e550d84d217b2a85c7730e71466e8cd8b88aa1313ec5c455078c0a3b8aa82c0fd01f62d8aa81c73d07a953f60408feb9fd6512aa79c5590b11539e081838ca3372e0c03194de8e031c04a79808529ce537c3ad8759099612645b982e3033a0b6c0c58b89171a2d9c59e8b55166202442a983592335539ea79870129fa539c171819d05b60b840c58b8316ce2cf45aa8b49166213c41ac827128262e243e78f51058a53fe340906ca9e753cca7c870129fe54062858b82a9ff53e4a7ec7010eae1d6c5c185ab14f553ee1ac82c4a9f31d6c3ac84c4a9ef13fca7ac4c516f953ce3808b08a9e3207c40a50dd81ee512c29e90dca9df) (ReplayFast.packedGroup 6 0xaec3028c5f042e08746308c5d021a061c17641b98006003c0dc407f8d0208a42b380770d2a319463c8359004a1c4c86c80ed18ea04345ca851300fe1f2c639407f8122153403f47cb98f204345ca869518ca1a041148b0b0f0e31b468d8c5d0f960fc46378dfd1eb243526b4cf631fc935262a68d2d9dda31ca693c08317291f2e24b8695262e48b435886c90f0e1f2a68dc17b245204bc3454d199eb63172668ccd118d51ab638e835d0d06153c356884b0de91ab638e868309f22114356484198d20d7408184fb0d3a31944208d0185a631aa420cc6918f21a0c27d871d0206318c020807d0f4221043564ce798d633960c5818f172a13fc63b4ce38f0e31ea668ccc5030e3182662c21722b2317a65fc19318e132d60c58c6a99671a24247855709c1328e22280af042532462e1893f2269320e07689670aba1cd263fc3b10e7204441774c4d989a310427d8e8e989b13bc27a8c5298730f048d84c298dbe0e94a884c1d9922340260dc7eb05dd305607c824297b310dc5ec4c1398260c9c1918c82982731fc1928d269823294c4dc814113f1303e6078d190a7e31d2607c5410a7631ca606c0fd20722e2a605c037050a36c42664c03891e456a5ffc54f0c4e13dc2bf4bfb97262e243448b5490a703c44294bf18eb21d6c5f84bf98a762e2c3598835105a14a25f9c06102d52fc624c84cc971714eca39488b91160d425abc0fd0a2240e42bf4b5196a21a143438b8a96a32d5c3418b5097db3e942bd4be3aa1213e42898b0097b70d8c8b84bd99dfa08b42144bd5845e17f40ec4bcb82164e3a5e4c4b522a52ed609981d49767199c53a4baba6ae0f9a5d4c1210f521e943d58f770fa21f8c7b28fc703752e9e27d84ef18852e962828e9c974744842624ba18bf652825cfc64b23ad222632786ff0ed6222434c4b9da61a0b3c174498f875e0bba4bcc16712f1262621992d492f3110c30a92fe9217056497f432f81460cba480c74f0e9651da47ec17b034d23be0bd81a491db026404b8095085a10c43be87530c11236617d80990126025c04a80a31992323c29181b511dd22a604980950c2a529a451c6e11ba1225e04980972101222e00e802f1115223e0498097202d222e1d282b89113418c5d342f58e9e1b4a012c2f50049216e7fe895485ff1b7c17bc3a50e650bd606f803109c9009617a82f3004a4cbc48042f397ee47f2012c2f505ee4cbc1ff88e101ba036c17a8bf708d611a4179802f059e46e4012807901320bac1768f67051a0abc153837f130a22b432283312a4a19b217bc2f505e64cbc4cb42f385ea4cbc34082f517ee0094049809711e6238417986a1244e0bdc04e88ad178a2404225841b133e0bec17f8cc48837026404b923685ff00f40788099012e386c86d8e1885ef024c04b82a7227a0b5c1a442f3804a0bd44708bf711e61a041e980dd01b6026404980970dca0bcc1908dc308820a9c454890108d20d241a8898508960e9436d89a5133e1aac20d82f705fe4cea20dc9850132024c6728cb32a46199c67142f781e200f46a3879b0f2a0a646e590db1b990bce8dc88e111e601a406e80d10132024c04b8095013a22b45e2890108961bfc4d283b5070e35a47038e3719a238e469682f705e6154c24980f1007a106a17ec64b0dce0bec35b42f9851a0d2217ac2f9004a494c42d890105ea269446388e10126025c17e888908de0e1c45690c1069122264d28097012a112460a8431115a1d343c486e525a2144c48e42fd92020374068837f076a426460a42f9a4a6216c48082f5134a238406e80db11e611a422582fd1e6a112c463809511120be46b448898126025c1c388d911590bf6012925310b6240447088f30896037406d846905ea269446380df01a2024c44282fd11120e1c38f88ad127a339c22291bd0b15222604980971c0e3ffc66891dd12790bf6480844b1e690bd692988c710b6240417e82f511e623841d288ad1d760bec4cf9519224e261217cc8c7036a25848ea8e23128d0bd6012925305fa0e94456885b12020264049809711161df421c8885111e42544cf88890c3224dc4b080a30a46336c6648cef05ae0b7417a82f9197e32d402090ac911f0e9445680dd0132024c04b802f012a112421887531c1242549f38997059e267c4b089370146148c6778687197d0bf60129253118e238403c80dd005e223c2248e09059e0bf2447d253111e216c3bd88a3086e1ccc4708787112d228e46388e11202037406d8093012e23cc23488a311b33a6c1a448a38896225e46388971159223e929885b1202238446380dd01b6223c456888b11e611a42258897a182302a447c093012e4722445c02524a6025c04c885b012a10b484a899f0892240404988ad111246f430c8885126e2584051852319de140448e488992ea12b4793888490b7009403c80dd012e00bc04a890b080a222442d847d05da0b3c44591e31a8a4b5404e488b880a242c929885b08fa222c22f809c911726945f18bb31309216e42d8889887a10cc04e485b92f2122a295c405121610fc12d8bcb0915027e2808bb4804b14ac012809f0c9e52fc42d888901ba03441da930d05a2300a444c45f1849216e327885b297e027242dc64f01ba036c23494bf01ba034470483b4813f0094295951901ba024c04b802f059e027c42d898f173e2f145ce82dd1146))))) (q (q (q (ReplayFast.packedGroup 6 0xd94636836719c538e62b58c7a9c6f061c6304e078aa2155c2aa8c7518e231cc04c8f7c996b1a0434a885518e129b61688c6293bb53fc1ac8271058a1fbc3f389dc94d7024469649dd8ad23bb483184e518e631bc246945318f1092e1258c751c7254b46328c7104e2064c3fb883d210231845ff871918f116363fb8f6310521e6426e80090101128e1b193aa8497092ca208c76849704442ae84a318e24204630807119fa31e401284fd01da40e463480ff13ba381c1bd837718da3194633821b08da1a1c45d87f30fe21f8c403824b2906189438b858c93bb31e46388c7b0d0631a4038811119fa0094076835514d6513416a82cd18ce0d24631832313b929ae63c8c7118f61a0c2ab908118c231a407f8c651b9651fc17382191253062c62e44a398f2418424f8c73092e31bc24684a318ea303c2a68e3718ea1414a96908118c231dc3138a6b0af220dc40c892918c60b7c634871f14da54c432044a38946253665a8c5c8947418424b8c6f288231dc28484a3210205b40d482e10816253433d8a8ca0033d445ee4cfd99fa31d4800854d18e645aca88ceed18e14006a9c95412a7a54446328cfd18ea54b4aa2821506ca4002aa2d16b18e203a40488c73093e1392aa1c83d0af154b607e81012a595506340916b18e203a4275553f80fa002426e516ba2d654f61198c5caa5313bc83b516b99fa31d42a7951118ca08541148c61020208d41178c6d18be45ac1b283f1011a3dc267ed52918d233f481c8b94aa53525c38b951118ca33f45ca8c791b96318c138908118c254a44038c8d2a7154d66398681225954a6a888c6506b203a43f882c50d021a1ca91c4eb18e133f663c951118ca54d407c8c61044a088c1138c5d18be31b41f8952319fa1f3c77980071ea21e7ca9486811bf954ee396858caa7308d46365537a35e0c7aa9ad51118ca0854119823518ba54ce7bd8c6ca1170c7c29c840d211554c63bc8738aa5f03fc07d952d98c242045ca551198d60b6ca888c78a4970d74925552ba09e31c2a94cfe7010203f4286850118ea31bc76a8c70aa470894111952318b9544611a82292a223182a93c6110b8d5496a628c68aa235314a8855239eca317aa88d51118f6039ca90cc691f7f2e54636846d06b603e46808c6300823efc190832318ce0a047618eb9063231c434086c921b631caa88cb9501f231b4a628c690e3632344038d010f3a3eec63154c585ae31aa925c71b072537367a584759092001c23a46ef80ee0094076916f06f20dbc6338c6518d2023c13b8dcd01f61bbc925546981fa3d0a918c69524710d7e1aa8075004a48c43408eb9059e1fac633803318c60d5c634926518ba0d7c83e5265846205ea918c0c121b6010497751c98b9e05cc63b821903423182802c113200940b62a684910a513f1e16c8fc718d13e3e16d8c6a9e031434276849718dd373601286870d0a31c48168c7a8593103c0e0400d844201ac1f8800d1f0a3e3c3f8801305910036006800f24c9331638e810306aa0de41ba8c6518ce373463188bb1e023d9a3e6c35506da0dbc6328c6d04ee0fc416487cd24612036047869518e201bc63c80ef01b2035406b80d1198a2e54088810d246e31d46308c690a9e1c7c1ab832310060e3c406883d23922ffc63b4cc584e60a3434a8c7118f21a0407780d90082140403e90db0f321e6c6398f95198a1e54634832322ba0a6c35892f71299331608b8c75198a153c2a88c710d2a31ea662c11318c203bc0478cc506c251a2a3bc62504954e760bd812f273933160348f6d1092331462e435f822e31d4a3b80ef021e2e5408b8c75022631841af8c6501ae544463894c5059d54460898c61021e2e5410c808f00d2045c63a80ef09f642dc3cc879d10924794a34c36328d1531601b80d909d951de2a6854f28e731cc8968c7086bf023c10c835f1eda3dec2a8946999c631b2813c35706463efc8138fa6a7cf140463c52ef98d60b4c63152d59b96318a944c015002e05d43e682c4a4bf20944138ef31ea205d400982c4a46f01c408780eca3fb086c1ad8848a3cb023c1b08f84830f061c635407f8186032c2a7854d0aa231c46398c7b013244b49f8807f18d1477624f8ed0a2bf126c8af51c98432063462e51a78872433a8b8c18d18ed446e3438c78a18b010486d50ad80260b0a840c19d18d541ee634903985c631aa7f2c1030e3e15fa7e3c6ad18f13e9627d84f7172a067c63b4be986ee15943648be90a6a14dc01b85ff063e4b0c18c4f6786460e3a5d8c08f17613d6e633915718bd373670d8dcc9eb31a242ab8f810fe2137479ac017032538e663b8e37834631aa70dc10306ce13ec34e4e19a92231ba703c0710222370e83e8813804a31e2377c68511761fdc40986ef0d621acc6398dc31e111bbe38d868506b21bba6ffc71b0d0a0d646e8808f011a003c6338c5f1e060b14212837506421fdc18d88130d621bc26e8c35900da3d2c3dc9281100609bc13b884318c60c8463386f10672455478a86b108424ab26e1c21501961f2c2b68dd12312318410b8dc29ba3158403b871b0d0a0d648b78c6711761fdc40986f10d6240826e6cb951b970b8463547cb8e361a14065821506b231d43568c7100ee158424f8ed91b9631b43e5916f18ce22ec3fb88130de21ac429a4dcb843e370e3028c5e9a37210c41d47cb86fe) (q (ReplayFast.packedGroup 6 0x31d48c48117022254846304d3d82621bbc0d88ce706f645ac340813118ba087404686ef18e2203463582db1f862e52673d3e1244e1a643a78136997f1c6c37a4697826604d434b481186de0dd46348c672a5e2ec23ffcf8f18c91fd61f893aa8f9704c462e8027005a33f483f811718da3f841f88c648f27010c606922d18e51bbe2b3907287270e4c63d468d8a2631e21f9d4c518c90c163ea87f104ee0b261f882c2826300d43778c7b0262492416486ef18f60dec632837718ce09dc406830522360b12182c2c90dde31ec1bd8c6500da04b462f837d18da0ddc633840f04ee0dc4634952f0d1a03ac046880d023600d43f787f11f0e1f4c7c283050382154c358879282630b243778c7b06f631941bb8c6704ee0dc4634952f06fa31b4075812d18be04c4097880d16161a043458c7107e61fd416246ef85921bbc634836b06da319c63287cb0fde1ffc34088ba8fff1f2c3f782c90dde31a41b68c6506d6319c13b8cbf059203ac01a84ec8f9704b462f82c90dde31a41b78c6d06d6319c207836d18ca09dc34680eb101a046c01a8f870fa60c140e086b10d661e4e2f7853918e51bbe3c98c710dde319416480eb006a0b3427647938dde31943c98b9500d204b462f82c906f231b4a97868d011a20342ab87b910161f2c2368e368f9754bc9258c788f2704b462f82c90dde31941bc8c6d06e6319c2078c6d21023184236952f0ff60b5463146f7aa5e1a2494092d48ddf00d437785510aae31d47688c708ddf54bc346806d025a317c046880d1f0a0b24075803509ca31c46738f588d1b0b2407580d7025a317c4068027005a02fc0658217043e3184636907d21020de463d8b9518ca17c463893e70d3917c667e83938dde31e2164c027005a33f43468c65072603b42f88c7b0ffe31cc37b8c61022a401463482c90f9631e2164c02d004e33f41c980ed0dee31848c485f118f64014634871d0aa203bc1648c6d0d1a31940968c5f011a1e4c6e846f78ffe31cc2f88c7b0d1a1bdc86294c91e111bde0968c5f042e1e4c3ff8c730be231ec016802719fa0e4c07680ef0d1a3194036808d101a046c01a8033019e1ee43eb884317621bdc63386b121151e4e3c98c710ffe54d23c9c5f118f600b40138cfd072603b4077868d18ca04b462f880d0d12155c3c947ff8be231ec016802719fa0e4c07680ef0d1a31940968c5f101a15543ff8c710d121e4e4088c61042e1e4a408c0ef21024624404cfa50d3a2e523ffc39320e51e4e673947e8be30b249d544598ace31c21c9d45307250fb62b18c72872733442a5868d18ca01b40968c5f011a20343dc8f851ea23e042b58c7b072615842ac8c7118ea1a2479a854b09ba215427b917117290e4e0968c5f011a20342a5868d18ca01b42b58c7b1f0a3e04639856718e21a242498ce709b90b263ff856b07261f5c3ff916b025a317c224868d18ca04c4097803316160b24340868b18e20fcc1f68c6687e7087c406811b006a09dc2078bb1117607042a987ef0bde31cc7c385390d620c121f6c7070f250b261c987d70ffe45ac0968c5f043e11243468c65026204bc08d8035006620241f68c732a621e4c7758c670bde0b221f6c0350ffe45ac0968c5f043e1a34632812f026220241c988110fae112408d8033161634f43c98c670f02103c22c875503820fcc1f686430be134f60368b0b0d621e043aa86c71a7954c603686b10d9234f669e8c66a49348e46384809961648e463888090aa631ca404d5310df64c5a1c9c7ff22d604b462f821f0d1a3194036808d026204bc4068b0b019e0e4c2a7854d18e231cc345912c872700d409781310ffe04b462f821f011a20343468c6500da45ac067802d004e33f42a580ed10121fcc2248033161631d48c48ffb18c231a423683930e2e4924638855318e654c434088bb18ce1b243c955318e2a53fe36294738f021d52924cb0b0d1648e28b5c027005a33f4077952d01da157c63a47ff804e00b467e87ff19cb03bca96916b01d91ffe63d87ff218a00d42748c7118d61a34632868900da04b462f808d101a087c7c2879d1f02062c672953f172943162ab855528e51ffe3b5868118f604b462f821f08921a34632806d026204bc406803316161d5432b879318ce09dc20787ff060a1acc6398bb11e1300d42a585348fff0234406811b0ffe3e1c3eb87b30382155c2aa85ef18e23c246394793863e492418c468d826204bc0198b0b059e1a3463886978d1e1a5c3aa468d961604c40978033059e1a3463d84d10f263e3c5ca94530ac615746398c75218a2102a29d52d22d7157463a4793961604c40978033059e1a3463d8027005a33f40768793172a3f1c0888c748f2700b40138cfd01da03bc5858131025e00cc167868d18f6155c340812d18be0234406916b27ce1e4a8b5c02d004e33f4076821718c246248cb8840901b0d54406945318f600cc8b58707059d520e63a8111172a140404150c598e20b3c1688681256e318c5ca90c518f1514ea29916a901b45ac4068c7b28a70d74a92480da2d60d5401982cf0e2245ac1aa8027005a00cc67e80ed28a60c7c633835718d2520c40692eea9070ec438a5453805a0d54013916b006a007c0198b0b2612514c9e9c2cf0d1b1a349e95453806a00b4013801f261245ac09a87872492163c21853ab8f0e31b28b5cc652073) (ReplayFast.packedGroup 6 0x319c34288bb02ee31c4280858c82ef2e5407c8c61030e3174a978c6906da31941b78c6d07e20dc463d868506d6319c45d8f630f321fcc779952d18ea02fc0b980050102143482c8c6e82e314048ad413199fa01d4a268c670f32211c01280ed1fc20dec6348c7b0e3615545ed4027972a009c9d580c3019601d4072cf7b18c9009e4098cfd004e00b61b88ffa804f31845ca8c69005a31943c38b95004e3efc63c402d90ae4eaa013c37b06fa319442b8c6c801b2c2c01a86ef18e2039462f8133026a00342a585570aa631ec639860529fe14e2006c0e518be04c462e880d0236009c0168cfd02e200340bb8c7b060a15ac07681c118ea46248048c61114231a20e0c00d19ca05c42708c650dde31c40988c5d101a0704630821908e907063778c7109c231947d2802d004e05dc63d93f118d242045ca911b198105de006802701ca317c0bb8c69201231d43778c7109c231943448ce502e204c462e880d038208646309081101105de3778c7109c23194344800d19ca05c40988c5d101a009c01681c10432318484090d9172a386c63a400d82e2138463286ef18e204c462e880d058e05dc3658c7b0d120034636836f06ea31a46338cc5117631d43fb8829234a32cc6398ed318dd05de075817109c231943778c710262317408d80bf2a5a54bc63a8c690f960dc41b5817718f6319c3e7868920011b2e0b884e118ca04c462e880d02360df41bb8c6d18ce08841f88fec858f05c42708c6501ca317c0988c5d101a046c3028c7301220b1c3658c7b06fa31b41108fdc8d970b1c0728c5f0c0a31cc2f7817109c231943778c71026231744068689001a3f3463686b306ea319a163c0eb02e204c462e811b017e54b4a978c7518d21f2c1b8836b02ee31ec63387c9105a1fd20b8c4e118ca1bbc638813118ba33f42e78c7702e254b4a978ce518ea31a407586370f960dc41b5862318f6319c3448bdd25161fd20b8c6ef18e204c462e85cf18ee138463280e518be046c013802d058e0864110817118c231b484086390f0e2e543e68c7b18e61a2424986cb21b231d442a88251de6472463546cb8c72035c0758ee308c2072c6bf42c789c231943778c71058e31b4365836f06ea0df46348c6718f6023c13b89088d971bdc18286cb18f51bde2708c65058e31b43778c712236138463280e518be04c462e806b101a00cc5d88f4b18ce09c4212915522ae318c199832108d63d1463442c78dde31c40988c5d09c231941f882c70dee31ec182911b101a13847b98c648def138463286ef18e220343448f730d971bbc63884e118ca1a2437280e518be00d40478091082a319c63985630c0a14e43658f18858f138463280e518be1bbc638803501d60b1c047809118ce31cc1bb86050a7231ec36586891e321052163c4e118ca04c462e806b101a3e143f882c718f60ddc7f18c66858f1bbc638880d0d120b1a270c6f706e6319c1bd8c7b011e20341b68c692a5e04c462e806b06f231b411087bb10621fd442487dd01d633f42708c6108da0884a3b86228feb039462f86ef18e217bc3028bd718e5138637b837318ce023c406836d18d254bc0988c5d00d60de463682210f7620c41bd8c7b01d6039462f86ef18e213842e78c770c721f347718c730bde2f5a270c6f706da31a4a97813118ba0de4636822106e6319c04784e08def039462f8135026600cc58588110dee1fd45ca86ef18e253144204811a7a631ea3fac6ef1f8e31c23e6c5632a0d1ed62b186050a651bde67280e518be1bbc638813118ba01ac4068027005a33f463a90d90aba3184076821902222e5437b85cf18ee18dc311860518e602444248799290631e237bc0e518be1bbc638813118ba203408d88230f6a024427a8c7318de181476944e1901a046c411430581ca317c01a8033011e0244633830518e511d688d81c0860b1594364831f03a614e20e0d0e728fa1382072c1c101ca31ec6738c650262317410e808d0dde31c4406811b004e00b467e837122d60c14076811718ea153c3fa8f70860b039471c41c1826231746738c6503820fc418241c198d20704182cc6d01ca338a0e0c1c12a5e339c6328dd10dde31c40988c5d004e00b467e854b0a9e03b463a811123122e5442b8c60838354bc0728c7b19ce31940988c5d043a1bbc638880d023600d4075837d06ee31b463383f1081e0c146e881c10aa617bc639870f0a7103966738c650262317410e86ef18e22034344855708ea0394634952f1a7a0fc44088c6c81cb11d407586ef18e2339c63286890262317410e811b19fa0dac1b78c6718da1f3420783f10b9e266469e8c770fde54b43e98c7501ca070223acce50dde31c42ab8ce718ca04c462e821d011a01ac40687b91ea23d6463486f7032611d45ca4f59826231746738c6518d61bbc6388557043a2034046806b0f723d4434482dd2486318a69ec6ef18e2155c0988c5d043a20340468ce718ca1a247b94ce5804e00b467e8ce499cf00cc6738d3d2a5e31a4784c36d059d34f66738f090262317410e808d0dde31c44068d3d18f631ac16d8c79172a1a0c7e14f358c6e188a69ecce7006634f2784c6ef18e200cc2ab8c7b1a7b0dec1674ce7836204c43778ce70f0e34f463c4dd182623174046821d023620347b84d3d83621bbc6388131004e00b467e8ce706f634f42a5854f01da))) (q (ReplayFast.packedGroup 6 0x317400b80ef04962e54636822101ca549400b80ef04962e541a68c5d18da0884072834d18ba31b4110824b172a01a400b80ef002221243cc807b18de037401d804102ef318c13c801701ae034c068824b172a003416786810072335424b8c7318e23f2c63c40dd869a3174636822104962e54034801701de00447b5407b84962e54021807a802331b41a68c5d0006003c0088c6300f61e647b182c91a02319203dc01701de092c7f38b9480230dfc125828d05d2005c636807b18c246240478c671d721a041258b950022005c0778fbb0f32207c4238cb518f632fc63c407b84962e540468c5f00060d3462e8221002e03bc0068cfd08da01ec7dd81df0f320754407840d08ad01d631c87cc802f05dc638856702ee31c41258b95002e0d3462e822118da0dcc67e821d18be025403b907d0725005e06e8c7506e605dc638801700ea31941ac824b172a54bc1638c6f0086141c7a181b9012254d2163c17718e2125c0bb8c7109ca05dc638856118e602442748681071903761b9817718e201dc00b807518ca0d641258b952a5e01a467e855b058e31e401280ed06ee319c04780dd1f0a2ec43ce868121aa3b5463740dd858e05dc63880770ab633f463c802501da0df406e8c6c87db0864630438d86e6005c03a8c6506b2092c5ca952f00d23732163c07519fa005c63d838d18da31941ac824b172a54bc006817b058d0e360bb8c710ab60dcc12585f117290dce0bb8c7106e631ec2aa8d2c86e7005c03a8c6506b254bc1258b95069a0b1c636817718e201dc6e1434d801a33f40bd4177801a33f41a680cb02f605da1a6c24b172a005ca97807518ca0d6488d87c918f105de0bb8c75002e01d4632835904962e54a978c5d18d60d34340837318f631e428087c9004e0e349d583f11bfa1fcc7b18ef30f3221440029432871b173c0d08c7686e70d34340824b172a005c03a8c6502ee31d41ac952f19fa1a742ab84ff00ce2ec463b8c670c6e157476f916f1c110d3600b807518ca0d641258b952a5e01a41a68c7b0d12155c20a8dcc869b31740bb8c75002e01d4632835904962e54a978cfd18f21a1c2808cc11f9631cc013834d18ce35a445d434d9d521b24015931682ef005c03a8c6506b2092c5ca952f09f6153c88d878c826317f40eb40dd8442334462e4075802e0dfc1258b9502ee0dec63d80dd18ea01d44208c7080eb05dc1bd8c7b002e037463a837918da0dcc63383552a5e092c5ca8c790a2604c41668c63225a01d2098c08f00d20104191827300fa1e643d08f95101645747d380c1071a113c374884881bb05dc1b98c6706f631ec00b952f04962e5463c871b1a02318c7c680c10d621acc4038c730f3a524486a8c6e80eb09e400b824b172a05dc1b98c6706f631ec07580dd00ea003463986b30262435463780630072125c24e8c710daa140434182cd151d05de0bb8c7500ea33f42ae881301d905de03a801706fe33f463c802501da05dc23a8c710d5a38e20bbcc7908b21a041258b950a26005ca9786ad18f6159436540c386420e3a060c3571ecd005e6348c7907e6005c0128cfd0d0a1a1c63d8c7106e20d3200bc24b172a030c039807500ee31740608c6518e214040bb88d707e231b463582dd18c6010403e8799002e338a0bbc0c302ee01dc03a87870d4105de1258b9500ea319403980c118da0d9416340c38dee31ec012824b172a33f434683ed18ca1a8406187b101da319c0bb88bb1ec61e64041824b172a14343e5d06318dd0fb637b8c7b004a092c5ca8cfd1fc2159c638850107da31d42ac8c73092605c441487a305a2318c020808087db54b41f68a6c8d1b1a341f943ed84962e5402090db07d91a3637b8c7b004a092c5ca8cfd06ce030c3d880ed18ce05dc45d8f630f321a3463885570f911a361258b951e021a32061c36704962e542a580c308b21f26280878c8187092c5ca80c301811bde012824b172a33f4016837118ea03b4a9685130ad2159463886cb98e63f4441487a30d1b092c693458d86ba3e12125d07b1b9631e43468c7b004a01c42c68c75022233f4125855b01da318c3ff8c790e360d54a97908118c21a1413882c51e061fc4191880718ce32341ba8c6c8d1b31e401280710b1a31d40888cfd0496156c076952f06fe4204630837b06ee0df46328c6718da11b46e58c6305ce52243fd8f4707e224a2125c58d18ea044463c8025210231840388cfd18e21a341258c7b0abe03b41bd837706fa31946338c6d11761fc44038c1725a9092e6e58c631f1e092a346c11118f200940388cfd0d0e1a0c6328c7b06f63e6a2c6c7ff129a0d64a978c792102318410c858d18e2153c27c8df48b1b4204630821906b201b463c871f2a5e29ac6a487b9101632346368c6b1bfe0b8463d89dd18c514e62b28371246d13862a784ef206911d6634871f2a5e15a42b08c7b18e60b3c13c828118c6460c633436d8e3e31e2182d0630d1a31bc896804318e631e4a628c690e3e303200bcf63103e064c00b915a858f31741108d188383194433e4187a33a317a061c0f91c6d0306012952f18d254b463a8cfd00f205dc7be8c7101f2318462e80c10b9e31dc0d08c6a81833174012952f18d254b463a8cfd00f205dc7be8c710a02030c05f80c11ff601d463286872512497c26e4177972a54bc63480c306e20db41b58c7b18ca) (q (ReplayFast.packedGroup 6 0x324023800906420a6a061ce3305ca040c38e80c320b930be24980c891231a2437282bb09a22242425c05d09321322023c68924861fdc41487f106ce155c2708e592366337c73a80f7008e13e4a3f40c99efe13e473a4047909631e4737811701921c5c02384dd092653cc7344047842a009403385010d5630bc16c82df1bd6371c138804724861fbc3ca829b064e38541b58ffa8193032437a4c79817e032442588370e3213e468e857b09ba1ac429e848d262e39a20fcc22d22dd04c6117812703f204c2626c3770d92440a601c4f318050e361c68c4d09fe13dc2788c3e871b0e3463c850b0a06311a63cce870a2230f21c6c38d1d1131de4078e0898eb16545cc914f0be531ce1c186ed0e4531c6307942698df17a43b64c6d8dbe533a635c7530c062302634c4332815319e21f83ad04be122a632d22920ea170a631c613087e452c1f64c618bce24fa62fc465085931763098f1e989304e49744c178eb249aa609c55f00fd30362c98fd297bb1d6c89c4bdb893249ea1c6c38d1d392f5e370843d0742406a1c9c43d07252efe5108eb908511e3e2af953a8c9309c40368329008e022c3f786490f4e1e543c7900d077e0a625d8c61f01d92eae0518330972b1c1c86986d50db61b0a585c6570cb60c7a54cc353069210dc6524a8f8c7e3f7a409c8131826320253cc3bb07b129b66ed840f1bc129ae1728a2186f20b3a070c27701c11dc61f1874d0ee1277632291f4933341740d2494f88be20c24a6c5750e5124a6132885483831b640e049098866531a46bc71d0c5922ee2a7857a903b012425e881d014d2286a81866a90af288453c84b5153121561d6848a90a3086412248418bb618a2418c4850906208e9f8878880ef01dc9d041d5845e0752409c09b182634941948d2a902342c4272480f86f24222406c10d24212026118837908d11ffe2ac85328ff741547aa90428feb047c8b447f3841e016410647cf844e09b406b846881b7034406d826c8f9b0ffc30881610b861d4c2ce859f17551f2e21e86df29711f2609381d68f27049c11181d687d342c427442c78ef21df4163911f07d11e3636986f78aca48d2008c011177e2b943318bbf26d51ba602480f303c645f40de46cb884a1f62356c3ff26fd1a7611a8e088d271b6c187843706a11a362ba87208bff1bec3c445f18dbe0ea439c458d887643f2273c10905d911fe222820c88f3394c70b840f1add11d6308864088b327cc4f5857513c1115e04c85632329009e0138cd719760c8c667444f8ef6120a1f9c22f266d0fb621f910c87270ea4241438d989a141c62443738dbe16221b6c5230bed0d7e3528720869b186ca6d80ec860b0eec14a93b505f644940f283d8858f130426185bf240d0b163ae93fc85871b9c354872085831b8433e42818886253a125c5d5127d06e61dc8187a0e233ca0bbc1211f69039605b820881bb4ddc0d240d38db60c3c36940cd88721d6c859407f86fa466203dc0ff0b1900ee21f8486804f009c70783271b81009e19483251b71005e1b8872d076900465468993152d003602e8cd4800f001c0138c65001a31b41ad9524801b009c63294c5004e31941258b950022001c066801701de31a408c835d06ae003463d8c6718e231e475c835f0d021a4c63990cd249a3862013d039000d00460038017022631a41ad8c6d06ba338a006c00706ae319c1ae8c7b06b23b0c6324007802e034c003800d00fe4622006c0070496009c00b8119001a31cc0089510801b0d3462e824b0aaa0032013c00701960d3462e801701de035c1258b9519fa045c7038c7518f6009c63287872a65009e0088c7104962e542a88c7b0d2a0c12008c34d18ba005c125854f0aae31d48c4800d804e31ea003c34d18ba00ec1f68017007606e43cc8f95069a317410e8c5f0022001c63280dd00f631a407780d704962e540068cfd02ee319c07292ee82ef467412f915681cb09cc813403b8022001c63280dd00f631a400b80ef04962e540348f6b0076010c020817718dd037600b80d7001a33f4585808f012202346338c7318be0a04212919d22aa366479f86db0bfe328ca228468800f00441a68c5d002e03bc06b824b172a003467e82c718c609c400387990f3e3e543f18c6b01ca31a48138c6701ba11ac23d8c61043230547b681df011a061a06ec24b172a33f41638c6304e2005c07780d70022001c3cc8f6305863e540728c69204e319c162834d18ba03748ab82c1043a317a163c011069a317400b80ef04962e5403482c708d6001c3cc879f06da1f8c6308219182a212404681ec800f005c077824b172a3f9c0dc8003000d0db623d8c6a858f03946348011069a317400b824b172a0374003821918c246240dc87991ec60b1c6388e1b19c50b1e00b834d18ba08646309189043a317c06c80d301a2092c5ca800d058e0dcc637836d0f250dce0318497007209bc16282c98d02139a163c017069a317410c8c612312092c5ca85070f9506e600b834d18ba0864630918901de092c5ca9411010631bc7d2906318e1001e0728c69069a317400b80ef01b2092c5ca806910923e147b5847f0f321fc40038083058a1364340952281cb0044635847900f60376047808d1eb501ee1a68c5d002e044c6308219022e31d407780d904962e5403488491ed61e64021808318de13eca954011869a) (ReplayFast.packedGroup 6 0x35140f28d6d01024eeca2a81330446076409a8035003e1a5c72f890d0c0a399c8688e570ce61322486cd3116de24343aa4dc78c0a399a486ce1300d61e14728822123ca155c3c08e728d2f04cc09a803516de13a42b386970d162432443c79d1b8e221c6164dc78f823374022811d029216940cf8e6f1a26131c72b4d45864a03d468780451a62047483443399a1e34c408e83d31b2208646e384411c7e337402281e701e605147ab87c10f52029473b8d451ca211bc19c83251c2539de9dd8dc507ce403419383c91c624ef47094e3f9b8e110404089ad0349082e040805b041602ca6e3cd0f1a62364404093bb07a60fac1f287530e9a371c66e805b04160a9c0594dc78432047402281e701e605147ab8d450f821ea4052832117aa11ba6a2c21b023a05147ab87bd08da1f1c71890bb05a237a2404c2090426183c9db420b8102041c6c88d0f020a30b401f81091c6203bc9dd83d31a8a34c48618d6d023e078410b81451eae1f0c235846d0f3e394410588091bd13516083810502da06923dfc03f01f23f9a040c44307d60a9c040905d1a89020622183e507960fac0ef93bb1a1e0f4c6168069007e1efc698811d028a1ef43e1879f1fce020444380bd01e2019c7188cdd06660b440498e131bd2371c9ab47bfa2b24eec8dc80731a1e35b408f808d007e01a422183e507960fac13e81df07a605143de87bf01e203ec66e8e3100b60b4419980391bd2384c6e3c48d237d1efe68783d3007e077c6b6811f0f7e05126a2ccdd08860f943a6875307d6077c9dd8d0f07a6371c6a28209030a34c26e3ccdd2776343c1e981df08860fac1f287530e9a35146988185248e07726a2c2df1c622f5608e80f5008a2dbc0a287bd0f821f1c3d480a5064a384c361949f1bd242ec7284965811e0d5c7c240479cee371c7378e61008e37aa440c45f007521fe3a9859d0b3e4d5c140478d8fb225945ea85c2866b11144e183351382164c22089b3086e26dc1dd878d139a1d8443f89cb0e82192c6eb89ce90ff11144e1878d139a1d8419a89c10b2611044d98437136e21de1dd91468f1b111419a89c11386164c22089b30f1a272c43b8fdb13691e3621b8445136e11044d9877b0a2f3a6c9484335888a2204442877d137e145c3c689d1137a3a1c2e3874f0b36167443f8335139a34dc4e582c11c3a0a8c75f487f937e27144e18ffd139d0cd63bd8d450df20cd4833478d888a26f4222878d1396145c4df89c3096a1aac2b9887f139a13647488b331d1521fe222878d13961aac4df84b510ee19a23c6c87f0a2f11144da84451386145c2cb85ef1c7e11044d98437136e0eec21e89b90ef61d943a08ebb0c860bc43c686ce8a2f111428b89c5240a3a1e2228437136e11047d789b29c7f111428b8441136610dc4db83bb1386273c71f89b5266227142cd85e71f5e2f32729c1b10c12158c3974e3f8c8e192c4e58e4d139937c604382e4927b12ac971487f8ef637c243bc445086e26dc21e89b90ef6190c32389cf0e0e1b3c43b89b48a2f145c22289c7137e21fca1b89d090ff547c2b6862c8a2f145c22288850ef621fc60d89d090ff11144e38e4d139626fc2ba8441088a26cc21b89b7087a26e4120823b0b4a0eec43f83d71f320a34025893d0e521a341bf838308da3e74828811f05e2051c1a487bd0136438c87b493d8d5626f228bc445139a145c22084451ca626ca28bc445138e270c71f8445138604e488e89bd09b21df42cd85c70956175419089bf0ae2152449e85169c7f271c4e285971c7e26f254cc77b1531394e21b8fa3136d2a661d282ab19e62a6439942c38aee0b0a71cc1b51b812a66222877b055637c4267929d153138de11781d89c6706d48c64e1ba3c2285a17cc09b05f1386628c8e158e0e434a707c01d2961381e32184ab058137fe255828d058137f62b285329beb0aac1d28fd50e664a7467984cf1533330454c4dd1806a008c0b54dc39b861f826e6c0111ce9372e14e82a90071370e7bb83669b83112c8244dbd8972360a6dcc77d0ef619f40e094669b6b08fc8dd4d8da90e34b26bfc36506c2376a6b7cadf1b1a27426b4ceb9059e0dec5e14d4985563f526a3c74d0e8e1d4ca9b4d3d825e4992696c1d50c1134ae09981da829f053c0af80389a4f293c78e4795842e1e525cac6571729304e08a8c129a4b085c9eb4bff82022ffa5d3c4f9174d347621b8dbc9a3310fc9754c1584323052680c269292933f62a88ff29837306c7044ce781ce4bea3d6c21f0f592f4e2a98bd299cb14ec816478f822e1e3a406c07110192f2e2a795288c6b18d45e54539813214e200bc117002d338e1ff951a99bf00f46a34cd783c25122668c6d728691e4e0f88792999f1b6484b46f98dae1be2662c08b2915077611581dc9983042c86f4cbf88ca4fda65dc071281d32d621e93ec99671b5c9cc4c818dbe4f1a63dc7690d3531e62f3912a985f184c9e24c1ba4b64d2a472c6e1214d224636686d30ad223923fbcc1b05d91fc608390de857b041c15e43f38c0a0fca3f7c05f1e591e560798db486cf0874a56419384aa1222064cf770fe242b485d40c3864a52ba023c0c3008e337a061c89104e2064c3fb88290fe21a241b3855701ee3d2c63c8e74808f09c40c987f710521a242708e590fe2201c3f7879506ce0a3415d8c2f1cd2212c33180c30212)))) (q (q (ReplayFast.packedGroup 6 0x2b12015c863080a1f3c03885e90b1a0ab448b8e510bce00ac21d82f319362f22675c7791895326e3a683b7080a20c448d844927de187c64d8a9f138a27a45d38ace9937104c0da89c7137e32662b88840979301c42f48863122e1d34179843b080a26f4418891b27de187ca018a82974f15c45e44929a7de20c248dc40512511a5e5d38c55284a3a7a038c16107f601c4179869680e301c403981aa8d2f05842c689170ea6171403185c307f63c8c49f83cb223a4fd4431874d1236391401c84c10d2d325654591b113b5312e36686d306ee529234bc43b0d2e16149a98265271d1a5e3bc83fb18960ebc39887030d2d312e1fd87cf24061d342c6828d0796076c0318077189612ac3a88c9500221a7c16882d5201e49940d54c95992a19bc54689cb15a227b42b881b5193132563378aa49897271c5438acf036a1f3c55089c70956480c4f580a31936325427b854890c710ec0b083fb1e46218c6258c790bce4882625c9170e9a246c1e5875302c216341fd8f231c9639dc2e394b50c1a076c3e782af055a02ec5208a35146e26dc4eb84b50ae2028c67580071dca324a5dec5191d6d2e9e5de8ba7189539de1fd81610f9e05842c680630956392c1fd8f23122e1d3448d89d7146a394451b92c1136d394621d816107f61854814825b042626668ac89989c970fec79189170e9a246c51f4e458792245a721c135205138fe30a85c89c631d6c09585b70fdd388638c871f1c95384e5718fd715d5380604a8e009c17028c0034dcd841212b479f4dc7892e03642724ba589e62e926d7ce931d4213bc7554d6d9ada390c1b18e0a9adb0d5c1ae8e28992f022c0488c968c0318042b184a49a372ed468d8d458aa20d7438e86f49a2b10dc2144d139d7e171a687c4bb0a9133ee03785571f05168e3aa85a30b4200e25f9ca3114ce112c523439188da0e425eac3fb09112ed62a8871d0afd26ae5e88bf30cf926a6069856510f1160e2c18734934f2b7c56685d7157d243626c8b9a91eb0fc4402835b0192201a447c6db0cbe0c3436748878c6e1612406c07d19be00fc0034801886e0c3c80b47cf888236ba3d6c56528511e5e04b88f48d8308b42118bb48d2f1df4807848b04ca01fa207c45f086610a21eece971c421acc746434580e2014ca66433982960822180c0570999089e36b87328417240c6e6420190ae2a8a0ddce7928b237b2036c61900d904de32e85310da901b60368137021a089c230826c826f0674086822700e21864136847d08ee242409b80ed111e027209bc07101be2ec2040c0f5202901b60d8808104160264298860100da1d443a286c10cbe183c03881b10efe06141008137010a00e2036c1b100e20434040820b0c1e06ec04c807f00da1b3a13bcead0e363912111c9ef13e61a944f6420b8c1e18243a787870da906ee06f852f0c1241f43a786d48103183c0868071012e2034297860920fa1d3c366806d8ef61b6c3cb81912051006e111843b088202049dd801b218635b41e98d0f037600cc01a812f07ce082c66e81e5008a047c0a287bd0fa201b471883330672384c11890831ca101b60f2811f008a05143e087bd0fa203d418083251c261b0c8c88f1506ee37a47288e7300da087c40085552466399c2f79464837702049dd801b218635b468781bb03c2364410ac22502f506ee11184411a1e02049dd801b218635b408f83d304ee0f9c1058cdd008a05143de87d102f6039c10a8231232206ec728840f1c250ce61998e13210645e47284277844610ec2208d0f01024eec00d90c31ada047c1e983dd0792371402581450f7a1f0c3e8879f04ee33744d68c2d298638c49de8e1321063944118917884ef343c1e980812776006c8618d6d023e371402581450f821ea41118441067239dc18042239a1e02049dd801b218635b403983d307d60f948dc83cb044638c47c4833305a233747098de9008a079413b806d068a12349ab4345823e0234820433981e603c46c881851859088e1f582a704450c0608f81e520d1088e1f2801b044639443a6875307d6343c04093bb218635b408f83d316de082ca4f8cdd1c2601140f280f5064a41a2111c3eb1a1e02049dd801b218635b408f808d07a60d6c10f8daf0416337402281e501ea1eb470986c3232237a41bb806d1ce605143de87d11092438c0de85571cce17bc76c8e5e8037088c00d83eb054e082a00dc01b1c62088c19c8d0f1a62047404093bb07a6110421d834519f626b46e2801f00ba30b4a2a8e57298635b43cd8f531a2639bc1808e510c721f3a180d4c30f323e5407d8bf51bd21b0c709827306460c0200dc22301260ce404093bb1f120fac1f38441087633ec3a6801b2146208a111c33901024eec6878cdd044637141f583e7088210ec1e583c928aa35b40f286971c624ef47098327134e26a44d5844b2146394234bcd0f19ba0ce404093bb04460f9c1e594551ada07943a6875307d6110469883d317a9088e1538d0f067234c49dd82231c620ccc1688e131bd2463c68a8e508447343c66e8045011634c49dd83d301ea088c13d86c323223c541bb8de901ce0d547288e7304420fc434b8d6d03ca04748238f648d2f343c698811d01024eec0ec8f710aaa371a111ccdd1a1e0ce4698808127760f4c7098d4503ca35b4a2a801f006a221c70983251a1e03d43d483d30672) (q (ReplayFast.packedGroup 6 0x132402e8213046e29bca1b8a86a1871cbc4ed8cb70872430c851c15b0c2a09742f382130c824e5471f472f952e276c65b84390c2a056c97f875b0e5e43442ea893f1c7e1d2c3a9859f0b3a412c26490a300ba1a4c86aca6f15063f8453f50d193b610e486890c28e5f18540e691cd0c3e245c39750d182b618543ad825d0efe179c3208ca30c360dca862c5c31f8304e47f94cb793b63f0448e8cb713b64314546815b152e218c5378575119618b42ea8237127e38fc2ce87d927d61322866c9251c2543168688cb713b62a340ad90cd0b22166c54185f30a3243142ea8e3f0956482c337921315263c7454a86db1c294336866893ea1a3276c43f89db02ce32dc30a85c3219b1754862ca9721872a1c4658a6ea1771c1c7654fe39f323c767f189fa9ca303a438a4cb793b630be30a8c2f18c2056c2f3825d1c7e190402e87d91ca12ec6219845f1f411e4e22f8c251e3a32dc1fd8909260e4eec1b5825504ca2ec43c94ff7875a3fda859c45f215b10141f64fed8c263fb2838c61d20e1276e92989da9c63042405c49db93b629ea20cc41913f9276e92989da80cf019c7184d1380ce344a3cbc0670f2d38060338e009253019c49445a380ce168a038c06700e11fbe03387ee90ff019c43f482380ce208a6e5c0671b95053e033814e9123019c4484bb180ce2ec2853c0672671304e0338c1283f3019c0fc4c6380ce318a418c06710613fd60338ff48f9b019c3e6445780ce115a163c067058d0d36033834c9ef3019c7bc400d80ce0032851c06722bd00b6033802c80ff019c03f4c8380ce320a7bac0671ee93fde0338ff6a12f019c9ff509580ce52a21cbc067072d422e03393ee84d7019c135508380ce4fe2840c06728d9259e0338966a0ff019c9f8507d80ce51827c9c0671f2541ee033936ea0e7019c9c24cd580ce335222ec06708b941c60339172a0d3019c9cb506780ce4e326aec0671ab9411e0339356a083019c984503980ce48423d8c0670f6140d60339196a05b019c8b74cd380ce334a63cc06718f1261e0338986a04f019c870495b80ce256a80bc06721dd405603390d8a01f019c83e500d80ce41fa7fdc0671ff50e7e033839e9dd3019c77440ed80ce03b201cc06700713afe0338ebea0130c3c4fe4fdd8df621e41878751212a0fcc77e49db951a276c4818fdd14fd3e3636f8c1a93b74afc80489db1f193fce8f08a1c93b7276c7cd8a7f0b2616c409c8ff2a0132a344ed843904ba18649418a6f1f36184c80485ad027217548678641013615b468750099f3616c2539ca730da540161e383ff227940067c588789fe70ffc9dd4f8d94fe164c7cd89fb1f1a16c27f6c06726e13f8e14a89de9fc33ff454a4fdda04a29ba4edd25313b629ea64aceed0d45276e4ed8c9515193f5e3ae8443225d3d9e0a08f30987330e454a4c9594de2a1c9648a7e93b718644ed4a918e9a1d441e485ff1e2a3342545c31f194a0dd43c44a898cae4fa2540ceed27d129c64de8a4ba80629fa50dc37505121804a4f49dba4a6276a4fed0951ece33424edca6f14e228d44fe8a8313b63d6c54a8a910dca50748e889de93b72a047ad8a8b13b62a2437f8e090892286c1e0941d1929276e291864b23ae1b9435d82fb283a276a4feca83149629ec2ca89fc9523148c7a74a4b94f6292c25d8a710dae1bec398856d14ea14642a14a7580ce1b5c37d87311ec6424c366907f0e9217fa525ca3514e229d4525859515223b3c5454fd5874a3d8a548cf6306fe4f9450d4a738c021d52538d25314de2a447ea8a7314ee148c75b8a709fab2a5c5418a911faa12ec7ee8e130a463f5c7a74fdd8976484c54a4fd78e32150a7eaca8b22ea2a027e8c09b04112a469298a911f9b3114a648ed917292a465378a7b00222a3425d8a911d062a4a7e5c9030b5910062008ee09f8f1dac38387889523482c5484fc389763a0a48bc437122d3efe18792a701a5295e0338439039a47342988a569f7702ec90180590b8d3ede05d920300b607027dac75326e93e9e9df810907693e9621c92569f3729ec9a48a8c9f1f10e488b4f8b80ce3e2a7c6d4e914f53e0e0a68f729ef71c1ca174f7380ce4d927b8c3f30d993dbe2328f6b8e1e1e227b3c65d28c93d8e36b94389eb71beca374f5986fe26527abc6db0efd0546033816302a13d5621d92dd07c53d2e24784bc9e8f0fec21d91f69e870acc1a94f2d887e3dba140c16705021d4ca5a4f1f88664d8490d424da25e12b2123c24d017e091a78ec3c7081d3c0e3a98bcc9e03059ca5a4ed58c1644ba761c60d22313ab62f785329d5317bc0de4e9d8ea6171a74bc6e1299d3a1e1578cf29b7f112c6df8eba9cef059c71f4e51841a241c1044c9b888a0d2a48cc6e7267d019e64d806708162462725d133199d391605f807c9977059c22194b50ea60f9264dc8cd1f6d0b1636f82c497931b9c3904bbb84be4dea527c315085d253e0309318922f1b6c88887470efd109e2cd8ec080e71d5421394a480e310cc22f8a4f129d00ae202875b122e163403882f30ea61d341e585d50bce00ac9ab8cbb00e62eec9a881a490c72a1c3558ade805710143e7858d055a245c3a98e5100e217a42f3886300562b645528ac713da2a344e592c10956171c3068ba7a8062b42015c58d055a10143e78e5100e2179c2f4802b1386279c53f8a9d174e) (ReplayFast.packedGroup 6 0xe5418f515fa2be45cc29a449b89364b0603084cca573256c10647118e2224a22dbc755093616dc9fd520985e60ebc9b383ff08764a2c90452a78ea6167c2ce904707cd4a2e37f8461202a1cda944d3c105cd4a06221938aa4f70ab403083ea98c725e46314e2182aa411c1f542b787fe41a415b42779c4209da935c2630c264f4409394a69c871de43aa812b1c85498e05783a302310a2e165828aa49b056c30a847ea1031194a0240dd887e101412d80dc9ee7096c21f93d5123602da15bd08100663dca152c3b924990a060b38281296a0adc1525151867e4542135c76b0c3609aa092c1ad024a49927c1c3ff086a3e0c9dd525f87fe09a47a38c4f046250822c6c2ad02ba1632145c30b0515497621e83a11fc53bf62138efc824b06bc09281aca4b73ae41a5516f80420a74a0d41cf879e119c0e78430a26b101478bc3af05de0bb43f5837b06f245ba360c6c1045a44d41f24c6382ce318a0b1c6dd0eb23c5a0a8c163055a0a7c0a8524f8872410492e4163888642bc1f5816320d10546221815120d20f9263bce09046a1bfc3b58c7708d21a6c35093e30cb23b4268dc1031a35420e9949082a49711149254df58dbe37d2864d0c9069549362ca91c0a49747bc1975249873a0b3a923c107069d0f861f09390854b0a9475f4999880a2662910c77b2521471e1e091c6988f457c88e46ad855e1ab261ec2af28f1266630a843f02b6096c109899904190f86085834e813f027c1f08c3d0a0a311a908d39b185a140472f50718a460bec0518cc890ab1dac37f8e090c3a44641bc907108d120c617d85ad0e761ada135c831125209ac42a4aa389662a8a903c445182d239654c88e4a4072f0c835870d0a6547de02d805f042547d67c98212a18b009486285c10b3a167c8d251c98b26236a8dfc377232146e63098f16a34b0ac41508038a32f3afc8cb519d890a40343204f438dc23d0a862c67b0cfe1d3c862519981ae03ac2c55197829e4fd2799d3291e654326864834ea32b330439b4393a83a17c46098392a31f0ebc267426d81b203a413651898c221d6c0ad825d0bce30bc71f864108724b0c9ca8212a307182c3bf517d803e02da8bcc43f24c545ce2b1915ea2e31fcc05b94a6a2df113c399516b85121b4223ac5e704d211d28afc59b0c1a455669681270c11453e02e8212a2971d6c2cd8754a27306d4762512b8ef61ce288fc30b0695446e3bd873282d34034398415582d2055288cc6a10d36159ca04510d8ef21cca87ec063257143be11a80eca1cf049c0ed50e18892365a0aac1550071436e389871101d9436621b9416a18b1de42e050bf8aea454a7f1c40523f131e62028c789f830ebc7ef8736932b09a44ca4f718a621b3243fc97910fd3c7636f8445217d325611b847e98c721fc2e1403b84c600ea5edc25d04192a3613191d918c52a0626284a88e131c2438580ec94e3325486944018bd2100250dc6fb0dae286c2ff4a4ba1b63822197d253065d1cbe2cb924e865f1cbc61c8bb1065d276e37d86d70bfe1d343a48f7108550cbe5468c390e5e276c5388bdb1f821df421d89fb1e3a28d41dd89bd13be29bc1978a9514962a0c2cd8a811526191494a4a4b949628d27e0cbdb137a29c44ef8a35151a1cbc4ed8a6f1f823c741978a95146a1b5ca5c910c97b729c44ef8a35151a30e439789db0eb6185421f8fd7225e29bc54a8a1d05f618541e0841703624744541859b0c3e18245ed88a494e328d461c872f13b61f2c6368a7115052a0636b86fb0ed6195c54086f89fc311247d04fd78eb6508a7e0d0e118713c962918597036a17e261ccc39151a1cbc4ed8f2513f63f044ef912714393f064fd8fc10dbe10dca5c8a8314de29fc7ee8fe09f8324747e0834c9e4b3c9461c434d8c22179c9fa874b069930e6546872f13b6431461c89fb146a3f8c63690d89873431439789db21b228d430a8c6d1fae277c50e8ee3187143164ed8c2f0c3226f45418a35036a43bc526424d98da09321a6c61d069909363ad861504990d369aa834ca14710e485147cd8bce1f32126c4390499286e50d89fc8e5f276c86292c7152e276c862802b151a1cbc4de89fb143a439c3bd8433087a28d44ef8f1d060a244c54a8a930e0e195c70a876b1501439e4fd83b907aa247478e840521f2246c224845f211628d482481b50c3e2a0a682cd050f1143864ed802b82c200aa862d0e7243a2934873921d152e446454690e121fa439c4ed90c5150e08fca1b8a6ea18b18443ad8a1d14fe27ec8938765218a277c2c8897726021b6c54a5119a1fa3c9679289daa1fb439c90e8a4d21ce487487e51179d7e170a87ec72f21fa4362886ca4b150543f630c872f137a28d454181b521df370450e50e793b6439c2f48a4ca1cf276c2f48a9713b6179c87085d5150e08fc9a18a6ea1c31cbc4de50db846a4bec23450d9949a2a1c4de8ee31e4d42e606b90b8a1a30e541d180ec9dc728d4526844b1439395e3cb878884bf07141cb425184be09447718797039a2fba72ac615223a170c2cf938099b711f44114cd99cae336c29e853b19b1336e72a854119b5395e66e8e670a7e395a861c3571bb53fbe30e8f3e9fdb3cfca534d5d8c3618742308d5c8e5f1cbc90e85e913b532de97f80ed12b63fbc7f6472f952e1cbc4ed8cb70872428c30a815b2186175449f8e3f0b3a))) (q (ReplayFast.packedGroup 6 0xadc625420b8ef21b64245919d041509de09283f9087601fc1f5875d23d61d44135874d0322314417983c9068a09dc15bc52d125109de10083f900fe1d748f5875104d61d3477883cb0ea6312c3bc8d2d1f9908061fc843b00fe0fac0928191228501fe09282a7135a0abc135832f08760b7c1fc91f9155a240c2f68483055e01fc0088cff0b0a13147558e930a8213bc750919304ee080203fc43b05be0fe48fc8aad120617b42418087054e0a7c15782d500aa0bcc15b8585098a01fc7768cc280ff195c8b984e300fe064c227889080ff117478a86d500fe122a1c6c6db1c5d0de61bc86850d0e39921bccde50d0637ba092c3f90876049478383c906f20ebc90488da86f304941fc82ef0b1a04941798f0720d20f241e5875107f23bc413583ad07420e6c9de8697098a0bac1fd82cf065e0de492f8585071a3bb434a86d486f317b47a3823506f11a5e0e08cd520d504961358f5b053e0abc2c683f904d610ec09282ed0d2e1e4c179826504aa0adc01a8379089e1a843fb8eb906f629f2350c709059a434c29680ec86f319741bc8a2101da1c24271852d0d321d2c54046978ede1a5a092c2af0b1a10ec92986a1024a09a412a890305e60adc2c2832f075a213c62d936d00222f52092c3f9024a1a86157925307360b441d6829f0b1a09ac21d875d0bda54347a38923098a05341ef82f3056e0cbc350888720da027a350cf8b14d61d2c350809f1dda1a2c27186d508ba0cca350c589292e3df42af86a0998739bc73084ef1cb131067588aab157e4de456f4c139bca13ec6f4437786ee0c5a092c43b024929f636786d101323e2a4c7c09f065d0ff67498e8f0a2631021fdc3fd1ea909ae135843b07f6263c53e848387f610ec16f91f90916120c043825505e6304c4b387369827304c2ae8fc0931f0fec135898f04d60fec21d83af053e482434b492387f610ec49184848727478c1c94a7d87d6064487645eb9b5a32f41938dda84d717ac135843b07f62ab453e8a8523f20b7c6dd4aad87f610ec7708f2f03321d348a045eb87f209ac21d8a7d0bd63d1c134892302722a145564a7d87f209ac21d8a7d24a6330c6ddc3eb02722ab2661c26b14fa494c2f682af1c26330a60cc6e118312ab65568aca824b04942424cc387f239d25eace9318ae4a5c2838b331d551e4e1fd843b23f22f542f681248d831d745fb83c70b450f763c983dd09ea1b02628c43b18a1316e1cd82d101da138c350878f109d29ae535869e98a3043c2454c1987d60574778875d1e860d2c05a80d72a6d29ae8588eef1021248e1f28d3d0349247e01f803d000d1a5e1768a210905027e04f869691b729ac241479398a230643598c5a8e4f0d0448f46c19d4a3a643598e268c934844360427184e21924a7d427784ee3abc724871d1d551b066188e7109f6398a1d3c7510cb2196c159c15507c909ae491826b08760fec8fc8f4706de118c92f82f30c3648da135c9230bd63d1c21d83fb23f209a43c9826b065e26f451a82b30d8229bc4ef8f4902ba0bec0519513198509ae7a383fb0f260e9c2f58dbb0e4e10ec3198c17013a09aa393c5eb08760fec8fc83a706fe236c5648a9d0d521b9c2b9872691b717ac21d83fb04d247e47a385d5074e1e1c1fd8ea70b26236c7e989be91b7164c1fd843b11b61b02753cabb0d521b9c73c4dbb889236ea712c2fb13c936ee30c8e251b76272c5208a2b1f562b42712c9c1147238465588771a50e487a1d3c5d50bd63d1c21d83fb23f209a44e88acd1c222afa159c3a7056517ae21d83fb23f217ac3b882df24bd248e99185ed12060fec21d89231cde38945438eb115bd389671285770aea29ba491c55d124538962f6890307f62a5c2c28e6f196b15c45554923a3523a9c24542b38f260fec49186e105664bc486f8cb495870dc438a4ab39cca37bc3438e78955b3cc455e4a85952a3c1455e4a7d955a29f453b85d715092ab65568e250bb22b0a556caad15653e262b984b322a538468e486c1a7760fac3608f8918391da625c8e110cd1100e3b48402a6af183c60b521982b648629a8c59b25d212643044c818dfe44621d5c3ab016a32029a5c7590dc211149c14c0186f61e2215ac2b518014ce62558548a663183c0e69466856b0ad46895319810a019280dc09701260d42445c6df012e024c445834e930f0dfc80d4897912e261ca6880eca22b0ffc88a53098b2e262a97dc4ab1d85447e01b83a51b961b7c21b911ea5d74bac977c439185d486612e8613088a084c0588c610bce486471f52eba37a184c12e8c6102b6179c109820d1c7e456426181a71d7e4a7482e52e98b364e8a96ec4c120d10eae36f80d70756351c1a552d59c9a0aac370945f06954b1e75c82e4a49f02bc0764f0190fe3c02140c2af0501427626c8e26a0f303c484e4f83878e3e0a476c8ed249d2eee21e8bba976b040c5da40c381e2030a605c2791815419e0809078805710ec0154281a0ce25e41404f8f8c1e3e3a7dfc4371f7d325e01a93a48b33023464b4123824616625fcc54d17f141f6612907c846308c49ce4ba9843e2ea265fc0e7197d4276024909ca3fb03fc8fe4c0b8042302a648d3cd1921466e289919aa12b1b6ca8b50798a9e41e272dd519212930f672d8e6309de39c2015c3f9187a00aa833c97920cd45ce254874b0d3d0e561a98351063f) (q (ReplayFast.packedGroup 6 0xcba620c23f25d92a261ff87cf00563a2c3538a4315ce0bd64e68ac915a63c9455342c783b200ac1ff87cf058e0bd4466866f9d3e3a4c6a38e9d18b63a9420084bb1d06290c71c8ad288032b8c5208b8713d90bd61ff8c04858f076401583ff0f9e100474f88d90f9a0b1c7558bd4858f0abc1639115186e2a220ecc3ff119a076474382f507fe19bc34246d595922aec2eb8ada8d0b131419789030bda161462041d98c320ffc17a914d0cde3a1c3e781d9065d19be3e78a910a5a0f9a0ecc76f098a00447488d1119da16340f381e51b3a35d412b81d88b1b270c4e08e3b13950bd61ff8c4305ea166c34291d50b190bd61ff8c430f9e29cc54883ff05ea00ac20087cf188600441978e9114e61d4c3a68751079234ac36a8c9d1d420a345ea866f0cd612d43228aa697ab2a9452089cb15b22b444f680a317a929ce3e7875d07ce0f9414f82ad0ef61df476e86d514e63c0e3a7865d0992171a76ec74b0e92171ca438cd51d971b4c366870f2321310e6219519186e445246cc99f110a23cc456893711b22582602c2af07ce30141f54eafa40612648354ea18eba0fac3bd877d18961b3c544870d24691a5e50d86971d413aae19780111d153a9e4f28a9b01462702241c48315622af454d92db15753a9650b8a2b13aa289c8e88a2e9a8f288c55e89e5170e28e2614c3a50dbe30a47b1839d1a8d3006599834094430b3c5108c008fff1ffc3984ea18e92334274fc9b914a229545198a591e4a299274ec9af139e273495a89ca9d33112c4eb4e9395d62aac56689d115ae3c945234e91a27638c44d680b901760ba406b8021059d32764ec89b914a2296451981b501463272747c61d08d13a2e62d92851a6e191c5734e81845e075a73ececb1e921e22682c4691a091b5618b8f151ed51afe35f86d49cf71b3c368865d0a6539c638686cc9cdf425402c86929cc30a9c6794e4986820cba712ca7d012e3e2c7b8803891b71bec84985ff0e6240347b146978dae0e748c8452d8df61b5c398829f0eba14b47248a1b11b61d2434b8e2519a1392614f8e490a621a5a724c6190df61b5c3989093208e053430f8c188a5b1bec36b87311c92286c46d87490d2e3344296919101ce3cd246dca1b0ffe236a724c6190bd937c6849852f0c423fd46f880ec99874ef47b146a38aee48ea350c44302b24dfc12e8a6b19850bd635087cd02c21dec04b809905ea4fd224fc76b0e0e195c724443b80561dac383865708361c240a886a3006e127c21d8f151f8d392634d87098e0e1dac40787888dab527c3c4458d9d86412ca4384c900ae411c49141558b361a148ea802b0eba1dac32b914b07920f2c0aa86d50e12411c2c64e2f8dae1bec50d8e278e9233443668e258dae1bec7b18731277a00dc3ff4e2180ba324a709c65d0ed61c1c85886989b774a646234dafa55a1f24685c0e70632342a6d3ca9514de148c5414da3957a279451c8a23170e294a6c6c0a30659342e214822d085d34262ad949c9a07110c659805d27013106620876f1d1d33fea3d8d8c99d7464c5998730986b17644e048ef855e36c43a883e689c730d447784e2986b39ec61a84ff1cf9313e9c98c4e986f130c96e4a899d3a0f9a477c50b09e230da385ca4105f627b22c6ceed0ef62a24385877d0b8e335402b82ef1dba16344774c5b98b628da649cc932701330e8678c53a2a202dc82e8c5299670f2c9c09029192702dc06a8f3e98c71dbc72c4857839a183c2d085310c110fee42b83fa98b7294450f89e1170e2aa262bc6a70cd1315655e8e251471314e06b87f698a31a8c3a6893298870abc0e04c3fa0ba4f7234bc65d0d2d30ee1b883b49833161c7ef8087035d304e1978ba5974a4aa46098e9109ee3a2a5d2cdaf174a3a3c27c8e889827140c2788e9e863f29ac15386e10f2644f41e4874d0ea60c7c60c4bd5836a07aa5cdd13d07921f3c153819912452e5e3558acc8f2754541a5476f8ede1e4c55c492592d64b1a448c92511212ade866866e8d43179c3504aada50616c2551cdc115622a060da89c08d4305843504a6b855a4682491c2ef1e120baa46dc7490d2d22469ae8abc910f1dbc8a2892515cd1e4e25984b915491dbe25a84b915351c9e45682fb11e51c266758d2c85673ac415946d5a3aa1a1471046a19e060f9234bc6d719661b32342c0350c1a14c4696458d81ce03541da44e3987613d47404483a50616ba22ec94712ea175c4aa444f9562475c54d443b8cba1b5220fc4bb157d0ff681b884e87f72a8c55b43f993da1aac4f94077a4f601da1c9c641022e42442ae8588856f369c27d8da280ff01fc15b85150a12143c61f4341a52e0d0420f872684d72e6c5cb84f51926001c13581e31a050d1636b873885e70474a2793b084d7342427a8d0a80ff0adc03f850b0a06315203fcc430a223a42015c26b155a0fe4135807f00563cb416f937e805701fc015815907f209ac03f843b07d60f9416f83cb04b6122493281a884d709ac03f402b805617b216ac27718c6131215bc3fd056e14142838c56856f314c2868eaa85672a5c5378575150d09de30a84c484d7096c0ac892280ff00ac03f4125a4f6026424c812484170e4c937420198262ff2092d069056501fe21d875d04d60fe4092807f23d63bc41f582f30ea61d343a883c903220d149a98c51155a066410082770416) (ReplayFast.packedGroup 6 0xc5c07592348887046431b8e4888832b1c5688fe915c510ee7248111182510d67ba85a287ff195c1ff8754880700bc018866087ff18048f443eb8e0e2f0a1f2d519074d0f7e2c984b687972a94568852315c50f265ec81d6875728fc51c85d714750e9e387870d01d90c7e17d82cda362381435b42c7a35e2a2a157c46128090a9e178829f8a3241aa140c76b0db61c1c70a87890ac6118c311414d829a2a820ecc6fb0bfe1d24a0c41959f2e2ae20b0c161144a1d8451641618ec61d94564415d93ce028c54e415995962b742eb8abc82ab2b644e5823f14c1054608b8586829b175c54e4137938e27042eb89c28263339c8c84125956a12ec550401b824a1dac00d83c7086a2fdc3ae83ff200a3e0c98f8a6b277600dc32c8e130d8236ba03bd3811c424c6a00dc12508060ffc098802b02b2110c00d860f12160544092865903b201dc3568684826301dc092815907fe00ac098913d1c9a1d440ec8684826304943b5802b032a01dc0ac812500360a7c09b814d02ba04c43a983c907be1a1494892cf0ef233548aa4131805605641ff812528d604c209bc077053e00ac0ac83ff180a04c61638da312060cbc25c8f13172e1da203bc01b07fe049430691d5050205843e7911d1d8604c4221931f0c420e9c61f948700ee05ec0d2861f1f260b343898c508263006c0b083ff0f9e475414084a900360ffc092802b0cae07640aa401b82b20ffc092802b1496006c0988ce308761ab49bf828d058e0a9c6d14131803605641ff81310f9e04e409b42a7865e12e455b413180360564015812514960a7c0988684853f0494015849e80370ffc0b087cf0036110c98f8f010c2a29ac1e58c9313fd006e1ff815902c20a9c14f832f005604945258e930b0a3ac400d42a7824a1dac0158e870cae1c1c20d870914e629c478c92a70ef21dec03b85c6853f049472688d90501056614f8ce3024a0ffc14f802b0f9e04e430c82a7055e056451c42af9c9a0bd455642ad8e0e536499283091d1d0a9e1ff829f02c21f3a14fc02b024a31dc3ae849f0c320a7c22193830d5a1b8a14fc02b024a127c74f88d90f9a04c462d8887065d04c6015812507fe0abc94892cf0ef612ac1f5813902610a0609282af28d630dc96741d98ed6382437f880f0d35065670486ff101e44620b3c3b10b0505665118aa314a504de09b81591382270c8a489c682b338447198ac122922b3a09bca391476452451f4131955a368a092c131264204c4671932f02ce0abc1468137024a00ac0ac890305ea2244163415982ce0abc09883ff12660f2c3a98159055a110c65d89790c2a170c98d8077187e456464981a50c3e2a3c324832e82cf0ffc9bf8130826f04c41ff86a0824b04c422183ff0eba049436b9257026e2a4434b90ae826f30a489e412587fe3a1c09b8125119a1a1209bc1310c26110c3ae83ff0c324e0c36d815908860f941f582ad19650496098844307fe1d749408167197621fc1408615053e0a9c15683e5024a521c78184c91a061d34625861f0d7e04dc387813107fe4a0415682a70c2a059c4bc844318a647d2098c3ff119a0c7c09883ff03b23bc415786190bda131417a89031cb104c61ff88cd032a0c7c30b877903b20ffc778829f078e44f49dd84351b5e44ec157875d02621bec76b87308263131409888ee832b0ffc0ec8ef1055e0c7c17a84c5078e44f4015829f277610d46d7913b0eba30e48978195029a3a0218fc3ff1e46076217ac76f1f350766997852d03b205840ae83ff05ea0a9c220913d063e0f241d5868507561864873892285eb0bd40ec815d02c2120c1ff89030bda113c19784c518c5120e17a81d90a5a05840ae802b089e0cbc09c86190ede3a7c5568d46889f0abc36e93da87c72af45548acb25922b7217ac2f50a5a07640b0814d02ba04e41ff89030d0a0abc22784830cde0f8c3a8931c8cdf1dec6dc867d012a3dd2241c4ab0b662af455d8c5514b62afa227c4831d250bd6296802b03b205840a6815d0272186446c8e930cde3dd498e84ab09062a1417a864b0dce2ab422742f585ea290a296c1d902ba0ffc015852d054e110489e86db0e9a1e4c1848a890e162e6c7704a89a11217fa385c70b03b2058429682a719e61a12385c1d907fe14b489e861921ce0f2415381610e16248e26288ef12d6248a385ce610a5b4cbc38581d9029a05840ae83ff15121bec36b90930a5a29f47128f8b1d720c446f886cc95131c2c0ec81610c323a1c34248ef865e1dbc0ca441f883e2aaa385c1d902c23a1c87394c10eba0cbc262876f1c5e06522c6c44b145506560088ced0b1a35d40f18d9d032a0644600807e880306d487d41d987fe23340ec42c7880229820ecc2c711de07621f3c70b15c507660ec83ff07ce12a42f6832f098a187c2758c19174923be30c82c6910f351c98a8acb17aa2892200c401145512a62cd860d19fe3b0a1f3c2af222a0fac3a9875107961dec3be867d28f634b2163c1d900560ffc3e782c7265e23bc54483e709523a7c6a3928326923f2a1f3c3ff0f9e0764163932f11de2a2425488d9098a0cbc1f3828d110d2f564f38b87147512a65528ae31482272c5688f25158d0f9e1ff87cf07ce1d4c3a6875107920f2c30d8a210a6e13ac2548039010a019471882e4951307641ff87cf058e4cbc46c802b1d3e23bc3e68bd51512)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x101421f85671fee08d424240c981923a2c2028e5d0ace39ac01282899cea3fda064c0831d16032423581df048e1f9441e87e11f0210141d08c2b1cce021416c81010a9e15e47358de70d0e417426e870b19b2123426340c981063a2c20281df075a0ebc23582891a5e30ac733821905b204041218a971cd6379c3f080250e320324736900f1c9d0a260418e8b080a30ac733818d0c4e39a2041ce8701060e8403c817182f641d400f8b96810701e412d840507420eb40d28157010603e407880fd016e32aa041c25b080a01e40d28e871d16077c1d680830f321e6c40f87a713423054144809503ea3fdc8078caf0ace363c0b891811b2105c6653849302e232b2144cc151342020c3cd87a70f323a2c12d81df07420e6c64294bb0f0e321c644828918f932266a6918119150a2665787d100d208748bd90e3081a0d8c1448d8923023282643c25b080a363a642c25b080a01e40d2815707420eb405b4c1581061e7c3f1840503be11ac1218c15042e347c041879f0fc6077c2358c1513421e6c3d38799103e096c2028079034a3a1c74583ad012a07d47fb900f0ace34bc6918c89190a124c0b88c869a4700f4053853d1a6131f6691918118f932be6d28caf007a45fc6d44e8f8e3215ea745c0990ac63fdc743c4051ceb08d426a490b82fe242a699cd33031a39d2740c0df0b15249665d89d29147089c6d846979c9a2f5c45183a105561a5c4924a97a4a62a5a737c2ab0959120e6f984830381398636e845f075e50ec267929f073a3d8c18c907c94ff494c53f4beb8cc60cba406c4fb10190ade15b8bea829b053454d433386661cca48fc91f1fcd396e36e8d5d0df6158c66787310e6648d43108e5a9abb3a8c98b46fda8b610f46ae431d80de02442a98f8480ef185488e873f1c7e167c03b431b895a0c6a113c31d0c26089c21c91ef1c9209748fb431d84f60c7436b86fd073a0c5a37ec31d0dae10e437e91ef0ca229d430a91208dfb0c7400d827b1c92316c45c80231f1e1bf453a4e59a47240c439847ff80fe40c41a0431d895a0c7237ec6d70d921ffa113c27b062e0ccc18e86fd044d392613d801b0571097e22f825f1a3938e6888875101a5318e631862c952304e45484e33880a46da712c2951c4938be0ad92ef04ba433a712c01b13e9241e0ad94b6868f016c4839407068e3b5a710c54d0a763f2245dc4ef1175200e081905f1005387621191669b0b010c03e94eb01f23612709c5671021384688790569c0b3bec9c74df1a21e14ca6e5c0d7211936e618e928880cb019468947b78ad61eda6d1c033003e0ae2393c0df006213b40128097132e255448e909d0e4e267a6cec5c10982053a33ec6e10caa0a8c33e4d758e9e387475f4d5da48e43226a3cdcb069134b61788a5a9a572a4c2ec8aba9a2318442f391971d7e13042e04427884e1f249fa4d07952627bc5748aa7070e15cc9be9153095643124d6c9ad1c6244ec1774d038db246e2680ca9315922aec98a8aa699ff4ab43be860899db164409c93f499c7273c0a08abc99ab2aec0a089cc997727940a089ae8d2719740e48f8b1b9602c43494cb7836a3e72245c77b0915253e30a8165129e52d265ac6450d4e4b7a659ca150d4a2842159c2b315be32d454b4c9d953a13645534c99954e32645644c938ec2401a63bca93096a2a9a631c1e11e51316e02f82b898a753c47a5434f812e024c1a7470f81621c3a628c01f0396052c8144c49857209ec81f466ba42e19aa12fc25f100100ee1d0803a91030e843b4403b84c6476401d8619110235723b4c43f080a1da2621cfa318923e7252bc615039a295c0b2894f1d851c2636087091e7d30fe17894d498330edc1468c18987b117c6cb4833905620ca61cc449132930de3a787cc985313647444c19a212304e91284d6855b3dec1564c0585760fd2600c6d71a0d2fe6051852319ed2fde0da81ec9547191496f4071880a1dac03883af0dfe543c88d8aa326a52fbe69b832e841710141054bd9852a2eaa23ac40504d2179c23a855d189e2f56088858894e7198c53943ff8ed60ffa0ecc6d703b12e6e017911e8cb718349a843f18c1a4ba2145c65b051503261f880c8972f10147b94ab78c2632da128c56b04a1048e03581228e231dac3884aad8c264ae2551d28b1c11092e125890295234bfc8fa4a8b803640ea1b2c49117f10a2e1e6828a81930d9406446e9842e1ba20c9c40503252a26132848887930c3c84a84831cde007c0118ec3150a1d441e49110950b034c4d4853284bf0c3c7df8bef21b2159412f4a73896a0cba535c5e702b62a345358d0094e304449c84a6ba0ba065c9e84a4baa3a443a4ffc09f034630f24bcc43f24ad24ce2229356924703b413381a69217417410448efa14630ba46cc157229d23462ae8640912323447ec86e52855221e9d4913683a718340e9935090ff164c80347cf803a3fd23e6c6010d991da612d848a8e27130c01c470f8c2a007c0b293808e1718548bc4709a2fa1a82360c2630c2610fc8b846bf825626aa356c199187d1a86131861324d63fb234bc44507424b52337c61523dd196630d8e150c3248d230bc6fb1785160e219845f13b514b602b84c68973095413283e4896f117c21986d90ca24c1c59c848689531df41a94483a12a01743494215845e03b20d5c1af042a06aa227cbc31162) (ReplayFast.packedGroup 6 0xe5c52185190a464734569427180320e5c521824d157609c457087590dba3e945538ad30b2a09d47678ae684eb0e5c521827115c237cc30b8651114509c600d8a11072e290c13886d7145a09d47d29009224e27ba13ac01b14220e5c5218019087209c44ed8a2d0772119436b86fb132e1d143ba8cd10d9a158c2128f93267909c61cb8a4304ea4d6c00c824d157610e44cb8ae7095a1b7c1388743074a278c64180d9112e2a4c1468dd884e3006457383971486093455d8c7104e22a9a13ac019072e290c1268abb08721d1c553804b15ce31c4138d17515a5012e3a889db0842334200cc4d504e201dc5318a2d08a6058430c8ad31592165c1cb81df132210541dc83ef07ae17cc24a83d50bea09d4025801884e3121c1e98aa70f962b841388ae9058a4dcc1ea873d07b219b2138caa70f962b8413888270eb62aec4e4859523e239fc695870084e301dc531918b13de11bc36d8ae70a463d3c38e871b0a8a2284516816104e20ee41fa4827872e383452147cb80ee298c3098397148610e43ac91ef15d2462c4f784178dc24e0a1cbc397082e111403b8a63145a006c50887cb0ef220267cc828d21551f2e03b8a63003628441cb8417145a112c22284e385fe11c220bc07714c628b422589cd082e273403b8a63145a138c6e046fd8b2244e236ac4490f121b94316846d0e4905c67cc828d08de41441bf82f102e1105e7938ada872f27bc00d8a1100ee298c7cc8dbf14590bfe11b8c4285ef04e464a42c5858a01dc53183971486112c51642c58dbe0bdc3c386df082e0bfc55d875b0c2225dc36a82c514211b5652189cd1f3a138e0da84878c322b4a17fca93082e273417f85a5003628440a08f411486121c3ac8b69164a37440cb819b258248e42714487886e050436f918315a62a9c2598e7e882f111430991ef152622543ad84c50ede2dd21cbc6df086e2f74680407780ee365c1cb845f14850e5e03b90e10036284420b89cd00ee0e5c3708a2d078210f47ce81b515a652e46fd8aba882f01dc1cb86e11fae2aec21e875927062b6c4998ad3154e490454943978dfa27341cb8ad3036a01dc00d8a1121c23e721cbc077072e2aec21e84170db652e21cbc4d500ee28b44cb86d50c1e187c3108397090e478237ec88100ed121e03b843d132e04e412d84871946422a36ac5a519aa01dc92e8ac90b26169436a85ae882f2b9c5708647145a0f0437e84171576164c56446fd82c21d0220bcae115ce105c569801b1422191c51693331591105e5708417154e006c5088ae915ce166c30686fd0a3218645538647145a0f0403b8adb0d760bc494a90f7051a026c8e546fd8c1a166c574840d0c12188430c8adb11961754648441789aa01dc3e58ad30dbe0ea451683c11fae27340da8f9d082e112417886fc8d5b2b24317c5db0c5d0f6625a8a9280ef01dc5498c9915b501de00d86ad15c24dcc5168a11077201dc40483d9104e2b4c2f38dba904f01dc4e688091486500c56448098866006c3568ae126e628b450883b900ee265c63c83d999aa0f62356c01b142201dc4e689ef0eb21ab44048ae70ca2209c90d8611154e3edc66a80a3000e26ac1e781271181209e30c8ad31592165c03b89cd243e290a404c61915a628b403b89cd13de20248e38a4290131ab45648759243618445538abb262a2a4a356c61915a62b242cb8077139a1b645738aa70a463c9452192e1131101de03b86ad14d62aea356c5a51a0119863ac8d0280ef01dc553947515d22b6c36a88ca80ef27bc00d8a11145a198403b801b142206e451640778c2a27bc00d8a11154e2b6c21f8a2d15ce12b452182fb220a06c48f0912702722b843378077041a2ba42ea8237268519868938ae08bfb18ac11b91ac8a570bc414f85f889ab006c508448581f23d721fec3fd00fd0ade4da81411445052e02e809319824e540a5815b098a0a267ba94be848f079408f808d00de155c1ae80cf0fae3ab40de41718dbe326a09accb3141d0396503934d1e210326047908e81070adc041850109f22f9a041cd9f0a262f92023c405172e011c1d783ad080a03240b8808501060b7c1d0824701d2039409a8a8d174a41743858f0f098a33cc256861f1e7d04d60b8839b008e0ebc1d684050192021404182df07423a2c95b824701d203940cc825b087e1ab482e87790eea185430985fd27b6121470e8289006600d40e4813522d619843c28754851320246e684250da1039616f825b12160a240cc80e48513096c0d48ba50296056c9788eef093a428433c84c4848f011c1d783ad080a032404280830512096c01888a91962131c0cc8ba482e3020c20283af075a011c0648648808f10141d683af008e032626a900d23b23a02023c04704b610141d78d91152e364c38c8b971b29020e29589a0808f011c20283af152e2e5c20280830ace135411a852b1fed020e72f8e630e323992023c0c9010610140ef83af08d613442498b97178e52640b88825104e1f8c7a8824718563d3410d8219008e309a5e3c4d1178e0b6416f83791b9237b47bf8e78978f30cc3418c3082e308d41d7840501922e5c268808303be0e842359499104a209c3f18f51048e30ac7a68219008e05c45e340478c4e0b6416f8a97008e30540c68d34985730b473982d905be37a49218dc4982b189c38c8d32972f1e1c26a49a184b6)) (q (ReplayFast.packedGroup 6 0x9241a2c53d1021092644b83d91bd203bc06a892f014e15e4686854d1145049e0048bfd020e37ac01e889726c61e8c41e879b0f4e0f646f4862701aa15046748e21125e22a2089c1271a1900260838deb112e0f646f480ef01aa04140868cbd1b02189c0048de30a82044c0ef81e703c634346aa81270f92379c2f7854d1066252a089c105197a0f646f480091bc615040838deb021a3604313810f1bba225c0778ce90f5e20f44d08580801300246e38de48013041465e808b021a36040878ddd020e37ac1ec8de901de044c6f180090a7a379c24c94a10f6a17bc6aa81e3042e092466b81bd1a1a048433a42498a9e01bc31387db0fae1f4441e80cf0fba2ffc1c1824880130f646f4854f021a36040828cbd020e37ac44b9067106e20d47c0882d0f4e24bc68683450012136c348c5cf0ceb05fc6944345820a32f40868d81125e343407780d5014e1ba40ef824783c617bc3e48d54822704346c08105197a0f646f4854120ce20dc7c0881928a2510ca408d28820f0f646f480ef02263794037854f020e32f41a2810f1bba091c6f185410cea37846f6871f117620dc7c084e10f0e0de233ac10d1b02043c6ee808b112e0f646f480ef06b6086c4d08fce848f0d140868d81021e37740838cbd01160f646f481131bca153c03780ef01b2015c33a853d1bce1264a5087b5098e17bc6aa85bd042e343466b82470fae37bc06787ad218519d61a2810f1bba041c65e83d91bd2044c6f2854f112e03bc33a8dad01521ebc41e89a10af519d61a2810f1bba225c1ec8de9065e19d46f6871f0e722a5a1a2c107197a0f646f481131bca153c06c80d701a22ff40df8d81206a37744f7810717fa32f444b8991020e32f41ec8de90a7a379c2a08de328f6034406c80d7022637940df8d81206a377444b88370d2215d41a28a968d230f646f481131bca153c44b890a837f32f45fe803d07b237a42a785d5112e03bc11b89ab02321ea43ea87e1105e20dc1bf8cdf0f321a446f181bf0af21e5429e89979aaa2046a518de6837f022c1ec8de90a9e01bc07786251df617bc374853d1bce18146aa81e3042e090c0df943110911ba607780d5125e029c5e988a88d23337c3cd87e70f32207c01e8541179624bc7988f4a820f225c082810717fa36047de83d91bd2044c0838d81021237743cc87a1108e202c3488ded191a37843c38def06f23512348c1091bba0f644d08de88227044c0b7c9971979044e5a580d91bda418c6f1889707b237a407785410d223774089810f1b022ff44e6868b1bde05bc3c0932c8d171544747416f9bc60f646f48541112e03bc06a8b4b0d1618046f3854d0af2189477d88cd0bde180c6aa8a9d2452287c374816f1a511a461ec8de9169603646f6889706fe1c7c8368811152e1a4439b49ef912e0f646f480ef1bda337c38f91768f5b15043d684991bc527364d58836939317bc91a49ab912e26424d0c71f1bd9265e084810505d926463ce8cde930f225c1ec8de901de15e429e8cbd02123774485cfe51bd922fe7768de691533434451c1271bcd225e1ec8de901b2225c6f68505209e378a44bc3d91bd23794413c4f91bd91f2e3d986ad84321a4e0c68d288cb72ff46f284d58a0237b224ac5151bd9049e0ef81e31aaa049c5ef448790a602a419083251b5a31346ed43d98222045c176439784361e1c6f0438596561dfa1c0ce09178a306a162c1cd122d09c601a94871d8614ca0f4d02d1cad06ce7018a1480ef2994517844b1489006626a801904e21d6c1cb8a43036610dc00d8a1103d22b4c03b86111eae305c5648ae715c2165c3238fdb145901de162807715d10b160f48ad303660e5c5218aa720122b9c2918fac80ef2a9c03b8a630032273456d82c1847e50da0f4c1b300ee298c00c89cd072e290c30682c10baa4474898861902722b6c0f481b1122e196a160c1b3072e290c3ad860d25862ba4553801900ee298c4e68619259a2b6a0d9c0190366006c508827199aa478451641b393de01dc5318271070e2ba40d98ae11b0e1b7494f86dd27be01dc5318019139a265c553919715262b6c2b8823f0d5906ce03b8a6313de09c41c383850702006c5088019139a264420a937311420f541ed873d027219b42558ec315922b4c13a8adb1d6e318c794854d0a0a14ec0d98fce84eb1844a5b4271803627bc03b8a63003227344cb8aa717564dcc5708473046e08fc56d86110bce1874a468d070dba0e7480b4019872e290c00c807714c609c457489ef070e0b045708439003628449b991ed08de0bc4224923c8033006c508827115d2006456d839714862a9c162857507b22b9c2a4884d0136148c13a8ad315763e3c09c8d7887b30b1400c8aa704e22ba456d83971486265c1ec80d30d2638e21ecc51910990b161608c7715c10b0600c8adb04e22ba45538575090e0e5c52182c5095a0f641788ae7092a2b4c30781cd28ce0b0432d8d00892b148c7958e070d75121e1cb8a4300320b1473743d980ee121c531909907b1121e1cb8a4300320b1425686e10872261a1ecc019154e09c41cb8a43058a12b45748ae715b610e445f8429085a28443a881cd145a2b4c7ff85231bfe2132162c27115d201dc00c8adb072e290c5318df313de0e1c1628bc30dca4c0c55342c585e201dc531827115d20e5c5218df313de194436c867084eb) (q (ReplayFast.packedGroup 6 0x14f43cc87a31bce1f4441e94ab0bde48d437b854b1bde1c642bf40058cea00140b781990c2608dc32040058092378c0ad800500c23792002c0491bc605fc69481df02de18940bb81911b0221443f08f770fba0864035815b001206645468deb0116184c2e7817506ce00146aa8d4f03ee0c849fd84c5093247bc6f385890aa603ac2af8849076a37bc1ae8ddc809305bc024817781e6137a024c16f009237ac0c18d290332077c3128bfd193e37a431f8d8102ee21420c1c049030505de13e87e08093012469484db02ee1eae6aa816f0c4a142c66f879f0fc61e540be8d8089b70124694822b20e905de0bf8bfc809305dc2e78de502de01240ef862509b6029c3d587e310a2137e12e8d8089b7150429f8de923ba379a0bbc16f0baa2a3402481df09be20943d584db19d2029c6f28de90a7e379c76c85ef0fae355410e81768faf408476c855b02de00245a581f71daa162226fc1df02de189477987e306ce21446aa81f11b01136e24784f1009218945a5945109be136ca258de90d02032c2ab8de70c7637bc6c088511a9e1f841908f77002e0d9c6ee8d55064a2fa46ed47c999be03c484d4183830637aa3d6c56b01d91bce00490868dd3040466f879b0f3e1e9c3f191810f2a265a345c17d1a5119d60c88d80835b01e40d641138ace0fcc1178de70226188a2c0c00900f60d6c6f7900f1bc114e6012854f001220dc18e835501da15ac6f7868b01920d7429e8ddb1bba467c65e448180121504124d087197905be124816e84fb1e747cf8dec82df05bc77089031bd509260b7927e80c30184826416f82de3794831848117fa09246f4827d1bd605bc6f28de322620c5c273d4eb0f4620f471088be890309246f4827d1bd606fc0c88d810c4e3b8454341bf8a1e37b20b7c27d1bd609246f484f7037e29fa097ccdf0f3e1e8c3f1883d025e173c694817d1b02189c3ca90671aaa14f43da8de6825f337c3cf88170f321f1c09785df1bce189c6c0817d0f6a05bc69443d9979601242a08c52878f189c6c043178c4e3c346c0427d8b7a378c1248de90b4a0c5c6f281991dda2ff46f38507008653ac29d849104f90c5e2de8de3049237a42d2800909de123c0ad8199210e2ff465e804329d6150413ed2670f350926004938e837f173ca4d8d28825f13fc097416f86ce3552097cfeb19bd04a65db8d28824f13f46f6412188d62ff407e808d16960484a2284811bc237741ad94688243017400490131b5a46cc1a1833d1bba52146ed410f99a60bb2083c0f717da029a06cc5051bd902a60c48d2880e7154483f8dee80bf150440e400d9bde14e46f340098012225c1ec8de901de017c6c080a9001a378c0838bfd1b0a010c3cc879b0f3e1f443d387e3021e355406c8ce91f22091465e862502123bec6ee85ef08da06f46f0812100e5036606c816e821f00346f1889707b2017c0838bfd1b0a1e64415810f001237a406a813303ae25f412440d9801a378c44b83d900be041c5fe8d850f3220ac0878d81001237a406a81e301b235546f3813303ae044e2f7894a820f043c006805f1b02002406a8105197a041c0f181e71aaa343409990bd03ae014c0b581992261043e0ef800d1bc60f646f4810f17fa327c0b7410f83be041e0068de30012017c6c080a9112e0f646f480ef021e04146ee8cbd0a8233a43d587af0fc620f467e8def0f0e3fc46f0400d801a021c5fe40a9843608646f080739a7a34a2006c05f1b020f646f480d500f201cc6948219001a37ac31381270f3e1e8c3f1883d1a4202a46f380d909ce32f206cc1e7022502a61ec8de90a9a261a006c05f1b0201cc694821900f201a400483d91bd203bc8318de50a9e06fc0848ddd020e1e744b28ddb050e02a4048808d1bce3554099800c815301e402f8d8120c637940df81091bba01a40398d2904320f646f4854f020e1e740548de100f61e1c6f740a980f2017c6c090631bca06fc0848ddd07b237a42a7806923fa1e64093407380120354097817a80bf017c6f180d101b2035c81a8ddd01aa409c65e810d17fa00243a68753112e0f646f48b4b19be1e647ca80730a7a379c24c87b5262e355435880a913020794686812900c200e43f782871b5a45746ed40a98012035c068832106520c946d68ddb04fa018c820831680e7225c66f879b0f4e00f4004874d0ea603bc06b80d11696214c05480a706420c940398dad03be376c6aa827d00c62a2c18b81e5208213041e38dd11a19017e06880d901ae40d46ee80d5204e32f40868bfd00121d343a9889707b237a40778b4b0a8216046aa8c9f10a6079419083291a1a36b4094805f0fde2a2c246866324e1160606a80d701b2409c65e83d91bd2150406890351bba04345fe889700e6214a124c5ef049101ce00487510e9a1d4c06b8b4b06420c9403942499296379a039c0731bb5049e5fe8107912e3ef2004c16f0492034406c80d7024e360481a8ddd00122ff40838deb112e0f646f48cdf10a61e8c1908329064a20f46d68ddb2016440c6f786c913de15346f3424981a2036406b81271b0240d46ee800917fa225c1ec8de90a7a15046f38de328f61ac41248def0aa20d7438e8cdf0f32211c379424987b237a429e8de70c022d2c9119472824f00245fe803d020e37ac44b83d91bd2189c9b1879b0f3e1e8c3d387e3107a1e546aa81271bc6) (ReplayFast.packedGroup 6 0x2641228de901ee18942b183f31aaa041c2b88575152d041e03580051a1a011400480a713622ea41aa90ef1bc1036607b80450a7a029c60487a91eee504c2e885ac80bf418c00acde91bc603646f48de319d21e9441587a90f82327c5fe8541000a3434022809b04fa37ac00a85a500be05140838de50092067c4dd81130411041e67487a910323e043d28541011601bc083848f09c212fc3c582911225017e0028d0d023a1a4a00acce90f521f0407b804500be00540a3427d99d21ea43e080f70b56410c00a805e848f17bc0618d54820f153c08342458e2e37a407b80051a1a01141228de51dda379c29e854d014e1e943d7882b107a15f483186251dda379c6f48de3129617bc1234249833e3602123d06d0ace1a7431142458e2e37a40028d0d008a153c1228de3020f15042778106848b37a42a78717000a343402282451bce14f44138106848b091402b849909924c5c36c898c848b1c5c6f480f7000a34340228bfd193e378c1228cdf0f921e643d1853d0fa220f46f380991dda37942a7857f0c4a0fcca508d550bde335c0618d80848b37a401e8bfc840f05dc5478d8083f31bdc22740c3800a34340f2811f0f321e6c3e887a7037a001468681e50012087c6f085632072334c061417782ee51045fe417783f237940028d0d040e1e643cf881f0fc605dc0ef81e7197a1814a1e41778ab20024a518de30c6e162c6f68c031bde1cb41cb81f51bba3de40b78176840f00143df8d0c83f300146868d55023e078410b944117fa00fc07c81f90fc21f7c3ce87d300fa06f40bf920083f351045fe80f9000a34346aa821703c215640048911048906b60028d0d03c2047c6f581ad20862ff40f88de280f700247bc8559000a34343ea8fb300f637743d8836f14d901ee0028d0d023e085c3ea81bd0bde00247bc81f51bde01ec0fbced91bc901ee10b808d00de155c03d41f586e20df46ee816f1bc107c624c805717c106b60028d0d042e41546f480f90fea378c8318ed31bca17bc27f8d2482ff17bc769417d846e00146e7416f81fe3fc20b6c0491bca186c6f48ded09f214b424e8025001205b438b87190e3e37bc6ee82df098a52fc33c8cf318761dec3888ac282db14b424e8a97098a052e26782df1b61012602484970c361392097c0051a1a08cc114822f1a5236046aa81e110a1012630e80490c7201246f186251bd236040978eed0d26378c6f48de70a76153404881010c4a0014686800900d608640718cbd012625ac0ef88511eba1f7c3f28355105a20f40768ce50afa15a43758dee825f139c5fe4059a9d63f1471040499bc637a46f58503000a34342d58eed1bce14ec5344005800a0124694812f1bc601646f5817f17fa142c0a54005801200140b79087197a1e7c3f180491a5218940be8d810f2a014e8ac8d548093014c02486ef1bc905ae6f580618a1237b2029c16d009237940978059000a05bc5a58061035a2ff4029801b02d618442e0874b0ea6384a0d6c059035901860978de3000a05bc004863b1bd212040c88bfd00c209220a5c0050295010e0219362809301646f5812f1bc613c40028009210e32f40248de70a7e07c4694817f17fa41e466f8799105605f45e98d810466091a0f8c0491bce154c0978de300b237ac278816f0c4a173c83b8825102e1782024c009000a421c65e80491bd201646f5816f0c4a07c469485cf0c7636040fa94d31aa907d66e1879483e301646f5812f1bc600140bf8bfd288e1eaa024c0591bd604bc6f184f1000a05bc312854f090203dc024857917fa20dc0bf8f8128a234a20bbc22d1bc104be02c816f025e37a40bb863b189d05de0f890631bca01640bb8dea83e3418c6f280590307049c6f5412fa0c604bc9fd8005003637420a5ccdf0de632f2097c005001204bc01a84991bce437c65e853d00c2060c5fe412f8b4a37940c18bfd00b237ac27b814b025e32f20c1cde500b237ac27b81778d2229fa030c0591bd6144466f87a3107a1e7c3f1879b0f4e03c4002816f0c4a15e42a8854d1bde379c4be8099090e35546ee879500e6360202cc05902ee378c2de806082ef05bc0bb86371bd105de02c819917fa01242a688be82970024002908680b306645fe8de5030637a4100854f0092378c2de80491bc603f4002816f0c4a002486f93fb197a126466f8de70f4614f4aa14049800a05bc312848129d63f147e440058092052c6f18005197a07fc6c081f51aaa085c103805903be05bc0048b4b016e05dc4758ed682ef0c843128b4b1bba03fc12287e10fd20d1c76b8dad067a013c6ed8ded04e641120a5c005197a052c024c005197a07fc0b7861300922ff40cc86408093001465e81ff1b0207d46aa821702de18940ef8de9020209143f0879d1f7a37a401ec5131bd900160b781df0c4a01246f1800517fa00f46c081f11bd205dc37441f183e2355401e8d81000a2ff40248de302de07dc31b8dea83ef025407881df0c4a002482c8de509fe337c3cd879f0f4e1f8c122821b1bc215740fc900d0187376c0618ddc83e300f46c0800517fa01246f1816f0c4a1e543f0879d19be05dc0c184951bd5060e31b816e82ef418c100403d800a01246f181df02de07c46aa868b0c762ff43128de9007a37b20bac21d0f8e1f444248f6522f60d5422a840d08d2378201ec21d007a03c428987c919be)))) (q (q (ReplayFast.packedGroup 6 0xf46f383550dda37bc2b587150d620cbc331923a80db378c01e8de7009237942a980051a1a189431b8de9020214ec02c857917fa20d441c87a70fc624bc65e896b03be06344288d2880bf00f46f380491bca124c2a988211f0220dc02d86250c6e37a4080853b0af1016e0028d0d009a00f46f3800900b64e3c6f4405b8fce14ec5f584be809308dc004800500b6418c2b384e50942017ca93804880bf23342b384e50942008c004800500b6418c2f68ec3296a188c05a822f197a307402f405b8ace2ee201eceed00b632f40398d81000a34340f3800d02ee00f202dc563020e01cc01e80051696016c5fe896b20ba1114036863308fe3d5c3028ef880db016c5fe905d064225ac0ef805100da37a42a7806f00e6360408080051a1a0fcc6aa847f011a047c10b860f0c4614dc11a8de11a7e376c364919f1bde37741b4871d0721016e0368de900b6378c0398d81000a343428c94eb0f32207c3e88bcb00ea18941f98d55023e085c0f08eb7037901d60368de900b6378ca75879f0fc6153c03780731b02040404c80051a1a002409780ed06aa01d46aa86050f6a14dc01a8023094e01ea03ac08d042e07842424073807a01cc2ac8a8e80e7002422b8099007a37a403a80a51bca15840c48d2900b6378c5fe94eb0f3a039c6f48bfd01fa01a4004810f1bc2088417680730f6247946ed40a5807a02a42a7803d00b6378c03a8bfd29d61e7407e8069001218e41f984571aaa0d54046821d1f0901d60cf803c80b700f40028d0d00b632f4036800d03ce07946c080751aa901b601e8eed0ab2081a02dc05d001202d48d98499098e3a5c425403d8ac6001468680a51aaa047c01e8cbd1bd6002406c8de300b602e405b905d03be008c5fe90430fea14cc3de80bf0bde416a02dc0051a1a03646f1804d0ac602946aa811f011a00f465e8deb00120c84036802300a2016c299931717fa36b42f786b100d2142c6928d8108ae0d541848ddb04e60c0c3fe8791091e041a036c0d91bc6158c0028d0d014a355408f803d197a37ac00480b503be410c3de87d100da360410280f10a6e17bc0de80bf043a45a4065406d800a34346f580a51aaa047c82187c1042e1fec6f4806d046605f2078c44516963d5a06cc601014a00f465e8099000a00248d9805d09322e84a3d90df0b8611fc266845704520e9c49340cb9a52030e0c28bfc814b00f465e8009014a077c863897c814b02946f48deb0ac6181491a8de3000a34340618d29023a410c3de881f28a207da061c03d197a511c0f9803d197a014430281dd025a158c11780990012417429b80a7874e4002052c03d197a002404c8605045e1ed492a80350046197403dcf3f016e0e9c43c403d9bd6001468680090136011401e8d8101e6079c006807b1aaa18141178ed31ef2378c2d580a51a524be431283f2814b18142ac944703ba14dc21c8313219e27f48cc407b807a36040028d0d03ce00346f5811f042e05f4119806d0f82410c0d68de30fbe3b4c3e98ea880db1f8403d403d9bd602640028d0d00da2ff40788eed1bca13fc66f803d1aaa07943fa80c3001a05fc6f1403d8c0a3b9400681df007901b67768005014a378c0f8806c814b37946f581851a52173c0028d0d0b5613c41ec8ded1bca123c0028d0d0b5601bc11b80450116002408e85cf045202949228c5901960de417990530f2e0ef46ed827307a902962d58825102e18b42ef406d800a343400681df03ca355401ec60512fa00d4a3240158e5a525a006c00d17fa37a401e800d17fa00540028d0d00da047c6aa8de9008a0d143e4400d801a0014686806d023a34a41228de91bda0b7c6ee871f152e06342878dea801b0014686806d023a34a408f8d55045609146f4809b001236b417580a5064217ac1948ddd06d60ed42358ded000a34340c681851bd636042878627152e41bc38c853d001902966f682eb1b5a0014686806d023a34a40098de901ee011405287a90fd220fc14c813d031a37ac2878185078e178a036c0151bd20014686804501b237ac0538499022601b45fe8cdf0f363d4c0a385a505d6018c263406d814e3bb400a80a7000a34340228129028e1ef43e88499000a34343da94a1262e35542f78cd72466360410f806d1bc104a66f48de50a9e005406c8deb014e044c24c809901ee00242d283010cc637b409481450b9e34a42b1931704661b6432880ed277e37747f2871f106e211435741459bd203dc06c80a7002a12646f2854f0b4a04a46f68301028a1c6438f8def1bba159429a82df19e505166f48de50a9e03646f580a7022603dc2bf8837107e1782094cdeb0012189c2eb8d8108ae1ed41aa8d55030a04a2089c4f7020f3bb46f240a781b237ac6f480f7000a34340228de70a7a029c3d487c1028e06fc00a80051a1a01146f48deb1bce14f40838bfd00ae169407b80a70f5e20f42a685790bae43748268de4820f14443e440d99bd203dc0028d0d008a03645fe81071bce408c8c0410781b22ff42ea80151bd203dc0028d0d008a026c7768de5040220343cc879b0fa23d4c0a381071b02001407b809b1dda37944068499013218e4a3283f3048d041e6f480051a1a005425586e90c4a0fcc5cc8cd71aa903662ea8015095637a407b80051a1a015c0cf8d81031a34a402f8de50a9e03646f38499020e011461092f8820f) (q (ReplayFast.packedGroup 6 0x4694803d1bce3794021944b001636040cf8182808b10949d74043800a343401e8de70926154c0048b4b104220944168ef30a520d9ca7686b11aaa378404a900f23fe1b2c2128785058d00d66948de5007a379c0028d0d17fa00fc021865b006a512a021cbfd000234a46f285cf1bd613540058d810c7208a40028d0d007e00f46f38de50926154c0218de901fa01f43cc87a3103e20ac41e949917a614a42bd86e70bde4c9c6f740438016360431c82291bca00f46f380090aba3b942c585ef1bda2f4c012882f12ce3e041bc9498806b20944148ef30f4639149d840019a5200046f4802d8016360400480138c764e3a000c0051a1a047401e8de71bca124c037800b1b020244004853d0a7632f46f1805d0fe246cc15e81df040a355410e801301fa040c5fe8ddd033e0cdc19f8deb1bb636b42e7800104e6414a009c21d1bca002c6c0803d1bce004c7bb831d06aa08a4813856b1bde0d741b18ddd066e376a009c21d0ada0014686803d1bce37942a9806f0016360404893b10b9e37ac114819f17fa080401f807d024205d43cc400d8a7e038a005c049007a379c00585531bca15346f4800d04663b4401a817a801b001411b81a8801701246f5800b001a017c6f1400d809237ac030800b802637bc0298de1043601246f5803d1bce02440028d0d0012002c5fe803f01f24d8c02d879b0f3e0d6c6bf87a70fc637743cb800d025e08bc65e86271aaa0cdc6f481e10fea4e546f1400b802637bc0298de1009208dc0028009005a002c0218d7f008a1e5a005c0491bd600f46f380051a1a01ac005806f1a5237940348de920c6378c2d5853b00d901a60378de51bd6001468690631da2378c91f85ab120900b60248237000a040407980ff1bd232f46ee8093005a011611981a88087004c6f7856b00a6378410d80491bd600f46f38091000a343400487b30f7221243d3880b0fba003465e809300a2010c0ef81e101663554190822f01da0dc44028ddc8087086c01e8de7012221243ee8f5d02de41543128ddd0f1e37a2006c21b000a34340f3800d195205bc12183211bba11ac00b401380a6378410d803d1bce02440028d0d0dca0da40098de3008632f402280f303ce01cc02d90631bca01bc2498cfb21c62f1c3ee816f1bb9016e034805a80e7004c6f180491bd6017e83181271bc9016e7b493628087004c6f180531bc20da40248deb00122d2c8318de500de010c6f4855d272a330422283731dae161a021c21b007a379c04880090202189c03a8f5c8027014c6f08369043601246f5803d1bce02440028d0d095616ac0218bfd0026002c02d8cbd00be25ac71f890480db00f46f38491000a343402684bd102a206c41587c30a4e051c2f781df03c23b9c6aa405f809205aa02dc53f1811004e0248deb00c200f46f38091009237ac0298de104360da40218bfd000a34342d584ab0026040407980ff1bd232f46ee805111d637b416f86351b5a19fc2e48bb2802700f46f3809104360da40218bfd0922001468685ab009a3e143d990e30f8220647c387dd097a14fc65e805112d641740ef832102de410c6ee8013233e128c6ed404380d2142c07c8f690085014e0248237000a06bc0028d0d009237ac02d8de30b5600f46f3800900a637bc4b8900f197a025429f8c09023e3552029c0051a1a016c6f1804d046a0024029855d205a376c0248237007a379c1b1805f201a02540498d550412307465e88590a7e26c202fcddd1bb600f46f386b30dca00146868deb1bc616ac6f685090e362a5c88685c923ce29da02dc2350012014c2ae902d1bb601246f5803d1bce418c6f284931bda009427e900f201a37bc8ff8ddf06f237748ad871b24f1014e0248deb007a379c0028d0d001237a40068627197a024c8078def00a62ff401f80590a224d8c5ab8de30f321c7402e8f951bba02dc8cf90850642376c6d682730945014e0248deb1bd200240068cbd0126403c6f780530202189c02d8de5007a379c2498ded0e32456c7c0883717fd016e0048093201e37bc11a803d1bce159c02d80ed205a0d541b78ddb1bba2ed438e883b06ca210c6f182c90de1014e0df8dea809301246f2805300be209c6f4405b807a00244b88235205a47fa029c009287e0014686806d17fa00fc07c807d0f321f443e3879d00b600f46f380491bca154c0378091001a32f402e80531a52047410c8173109201cc11782351aaa378422a8fb280a7016c0068cbd00ba01246f280051a1a01b45fe803f01f201f43cc879d046601cc10b805280e7024c01e8de70aa601bc048800910920d542c080ed1bba15ac6f780c9233e376a036c05b0012017c0068cbd00e601b403ac1df21bd01ce2f3816c80db017c0068cbd1bd2040402d86ad00ae01e401e8de700923794249855300de08dc048806d1aaa08bc039856b1bde01d46ee8bc71bda52647c0853880eb0d7438e880280e7024c0808079007a379c249855300de0244004862301da17bc1aa87b30f76033c7ae882d10521f8c29384dd03ea15d45e388031bb901b6049800900ae00140d890df016e11fc92682771e1e0a22006c0051a1a079c006405f801250fa02dc00900b61574036858680b700f46f380491bca154c2498de300da016c41a879b00be13740378237012237a46c281010a762e2c5fe87cb0e2e1a040028d0d009a) (ReplayFast.packedGroup 6 0x80c7d38d511a9635ac236888d115e0a5471688f88113000c007801b0eae01160fd81fd00521dfa007c7670eae0244045808f1992166473e800f1e421f64766889d1895003e0458091011e33248ab85988007011405e8003011a022c047800f045e08d42cc8c8f1e163c82007c0bd008a000c99b87670eae16648b387d90eaa188c0458091011e3324075856b0ace2c2c67c8cef001e1052022c00301160244044808f19920c2c1878599008a071405e8a048113022418780bd1df1022605e8003198a03140448ef8818b05cc2b187570ece37c2044c08910020c3c86c8cc50aca071486840bd888a1d5c00d8250801f1a0c67b4003888a1d5c00d82510006006c13b84450eae0234048808f001e1854a678f57067a3be46b0400f811a023c00790f111d2441445b400f811a023c13e88e6800709dc05780b1088a0c843ab80bd001e000c0628089011a024404782c705e63be46b0833b066e0b146a8817f1ad6198c20a829b0fd2201c1c78a5b125a44044b442c581121d5c13b82f3088a02c405782c7011a024404782c512b2134c4bd42f3815e11143108fa505930cf430f842d08ca03b2162c089088a02c405782c7011a02440478ef91ac20cf4a6782c4858f444418783cf085a119c05342c5811a024404790eb12810af64ab90e9001509de0fe84450eae09dc3bf42998116023c196414982920a6415ac95f053b024475b89528533006c0448409053222dc85380c711d10a6620385e90517023404890e91d6e24e2144d31510d109fe01494b884fb441445a4277803600a212bc01b1189095688288f08293006c79b88c50292031c4784149803610cc22f8c6b04aa220c0e6937521ea188421687890f2e05243648c6884ab2314046808b005252e4495894484a300a492b41898e9e167c2cd859d04562a140c48038835306a4761424b8b1e36e2124c3ed0c32118c3844247a1e6217a103c20702350916854811a848726fc528823f154108b660e80b9137a26fc4e385711ccd08ae01b86db0cbe08aa112c097044908ae18682258d9e37f436942219f3228e210fc3ad1a31015e2e48057222d087611487ac80ff213c9b6807e842f334c41142079f4603fa102c6150c5a18a411b85d5042638fc100c09b267107de4a889ca83eb1b7c6be41f39f3203fa0f8c5750daa11ba02fc1cd00bd07ae1ab8273230d079636d811e837f11147ab41bd992e111a0ddd0c109ad06be2378f9906fe0a34a31834a835b160c25641a9887218548e681cd09324c5c48b931a82df086c0b74189888a1c3a0c1c43914ad045630c8fee80270454009417f8c9e52f20bec615120d05ee36b898c82ef00cc5cd4175853a0a2a0b9c22d1c3905b63bd8e4282d727fc5d2415d8eb210d20a4c26304a1051e33e82b4828b0ca40f7412f97860bc4759412d949a0e1c4ef41298dba4a7c1558d4911ca2a641d28395194a4652093ce9b19e5048621c842880b73c5c043805b04aa259a036c06d19e503f694e86e1283a17c42af8fdf01fa4044a2d411fa50a12d432188908237494c50640438e0e1dac68b804282273d3c390853b0cd1043e14a920e820f1d64936410388ae2e543db41019ade11cc53340ffa4a628fa07ec43d07520f842f840f993aa3a644ec40f782ba270a079cb0901e32e2427a8b8281c7246450a40d9a59607ba030c06113a9032e21e8f56819324cc6fa40c385f207aa03ac61900e902fe33f86770ca6469205cc9cf138a148c4df40b59f322912059c01b13f501ee7118a1c80eb01cc77c80750c36187490e807b1bea02cc7fa8e31014902ce0398ef900ea01ec6fa86dd073a487430e84cf202e308c052407b8c3a1b741ce8889243a01ec03987590c26383490386410e4e405a03ac0750dba18dc398856b0e72179446682dd27b618743e740758dba18dc39c83b10e62187403a40a9856e27d203dd2bf00f5029601288ad110a267c49b8bf912c101ee31d825704ce1864946807580e6259c4cf893710b62582039ce5b283d01b636b8333178501ae1bc81ba80d309ec6cd40619c4a28aa02fcfb5085d016e1d790ed0912122c895911b08c60df40888c8280870abc02140538556120a024c433060e116c21640438c9e1b641f591910cf100fe36a918a807b00bc04b801d01320ae436d86d2806b00dc01182b8805b1b6c738400ba4a62ad2004c60f0589000600094591565001613f86788003000483180091bd600b46f48001007a379c0028d0d1bc6013424885030a7616ac25e8d3b103617bc40b85e30c4a0c5a004c00b049100060058d81000206146f28bfd09aa0014686803f001200f46f394fd1bc900260058d810002001402180491bd6016c01a8de91dca447477081370016360411280051a1a00240bd9159003e35540f280b5197900d66f280491bd600040058d81008606145fe84ff000a343401f82250b96173401e8de70926154c037809101fa014c03e85d70f321e6c40f8f53293205ec08d878b006a052202dcde5009237ac021800b1b02000401e8de70aa6189431d8de909ee030c029c00b1b0200f46f380051a1a00fc07e805900fa378c3d1883d0af214f43f88cbc8093002c6c081890001010e0058d81000206240058d8104ba002c6c08001044a48a46f58ee1049500d632683bd0e8100066f2800b1b0234a401a80010b9e067c6f54001806a))) (q (ReplayFast.packedGroup 6 0x3c2dc91ef05ba36c432a8d9b076246cc97b822102f347540bc43018e060c72110cf750762074403a801b02a24a347fa8221270e111a0bcc09504120292007c2dd00e61b749ef911d1dd6089c0d388891cb236c43a7801905ae1cfc7188ee7014a003c7ba8b0f02f21c0c7fa422783a631ba110cf75039e259a0e9c76b0ece01cc00c87490dba4f7c33b86791cb212ac0e982210e661cc416e830684431dac3b3875f00ea006437290d5051a006c180856d0442089c54e8f2b1595089e86a822710822b72113c5970c96475c50183ef143d088651381d59ffe282a0e9c7490dba4f7c33c867700e6074400d91d5297246940dec1d3037907460e8874903aa1b7433c807505be29c40a541d583a21dac89a41d180e6089c36e8fd7098201d43ac8317044218341f8861f243607540e8839f062600cc39993910e7219cc382811117390c762ae8730862f02544c4950e862713041f8914b02660752113c6dd1fae01cc3ac82210c1a486c761859b22aa3a8c8af422180ea38148c740698036281c155828d00ea01a44e082270c2e12b411040698dba01d400582ab00360c4c5298a9b00d2507c3288ba3199d01a61468a0713ca3e6451c80691e4e112494d83d503620edc2184313928e1b7460d8019055650ec73086e50df631548ef8abc860f0b44396806a8603133c16f82dd0c91048e3ac86be8007000c09142f980063d7a067c003019d0bce0018790858b000c7b642bd80063d1215acaa913c20bec51b41e98c3607a2150c1b50a56441214ec9e7159a0a745638bc1046e0e1c6798a9d051a2eac0978f9907b60cc44e18ac5147604e404d91a6853b2b344f38bc1046e0e1c087829513863e641ed8331147604e404d8439219e12b421c89e7159a0a74563801b14120a541c391ed2316244c1788449003231148f4922d08590a762568ac5153a2b344f3812f8aea4b4467986e5051a04ba14dc0191a6e29fa14ccd751b3a170a145ca29144a176c50e4289a9aa1dcc1ff4287919e0b5c3b38c8084ff2b3c8d58a5884fb0eec18f427781463a12131c70507321cca12fc6dd11ca0e749c44257941600645608a3d24fa324a12ac62d046e1c941bf92588123117c0488d1c84a31854689424794b20e1c9f28a26842b494c54141f985421b643288ccf03f23b2a101c01b24a6282a0fec593226649ca0bfc325065236ca0b9c173064e0ca45ac4173967e0c945a04149974e2b1a090c3b3151103f62ae821481d7186456c40c78dba3f5a062c4ab1cfd02f696780188173098c30994a7045e1a82048c45f087e097c18790d9015e10b411783a6811f1ad4044408d876e0482036c6fb00d9022e6fd8c191bed02267268018808b280c4d980a313a500a699f8a031366282c4fb907113a5003e05c9369121a369a004c07501f9000e0018009003622cc04440038052003c001804521e6226a001c08b011e22f4022801b00060234123811a811b00242058045005202344b688d3116648747979127001617543a48d832656258a046d0f30053000c43080030036217c0a48867001e21740148fff070e21f4048808f051a0a5443a8cf31b6237e443d40298006003c14c885c801f0024459801b001e023404880bd116e43a401440bd817a003c4ae828b127502f60078003011a024443990e910d902260018149011a022c43380bd115d011695f8008801f003c00181490036186442f88af21e6046a007c00f0292023404583d3008a0224471843704fe02f649588f68113011487980090112011430c91e11c464b1400540898c32234c022814921e62322022c3d3001e000c432843704fe000c436886b051221c2007c003001e006c063885e801f003c00d8619018e046a007d0f3001d00a600d88b4801f052400d800e80130ad40a488ff0006220c046808b03da43cc09c8973240a251449582568007000c00488ab0052052447f808b011e22f44d180751306449412b4009800601140448009017a2672044c003011102f600181df066a00a487f89830eb2105a044c08912bd0116001804511e10226001829c8053000c01488de808b000c00d80c7118900a60018257000625cc01488ab0006077c19a808d0122023c022899d21d6260c49a84d312be440430791ef1345011600180c711e20ee46f980091306257c7bd84150ec640244d191471d060f5c2c88595095604e4a5a89448053000c046808f04aa0c8425680031ffe449c1468cf31305000e0a492bf08163b842f4800300520a2c49d8949121e0f7c4904029811a024415e40038036000c21c875704a1003e06388ae8007011400780030ece1d5c04480291e4202f4047808d1ab6331400d86bd0bfe1b141018fa71a86356423688e3220a22ba05ec01b14964c5a014c0450006003c04480290f0e08d42b186230c1e519c047808d1ace203c6a98c7b082a44b43448d5e8053003c001804501121e1c047808d1ace006c05e80290d9d02f6046808f0cae10548968d5f0d063592044c5630ece1d5c73e86c91e4208d4a65949e808b0fcc007c01b00061d5c00780450112000c3b3801b011a02440478d611cfa0dd405e802922d502f6048808d011e358400180891e2a0a1c3618d57217610543b38757011a02441f48d770d0e35ea044c003001e1d9c00d8757011a02440478f21011235846b88e7d06ee3b3444e85ff04f6) (q (ReplayFast.packedGroup 6 0x1dac3a486fb0dae1b3489687670ed6006405085ed098a0cbc17a8e891a6e32720cfc76702c604c405a83b90ed600640508749033e1bec36b86cd225a17b4262832f05ea30a20cfc5930032470457140b58ece02d434241038e921d3408140b58ece1dac00c87490e9a02d454d8abf0aea067c55e864b0dce52fc4f286b725a20bc462a840f0295067e0dc81308323028478840b582c602d499a418581024c1a05ac1850956058c09880a1199e1d9c2c983b90ed600643a491c10cf60a347b389cf21ea02d20b1c131077206143b3876b003202843a48aaf153a058c25584bb158e06442d4867b051a3b220b1c767153a1dac00c8749033e2b2c0b18acd0dce15d41af8ac7037a28ec87a8d83138506f641894bf13cd058e3b3876b1b06270c0b1829b158d058e307876b0ece24cc0b180be833f1d9c4aa8749033e2b3437d86d70d9a14bc7b186211fe9067e3b388cb1539061609887670ed60064050927d030a2abc51283b90b5a064654e84ab09762b1c66791c1159506163b3927d014206145118a27143e16b425584bb1456333c98241858ebe1d9c3b58019026249f474a81850ece02843a4819115722a6c4658abf00d301a46d841918ece064410a9315153d06460c2813107721d9c93e876b003202843af874903222a940cf81bd0df61b5c5de86cc837b232c572419f82de1d020c8c767026206141dc927d014206443b3876b0032067c36e91c11552232c575419f8e923bd20c8c76724fa0284725418582621d9c3b58019159e4ccc322864b15b22b743b38acf001602849888cce82df19143258ae282631d9c00d811b1412281c098934f141d04c63a494bf0ece04c400d8a150ed6274c0b789f9070e046c00c89fb0d5236820b7c01b0ece04c45038a090b261dac00c80a10e9a392c00d89d3267e038c32586b705e2103c50941318ece006c5038a0901421d2409881fd141d04c600d8767014203960728a08820744243c1887881eb2b2c671914881431d9c481408188be30940de845f04ca096c1348229000202043a6840f1182339c0eb80331b2e0c62040c45f184a10cc3c48cbf0439000600082650ed61c1c3c4847b08ee117c20d8657055e040c4944001880a000202aca41052a27da000c0010db24a7c6b484b904ca22c402a82ed0736115a02ac00109722f0c1348cf30ca252fc36c82df033e0644484816f223a04c2000c8cd0032015421e83a10db60d3c87c846108c61fdc086908b074e223c16785670001015646680191eb61ac400d846b03ba06144848e35010207cc176905d00aa338415c8e4901ea09bc70b80a10ff107ce14682790d8622e405089ed122627ca040ce3505de0b9c6e4905d0d8633840408e16830b0774466801b075a0e6c23e81fb1b9252cc66d80610e9a061475c82cf081e008401981f3016e11e49e189d6830b0bac0c293f283f7006c01a82d103f600bc00e82b883f7233400c84e920fe01aa0f9ce010c3e4f220eecf5b119a00420e9c5e7294244da090c40502410746023876882f310140bc8229260d073e10f83a6837b187c3108179880a3fdc484416f99e619448908eca80b7101484b805b222505160a283da82d31d8443f4129819204a20a9c25f01931b8406494bf0ea20c0421b807502a503f607e822f1dd1059639981690f1105760f9811a82a733343114151a19245bc652414f98da00120a5d25314a502fe039801b00ea001400c80bf144627d4517864b02c228942c98f31200e02a42568a16817f1b740a7814b09560c0433f828d003601cc03a929f1b363ffc08d933f13f2231c50480bf0b2647041e089f7095a073c4d98ff5207a21ba0a7c005003601cc03a86dd253e002c0348a0713ca2af45298db10772192c8e0874f0ea21d2413e927d147212b46ae8cff13823a9c883414b800a01cc03a815302a216cc6c1814b095a05740a78f111595057678889e682a7006c9d985ac82a31b743a48d38829f192c788827d1475052e1dc89c31ac6338a067c3b90c96470413e85951479029618080ed12ce1ccc1b78788813f08bc218406784360d6c0b787e3019d003e56e89eb277203fa002c00f03a6074403986dd00ea006c3ac93df2722034404f859b2972019c76184c3037a3dd40028038813f01d400786dd1c0a1ce2007c6dd03a6003c0ae809f23aa019a04fc00f02ba1b740e9830127be052c0398535044e0294033d3df029e195433b80670cf1003e36e807503a60c040a887310dfe4f7c1138073019a003c0b281530e4e3dd46d880670ced003e04f86dd0296003c104414ba10a04248d9867e801f01d403982270dba0c049ef853502a23ec404f800f02f20574337822d063603340fd81dd0fb20694452814b09860882116c6150b36182431081fb246e4f520aec01b00e6074411386dd27be074c1808535013e05e4116860d0b3652e43048ec3037a111c20e84c325ea0572116c6dd0602089c03993df0a6a139404f800f02f2435403986dd27be0c0429a807502a238c43988fb1045a192471b82df029648dc33f8655113a073c3894179812605e204fc6dd00ea074c18081510e621bfc113807303a2085c06d80cd0e4d003e36e807503a60c040e882e3001e085c16e8b3905ae036c3a793d90e7d003e36e93df00e6089c4448e5900ea0c040a8800f013e3b0c86a400f80e6089c36e83010986) (ReplayFast.packedGroup 6 0x3df45998037292e1be418c41fb8eb21d5c3ad84c505ea2e0a05cc02b0172140427a94f9170502e605c8b09030f0b8c5b940b980561d643ad84f309f202e4089c4c516fd02e601584fd09e6134404d87750eb21d143a187770eae1d6c3ae94f915fe2d0c5c082d90bda066431f869f169e2c9c1098b370d0e079c3f640998eb21d6c262812d0225025e3ac875b0eba00bc04b801d0062024c26580b9057202640968113163104b63ad87590eae0bd2089cb43064e2d6a04cc0b90eb61d643b980970e8a026436980250056227c4539215112502e606f803109ca1dcc01280d100561ddc1d2901b0b120b7ca8440b38eb21d5c520844b14c1023e5c78b090056542481b8507170502362898b7e80f7184414c402ba4a600aa024c647022500ae059832f009226f40158a4d00f61114370808d146a3b8c0d7408d830e2a5c02489bd00f637cc54a808d1b4e023a046c049137a01ec6f981870c1e073452e808d150e0acc50e890323c20bdc318408d809226f49a5807b830e2a5c0158a4d13be45944ef802b030e2a5c096807b051a01244de8cf3152a023451a822705fa1dec28b8018811b00ac0c38a9713be04b47f9813900f60a346798a95009226f4537843924c212b48678da70136151c35a84ab017901ee0c38a97009226f40158a4d1f32462c1958a3508920bc404683d4809301ec54a832f024e012203dc049077600ac5268187152e1ac46fd8a7b07ae04e4537807b150e4b342ea911d21a901ee02483bb1bf629ec1eb813914de18649fa86fd1505012651a8a1d0092277c03d877b2182061c0158a97149a4b5c54383b91bf629ec2f3832f110e29bc25590cb19e618646d3407b830e00ac54b8a4d0092277c96b8a87077237ec53d812d03be29bc051846f065a112417886190c3a109c2164049865e10dc1dc8dfb14f6077c48e86e100922a1c30885e70532008418582a30f2501263708437005629340c38a97047e0f54146847309060dfc54a8e4d03f60d2a015c02b13f601244de80b900f629ea05cc32f005627ec10f81fd146a01244de8a9514de02e45418f2514fd02e654a802b13f607f451a83bb0172277c306859b07ae4ed409c8e5283fb10cc0c38a970172277c01589fb009226f448e832f143a478409c8c7914de0acc54392d322a606e497d8da6817300ac4fd891d03fa2a541978091024e28d2024c32f005627ec024821f1529012610e8a3501721ac425686e1044202e410e8a350d62012425642218d622a0c6d38fd70be6165453d421d830e2a5c21f802b13f608744ef832f04422a54113c3bb07ae4ed47cc813903620a3417e801925224b3c3bc931a844300ac4fd832f043f06e450e421d805627ec1dd8187017210fc48e83a107ae3e640fe8139051a2a541c6902f14de0acc04d80b1061a33cc2a484ab04a20bd20fec187152e0cbc7268bd703f734b400c40b98172198419740b9952a42cc51a86130c4a061c54b832f0c32041c54189df14de369c05c809b05f60cb42a282fd1a363b1a0e4c13917b5061e197891d039203240c38a83143a006c84b8073000a27ec00c8a95054a29ea0e4c32f0392277c03981528393006c4fd8321030e247450e832f212e01cc0028019152a038c0678a7a830f02cc19781c90c1e061c4ef891d23de425c03980050872006454a80e3146a0776325827c839328744de832f030e388c0028a7a837f192c0b441878166061c307924a830f06fc51a83bb0392061c19741c982520cba024c1c903f61d4c48e861903ba0734307937500922eec2b1862101d907ee92e81bf03ba073446041dd805627ec4de8a8703ba04e40a08a7b223a07e62ea81f3856618a20eec02b1fe627ea0dfc1bf065e3f740a941c980120cba0dfc075065d029e1e68a4e812b0c3c21c86db037e0d4440083a30552025471c8099058d025618784390db606fc1a882a910020e8c04a80a6837f10e404980af01620b1c053c1c9038a029a0dec2d9131d028631480a1203106469a08fc682631d6436c8e0c81c71d9c071801b02622824501931513f5038e071819119e61d9c034861901c6064436c807524fa04c400d8743051a0aac66781f909563abc706816305e216c40d98cbb1d6630420c8c1910ece04c419782f51e2506463b380690c3249f43b580190ebe289474a8ac681c71d9c3b5801901c604c400d8191141e4cfc8b189fa83231d9c03480e30ed600640988191280228ac8b18a1c81c701a403a861900361d9c3b5801924fa038c5758a1524ea28c2071c0690c321d9c3b5801900ea006c0de8a0b01c64cfc5cf8a02837b01a430c87670ed600640c89401144e4b6c50f419180d218643b3927d0ed6006409883b923822aa45659315152904c6034861900361d9c3b580191562281c5578a2302622af43259332826304c43b38a23003606e45034163810212da098c0690c32006c3b3876b0ebe006493e8a0714463a5455c40b58c2606fa050c56f0d4501a63b380a100d2288c50f8767016a12cc50e40b58ece3c4451240698ece0284034800b158a2a8405a902515b102d603487670ed600640988ac50016164c93a8add0db21d2433b84ab032101a63b3876b00321d2405a8163153601a45f78ab8833f020492c4163816a058c050874903fa058c0cf81bd0ece1dac00c859302620ee40c884bb23822aa20dec19f016a))))) (q (q (q (ReplayFast.packedGroup 6 0x1ddc006804d032e019c3ba821300c6068c037802b0eae1d6c3ae8295080a281c4d989f9161a455c03e805880f300545908b230652001a037c02b0eae1d6c3ae89e5124a2ca42ec89e680cf01340ce800c80b300545bc8b6508da2cea026c7590eae1d6c01584c5043d010600a94e4801b0034033806e801b01bc02c800d009a0102037c06f00f22c1a037c06f025a01e48318b8080f3003400a87c50c6e542a037c02b0eb21d5c3ad876f00561d643ad84c507121d5c037807880fb1764380407996fa2dfc27d8afe80830054a85403da2da2ae2006c02b0082005417487590eb600f403c8aff001a2c149288497160213e45844079801a00f45828505161100f6006803d00f22dfc1148b8e80f3003401e81fb0eb21d6c020801521fa407201ed19b008200f2031c7590eae1d6ca778ab88083018c006801500822d8c04c807906463ae45ae4079802a00340318041171e02cc16987770ee6496c05c404180c601e40208eb900fa1d5c3ac801080fb00545b38b4906462d7a020c079002a003404b950500c61ddc3b9808f08d63ae41a580b916ce2d245af804106ae539c403879d00fa53aca84936d1705023e0318eb900f2005400680972a0a018c3bb8773069602e45b38b4916be02dca84808f225a2e4c8c28b8c816f005403187770ee601e41a580b9012e2d240069505216e1e647ca80b681731d643ab8222816f00543a18b6716922d7c8ae80b903d61ac45c9840d06f6394468240b380f20054177407984f2018c03c4097812e0b4c57e409780c62c243ab8759002a2bec0068b050e3e2b943ae87770ee62bd492d935e80c7025c031800d016e02cc34a8b8f172603c45a482d316e503c63ac875b0172141c070c4c5170502e602087570eba1c7450a835d0eb249a414a8ae48167003403180b2816f018c58440b3aa1200aa04bc063002a2d9a031c063001a025a04ccb4505a62dba04bc7590eb600ac11485130225018e00687590eb600ac114806280a316ac7d1400d80a2003400a802b05d253e40fe87590eae004434a855b005600543a287770ee616240858eed06a61b342c783f9011b00540b98b1516220c8c5894051811a2c245c8804d00a102363ab875b00df18dc2f6406780561d643ad8051160213c4031c4c515fd014601587590eb6142ca7b404d8ab600ac8278250807b0054174400d802a1d643a287430eae1dcc3ae8051001a018ca6f8bf105a61a7c00c808d009a00f462486d306420c240338b89171a2c245b38b5500de154c07d8359012e2dec80a8b3d043611b415e409780a2003416987430e8a018ca6f869f0eae00643c3808c80cf0cec2af84ab29ba1d743ac8757026a1dd43bb909f1af22a440fb404d801a018ca6f805105a61d5c3a187450d3e0064046855f0e8e1ddc38a837d13c6019c04b8687009a2dda04bc00d00a20b4c3a1874500c6537c34f875700ce006404687470eee157c38a89e306fa2d34026c4050099019e028800d05a61d0c3a2806329be1a7c3ab8019011a157c38a837d0e8e1ddc4f180d716122dec2c5801516ce03ec03194df17122fc45c6855300de1d643bb875b0ee61d7431d900302a22cf40ef8066811b2d445fd404d8eb21d5c5f986a5016628aa006c02b01e60144015800d16120944116855b0e8a1d0c169804d0d3613aa026c18f166200545b38b5501f62fd43c38b7a801b0234028802b002a1d643ab850d0022142404b82d30d022c1c57b818f15e24f3c0d08aef15e6047410c8585009a1d643ae862525ca3bb42468035160603840068af906762bb2046c05115fe2e0c04680978eb21d143a1875700220b4c34d408d805609445c082d3031e2cb400a8b61169e03ec5fa878716e901460288afd16d6018c5b994df16da140401540798e862882028cafd16e6143401540158056025c028807906e203c40468569209e088457f8229002a3df2046c08d01e201e43ac87450e861d5c34f80110e5a087403c87590eae03c4008872d00a200ac27c80b7160901e6028807901721d643ab877301320b8c0c38ceb00222dca0c3c0b90eae03c45a8801881e3061c04c40b98e8a1d0c046869a8133014402cc7590eae1d6c02c408d80a201e63ac87570eb60b6402cc4c505ea2bfa028c7590eb613140468eed00f200ac3ab8251045a17b431280511a120164289822916fd014601587590eb6131412880510eae0e9404c89e5181a279a02ccb8d171e01645c1409980a21d5c4f0408d80561d643ad84c500f207f4078405180561d643a287430eb61d741908051006a0b7c92882d125ce13a407940518642023404c805101723b440118265203e2bb2132c0b91da2008c82c802b04ca143480f8b1e84cb407c58c42518a2a5402116cb810a1a2e4205cc051005602e49ca80f381e607f60fe863d160107f6279850115fd02e658f8b1b0a022bb2028c2e3162e014480f40998172026405bc2e316dd026605c808d01320c8401580b7160a07ee5c28501171d02e60468099064200ac82e8be3016f042405b802320c102663ac875b163a02642628b18813300ac2828b1e811b0264190802b0eb21d6c05c81fb03fa13141108229011a2bfa114c50d0a0a2c12110c7590eb61314015875705c6087e3b78b6a843b00ac3ac875b170a1414a7a41fd80561d643ab875b03fa53e43b78b7c83fb0dac04b8ed11dda) (q (ReplayFast.packedGroup 6 0x28ac00d8a0f1b7e3e620b9ca6102e651d4371417382e611020c1c9cb0baa060c50783351f5e06b20fec9850312166c22041ad930a103430a911d0e7e172472a81890956026c1e5854683070b5473b414995ca2a9420681df0292060c28c8c47032b175446541838036283c42684ab1f5e3b0a063c4ad009710e404a89ed03062984025800910ae183c07d8ae5070e183c0e68439178211bc11b84490fe623b2025c09513da10e400d8a0f03062b1c5308597032a11248c58a2b15ca1d9436b86fb018e093461b804b01c601ec32183ee832b006c0c18a61158e2a945078439035a2b945e08195046e184c79481b123a608320caca6123162b642ba88cb0daa17540ca874b127d06b621c86d7018e276a0c1c32103062b940d686d7018d060e0c181fd0011060e552845f0c32060c10ac0eb032a232a0fec45f158e10e40fe874d0856080e0d88f2883fb117c4c292fd02f107ee36a8f9c83d318740f441f7886e32fa0f5c779095107969298a54816b1864004400d801a02d2065c00d019507560068e12833b00341f44197801a0d1a0c5c00d1c21061e0068f5682e700344bc416d801a126a0afc00d0b6d05460068a1a8263003492b412d801a0e4a095c00d2705047e006816c823b003477b4113801a3c7a087c00d1129041600685a281f7003489740f3801a08c2078c00d0c0d0386006949e819f0034a5240c7801a3832061c00d025502e600692c2816f00344bb4099801a3cea047c00d216102360068ed680fb00343bf407b801a1d5203cc9b313ee01cea018a0880d7018451889131455018e01b80311a2101360069293151500269298008802b1aa4015400980c60854004801515a22b5c3558a9f096a013490981e515a9002654f801515a212d41468009009a111436f83a506a6026c81e854880c7289c00d81d4809b006c5058a9f002a2b444f4829507aa1cf4539866c802b005400480631be6032456b804d15a9018e00a82ab00c60054358806b04be2b5a035c015009b393400c82ab0dc2002422286e723be0bc41a5837f0e461aa410a401593d2013451e801515ae091c004843f0036282c4f4804d147a005456b8227024e2b52026c009009a117c040806b096e12b2035d0ad00110136004804d095a4bac10a8a9f25e62ac2026c9e9002a2b5c52c8a9f001204c40978ace802b003400486dd002a01cca06401592c2005484b8018802b002400a8a59018e2ac44f4801b00e6038c505804d144d005636e801b141628f41dd89e9042a289c22591b115aa0e040398019196a2b42004c009011e0852004c099011a01ac56886d912c20054004801b17ba01e42238fb700f63444261815f05624c6203dc037062a480a03cc5e700f501ae04c808d00f22b5c4e2807d00d6043c4f486db153e0854355811e813301f40468a270772271400a8ad51bf62ac404c8ad115821d94059d1e119da4c0204cc015011a01e44e2807d144e0ee46fd8ab115ae258454f91e1042a04e42b982750956130c8a98d11253a27a204bc5730055023e0468ac1138a01f4558927d0bb2387a046d2bf002901f600d8015257e282a03cc01500124afc4b08855002a01d495f807915a101ee115807a80df179c03d4015a4a6002452c8acf002a01f44e2806f147a006c5058009019227a413f814502820014558407d95a200544e28f270892382403cc079042901be00d8a0b1d363e6400a806f15a20a544f486df12c2085460d8079803234dc54f406f881a006c00a930d003201cc56a864b04ae01cc094800480d700249298a5880cf15dc317406399e62b5200ad2530029016621b8d15085a0edc0d880c307a90056004801514b22b3c56b82151b56176c5604015a4a62712004c21524a600545688a270036282c9589253002a2b4400486ab153e12d492e8d37242600641408ad4802b494c00a8a9e809b033c56a4015a4a600544f489c500121c5c051804d159e15d420281850b0a454c2558a3d13d2333c4d6824b15aa0bec665404da4a62714004801513d21c5c23a8ab11f1200aa00ac4050d2d00269298ad70012080c9298ad104160052020cf3d0031005692992b28013494c56b8009000a494c0048961003601cc84b8ad51cc200643258256800f048c003401185b201aa006c7590eb60104262804d00b200343ac87450e861d5c00a806700210056026800d00c600ac00a80590e8a1d0c5c184f11712019c5994063809a016400687450e86018c033c2db0d35005602c800d0eb21d143a18757002a01045c880110d360b6c5b8404180b2010200ac059001a00543b980670e6601bc02c922b002a1dcc39987590eae1d6c0158011171e2e2427780e080df044431b8ede80cf003483181a300561d643ab875b043d018ea7c802b00b200543b987350eb21d5c3ad801117262d9c5c78b830e3a0fea02cc04d001a1dd43bb87730056068c0cb805916520e14284806280b3013400680790ee600543bb805906a60d2c08281a300ce01bca70861d0f2d01be3ad87570eb22ae45a38b910cce01ba033c04d001a01e43b980150eee01641a982db020a0d3c190818b0346019c015807d16762d945978b5311ea403c5bc407985c20032037d4f91701018ea7c8b2680b3003482e800d009a065c0d1806700561dd43bb87570eb6084c037808d00f2016459a8b11168e079c61a870080b3) (ReplayFast.packedGroup 6 0x4a4005415988ce01a4052412982963c9c4e04107848611c452840f58dbe1cca06ccac51ffa2a8203bc62b2556090a02bc1cb0011010602b8a45008205a4532405b8dba016a02bcacb00ee273c02b94030011015e02b80d91595015e00d933f00ee03d402b8adc81b303d456e80d900822994306802b020e176c0028f3915d503d603b80d90082299400d933f00562b2c07a8abd19c644a207ac07508e9036600d933f007a03d414a80d913e103d60208a6501ea05a452240f580363e6499f40d980364cfc03b89cf008229944cf843d145e0ee46cb891b0892118422f846301da291420980ad836a019e30f80088083006c99f8077139e28bc0208e231579015e07a8abc8083006c99f8a2f077202b402b8add01b22b2c3b2804101722bac5658077139e2b7411f8067005501065658077139e08fc30680091552165ca1b8aeb025200f479391470081036600d933f13e2054c06c89f082a70ee40a7d1610079015e517814f007a2b2c3b286190012165c03b861100364cfc1dc80ad133e0f5c8a381390032449c30d876b13e2179c9fa81f702ea187491480571245053e30c80091596165c03b89cf0c22006c99f80ad133601d45758aa902f227c437080b681b301dc4e7823f00364cfc19080d925ae338c0028aea815b02b456e8077139e18640048a45036a370451740ad80ee273c11f8a45237628ba03bc183015a07440c4899f00ee05c40a9814f212e056405f417183060744532801b267e062452283bb007a45840b889f083070744532801b267e062403b8182822b319c12440ad835e29940d48619031202b4360870903860452056c1f1157a186400481af14ca06a4309818901aa1a8482e80ad203e31742ea91b5027203720f8c189185d06be0d7807515d606a44f88189148a0e1c9f28a2e835f0624522801b267e06a44f881ad8a3e00f20d4c61300364cfc0c48a4500761114532807709c506260d481ad0c2606bc05c934b031106be4f881a900122b2c2cb81af13e2006c99f92bd007906be0d78a6500364cfc0d686130352002421c807515d628bc1dc83d7027217d496c8bc0835f42cc0d6c4ad035206b40c48e9701c62aa456e8aeb0aea06bc532845f0f121b9412a41af835a006c99f81a900122b7425681891d2e2af42ca80e30dc22aa457585750872266c36a8a2f23c23ffc23881f1027a050c146823b04820dfc1c183531c9a026c00c90f71316193428d41ad955206a400484ad0192093401e8abd097616540ac85ac8353186430784ad01722bac517860f039a10e400d933f03524a8410841a9933e18642568439026218840d6823715522b740ff81a902b24d0a0d6c60f039a10e410780af0591062601e818915d62b74554857508720f8c0ad82048313006c99f8a2f007a478409c800900364cfc1dc8439133e186c56587650b2e3ca48a381b1003242045564183948a2bac8c5847113e208dc22281af0ef2310a078c59b0011034e03d89a901a6129421b80d3061e03c20b9c7ff005505562cd859d0e9e1b6c112818881f73b0c00440eb87820b32063c4b3005502f699f89d3023627dc9d689b31406011450a90d70aea152414684ab05fa02f2025c5d9005500f655280fb15b203ac01e81df018e18540ad8009158e165c7678ae3009629040d68445030617f20a4c5d5206600aa01ec03d01f6055456c8aa5158e00ac2ed902a823b1de436a81ae81f704744e580fb0036283c55c814123c228aa07dc11d139618640048aa5007a298400d8a0f12fe2b1c2cb814913da03ec0bc8ae481f703ec57181731482006c507898523a60d3207dc14913da18640048ac70b2e184408e89cb154a006c507803d14c226144bf817915ca03ec515844723c204e41a64179877e028c1c3918b117a2f045d5836104e608f411c82930a3617ca0a4c619023a18440048ac70b2e272c01e8a61029229040da8dc1145505ce08e89cb0c320024563859722722a920a4c619001210dc0c383cb0be504760ef80eb03fa23ba075cac7154a2ae498a802a807b0474235801b141e05240b989cb02f22ae40a0803d08d604740a481731396006c5078179157205044f68169148203ac10e4179823a11ac0a48173139605a410d8a40829307444e581691482086c0bc411d987a047492e8ad8823b006c5078a410776047410a80c71396052410c4215801200041e592ae80030004719417983a2272c10a870d130a087c0bc8a40843f006c5078f411571087655280a317ee002210ac21503a2272a10ac16914822a9410d8a2b023a2b94071878908923eac00486190429086e08e814908ea2b620b4c405030904767ad8071023a2ec41f38a4113da006c507801914562b1c3b08ae30c9605a4984900723e61aec55c80090b2206c428c821b0c1104761d4819f07523d8c00d8a0f148204744c28ae3158e3e3400c864b043605a455c421b8c1a110210ccdfb1571031e0638a41043229842c6801b141e031c520821914c2183c1dd846f1f3211c411b841118860c8c22289ec818f08742338465130a18640638a2b0036086c507421d930a10e430c80c71456073400d8a0f085a515c310821b8c3e03b405792a11f1d086610c862501d50866440843f0c1e26140d68a41039a12b442b80a704b631443f9803883fb179c4e5821903fa2f3210cc15b139506b60e889ed14c2))) (q (ReplayFast.packedGroup 6 0x494c05f40299e3601ea00bc0991441000e92980170006010436b802900b601b43a488da80db334466186d70df61b342978cd1212601b403a827b013a17fc0ec87cd00d218847fa904b01c1027666883110dae1bec36687850c02033a02dc0290006010437d86d71c4e0542014c0031faa0102001c01b0026006403a8003023600a45038d731412164c2e9802a8053006c0688005007a000c009801901ea00aa001c02b01a2000c0148005007a004c00c8d3713c100a6014800381a2000c04e8013003200ac65a805b007900a60688003013a016c01e89e500ea51d401585dd1b7a26ba001c0d101e603ac01e810f0776000c8b089d4800703cc087801b01d600f406880130032192c03a871702a603e44ec89eb0ec60eec01480ef07de3e649f291bb057e0a5c120823b07ee3aec0608003100d043e00d80d100e103ae07980d10026006432586b100360014071810f13ea274c9d680ea821f001400980190c96006c1dd81210ec604a408780be8253004c00c80e303b90486071827d13a9043e4f280ef0b4e1d02079c0d10036004c00c89f7142e275c1dc80ab007a001405f913f1471034601580d100260584358825f007a006406f810f078203cc8a3410f9a6e28da079c013003200f436f80df0416006c0798a0910120792079c03d002600643538075242a165c00481312972052c225812881bf34dc50f40d180260584358825f007a006400d820b002e01d43be833501a2037c0798a2914320a2c72040f3807a004c00c801b01e603d669b8a0281e7004c00c864b131600f40098019066a0e9410580750b221a9c3258e3b0efa476c14680f30016315c25580e081e71df4353864b1b6a052c8e280e18b82171c0cc819b05c9037e353864b13ee285c90a920b07de24f451c40d987760ee450b40d183ca28945628db5147501de0098eb919a21d2432f8a20802f006c00b86d70dbe010403b89f513ee274c03883c111aa1dec7d04077802e009401e807701560eec012814e8157449c50b40778dbe1dec15d80130032275c4ea876300520eec7f08013003227543b18c048053275c1dd89d501f20fd200bc01b004a00f40098eb9073a0b3c3f5828519a2010400b8f1d00520dfc1d7807100ee276407c846e80ef0a5489393b9142d01c64fa89f713a62e1c4fc4029804a004c1ce87eb059e3ae400b8f1d004f008439c901f0026006401e864500561a9c013928513c1005e009839d059e00dc019802f00423ae400b83a51dfe351a00bc01b00263ae4012803d073a0b3c1428cd1004202ec00b8c0b00e2038c04c8591008205840144071a75a4d340228cc6805300a451b89d721ca28e2014c01310ee006200bc013073a0b3c75c828519a20104141802f0032009401e80172296059400486e526762e7c15a401780260e741678285004202ec012803d1d72334401b8033003601d403b844700fa52e40ed8eeb0052060c05582d705b2005c398807102e616ec0158e591e6609aa038c5bf0b7206aa00bc0372462005c82580708157004c75c839d059e0a146688025007a006c03b84472972008405d80371dd600a40c1803303b601d43f587330e7248c405582db005e00ac82590830682066c13540ab8e661c0c39c807518fe161a03bc013073a0b3c8898783075e064c017812112cd01c60de8738804b004c36e929f2491004e03886ff004a307c07a80250dfe1cdc00980df01a201d42c340138dfe1dac88c80e1081601d40128c011c121bfc39b80e10b1e0b4c9c7810b01b200ac00d80130272066c0778077015503be4e991e113a901de01385151971004e7048c1b0ef2038403a86ff004a1cdc9c780f3005600f46008dcb0d3a11a425684490082041c2c782cb05a6042c07780d9002615743b586810e2e069c2ea8065244e062c03b80ab004e204c2808d6d021e362c71e93590a3a0b12087c501021e05fc28e8cee80ef01dc4f5410f8a02247c6b687990f42211c40586f5071e374c67a83271c51019682780650bd903ce3b581812926063c2e184c508761a3c07940e18dfe009439b8e0900ea006c00980d905de0bb46d1827918b6350206ccdcb1ff1009634e802501b2187c7fa40d9804a1a747fa80e10dae3be436f87791c120094806909700560dfc224876b00ea006c2b38901075e0a1c004804102e2013601e852301b249047fe8571155e28244f3804d052a3752070cc1b004b1bfc03a80d101be161c3989093004a006c36f86dd050e010401e94b323b501d695f80e1021e278400d8a0300ea00f48938a1e821f4afc070801b021e280c4df81891536388c50f41898c32002495f80e1153a165c08789bf0c2202e490f8a3682cf2a749998a1e81c3186495f818901c6186c0d486d70df6059c61b85ff1cf6082c22f80e08353062495f861900120104291927d0be5062695f8075007a00ac25a81890dbe186400486d70082148c8c48ecf0b2e03dc2a341898c324afc03a803d17ba0624020816708663f340d44189a57e06bc00c8075031200f20d7c6b10c323be40048523257e01d401e802b096a306c0128e0f1d19059e03a803d02ce0ab40d4c019031334dc01541678df61b5c30c818901c627f40b381e883131bec36b861917ba06243c4841902a1062636b86190df630dc3a481d30d99060e4da9127135d05d6501829513c105c62378a508253) (q (ReplayFast.packedGroup 6 0x101409c86110bce31948fd409d9f5228c204cceb71599021e1bf83a50742040203fc0f1006e170a039c003142a280c4d9802113ee01fc4fc82c1023601cc05a40839e52282203fca0300062854010807f016a046c04180370196021601b80f1119617543c685c128f60022041ca03016a00d608d8003006a2852040cdd7007901fe01080788057142c015407789b200aa03ac5db005501b6355802a8013182400440698a5e0022032c1c70011018e298800880bf17ec004405d839a002202dc5a1001101363078008806f1834004402f8c160022011c02300c5007e00f811e804300dc0208a031492016c026811b004200f45018003142a00bc9a6884c805f00bc3b5805d0dca345c001804d0236280c50a80370c1a166c52e89f913664b347dc884c80bb00dc0208021007a3d3c02dc02f0ed6000c50a8a03009a046c01b8041086e231c28c85230012016c48a8c3d13f24b344d9933126ea183c02f8753016e0cf4185810502ae3e3a02dca03006e010429180090a32013408d8003142a47344d98c3d058227e2017c003142a280c01b8041004200f400c8135005d013601b804114061864524402181121b845018003142a00dc02084370dce013450382ab00b6046c2ba8b9f00121ad452d851905e2017c3c9835100ba026c010405b8006285401b804100b31b9c30c8b9f001101360018a15006e0104370843717ba046c161802a806f00dc3728f7b0db610dc0298049940600640018a15007a04d4741868d269a2f7408d4037861e1b6c21b88790da21d4432e87b5085d00d648a88ca80671c1c3b58d168063271c4d792d10dce00643b5803f135d00be373804880530914a71811a804f264c4a6811a804b0f4c608823f1e4e11cc224837f00b20bc4187804114b60064726803d11ae4cea010cd0f282a00f200bd1e1143d004e2ea82b30c6100464d7823f13b100165018aa313c1000e0018005004a07d2002c025002601d400b874b00d21d9c0028019007a0044010802700561a9c0d1818d0332171c3bc80df0e621ce43c182d927e5008603a801700d200140128013004213ac4c78027802e1d9c03a84ab002600640348005007a48340154021804a05ec00b876700ea01a4002874d095a004c074861f0042262420781d700662262010c019007a00ac353816f04da159c9428243010500460128013002201fc01540118042009400b876700260064013873705c60042013c781002d008603a801700d21d343a5802502f612b4009936d013a44c42e287790efa36bc39880372471005e03a802502f6004c00d935500421d4401783010e7200a400b82e305be3cbc6d88099246e02e4310877d00123be48368099007a01043a984ad010a00ac83d80cf009a12ac95d89e0802f01d4012817b095a00bc1808739005200c40138e31002d009e012802f0e62004c013403181b6085a00bc025005e1ce41d8801300421d4c00b83cf079a01d40bd84ad003600c479782eb006a069411980a500da026201ac01b18b600145e84031804a05ec00d8075005e00a439c83b106021cc401083cd0ea21d4c2568b3905ba494c020809912ce066c05c86210efa002477c802b00ca020c0268242805f494c012817b00420f343bd80b90dba004c3a9801700ea12b400d8099005e1cdc4b380870026006c174803528e24e9c4c7402f804a05ec020807500260064017872b1fea1e2430f85630ace112400480c1161d00be3bc8081022500a6012873926aa05ec22f89890766309407e4021804a05ec0108899002601d4256802f00621dec6db92ad1a1610a4014861f1fea1e1c39b4031805e00940bd80211132004c00d83010e72016c00e80310132100c3b68f2f00f60674171898f0b6a133202dcff508ce027a017c02502f6008444c935500ea12b436e8005099e0ec4036815901fa10c2010c0210dba4a7a010c02f00424d5403a802502f612b4009805b22561cdc05d8077010e04643fb81a1004d01de666896680b70094009819d00b60b8c7978019007a00ac82586a702d5016e825898e804f0ff40154025817e016c0098eb900ee03449aa8a21002e0f3401280e10026288401781650e5a00943f58eb924a6009a070c075095a004c3bd80b9085e180c01440d180ea02fc02d807700263ae43a680690ece001402080e10ef21dec5df803704f24c5c06840e180b601dc3b3804100263ae43a680bf00ea01a400284ad073a0b3c3f58033006e4c5c070877d01a31d9c01e8013003201d4034874b00562ccc82586a7013a171c0cc80d107ba1cb417740e1817210bca5c81d6817f016c0098437017e1d340bb8bbe817f1b7c13180bf086e016c00981650e5a3ae43f5834a81a301a43a585c703360272067c11b141226cc62089f88173119c073822f1a4d016e02d8075265102763a585c100d1016e03a8dcb002601d404e802b019e034402d86df019202e47fd9391021607ac146925300320104947803c81a33d8c53a81171ef1033e04092590aba0e7a02dd25300b500a60eb8ec1026600a202dc075019e00ac00980190082034408b80e1000a240c02d40e1807a1a9ca1691da81a301d49c740cf80ea04449c740c18a46041a04ec09d017f006c0648437111502768498075003612b40369253013300f445688c7224e2382036c01b24a6001446388e1128e388c442405b8026) (ReplayFast.packedGroup 6 0x269a047c04d0c2618543bc8047009203fc51c83ab18e9020e7d1805102723f442a4405d801615d455f404980361de4023877d140628dc5288f99051a0124027d0ab143d012602686130c2a006c5018779008e28dc52880031556038c54d8fa302860eec550877d13c2041c8c58bc1007a1b54113862701422e62013c6e521b60e9c00c8b9f0081007e092920a803b011c00d80cd0ef2007c00e8439004e01743f9804f00ce3e4a013c09301ca033425686d7003e03a406f8049046e009c03a862a80931de421c82030fe5009e52f8bc115bd007e21c80491b6e024c06684ad008e009c32b82890ed60c5400f8039011e3112024c0e50036024c06684ad008e1b5c3bc802701d200f43a9874d0e0e106c3c490410842108c8f480490a3217cc05b9286804f000c21c8047004e020c9e583cd01c1020e074803d0126006c06684ad008e009c04a84391b6e038405381b1014a020a070c09301ca006c00c80cd01d200f43bc80271d7e03e407080f31226039c0ba40f3979e2852013c01b012600f400c8645004e4d7c20f866c804f039400c80cd007a03a44c98aa313f2280c1c3802681cf0e1c4c9894c81cb000c066803d01d2039414a8093095a039c518803301d7244c00c40e7807a03a489380e581ca024c4cc40e5819a00f400d891501c9035606a8253038a4282066c01b007a024c00180e7012610e407580b5007a03cc94380e31ede03345018a07269a2e6474185d500323f1c30d922f046a04e455b40cd81d200f414a8fff019a288a084d1271461041e501817507a903d601c831514fa1b4c2b28eac816f2f3c50a89f9016e0e1c036872881bf037c0f240f3812623ba075c0030dc604aa074c0f30126279c2cb80e900823b3c4f040e981d206c4049930f01e503a604989e1012603ac4ec80e90c2610e407980f513ca041c09c820d263608dca93910b08e1041e0498105803603ba07ac01b13a6165407a83db245e0a3407eccf3007903d630981c881e702d407440eba16603a604989eb13c2000c4f980e90bba232a074c09313d627840018459003610e407780db82720812066c2951ffe287c25d912280b7462c4f240478872011c067404f8872515c62f404980b6018c00440478126033494380db087204ac25680e90a32013c3a886cd0da61b9417880470092024c00184390256033425680e90a32013c3a886d305e2011c07a8903000607ca023c047033d013e07980eb033e024c21c812b095a03cc17880e90a32033494380db0036000c02786e50d8e0124057810501fa06e44fc41058372285207ec6710372274a027c0190006006c458803d01c203e4073891300c2391c02789d281f32764533934513f103d656f89eb0ce2297a057c9d5146202bc51440f3819a4a1c21c9347085d03ae21c8db701d2146404980cd250e036c09580e3095a000ca2b80eb076a3b6c08480f5041203cc366833902ae3e2a079c2f10dca1b1c079804881eb0334943934681e7057c66740eba6b610e46db80cd01c6024c09584ad08be073c68b40e9819a0372073ca31142a4d7c7ff40e195be27ac9a2811a81bf0a7450440498032000c00d803d0092391c4ea806114623acc50c40db887204ac0668093095a385428c80db01bb4a1c2f940db8872033e026807c815f28640978a1e814b006404984ad012a000c14a809d8c8a244c51893091599025621c93cb0c2a01740788009014e253c0319072809f00643b18003003628541c388c3007a04d48a38e83122617cc23991a3078a0f0c248804f0aaa090411d86ed05f1024e04980a5249a027401e80950c8e006c01081b100ba03241b68a9c814b024c05780a508ce025400d8021013a00f421c80cf216a017406d40cf8006019c0ad80ce81b710e49e58465202a185423380950d62027485a80ed01e20434004947b2042263a049c0a5015e119c232809d012a006c01080030872034402e804d00ce024c10782371f2625d422e862a8127024c92740af814a1e142338465013a006c01084390c26186c06e80db237a03b40578ca3041e108c0b680df0c6e184c651819924c5037e30d80ed015e184c3c28641025a07547fc844281bb186c31c895b156e4a8447040db813a4862068c03d0c8e03245668a9d158a2abc25d9312819f191c0648acd153a2b142ba82048193165c7678fdb143d029606482f1012a006c010809d007a10e4067805d009a10ac3a980a4819f00f4178864721d6148c0b340c9813a00f404a8647087210b421481b1038a01743a9874d0f124bf437291d7231a2a6c63090b4812b025402040a5a0ca002204ec0c9014a37cc00d80410042393400c864b013a287c9848a9c814b10e40268c16813b148c5cf86e7013101ae01e803b00364974035813513264d7c04e406ba4ba006c00c806b13a600ec01e80cf13ba11d4052406ba4ba00ec8f0806a819f27845d78a028197038c3c440c18a46010205fc9d50146287a05dc03b1f4502e606c83d6813f275c0518a3680974784518403b84d206dc01d80b9013e05044e1804b016a26fc0638b98813f006c04f803b080a4c1c46389b313ee02a430e80b50c363eac7fb8c38817302e404f89470c3a186c7fb40b98036027c503803b13823f8c4ca8433089228e465b80b4807704e49e886130076417406e40b7942a025c50140a5940e4d1455f409f8c3a)))) (q (q (ReplayFast.packedGroup 6 0x291c2ba80690032296c3738bc905e21c944c9837f007a0aaca0a8201069101a60018a470082393401e8a7300da484a031c0b5004b3ff451d4021987a0104012801b0042012c03180688097000c025406380360084049806500c6478450f8ffd003602d4160824480c7006c01091e11431009601280410272024c00d80210006018c037808700fa2b1451289c303ca15d40a48fff047e01fc14684730a463cac1bf90f70956026c0f585c8810f274456f8a67029201fc291809880fb024c031806f000601f47fe8081827203c401b807f0b8e175425582b30a92079c46589c680fb024c00d802100c601bc09c8437000650dc4b78a5f138e28a47ff847108e604fc1df828d08a2114c1bf838b1ffa03c401b85c709560acc2a4854301361474290835305f21b84148803c80df04e40498437016a2f7429186e1007a43ac17893f50c3a1d4c77e40638036008421b8003153a287c3b2806317ba02cc370803c80c7024c54e8aa104860acc03a8630804b024c00d802100c6009400b4065a3c226d2012c093016a00a400d8021000601940d980250aea0292032c01b004201948a48069a3c22892032d1e1144500a600d802880c7024c00d80210082018c00bc0b7002d018e29180dc80b70c84001801b0db601a40378021086e018c040805b0c4a00bc03e405b8db6011c00d80211ef6016c01e808713260192043c6db008e006c010806300062744533808b157d020636d8047003600847bd80190206000c1e4828d013a025401e406f800201a451b8003148e28cc0408a3b00de03fc2ba8f290c5a0b040d88237249a26da037c081000628dc00d89f711e6291c36d8087007a025c70d86110272051c255806f0a860c3414f40878006291c043813904ea12ac32c8e830031021e00d8e1b13ed020651b801b13ee01a40718a390b2a020407f800d0142023c917803c810328e40018a37148e1b6c04084bb1f86213470c801880d3375c01e8069146e021c00c80911472006c4fb8003148e00dc0788a171d0612ac9514091816a03fc9648a3a810f1b6c01e8069146e02d407f8003148e1c1c3b586571c2a223c0168519010e28e425d884c810f006c078807b07a2030c1384069807a02d436d80030036011c0108f7b00ca264c04381bb1461019600d8021007a228414684d707920dfc043806523c2287c4a68a2880cb538c4a680b680c71b6c8e180908073111401c402d80d200b202bc259049e3e4c1f28926807311fc651821300ae01941f280b11162223c031803881c3099c2f38611291a23445ea88fc81a704e400d815b122a031c7d183aa818f017404984ac817f0f4c8f092d7182102de54d8141137d02be05a80b7008202bc2918e2f02fa026c47d40b782720974309805d016e2afc9778c610fb2083205bc25d0c261654006918d036202dc32080c724ed02de12e81390412026c2b68197272a0704687803c815f010455f91751555008e555813907a626940ef81b300464fd413a85910e9e167c07884ab0986432c29180410db20a8407a8a46805702fc01580af13a100ae36c8651016e299c56f8aab13e6077c0518fb701a6301c1598585175a454c015886e81bf09dc55f40d39556028c06240b7955627cc05b89d1014602fc7db80cd880a0316159858519b902fe4f98109007902de05b80af007902de02e8a470a3e27ca057c05d024e291a02fca03142a017c00c807194e63a0a02fc40d08d6127c038804080bb007436c804680a327e416089b2805f0174029803d001600bc7018abf083e35e2017c00b005e26fc54d89e11e82022c51b402f8016017c028802f01d5017e4d790a513c900be1488297051a002c35880510032264c74189dd18e612bc09289c1128600bc1df82f30ffa0c0c7b08a3918263472028c7791c2a3dec28c805f00a2406451c405d94a2002c4dc801b00a600f43bc805d13b20a5407c90d7187e006202eca6714a2002c4dc8053007a017451980af214a052a057c0372806079202eca511ef600644c9891313ba0a341e4814a80a7002c00d805300ba26e452889f914be299c67980a713b2016c74d8a32814f33cc14692d3054e435a02ec0530036002c02e8a151406046c053812f13a5029e00d807280bb06e4029805d015d02964e381370c5102364da8a29015202fc0f7405d824e014c005805b136e28dc52382c101fd016e081809480a71844017805b00a64a1c02e40538ef2006c328800b01c6048c4dc8c1114a228cc0298fb71c16276202ec05d00b61844071802f011a002c0478095014326dc0a08a38812b19440698a010905023e32883d707b60edc14680d30382031451c408d80ba1de400d86510016184407181231f6e023455589d11c06382c4f9408d8016006c30887790ca2038c091800b1f6e00bc30886510efa1de404685f30a3241ac178808f13c226bc4f28cbb181e427a047c7790ce10176017801b0c22002c0398a1513f24a1c4e98045070e0cb415385f280b7006c308802f0016049c3b889b280a3406454085f680170124309861500361df400180e3011e0144503814b00162afc02e86d5023a016a028c04d0c261de4023801b0092000c80c91750a32010470a801900a2057456f828d1f8603f2028c7790c26013430a801b2032146402491750082385400c808f000631d448a8f9900a20a34679803d1d06) (q (ReplayFast.packedGroup 6 0x4400d8041016a001c17d801d1406003420089b2801b00442068054800f00ec08240058236147c4f54001802e006c003811b0002297c00880050db63e8c09c8023007a003400c8993003e3a0c07880372549008e00d8007023600040088fa30272005c4ba800500061944029802d0046015c01c40238002000c00380110036046c7d1801714be2a84a718081237628a200bc0110036001c08d83bb00020014001801700322b143b08597228e00f402982a1066a305a010c2b3002a1c8200bc01114be1b6c006c70729ae0bc475d8a28800f000400282ad000a003400d80730032001400680b50002004400d83bb000e0cd40da8dd7007a005c7d18e83027212ac6e082750151005e05a872f03c9001e36d83210006061c5ee802e80030004002c011000a005c00e89eb035a001400b801d13d62a8400186d900860064010806700463edc4e380a3000e4f7c56284ed0b0a0acc03b8cf0800f27ac55089c70146538c0034023887e033a010c005002e00745628005002e00740088597054207444e3401d8176004200bc011081a006c001811b016a005c0358fc7089227d482481b500aa26ca00bc03b016a006c0088661136601145fb40058036001408d8011081a006c00189f900be00f436c8651016a33cc6678ecb0c362722002c005024e0042002c011081a006c01e849f0032264c0388004802300940118185005200cc00e80b5004a008c0c28021018e000c028801113e6274404a8a67028a037c0158139010e0102008c01d016a009401181850036008406380510066000c0088031008100460128023030a004400b4033804a008c0c280328047008c00d8021004a007405a80c700061014019802900a200ac018c03100d20adc49281b902a500c603280ef07b647840538060805300cc00e80b50036008401280c700062b7c4f58245006200a2011c01b0042009400e80b5018e000c0208023080a00cc0088adf13d60914018ca5f01022f02008c033003a02d401280c700060144008804b0272021a008c021004a007405a80c7006600c40089436806300cc00e80b5004a031c00180510062286403491e08063009400e80b5018e00cc2ba802125ae00c2019c01d016a0094063802100062aac4f08aa1012226fa011c041080a005e00d8021004a007405a80c70052014400b8023011a2862011c025003a02d4063801b00a2008400191e1036624946088575017e00c200ec023003600744d980250036018c501401d809a008c0108025003a26bc4df89c31ffa01040198019268a00f40b1807d137100ce019819113710076012805d0082007402d8018803b009402e8041018e184c21c801d009a1dac32780470a463b3c7fe85f70b224a1c4aa81b100f6253c82084c125c5011e0128021018e011c06a843900ba03a449b8a9d01263ca406b8261036231a4693934114a1016e02686e70c962e7c0b3404d804600940018aab159a016c4e84023809a00840ef800300461894028808b013a025c04f89d90582278204fc38714a2079450c9153011e165c3168f291fb600f40f082950cca19aa04bc625012e116204ec02100062aac01580c10131025e2ba838714a1022e02686250042077c0018095011615d404884588117077c010804d0c4a025404580f70c5a078c794409580060402045c1df009a008402887250dca022c4f08091a5ae2942045c1df0a8a14642918041116218b401e8bd900210146001801b142a01445014023809a006c010802313a627e45018a090b2e006c0018a15070e363417885f31d9e1464020906b23d200f400c81351d0614ec75e4023809a00840018023143e275450c8a31144a23742cb8178804f025c2a24023809a006c010800300462b7c5508a5f13d625bc562824523160e1c7ff84530b2e04fc09d845108e60a3c0f0823d0a3617e2011c021009a077c0018023126e2aac4f0801714a22f048f082370272523485c808a8047009c04a80210772009400183d70272008c9fa88ad0e9602440454095804e006c010804d0772077c00180cb08920f5c0d9892523163042013c01b004201341dc81df00061b9404a802707ae06cc4928c11012e4b42013c1df009a1b9404a80210c3a0ee400183d70272008c456802701ae022a011c13904ea12ac8939153007a025c01140958042000c55589e1002e29449688bc10ada523a049c76b0c36436c076809188ca1e22003c0e30036194436c8fb7000d022e9fa861b0b3e187400180e101d901360b480258042000c00d8a47146e27dc4eb804d011603fc01289b7011e02ac01e402583a20092047c0a701824b4a012c01b13ee008451b80030116291c4eb80ff009a28cc055803d025e0094020408b809a28dc01089d70006291c04589b7013e025c8a98545095629cc28c8523007a010483581c1237e22c2045ca370042275c0018a4700aa28cc03ed18b08920e1c04b92d10e521b9400a806fa64a006202ac4050229013651b802113ae01bc026801b13ee000c05a8a4701fe15d406c8a1701720f5409c828d00aa06e4020807d00324a44967877b0956152404d8213046e50da03ec6e714b60c8c392406f803627dc0108a37000602d452389d701fe26dc85f84ab1c3604e407d80a080d30204a1b4063818e02d400d8a0900b7165c02e8ecf0081008602d8021146e000c020806301fe) (ReplayFast.packedGroup 5 0x189400d80110006280c5288a9d056601d443789bf0092002c50f8a5127ca0042005c38713c21114318823708da310a003c0010c4a001c0058a9b029a3c4454e400b8956002c0208011003a001c7cc828d07760f5c05b8005003e00f4a0a800e803f001c54d80010c4a007400883bb07ae002c0208f99027a050c52889310006198c14884b105e61f5450f8dc12376034466b400b800e007400883bb00363e641468a9b1bf62944679803d020e0cd436d804e800f004400e80010016052c7cc828d03ca4b242eb800680170044000800b003e27046da8a22803f002c00080050aea00740088625003e4d0c7a08136803f0004312823f0149002e00080050aea007400880e3119650dc11b800b003e020a005c005002200043129437046e232c2ba801d01c6034c00f800b0002038c002847f007e279200fc1b103f5007600d80010c4a00d4501400f803a2782002c0010c4a006c0088003155628541dd83d5051a001455f8acd134e4094003cf11007a12ac0e092cf008206fc00c4005800a0004312801b0006285400883bb07ae04e40fc807e800b0004312801b0006285400883bb07ae04e45558acd0132500c29189d10082002c01583350bfa17544d381550e7d00060018001159a000c0008011003628547d1800300022b7c00280af15550016000800315be02d42cb8011243e2742000c005000249740034001800a00040208011000e003c01e801f0042079402080b50b2e007c76780b4804302d4291801b1e9e005c06e84490c223ff42fb8a09036a0cd427189c2803f294400f800b0022006c501801f088a287c22582ff2375007e05a8011137e06d46e08a1e801f02d4008934b001e26fc0da930a801f010402c8088801b1b8428b400780360044002811b1f320a34003800d007a1b84948801500310036003800310c5001e00d811b00223e647d18139000a00040208003000e191c90984ab024a2b1406480fa800f0a3401e86e1252200643738020800b00040208011081a006c003800d02362a8452f89eb000a0e1c17d803d001e363414689c7003b0bec52d822724420062006c011081a010405a800d003a27847d1801f13ce165c89c8c2f135d007e09c80b50a464a1c65d8ec504ba06c4104809b004d007600680b50082004417d9105273e112400b8ec70d7224c45288525089a22f45e0945d1361003600d89f9016a01045018523002210349d689d30d72462c2248016800f074400080070022006c006840d040e27ac55089c70146006c08d800329c603c401b84051f760312006c001000e27ac0068aa0802f1b94373806e801b0104291801105f6473c39d85f2800f))) (q (ReplayFast.packedGroup 4 0x15d4002843f144a036c8f04007800a001c21f86151fae096c0ad870b001203ec46c83430ed1002600380050c2a056c21f825b2359001e003859700020044001921f13a200344df40078002001c03a80010c4a000c15980050c6208dc7194007800e00440008625000600244f089f300d23e8a004c011000e000c00086250012002c4df800f14f204e40f3801300fd003e00880010c4a000c193910503c60acc316400b8022001c00180010c4a002405189d10aea01a453c828d052a0c9c194803d20a21c946798449002e0102004c0f1006e3eec00280010c4a000c0664007803600043128003142a280c4d98007006e03c40398069008a07b487b81b10a320022003c01b0022103403c40058002006c002800b000e2824006c0751195001e000862500061614002800b0aea001c008840d001e2534392801500da1b9400c803d0ed6193c34c869b1dda22c40208d99003a00342918eb71c560bec4f3401d81e2418c4528084801f000400580050c4a003c75a88ca801f00040058005070e003c0ca80070002004400583bb07ae04e407d80050aea38fc2e485c50efa1d2c36a811d196e26ba007c0010022002c1dd83d7027210340028575000e12ac4268519032a01fc7958041024e00f48258e8300323f1c70a86db1e2a47a2005c0050002) (q (ReplayFast.packedGroup 3 0x35cc03989b30b2616bc9648925007a029c05e400580223e8c0008625000e003400880090016003c2ba862d046e004c4e0800503c23e7422480cb0dca3d6439240138002003431280070012002c00785750bae164c70f80a4801f2a6c0a680b71e6100360058003000e004400d8a151c063e8a005c1d100090026008801b000e00145578a091e8207444e140078002004420680030036001c5048a9d159a00244e1800b01ee279c87b8519001a00f48929345060a0bc400c91e90081003604780a70109002e002843d000e00244e18011003628244aa891b1b2e422c22480ad1f3900260008007153a006c5048003159a) (ReplayFast.packedGroup 1 0x1840b0001000e4668001800a00440008625000e003400d800b001210340018a03140e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39436 : (runProg 6 (evenMask 217) (s39436,get4 s39436 0) p39436).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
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
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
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
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h58 h60 h61 h64 h76 h84 h91 h100 h102 h107 h111 h116 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u47 := (R u111 Z2401 111)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u63 := (R u127 Z3211 127)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u164 := (R Z3653 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s39436 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3524,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z690,(R Z5369 u102 102),Z690,Z690⟩,⟨(R u84 Z1435 84),Z6811,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u111 Z2332 111),(R Z7625 u116 116),(R u111 Z2332 111),(R u111 Z2332 111)⟩⟩,⟨⟨(R (R Z165 u12 12) u20 20),(R Z4114 u60 60),(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨(R u65 Z849 65),(R Z5681 u100 100),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1646,Z6905,Z1646,Z1646⟩,⟨Z2613,Z7778,Z2613,Z2613⟩⟩,⟨⟨(R u7 Z343 7),(R Z4464 u60 60),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1044,Z6002,Z1044,Z1044⟩,⟨Z1828,(R Z7058 u28 28),Z1828,Z1828⟩,Z2858⟩,⟨⟨(R u76 Z575 76),(R Z4686 u60 60),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1184,Z6614,Z1184,Z1184⟩,⟨Z2056,(R Z7413 u28 28),Z2056,Z2056⟩,(R u127 (R u111 Z3254 111) 127)⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3644,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u7 Z722 7),(R Z5466 u91 91),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1484,Z6835,Z1484,Z1484⟩,⟨(R u127 (R u111 Z2443 111) 127),(R Z7665 u116 116),(R u127 (R u111 Z2443 111) 127),(R u127 (R u111 Z2443 111) 127)⟩⟩,⟨⟨Z266,Z4234,Z266,Z266⟩,⟨(R u84 Z894 84),(R (R Z5736 u60 60) u102 102),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u65 Z1700 65),Z6934,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2664 u116 116),(R Z7828 u116 116),(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4523 u102 102),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1076,Z6114,Z1076,Z1076⟩,⟨Z1877,Z7195,Z1877,Z1877⟩,(R (R (R Z2899 u54 54) u64 64) u184 184)⟩,⟨⟨(R u76 Z591 76),(R Z4722 u60 60),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R u84 Z1219 84),Z6720,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u121 Z2126 121),Z7470,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3357⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3729,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z778,(R Z5575 u60 60),Z778,Z778⟩,⟨(R u126 Z1544 126),Z6859,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R Z2506 u128 128),Z7714,(R Z2506 u128 128),(R Z2506 u128 128)⟩⟩,⟨⟨(R u7 Z305 7),Z4303,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z935,(R (R Z5794 u60 60) u107 107),Z935,Z935⟩,⟨Z1746,Z6966,Z1746,Z1746⟩,Z2751⟩,⟨⟨Z459,Z4575,Z459,Z459⟩,⟨Z1116,Z6358,Z1116,Z1116⟩,⟨Z1937,(R Z7288 u116 116),Z1937,Z1937⟩,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩,⟨⟨Z625,(R Z5019 u60 60),Z625,Z625⟩,⟨(R u57 Z1248 57),Z6744,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2183,(R Z7520 u116 116),Z2183,Z2183⟩,Z3415⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4063 u91 91),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z799,(R Z5641 u60 60),Z799,Z799⟩,⟨(R u127 Z1588 127),Z6886,(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨Z2556,(R Z7750 u28 28),Z2556,Z2556⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4364 u60 60) u91 91),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u84 Z1010 84),(R Z5855 u60 60),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1791,(R (R Z6999 u28 28) u116 116),Z1791,Z1791⟩,(R u126 Z2816 126)⟩,⟨⟨(R u76 Z482 76),(R Z4644 u60 60),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R u7 Z1143 7),Z6502,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2016 71),Z7337,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u57 Z3032 57)⟩,⟨⟨Z653,(R (R Z5266 u60 60) u102 102),Z653,Z653⟩,⟨Z1326,(R Z6777 u116 116),Z1326,Z1326⟩,⟨(R (R Z2267 u12 12) u60 60),(R Z7588 u28 28),(R (R Z2267 u12 12) u60 60),(R (R Z2267 u12 12) u60 60)⟩,Z3471⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3548,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z699,(R (R Z5388 u60 60) u107 107),Z699,Z699⟩,⟨(R u76 Z1439 76),(R Z6816 u116 116),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R Z2346 u125 125),Z7635,(R Z2346 u125 125),(R Z2346 u125 125)⟩⟩,⟨⟨Z194,(R Z4196 u91 91),Z194,Z194⟩,⟨(R u65 Z856 65),(R Z5693 u100 100),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1657 u128 128),Z6916,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2632,Z7799,Z2632,Z2632⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4478 u100 100) u107 107),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1053,(R Z6022 u116 116),Z1053,Z1053⟩,⟨Z1832,Z7074,Z1832,Z1832⟩,Z2863⟩,⟨⟨(R u76 Z579 76),Z4696,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1198,(R Z6646 u116 116),Z1198,Z1198⟩,⟨(R (R Z2079 u100 100) u102 102),Z7429,(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3651,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u111 (R u71 Z740 71) 111),(R (R Z5492 u60 60) u91 91),(R u111 (R u71 Z740 71) 111),(R u111 (R u71 Z740 71) 111)⟩,⟨(R Z1495 u125 125),(R Z6841 u28 28),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R (R (R (R Z2475 u46 46) u47 47) u64 64) u176 176),Z7672,(R (R (R (R Z2475 u46 46) u47 47) u64 64) u176 176),(R (R (R (R Z2475 u46 46) u47 47) u64 64) u176 176)⟩⟩,⟨⟨Z270,Z4243,Z270,Z270⟩,⟨(R u84 Z902 84),(R (R Z5748 u60 60) u102 102),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1706,Z6940,Z1706,Z1706⟩,⟨Z2672,(R Z7842 u116 116),Z2672,Z2672⟩⟩,⟨⟨(R u65 Z421 65),(R Z4534 u102 102),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1088,Z6154,Z1088,Z1088⟩,⟨Z1894,(R Z7217 u28 28),Z1894,Z1894⟩,(R (R (R Z2904 u54 54) u64 64) u184 184)⟩,⟨⟨(R u76 Z595 76),Z4923,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1223,Z6724,Z1223,Z1223⟩,⟨Z2145,Z7482,Z2145,Z2145⟩,Z3375⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3818,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z782,(R Z5591 u100 100),Z782,Z782⟩,⟨Z1553,Z6865,Z1553,Z1553⟩,⟨(R u57 Z2515 57),(R Z7728 u116 116),(R u57 Z2515 57),(R u57 Z2515 57)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4319 u91 91),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z943,(R (R Z5809 u60 60) u107 107),Z943,Z943⟩,⟨(R (R Z1761 u100 100) u102 102),Z6976,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,Z2761⟩,⟨⟨(R Z464 u12 12),(R Z4591 u107 107),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨Z1123,(R Z6394 u116 116),Z1123,Z1123⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),Z7300,(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,(R u121 Z2955 121)⟩,⟨⟨Z631,Z5042,Z631,Z631⟩,⟨(R u121 Z1270 121),Z6755,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2188,(R (R Z7529 u28 28) u116 116),Z2188,Z2188⟩,Z3424⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4075 u100 100),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u76 Z803 76),(R (R Z5653 u100 100) u102 102),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R Z1600 u91 91),Z6890,(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),(R Z7755 u28 28),(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u71 Z331 71),Z4391,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z5866 u60 60),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R (R Z1815 u100 100) u107 107),Z7010,(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,Z2828⟩,⟨⟨Z486,Z4659,Z486,Z486⟩,⟨(R u7 Z1149 7),(R Z6534 u28 28),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2022 71),Z7344,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u121 Z3046 121)⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),(R Z5290 u60 60),(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨Z1339,Z6789,Z1339,Z1339⟩,⟨(R u76 Z2284 76),(R Z7592 u28 28),(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3491⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3610,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z703,(R Z5410 u60 60),Z703,Z703⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z6820,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨(R u126 Z2386 126),(R Z7646 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4211 u102 102),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z873,(R Z5699 u100 100),Z873,Z873⟩,⟨(R u1 Z1666 1),(R Z6922 u28 28),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2656,(R Z7810 u116 116),Z2656,Z2656⟩⟩,⟨⟨(R u71 Z367 71),(R Z4490 u100 100),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1062,Z6046,Z1062,Z1062⟩,⟨Z1836,(R Z7150 u116 116),Z1836,Z1836⟩,(R u127 Z2868 127)⟩,⟨⟨(R u76 Z583 76),(R Z4701 u60 60),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1206,(R Z6694 u116 116),Z1206,Z1206⟩,⟨Z2083,(R Z7448 u28 28),Z2083,Z2083⟩,Z3321⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3670,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u71 Z748 71),(R (R Z5506 u60 60) u91 91),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1499 u125 125),(R (R Z6846 u28 28) u116 116),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R (R (R Z2480 u46 46) u64 64) u176 176),(R Z7692 u28 28),(R (R (R Z2480 u46 46) u64 64) u176 176),(R (R (R Z2480 u46 46) u64 64) u176 176)⟩⟩,⟨⟨Z290,(R Z4267 u100 100),Z290,Z290⟩,⟨(R u84 Z906 84),(R Z5766 u60 60),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1720,(R Z6949 u28 28),Z1720,Z1720⟩,Z2719⟩,⟨⟨(R u65 Z428 65),(R (R Z4545 u60 60) u102 102),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),(R Z6226 u116 116),(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨Z1914,(R Z7252 u28 28),Z1914,Z1914⟩,(R (R Z2925 u116 116) u128 128)⟩,⟨⟨Z599,Z4947,Z599,Z599⟩,⟨(R u84 Z1227 84),(R Z6729 u116 116),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),Z7503,(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3825,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z787,(R (R Z5606 u60 60) u102 102),Z787,Z787⟩,⟨Z1558,(R Z6872 u116 116),Z1558,Z1558⟩,⟨(R u121 Z2538 121),(R Z7736 u28 28),(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4340 u91 91),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u84 Z997 84),(R Z5826 u60 60),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1765,Z6983,Z1765,Z1765⟩,(R Z2769 u125 125)⟩,⟨⟨Z472,(R (R Z4614 u60 60) u107 107),Z472,Z472⟩,⟨Z1127,Z6422,Z1127,Z1127⟩,⟨(R u7 Z1987 7),Z7314,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u121 Z2962 121)⟩,⟨⟨Z638,(R Z5054 u60 60),Z638,Z638⟩,⟨(R Z1282 u91 91),(R Z6762 u116 116),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2204,Z7548,Z2204,Z2204⟩,Z3441⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4087 u107 107),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u1 Z814 1),(R (R Z5663 u100 100) u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z6894,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2592,(R (R Z7761 u28 28) u116 116),Z2592,Z2592⟩⟩,⟨⟨(R u7 Z335 7),(R Z4415 u60 60),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1023,Z5962,Z1023,Z1023⟩,⟨Z1820,Z7017,Z1820,Z1820⟩,Z2848⟩,⟨⟨Z512,(R Z4666 u60 60),Z512,Z512⟩,⟨(R u71 Z1165 71),(R Z6554 u28 28),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2041,Z7364,Z2041,Z2041⟩,(R Z3120 u128 128)⟩,⟨⟨Z679,(R Z5308 u60 60),Z679,Z679⟩,⟨Z1358,Z6795,Z1358,Z1358⟩,⟨Z2313,Z7607,Z2313,Z2313⟩,Z3501⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3635,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u7 Z710 7),(R (R Z5441 u60 60) u91 91),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1475,(R Z6827 u116 116),Z1475,Z1475⟩,⟨(R u127 (R u111 Z2430 111) 127),Z7653,(R u127 (R u111 Z2430 111) 127),(R u127 (R u111 Z2430 111) 127)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4223,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z885 u20 20),(R Z5714 u102 102),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u65 Z1692 65),Z6927,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2660 u116 116),(R Z7821 u116 116),(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨Z386,(R (R Z4506 u60 60) u100 100),Z386,Z386⟩,⟨Z1072,Z6070,Z1072,Z1072⟩,⟨Z1871,Z7158,Z1871,Z1871⟩,Z2884⟩,⟨⟨(R u76 Z587 76),Z4711,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1212,Z6716,Z1212,Z1212⟩,⟨(R u57 Z2097 57),Z7461,(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3692,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z761,(R Z5549 u60 60),Z761,Z761⟩,⟨(R u126 Z1536 126),Z6850,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u111 Z2487 111),Z7699,(R u111 Z2487 111),(R u111 Z2487 111)⟩⟩,⟨⟨(R Z297 u102 102),Z4291,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z915,(R Z5777 u60 60),Z915,Z915⟩,⟨Z1726,Z6955,Z1726,Z1726⟩,(R (R (R Z2743 u54 54) u61 61) u181 181)⟩,⟨⟨Z440,(R Z4555 u107 107),Z440,Z440⟩,⟨Z1107,Z6322,Z1107,Z1107⟩,⟨Z1923,Z7273,Z1923,Z1923⟩,(R (R Z2930 u116 116) u128 128)⟩,⟨⟨Z618,(R Z4989 u60 60),Z618,Z618⟩,⟨(R u57 Z1239 57),Z6733,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2173,(R Z7510 u116 116),Z2173,Z2173⟩,Z3388⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3898,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u76 Z795 76),(R Z5630 u60 60),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R Z1579 u63 63),Z6880,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u121 Z2547 121),(R Z7744 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4352 u91 91),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u84 Z1002 84),(R Z5841 u60 60),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1773,(R Z6993 u28 28),Z1773,Z1773⟩,(R u126 Z2803 126)⟩,⟨⟨(R u76 Z478 76),Z4627,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R u7 Z1135 7),Z6450,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2007 71),Z7332,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨Z649,(R Z5245 u60 60),Z649,Z649⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z6770,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨Z2244,(R Z7562 u116 116),Z2244,Z2244⟩,Z3447⟩⟩,⟨⟨⟨Z141,Z4103,Z141,Z141⟩,⟨(R u65 Z840 65),(R Z5669 u100 100),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1637,(R Z6899 u116 116),Z1637,Z1637⟩,⟨(R Z2608 u116 116),(R (R Z7768 u28 28) u116 116),(R Z2608 u116 116),(R Z2608 u116 116)⟩⟩,⟨⟨(R u7 Z339 7),Z4447,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1030,Z5982,Z1030,Z1030⟩,⟨Z1824,Z7026,Z1824,Z1824⟩,Z2852⟩,⟨⟨(R u76 Z520 76),Z4676,(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R u71 Z1172 71),Z6586,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2052,Z7378,Z2052,Z2052⟩,(R u126 Z3207 126)⟩,⟨⟨Z685,(R Z5350 u60 60),Z685,Z685⟩,⟨(R u84 Z1431 84),Z6806,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),Z7614,(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3545,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z692,(R (R Z5371 u60 60) u102 102),Z692,Z692⟩,⟨(R u76 Z1436 76),Z6812,(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨(R u111 Z2334 111),(R Z7628 u116 116),(R u111 Z2334 111),(R u111 Z2334 111)⟩⟩,⟨⟨(R (R Z166 u12 12) u20 20),(R Z4115 u60 60),(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨(R u65 Z851 65),(R (R Z5685 u60 60) u100 100),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1654 u128 128),Z6906,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2619,(R Z7780 u116 116),Z2619,Z2619⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4470 u100 100) u102 102),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1046,Z6006,Z1046,Z1046⟩,⟨Z1829,Z7060,Z1829,Z1829⟩,(R u127 Z2859 127)⟩,⟨⟨(R u76 Z576 76),(R Z4687 u60 60),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1191,(R Z6622 u116 116),Z1191,Z1191⟩,⟨Z2076,Z7416,Z2076,Z2076⟩,(R u127 Z3255 127)⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3645,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u71 Z733 71),(R (R Z5471 u60 60) u91 91),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1485,(R Z6837 u116 116),Z1485,Z1485⟩,⟨(R u111 (R Z2449 u107 107) 111),Z7668,(R u111 (R Z2449 u107 107) 111),(R u111 (R Z2449 u107 107) 111)⟩⟩,⟨⟨Z267,Z4236,Z267,Z267⟩,⟨Z897,(R Z5740 u102 102),Z897,Z897⟩,⟨(R u65 Z1701 65),(R Z6936 u28 28),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2665,Z7829,Z2665,Z2665⟩⟩,⟨⟨(R u1 Z402 1),(R Z4526 u102 102),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1077,Z6126,Z1077,Z1077⟩,⟨Z1879,Z7197,Z1879,Z1879⟩,(R (R (R Z2900 u54 54) u64 64) u184 184)⟩,⟨⟨(R u76 Z592 76),(R Z4723 u60 60),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u84 Z1220 84),(R Z6721 u28 28),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u121 Z2128 121),(R Z7472 u116 116),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3359⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3756,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z779 u12 12),(R Z5579 u60 60),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u126 Z1545 126),(R Z6861 u116 116),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2507,Z7717,Z2507,Z2507⟩⟩,⟨⟨(R u7 Z306 7),(R Z4305 u60 60),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z938 u20 20),(R Z5798 u107 107),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1758,(R Z6972 u28 28),Z1758,Z1758⟩,Z2755⟩,⟨⟨Z460,(R Z4581 u60 60),Z460,Z460⟩,⟨Z1118,Z6370,Z1118,Z1118⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),Z7295,(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,(R u121 Z2949 121)⟩,⟨⟨Z626,(R (R Z5027 u60 60) u107 107),Z626,Z626⟩,⟨(R u57 Z1250 57),(R Z6746 u116 116),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2185,(R Z7525 u28 28),Z2185,Z2185⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4064 u91 91),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z800,(R Z5645 u60 60),Z800,Z800⟩,⟨(R u127 Z1589 127),Z6887,(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨Z2560,(R (R Z7752 u28 28) u116 116),Z2560,Z2560⟩⟩,⟨⟨(R u71 Z328 71),Z4371,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u84 Z1013 84),(R Z5858 u60 60),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1803,Z7001,Z1803,Z1803⟩,(R Z2821 u102 102)⟩,⟨⟨Z483,Z4651,Z483,Z483⟩,⟨(R u7 Z1145 7),Z6514,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u111 (R u71 Z2018 71) 111),Z7338,(R u111 (R u71 Z2018 71) 111),(R u111 (R u71 Z2018 71) 111)⟩,(R u57 Z3033 57)⟩,⟨⟨Z654,Z5270,Z654,Z654⟩,⟨Z1336,Z6780,Z1336,Z1336⟩,⟨(R (R Z2268 u12 12) u60 60),(R Z7589 u28 28),(R (R Z2268 u12 12) u60 60),(R (R Z2268 u12 12) u60 60)⟩,Z3472⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3550,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z700,(R Z5395 u60 60),Z700,Z700⟩,⟨(R u84 (R u76 Z1440 76) 84),Z6817,(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,⟨(R u126 Z2377 126),Z7636,(R u126 Z2377 126),(R u126 Z2377 126)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4200,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z859,(R Z5694 u100 100),Z859,Z859⟩,⟨(R Z1658 u128 128),Z6917,(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨Z2651,(R Z7801 u116 116),Z2651,Z2651⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4480 u100 100) u107 107),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1054,Z6030,Z1054,Z1054⟩,⟨Z1833,Z7075,Z1833,Z1833⟩,Z2864⟩,⟨⟨(R u76 Z580 76),Z4698,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1202,Z6650,Z1202,Z1202⟩,⟨(R Z2080 u102 102),Z7437,(R Z2080 u102 102),(R Z2080 u102 102)⟩,Z3317⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3661,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u71 Z742 71),(R (R Z5497 u60 60) u91 91),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1496 u125 125),(R Z6842 u28 28),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R (R (R (R Z2477 u46 46) u47 47) u64 64) u176 176),Z7673,(R (R (R (R Z2477 u46 46) u47 47) u64 64) u176 176),(R (R (R (R Z2477 u46 46) u47 47) u64 64) u176 176)⟩⟩,⟨⟨Z271,(R Z4247 u60 60),Z271,Z271⟩,⟨(R u84 Z903 84),(R (R Z5750 u60 60) u102 102),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1712,Z6941,Z1712,Z1712⟩,⟨Z2678,(R Z7844 u116 116),Z2678,Z2678⟩⟩,⟨⟨(R u65 Z422 65),(R Z4535 u102 102),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),(R Z6162 u116 116),(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨Z1897,Z7227,Z1897,Z1897⟩,Z2908⟩,⟨⟨(R u76 Z596 76),Z4924,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1224,Z6725,Z1224,Z1224⟩,⟨Z2151,(R Z7484 u116 116),Z2151,Z2151⟩,Z3376⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3821,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z783 u12 12),(R Z5592 u100 100),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1554,(R Z6867 u116 116),Z1554,Z1554⟩,⟨(R u57 Z2518 57),Z7729,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4328 u91 91) u102 102),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u84 Z947 84),(R (R Z5812 u60 60) u107 107),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R Z1762 u100 100),Z6977,(R Z1762 u100 100),(R Z1762 u100 100)⟩,Z2764⟩,⟨⟨(R u76 Z467 76),(R Z4594 u107 107),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1124,(R Z6410 u28 28),Z1124,Z1124⟩,⟨Z1977,Z7301,Z1977,Z1977⟩,(R u121 Z2956 121)⟩,⟨⟨Z632,(R Z5045 u60 60),Z632,Z632⟩,⟨(R u121 Z1271 121),Z6757,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2191,Z7532,Z2191,Z2191⟩,Z3425⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4079 u102 102),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z804,(R (R Z5656 u100 100) u102 102),Z804,Z804⟩,⟨Z1606,(R Z6891 u28 28),Z1606,Z1606⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R Z7757 u28 28) u116 116),(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u71 Z332 71),Z4403,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z5869 u60 60),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R (R Z1816 u100 100) u107 107),Z7011,(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,Z2829⟩,⟨⟨Z491,Z4662,Z491,Z491⟩,⟨(R u71 Z1158 71),(R Z6538 u28 28),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u111 (R u71 Z2023 71) 111),Z7347,(R u111 (R u71 Z2023 71) 111),(R u111 (R u71 Z2023 71) 111)⟩,(R u127 (R u121 Z3055 121) 127)⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),(R Z5296 u60 60),(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨Z1340,(R Z6791 u116 116),Z1340,Z1340⟩,⟨(R u76 Z2287 76),(R Z7593 u28 28),(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3613,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z704,(R Z5413 u60 60),Z704,Z704⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),Z6822,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R u126 Z2390 126),(R Z7647 u28 28),(R u126 Z2390 126),(R u126 Z2390 126)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4216,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z881,(R (R Z5700 u60 60) u100 100),Z881,Z881⟩,⟨(R u1 Z1672 1),Z6924,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2657,(R Z7813 u116 116),Z2657,Z2657⟩⟩,⟨⟨(R u71 Z368 71),(R Z4491 u100 100),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1064,Z6054,Z1064,Z1064⟩,⟨Z1837,Z7153,Z1837,Z1837⟩,(R u127 Z2869 127)⟩,⟨⟨(R u76 Z584 76),(R Z4702 u60 60),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R Z1207 u20 20),(R Z6710 u116 116),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u57 Z2086 57),(R (R Z7451 u28 28) u116 116),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3322⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3689,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u111 (R u71 Z749 71) 111),(R Z5519 u60 60),(R u111 (R u71 Z749 71) 111),(R u111 (R u71 Z749 71) 111)⟩,⟨(R u126 Z1530 126),(R Z6847 u28 28),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u111 Z2481 111),(R Z7693 u28 28),(R u111 Z2481 111),(R u111 Z2481 111)⟩⟩,⟨⟨Z294,(R Z4271 u102 102),Z294,Z294⟩,⟨Z908,Z5770,Z908,Z908⟩,⟨Z1723,Z6950,Z1723,Z1723⟩,Z2735⟩,⟨⟨(R u65 Z430 65),(R (R Z4546 u60 60) u102 102),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1103,Z6234,Z1103,Z1103⟩,⟨(R Z1919 u102 102),(R (R Z7255 u28 28) u116 116),(R Z1919 u102 102),(R Z1919 u102 102)⟩,(R (R Z2926 u116 116) u128 128)⟩,⟨⟨Z603,(R Z4950 u60 60),Z603,Z603⟩,⟨Z1228,Z6730,Z1228,Z1228⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),Z7505,(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,Z3384⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3854,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z788,(R Z5615 u60 60),Z788,Z788⟩,⟨Z1559,Z6874,Z1559,Z1559⟩,⟨(R u121 Z2541 121),(R (R Z7739 u28 28) u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4343 u91 91),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u84 Z998 84),(R Z5830 u60 60),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1767,Z6986,Z1767,Z1767⟩,(R Z2770 u125 125)⟩,⟨⟨Z473,(R (R Z4615 u60 60) u107 107),Z473,Z473⟩,⟨Z1128,Z6434,Z1128,Z1128⟩,⟨(R u7 Z1990 7),Z7320,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u121 Z2963 121)⟩,⟨⟨Z644,(R Z5206 u60 60),Z644,Z644⟩,⟨Z1288,Z6764,Z1288,Z1288⟩,⟨(R (R Z2210 u47 47) u171 171),Z7551,(R (R Z2210 u47 47) u171 171),(R (R Z2210 u47 47) u171 171)⟩,Z3443⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4091,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u1 Z817 1),(R Z5664 u100 100),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z6895,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2596,(R Z7762 u28 28),Z2596,Z2596⟩⟩,⟨⟨(R u7 Z336 7),(R Z4416 u60 60),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1025,Z5970,Z1025,Z1025⟩,⟨Z1821,(R Z7020 u116 116),Z1821,Z1821⟩,(R Z2849 u63 63)⟩,⟨⟨(R Z514 u12 12),(R Z4667 u60 60),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u71 Z1167 71),(R (R Z6562 u28 28) u116 116),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2042,Z7373,Z2042,Z2042⟩,(R u126 Z3204 126)⟩,⟨⟨Z680,(R Z5310 u60 60),Z680,Z680⟩,⟨Z1359,Z6799,Z1359,Z1359⟩,⟨(R (R (R (R Z2316 u46 46) u47 47) u61 61) u173 173),Z7608,(R (R (R (R Z2316 u46 46) u47 47) u61 61) u173 173),(R (R (R (R Z2316 u46 46) u47 47) u61 61) u173 173)⟩,Z3503⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3637,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u7 Z713 7),(R (R Z5448 u91 91) u100 100),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1476,(R Z6829 u28 28),Z1476,Z1476⟩,⟨(R u127 (R u111 Z2435 111) 127),Z7654,(R u127 (R u111 Z2435 111) 127),(R u127 (R u111 Z2435 111) 127)⟩⟩,⟨⟨Z247,Z4227,Z247,Z247⟩,⟨(R Z887 u20 20),(R (R Z5715 u60 60) u102 102),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u65 Z1694 65),Z6928,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2661 u116 116),Z7822,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨Z387,(R (R Z4507 u60 60) u100 100),Z387,Z387⟩,⟨Z1073,Z6074,Z1073,Z1073⟩,⟨Z1873,(R Z7165 u116 116),Z1873,Z1873⟩,Z2885⟩,⟨⟨(R u76 Z588 76),(R Z4713 u60 60),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u84 Z1213 84),Z6717,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u121 Z2115 121),Z7464,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3352⟩⟩,⟨⟨⟨Z35,Z3694,Z35,Z35⟩,⟨Z768,(R (R Z5557 u60 60) u107 107),Z768,Z768⟩,⟨(R u126 Z1539 126),Z6852,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u111 Z2489 111),Z7708,(R u111 Z2489 111),(R u111 Z2489 111)⟩⟩,⟨⟨(R Z298 u102 102),Z4294,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z917,(R Z5781 u60 60),Z917,Z917⟩,⟨Z1729,(R Z6957 u116 116),Z1729,Z1729⟩,(R (R (R Z2744 u54 54) u61 61) u181 181)⟩,⟨⟨Z446,Z4559,Z446,Z446⟩,⟨Z1108,Z6334,Z1108,Z1108⟩,⟨Z1925,Z7274,Z1925,Z1925⟩,(R u57 Z2945 57)⟩,⟨⟨Z620,(R (R Z4991 u100 100) u102 102),Z620,Z620⟩,⟨(R u57 Z1242 57),(R Z6738 u28 28),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2175,Z7513,Z2175,Z2175⟩,Z3390⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3966 u60 60),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u76 Z796 76),Z5634,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1581,(R Z6883 u116 116),Z1581,Z1581⟩,⟨(R u121 Z2548 121),(R (R Z7746 u28 28) u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4356 u91 91),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u84 Z1004 84),(R Z5845 u60 60),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1787,(R Z6995 u28 28),Z1787,Z1787⟩,(R u126 Z2807 126)⟩,⟨⟨(R u76 Z479 76),Z4631,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u7 Z1137 7),Z6462,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2010 71),Z7334,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨Z650,(R Z5252 u100 100),Z650,Z650⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z6772,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2247,(R Z7568 u28 28),Z2247,Z2247⟩,Z3449⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z4107,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R u65 Z843 65),(R (R Z5670 u60 60) u100 100),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1638,Z6900,Z1638,Z1638⟩,⟨(R Z2610 u116 116),Z7769,(R Z2610 u116 116),(R Z2610 u116 116)⟩⟩,⟨⟨(R u7 Z340 7),Z4451,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1032,Z5986,Z1032,Z1032⟩,⟨Z1825,(R Z7029 u116 116),Z1825,Z1825⟩,(R u127 Z2853 127)⟩,⟨⟨(R (R Z545 u91 91) u107 107),Z4679,(R (R Z545 u91 91) u107 107),(R (R Z545 u91 91) u107 107)⟩,⟨(R u71 Z1174 71),(R Z6594 u116 116),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2053,(R Z7386 u116 116),Z2053,Z2053⟩,(R u126 Z3208 126)⟩,⟨⟨Z686,(R (R Z5361 u60 60) u100 100),Z686,Z686⟩,⟨(R u76 Z1432 76),Z6807,(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨(R u111 Z2323 111),(R Z7616 u116 116),(R u111 Z2323 111),(R u111 Z2323 111)⟩,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3546,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z693,Z5375,Z693,Z693⟩,⟨(R u84 (R u76 Z1437 76) 84),Z6813,(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,⟨(R u111 Z2336 111),(R Z7633 u28 28),(R u111 Z2336 111),(R u111 Z2336 111)⟩⟩,⟨⟨(R u84 (R u76 Z181 76) 84),(R Z4116 u60 60),(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨(R u65 Z853 65),(R Z5689 u100 100),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1655 u128 128),Z6910,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨Z2620,(R Z7792 u116 116),Z2620,Z2620⟩⟩,⟨⟨(R u71 Z361 71),(R Z4473 u100 100),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1049,Z6010,Z1049,Z1049⟩,⟨Z1830,Z7061,Z1830,Z1830⟩,(R u127 Z2860 127)⟩,⟨⟨(R u76 Z577 76),(R Z4688 u60 60),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1196,Z6634,Z1196,Z1196⟩,⟨(R (R Z2077 u100 100) u102 102),Z7418,(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,(R u127 (R u111 Z3256 111) 127)⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3647,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u71 Z736 71),(R (R (R Z5479 u60 60) u91 91) u107 107),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1487,Z6838,Z1487,Z1487⟩,⟨Z2454,Z7669,Z2454,Z2454⟩⟩,⟨⟨Z268,Z4239,Z268,Z268⟩,⟨Z899,(R (R Z5741 u60 60) u102 102),Z899,Z899⟩,⟨(R u65 Z1703 65),Z6938,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2667,(R Z7832 u116 116),Z2667,Z2667⟩⟩,⟨⟨(R u65 Z415 65),(R Z4530 u102 102),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1079,Z6134,Z1079,Z1079⟩,⟨Z1885,Z7203,Z1885,Z1885⟩,(R (R (R Z2902 u54 54) u64 64) u184 184)⟩,⟨⟨(R u76 Z593 76),(R Z4724 u60 60),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u84 Z1221 84),Z6722,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2136,Z7478,Z2136,Z2136⟩,Z3372⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3795,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z780 u12 12),(R Z5582 u60 60),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u126 Z1546 126),Z6863,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u57 Z2509 57),Z7723,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4307 u60 60),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R Z940 u20 20),(R (R Z5800 u60 60) u107 107),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R (R Z1759 u100 100) u102 102),Z6973,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,Z2757⟩,⟨⟨(R Z461 u12 12),(R Z4583 u60 60),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1119,Z6382,Z1119,Z1119⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),(R Z7297 u28 28),(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,(R u121 Z2951 121)⟩,⟨⟨Z628,(R Z5034 u60 60),Z628,Z628⟩,⟨(R u57 Z1251 57),Z6751,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2186,(R Z7526 u28 28),Z2186,Z2186⟩,Z3418⟩⟩,⟨⟨⟨Z87,Z4067,Z87,Z87⟩,⟨(R u76 Z801 76),(R Z5648 u60 60),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R u127 Z1594 127),Z6888,(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨Z2563,(R Z7753 u28 28),Z2563,Z2563⟩⟩,⟨⟨(R u71 Z329 71),(R Z4379 u102 102),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u84 Z1017 84),(R Z5860 u60 60),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R (R Z1813 u100 100) u107 107),Z7003,(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,Z2825⟩,⟨⟨Z484,Z4654,Z484,Z484⟩,⟨(R u7 Z1146 7),Z6518,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2019 71),(R Z7341 u116 116),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u57 Z3034 57)⟩,⟨⟨Z657,(R Z5275 u60 60),Z657,Z657⟩,⟨Z1337,Z6786,Z1337,Z1337⟩,⟨Z2280,(R Z7590 u28 28),Z2280,Z2280⟩,Z3475⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3551,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z701,(R Z5401 u60 60),Z701,Z701⟩,⟨Z1447,Z6818,Z1447,Z1447⟩,⟨(R u126 Z2380 126),Z7639,(R u126 Z2380 126),(R u126 Z2380 126)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4203,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z864,(R (R Z5696 u60 60) u100 100),Z864,Z864⟩,⟨Z1659,Z6919,Z1659,Z1659⟩,⟨Z2652,(R Z7806 u116 116),Z2652,Z2652⟩⟩,⟨⟨(R u71 Z365 71),(R Z4482 u100 100),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1056,Z6038,Z1056,Z1056⟩,⟨Z1834,(R Z7097 u28 28),Z1834,Z1834⟩,(R u127 Z2865 127)⟩,⟨⟨(R u76 Z581 76),Z4699,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R Z1203 u20 20),(R Z6666 u116 116),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R Z2081 u100 100),(R Z7446 u28 28),(R Z2081 u100 100),(R Z2081 u100 100)⟩,Z3318⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3663,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u71 Z745 71),(R (R Z5501 u60 60) u91 91),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1497 u125 125),(R Z6843 u28 28),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R (R (R (R Z2478 u46 46) u47 47) u64 64) u176 176),(R Z7676 u116 116),(R (R (R (R Z2478 u46 46) u47 47) u64 64) u176 176),(R (R (R (R Z2478 u46 46) u47 47) u64 64) u176 176)⟩⟩,⟨⟨Z284,(R Z4248 u60 60),Z284,Z284⟩,⟨(R u84 Z904 84),(R Z5757 u107 107),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1713,(R Z6944 u116 116),Z1713,Z1713⟩,⟨(R (R Z2691 u20 20) u60 60),Z7845,(R (R Z2691 u20 20) u60 60),(R (R Z2691 u20 20) u60 60)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4539 u102 102),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z6202,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨Z1909,Z7239,Z1909,Z1909⟩,Z2914⟩,⟨⟨(R u76 Z597 76),Z4932,(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R u84 Z1225 84),Z6726,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),(R Z7491 u28 28),(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,Z3378⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3823,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z784 u12 12),(R (R Z5596 u60 60) u100 100),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨Z1555,Z6868,Z1555,Z1555⟩,⟨(R u57 Z2522 57),(R Z7734 u28 28),(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4332 u91 91),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u84 Z950 84),(R (R Z5814 u60 60) u107 107),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R Z1763 u102 102),Z6978,(R Z1763 u102 102),(R Z1763 u102 102)⟩,(R Z2766 u125 125)⟩,⟨⟨(R u76 Z469 76),(R Z4600 u107 107),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨Z1125,Z6414,Z1125,Z1125⟩,⟨(R u7 Z1981 7),Z7302,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u121 Z2957 121)⟩,⟨⟨Z635,(R Z5049 u60 60),Z635,Z635⟩,⟨(R u121 Z1279 121),Z6759,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2197,Z7533,Z2197,Z2197⟩,Z3427⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4083,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z808,(R (R Z5660 u100 100) u102 102),Z808,Z808⟩,⟨Z1614,Z6892,Z1614,Z1614⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),(R Z7758 u28 28),(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u71 Z333 71),Z4404,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R u84 Z1021 84) u116 116),Z5954,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R Z1817 u107 107),(R Z7014 u116 116),(R Z1817 u107 107),(R Z1817 u107 107)⟩,Z2832⟩,⟨⟨Z493,Z4663,Z493,Z493⟩,⟨(R u71 Z1161 71),(R Z6542 u28 28),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2030,(R Z7357 u28 28),Z2030,Z2030⟩,(R (R Z3118 u116 116) u128 128)⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R Z5301 u60 60),(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨Z1352,Z6793,Z1352,Z1352⟩,⟨(R (R Z2289 u100 100) u107 107),(R (R Z7595 u28 28) u116 116),(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3632,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z705,(R Z5415 u60 60),Z705,Z705⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),Z6823,(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨(R u126 Z2393 126),(R Z7648 u28 28),(R u126 Z2393 126),(R u126 Z2393 126)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4218 u107 107),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z882,(R (R Z5703 u60 60) u100 100),Z882,Z882⟩,⟨(R u1 Z1678 1),Z6925,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2658,Z7814,Z2658,Z2658⟩⟩,⟨⟨(R u71 Z369 71),(R Z4498 u100 100),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1067,Z6058,Z1067,Z1067⟩,⟨Z1838,Z7154,Z1838,Z1838⟩,Z2874⟩,⟨⟨(R u76 Z585 76),(R Z4703 u60 60),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u84 Z1209 84),Z6713,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u57 Z2089 57),(R Z7452 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3323⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3690,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u111 (R u71 Z751 71) 111),(R (R Z5530 u60 60) u100 100),(R u111 (R u71 Z751 71) 111),(R u111 (R u71 Z751 71) 111)⟩,⟨(R u126 Z1533 126),Z6848,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R u111 Z2482 111),(R (R Z7695 u28 28) u116 116),(R u111 Z2482 111),(R u111 Z2482 111)⟩⟩,⟨⟨(R Z295 u102 102),Z4275,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z909,(R Z5772 u60 60),Z909,Z909⟩,⟨Z1724,Z6953,Z1724,Z1724⟩,(R (R (R Z2740 u54 54) u61 61) u181 181)⟩,⟨⟨(R u65 Z431 65),(R (R Z4547 u60 60) u102 102),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1104,Z6294,Z1104,Z1104⟩,⟨(R Z1920 u102 102),(R Z7256 u28 28),(R Z1920 u102 102),(R Z1920 u102 102)⟩,(R Z2928 u128 128)⟩,⟨⟨Z609,(R (R Z4964 u60 60) u91 91),Z609,Z609⟩,⟨Z1232,Z6731,Z1232,Z1232⟩,⟨Z2164,Z7506,Z2164,Z2164⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3866,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u76 Z790 76),(R (R Z5623 u60 60) u107 107),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1564,(R Z6876 u116 116),Z1564,Z1564⟩,⟨(R u121 Z2542 121),(R Z7742 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4344 u91 91),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u84 Z999 84),(R Z5833 u60 60),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1768,Z6988,Z1768,Z1768⟩,(R Z2771 u125 125)⟩,⟨⟨Z476,(R (R Z4616 u60 60) u107 107),Z476,Z476⟩,⟨Z1129,(R Z6442 u116 116),Z1129,Z1129⟩,⟨(R u7 Z1993 7),(R Z7322 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨Z646,(R (R Z5220 u60 60) u91 91),Z646,Z646⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z6766,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2242,Z7552,Z2242,Z2242⟩,Z3445⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4099,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u1 Z821 1),(R Z5666 u100 100),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1633,Z6896,Z1633,Z1633⟩,⟨Z2605,(R (R Z7764 u28 28) u116 116),Z2605,Z2605⟩⟩,⟨⟨(R u7 Z337 7),(R Z4427 u102 102),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1027,Z5974,Z1027,Z1027⟩,⟨Z1822,Z7021,Z1822,Z1822⟩,(R Z2850 u63 63)⟩,⟨⟨(R Z515 u12 12),(R Z4668 u60 60),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u71 Z1169 71),Z6570,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2044,(R Z7375 u116 116),Z2044,Z2044⟩,(R u126 Z3205 126)⟩,⟨⟨Z683,(R (R Z5325 u60 60) u91 91),Z683,Z683⟩,⟨(R (R Z1363 u28 28) u155 155),Z6802,(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,⟨(R (R (R (R Z2318 u46 46) u47 47) u61 61) u173 173),Z7612,(R (R (R (R Z2318 u46 46) u47 47) u61 61) u173 173),(R (R (R (R Z2318 u46 46) u47 47) u61 61) u173 173)⟩,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3641,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u7 Z716 7),(R (R (R Z5452 u60 60) u91 91) u100 100),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1479,Z6830,Z1479,Z1479⟩,⟨(R u127 (R u111 Z2437 111) 127),Z7661,(R u127 (R u111 Z2437 111) 127),(R u127 (R u111 Z2437 111) 127)⟩⟩,⟨⟨Z263,Z4231,Z263,Z263⟩,⟨(R u84 Z891 84),(R (R (R Z5723 u60 60) u102 102) u107 107),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u65 Z1695 65),(R Z6930 u116 116),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2662 u116 116),Z7823,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4508 u60 60) u100 100),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1074,Z6082,Z1074,Z1074⟩,⟨Z1874,(R Z7168 u116 116),Z1874,Z1874⟩,Z2888⟩,⟨⟨(R u76 Z589 76),(R Z4715 u60 60),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R u84 Z1215 84),Z6718,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u121 Z2117 121),(R Z7466 u116 116),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3353⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3696,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z772,(R Z5564 u60 60),Z772,Z772⟩,⟨(R u126 Z1541 126),Z6856,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2491,Z7712,Z2491,Z2491⟩⟩,⟨⟨(R u7 Z302 7),Z4295,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z928,(R Z5784 u60 60),Z928,Z928⟩,⟨Z1734,(R Z6961 u28 28),Z1734,Z1734⟩,Z2748⟩,⟨⟨Z450,Z4566,Z450,Z450⟩,⟨Z1112,(R Z6342 u116 116),Z1112,Z1112⟩,⟨Z1928,(R Z7276 u116 116),Z1928,Z1928⟩,(R u57 Z2946 57)⟩,⟨⟨Z621,(R (R Z5000 u60 60) u100 100),Z621,Z621⟩,⟨(R u57 Z1244 57),Z6741,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2177,Z7516,Z2177,Z2177⟩,Z3412⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4055,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u76 Z797 76),Z5635,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1582,Z6884,Z1582,Z1582⟩,⟨(R u121 Z2550 121),(R Z7748 u28 28),(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4361 u60 60) u91 91),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u84 Z1007 84),(R Z5848 u60 60),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1788,(R Z6996 u28 28),Z1788,Z1788⟩,(R u126 Z2809 126)⟩,⟨⟨(R u76 Z480 76),Z4635,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R u7 Z1139 7),Z6474,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u111 (R u71 Z2012 71) 111),Z7335,(R u111 (R u71 Z2012 71) 111),(R u111 (R u71 Z2012 71) 111)⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨Z651,(R Z5253 u100 100),Z651,Z651⟩,⟨Z1319,Z6774,Z1319,Z1319⟩,⟨Z2253,(R Z7578 u28 28),Z2253,Z2253⟩,Z3469⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4111,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u65 Z845 65),(R (R Z5676 u100 100) u107 107),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1640,Z6902,Z1640,Z1640⟩,⟨Z2611,Z7772,Z2611,Z2611⟩⟩,⟨⟨(R u7 Z341 7),Z4452,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1038,(R Z5990 u28 28),Z1038,Z1038⟩,⟨Z1826,Z7030,Z1826,Z1826⟩,Z2855⟩,⟨⟨(R u76 Z573 76),Z4683,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u71 Z1175 71),Z6602,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2054,(R Z7393 u116 116),Z2054,Z2054⟩,(R u126 Z3209 126)⟩,⟨⟨Z687,(R (R Z5364 u102 102) u107 107),Z687,Z687⟩,⟨Z1433,(R Z6808 u28 28),Z1433,Z1433⟩,⟨(R u111 Z2325 111),(R Z7621 u116 116),(R u111 Z2325 111),(R u111 Z2325 111)⟩,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3547,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z695,(R Z5380 u60 60),Z695,Z695⟩,⟨(R u84 Z1438 84),Z6814,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2339,Z7634,Z2339,Z2339⟩⟩,⟨⟨(R u84 (R u76 Z184 76) 84),(R Z4194 u91 91),(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,⟨(R u65 Z854 65),(R (R Z5691 u60 60) u100 100),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1656 u128 128),(R Z6915 u116 116),(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨Z2623,Z7798,Z2623,Z2623⟩⟩,⟨⟨(R u71 Z362 71),(R Z4475 u100 100),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1051,Z6014,Z1051,Z1051⟩,⟨Z1831,(R Z7072 u28 28),Z1831,Z1831⟩,(R u127 Z2862 127)⟩,⟨⟨(R u76 Z578 76),Z4695,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1197,Z6638,Z1197,Z1197⟩,⟨(R (R Z2078 u100 100) u102 102),Z7427,(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,(R u127 (R u111 Z3257 111) 127)⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3649,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u71 Z739 71),(R (R Z5486 u60 60) u91 91),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1490,(R Z6839 u28 28),Z1490,Z1490⟩,⟨Z2472,(R Z7671 u116 116),Z2472,Z2472⟩⟩,⟨⟨Z269,Z4240,Z269,Z269⟩,⟨(R u84 Z901 84),(R (R Z5745 u60 60) u102 102),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u65 Z1704 65),Z6939,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2669,(R Z7838 u116 116),Z2669,Z2669⟩⟩,⟨⟨(R u65 Z418 65),(R Z4531 u102 102),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1082,Z6138,Z1082,Z1082⟩,⟨Z1893,Z7204,Z1893,Z1893⟩,(R (R Z2903 u64 64) u184 184)⟩,⟨⟨(R u76 Z594 76),(R Z4922 u91 91),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1222,Z6723,Z1222,Z1222⟩,⟨Z2140,(R Z7481 u116 116),Z2140,Z2140⟩,Z3373⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3799,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z781 u12 12),(R Z5584 u60 60),(R Z781 u12 12),(R Z781 u12 12)⟩,⟨Z1547,Z6864,Z1547,Z1547⟩,⟨(R u57 Z2512 57),(R Z7725 u116 116),(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u7 Z310 7),(R Z4308 u60 60),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R Z942 u20 20),(R (R Z5805 u60 60) u107 107),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R (R Z1760 u100 100) u102 102),Z6974,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,Z2758⟩,⟨⟨(R Z462 u12 12),(R Z4584 u60 60),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1121,Z6386,Z1121,Z1121⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),Z7299,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,(R u121 Z2953 121)⟩,⟨⟨Z629,(R Z5040 u60 60),Z629,Z629⟩,⟨(R u121 Z1268 121),(R Z6754 u28 28),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2187,(R Z7527 u28 28),Z2187,Z2187⟩,Z3422⟩⟩,⟨⟨⟨Z88,Z4071,Z88,Z88⟩,⟨(R u76 Z802 76),(R Z5650 u60 60),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R u127 Z1595 127),Z6889,(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨Z2576,(R Z7754 u28 28),Z2576,Z2576⟩⟩,⟨⟨(R u71 Z330 71),Z4383,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z5864 u60 60),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R Z1814 u100 100),Z7004,(R Z1814 u100 100),(R Z1814 u100 100)⟩,Z2826⟩,⟨⟨Z485,Z4655,Z485,Z485⟩,⟨(R u7 Z1148 7),(R Z6526 u116 116),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u111 (R u71 Z2021 71) 111),Z7342,(R u111 (R u71 Z2021 71) 111),(R u111 (R u71 Z2021 71) 111)⟩,(R u127 (R u121 Z3045 121) 127)⟩,⟨⟨Z663,(R (R Z5283 u60 60) u107 107),Z663,Z663⟩,⟨Z1338,Z6788,Z1338,Z1338⟩,⟨(R u76 Z2281 76),(R Z7591 u28 28),(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3489⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3606,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z702,(R Z5406 u60 60),Z702,Z702⟩,⟨Z1461,(R Z6819 u28 28),Z1461,Z1461⟩,⟨(R u126 Z2384 126),(R Z7641 u116 116),(R u126 Z2384 126),(R u126 Z2384 126)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4204,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z869,(R Z5698 u100 100),Z869,Z869⟩,⟨(R u1 Z1663 1),Z6920,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2655,Z7808,Z2655,Z2655⟩⟩,⟨⟨(R u71 Z366 71),(R Z4483 u100 100),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1058,Z6042,Z1058,Z1058⟩,⟨Z1835,(R Z7132 u28 28),Z1835,Z1835⟩,(R u127 Z2866 127)⟩,⟨⟨(R u76 Z582 76),Z4700,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R Z1205 u20 20),(R Z6682 u116 116),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R (R Z2082 u100 100) u102 102),(R Z7447 u28 28),(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,Z3319⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3665,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u111 (R u71 Z746 71) 111),(R (R Z5504 u60 60) u91 91),(R u111 (R u71 Z746 71) 111),(R u111 (R u71 Z746 71) 111)⟩,⟨(R Z1498 u125 125),(R Z6844 u28 28),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R (R (R Z2479 u47 47) u64 64) u176 176),(R Z7683 u116 116),(R (R (R Z2479 u47 47) u64 64) u176 176),(R (R (R Z2479 u47 47) u64 64) u176 176)⟩⟩,⟨⟨Z287,Z4263,Z287,Z287⟩,⟨(R u84 Z905 84),(R (R Z5759 u60 60) u107 107),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1718,Z6945,Z1718,Z1718⟩,⟨(R (R Z2692 u20 20) u60 60),(R Z7851 u116 116),(R (R Z2692 u20 20) u60 60),(R (R Z2692 u20 20) u60 60)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4543 u102 102),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z6218,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨Z1911,(R Z7251 u28 28),Z1911,Z1911⟩,Z2920⟩,⟨⟨(R u76 Z598 76),(R Z4935 u60 60),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨(R u84 Z1226 84),Z6727,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),(R Z7502 u28 28),(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,Z3380⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3824,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u76 Z785 76),(R Z5601 u102 102),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1556,Z6869,Z1556,Z1556⟩,⟨(R u121 Z2535 121),(R Z7735 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4336 u91 91) u107 107),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z969 u91 91),(R Z5821 u60 60),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R (R Z1764 u100 100) u102 102),(R Z6980 u116 116),(R (R Z1764 u100 100) u102 102),(R (R Z1764 u100 100) u102 102)⟩,(R Z2767 u125 125)⟩,⟨⟨(R u76 Z470 76),(R Z4603 u107 107),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1126,Z6418,Z1126,Z1126⟩,⟨(R u7 Z1984 7),(R Z7310 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u121 Z2961 121)⟩,⟨⟨Z637,(R Z5052 u60 60),Z637,Z637⟩,⟨(R u121 Z1280 121),Z6760,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2198,Z7547,Z2198,Z2198⟩,Z3428⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4086 u107 107),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z811,(R (R (R Z5661 u60 60) u100 100) u102 102),Z811,Z811⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z6893,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R (R (R Z2586 u54 54) u58 58) u178 178),(R Z7759 u28 28),(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R (R Z2586 u54 54) u58 58) u178 178)⟩⟩,⟨⟨Z334,Z4408,Z334,Z334⟩,⟨(R (R u84 Z1022 84) u116 116),Z5958,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1819,Z7016,Z1819,Z1819⟩,(R Z2847 u63 63)⟩,⟨⟨Z509,(R Z4665 u60 60),Z509,Z509⟩,⟨(R u71 Z1163 71),(R Z6550 u28 28),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2038,(R (R Z7360 u28 28) u116 116),Z2038,Z2038⟩,(R (R Z3119 u116 116) u128 128)⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),(R Z5305 u60 60),(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨Z1355,Z6794,Z1355,Z1355⟩,⟨Z2295,(R Z7596 u28 28),Z2295,Z2295⟩,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3633,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u7 Z707 7),(R (R Z5429 u60 60) u91 91),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z6825,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R Z2396 u102 102),(R (R Z7650 u28 28) u116 116),(R Z2396 u102 102),(R Z2396 u102 102)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4220 u107 107),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z884,(R (R Z5705 u60 60) u100 100),Z884,Z884⟩,⟨(R u65 Z1689 65),Z6926,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2659,(R Z7817 u116 116),Z2659,Z2659⟩⟩,⟨⟨(R u71 Z370 71),(R Z4499 u100 100),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1070,(R Z6062 u28 28),Z1070,Z1070⟩,⟨(R Z1840 u164 164),(R Z7156 u116 116),(R Z1840 u164 164),(R Z1840 u164 164)⟩,Z2878⟩,⟨⟨(R u76 Z586 76),(R Z4704 u60 60),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1210,Z6715,Z1210,Z1210⟩,⟨(R u57 Z2095 57),Z7454,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3326⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3691,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z758,(R (R Z5540 u60 60) u102 102),Z758,Z758⟩,⟨(R u126 Z1535 126),Z6849,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u111 Z2485 111),Z7698,(R u111 Z2485 111),(R u111 Z2485 111)⟩⟩,⟨⟨(R Z296 u102 102),Z4283,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z910,Z5776,Z910,Z910⟩,⟨Z1725,Z6954,Z1725,Z1725⟩,(R (R (R Z2741 u54 54) u61 61) u181 181)⟩,⟨⟨Z436,(R (R Z4548 u60 60) u102 102),Z436,Z436⟩,⟨Z1105,Z6318,Z1105,Z1105⟩,⟨(R Z1921 u102 102),Z7268,(R Z1921 u102 102),(R Z1921 u102 102)⟩,(R (R Z2929 u116 116) u128 128)⟩,⟨⟨Z615,(R Z4977 u60 60),Z615,Z615⟩,⟨Z1235,Z6732,Z1235,Z1235⟩,⟨Z2171,Z7508,Z2171,Z2171⟩,Z3386⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3868,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u76 Z791 76),Z5625,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R Z1577 u63 63),(R Z6879 u116 116),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R u121 Z2544 121),(R Z7743 u28 28),(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4350 u91 91),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u84 Z1001 84),(R Z5835 u60 60),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1770,(R Z6990 u116 116),Z1770,Z1770⟩,(R u126 Z2800 126)⟩,⟨⟨(R u76 Z477 76),Z4623,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u7 Z1132 7),Z6446,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1996 7),Z7326,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨Z647,(R Z5233 u60 60),Z647,Z647⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z6767,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2243,(R Z7559 u116 116),Z2243,Z2243⟩,Z3446⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4102,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u1 Z823 1),(R Z5668 u100 100),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1635,Z6897,Z1635,Z1635⟩,⟨(R Z2607 u116 116),(R Z7765 u28 28),(R Z2607 u116 116),(R Z2607 u116 116)⟩⟩,⟨⟨(R u7 Z338 7),Z4431,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1028,Z5978,Z1028,Z1028⟩,⟨Z1823,(R Z7025 u116 116),Z1823,Z1823⟩,(R Z2851 u63 63)⟩,⟨⟨Z519,Z4675,Z519,Z519⟩,⟨(R u71 Z1171 71),Z6574,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2047,Z7377,Z2047,Z2047⟩,(R u126 Z3206 126)⟩,⟨⟨Z684,(R Z5338 u60 60),Z684,Z684⟩,⟨(R (R Z1364 u28 28) u155 155),Z6805,(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,⟨(R (R (R (R Z2319 u46 46) u47 47) u61 61) u173 173),Z7613,(R (R (R (R Z2319 u46 46) u47 47) u61 61) u173 173),(R (R (R (R Z2319 u46 46) u47 47) u61 61) u173 173)⟩,Z3506⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3642,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u7 Z719 7),(R (R (R Z5462 u60 60) u91 91) u102 102),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1481,Z6832,Z1481,Z1481⟩,⟨(R u127 (R u111 Z2441 111) 127),Z7663,(R u127 (R u111 Z2441 111) 127),(R u127 (R u111 Z2441 111) 127)⟩⟩,⟨⟨Z265,Z4232,Z265,Z265⟩,⟨(R u84 Z892 84),(R (R Z5730 u60 60) u102 102),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u65 Z1698 65),Z6931,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2663 u116 116),(R Z7825 u116 116),(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4514 u102 102),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1075,(R Z6094 u116 116),Z1075,Z1075⟩,⟨Z1876,(R Z7178 u28 28),Z1876,Z1876⟩,Z2897⟩,⟨⟨(R u76 Z590 76),(R Z4716 u60 60),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1217,Z6719,Z1217,Z1217⟩,⟨(R u121 Z2119 121),Z7469,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3355⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3727,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z774,(R Z5570 u60 60),Z774,Z774⟩,⟨(R u126 Z1542 126),Z6858,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2498,Z7713,Z2498,Z2498⟩⟩,⟨⟨(R u7 Z304 7),Z4299,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z932,(R Z5786 u60 60),Z932,Z932⟩,⟨Z1735,Z6965,Z1735,Z1735⟩,Z2749⟩,⟨⟨Z457,Z4571,Z457,Z457⟩,⟨Z1114,Z6354,Z1114,Z1114⟩,⟨Z1931,(R Z7285 u116 116),Z1931,Z1931⟩,(R u57 Z2947 57)⟩,⟨⟨Z623,(R (R Z5010 u60 60) u102 102),Z623,Z623⟩,⟨(R u57 Z1245 57),Z6743,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2180,Z7518,Z2180,Z2180⟩,Z3413⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4059,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z798,(R Z5636 u60 60),Z798,Z798⟩,⟨(R u127 Z1583 127),Z6885,(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R u121 Z2551 121),(R Z7749 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4363 u60 60) u91 91),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u84 Z1008 84),(R Z5850 u60 60),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1789,(R Z6997 u28 28),Z1789,Z1789⟩,(R u126 Z2813 126)⟩,⟨⟨(R u76 Z481 76),(R Z4643 u60 60),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u7 Z1141 7),(R Z6486 u116 116),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2013 71),Z7336,(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3018⟩,⟨⟨Z652,(R (R Z5256 u60 60) u100 100),Z652,Z652⟩,⟨Z1322,Z6775,Z1322,Z1322⟩,⟨(R Z2264 u12 12),Z7587,(R Z2264 u12 12),(R Z2264 u12 12)⟩,Z3470⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4113 u60 60),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u65 Z847 65),(R (R (R Z5678 u60 60) u100 100) u107 107),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1643,Z6903,Z1643,Z1643⟩,⟨(R Z2612 u116 116),Z7777,(R Z2612 u116 116),(R Z2612 u116 116)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4463 u60 60),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1041,Z5998,Z1041,Z1041⟩,⟨Z1827,(R Z7032 u116 116),Z1827,Z1827⟩,(R u127 Z2856 127)⟩,⟨⟨(R u76 Z574 76),(R Z4685 u60 60),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1182,Z6610,Z1182,Z1182⟩,⟨Z2055,Z7404,Z2055,Z2055⟩,(R (R u126 (R Z3210 u125 125) 126) u128 128)⟩,⟨⟨Z689,(R Z5365 u102 102),Z689,Z689⟩,⟨(R u84 (R u76 Z1434 76) 84),Z6809,(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,⟨Z2330,Z7622,Z2330,Z2330⟩,Z3522⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39436 ok39436)
