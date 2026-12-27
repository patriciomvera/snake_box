import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s27537 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 125353654730852) (lf 792716002487304214) (lf 155653)) (node (lf 95119232770189) (lf 819754092120686644) (lf 95119232770189) (lf 95119232770189)) (node (lf 14698569923) (lf 963880279876485192) (lf 14698569923) (lf 14698569923)) (node (lf 3293443) (lf 1103478676869480486) (lf 3293443) (lf 3293443))) (node (node (lf 1695883) (lf 10201579578) (lf 8781505954281794551846) (lf 1695883)) (node (lf 2039991) (lf 125356405981236) (lf 2039991) (lf 2039991)) (node (lf 1826911) (lf 981902373625217110) (lf 1826911) (lf 1826911)) (node (lf 3522881) (lf 138004682096710) (lf 3522881) (lf 3522881))) (node (node (lf 10268893333) (lf 11543085084) (lf 10268893333) (lf 10268893333)) (node (lf 1613893) (lf 136351656640566) (lf 1613893) (lf 1613893)) (node (lf 61029942616103) (lf 1130493675550572552) (lf 61029942616103) (lf 61029942616103)) (node (lf 3473791) (lf 720650713075810312) (lf 3473791) (lf 3473791))) (node (node (lf 10773348923200854310916) (lf 14227767324) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 127557309112456) (lf 7896107289032050409536) (lf 127557309112456) (lf 127557309112456)) (node (lf 2023635) (lf 1103478675795738646) (lf 2023635) (lf 2023635)) (node (lf 100064618856502) (lf 7010483400919983849484) (lf 100064618856502) (lf 100064618856502)))) (node (node (node (lf 1335435) (lf 116558433779740) (lf 1071939182068957206) (lf 1335435)) (node (lf 12819226795) (lf 1026919677798334516) (lf 12819226795) (lf 12819226795)) (node (lf 1098999269653250196) (lf 8265096220299510841420) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 3227927) (lf 1130511270018580522) (lf 3227927) (lf 3227927))) (node (node (lf 663585) (lf 1008916277895102536) (lf 936845484885590064) (lf 663585)) (node (lf 1414164371814563866) (lf 12214288438) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1004422578034032798) (lf 1117010363788755030) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3391829) (lf 138004279394392) (lf 3391829) (lf 3391829))) (node (node (lf 119857371897994) (lf 900819985864507420) (lf 119857371897994) (lf 119857371897994)) (node (lf 125907571875973) (lf 1026930672914726970) (lf 125907571875973) (lf 125907571875973)) (node (lf 66527500755045) (lf 137997836812296) (lf 66527500755045) (lf 66527500755045)) (node (lf 116558434230356) (lf 792708307113869320) (lf 116558434230356) (lf 116558434230356))) (node (node (lf 161635054829607) (lf 125351439925276) (lf 161635054829607) (lf 161635054829607)) (node (lf 1679437) (lf 8043735284817523802176) (lf 1679437) (lf 1679437)) (node (lf 8121147479) (lf 1130500273828397082) (lf 8121147479) (lf 8121147479)) (node (lf 918839886160166976) (lf 76971720097804) (lf 918839886160166976) (lf 918839886160166976)))) (node (node (node (lf 9463472261) (lf 98966247522356) (lf 8781695098869074690074) (lf 9463472261)) (node (lf 12282405043) (lf 8265042163909842763828) (lf 12282405043) (lf 12282405043)) (node (lf 48934106603593) (lf 126457528238156) (lf 48934106603593) (lf 48934106603593)) (node (lf 3227941) (lf 134701986283568) (lf 3227941) (lf 3227941))) (node (node (lf 46732801122323) (lf 1008922874964869204) (lf 999903577189843006) (lf 46732801122323)) (node (lf 105565935485086) (lf 8412634131997808754742) (lf 105565935485086) (lf 105565935485086)) (node (lf 1153045214564942032) (lf 1026943868799320160) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3440993) (lf 8559919828922833928200) (lf 3440993) (lf 3440993))) (node (node (lf 14966579355) (lf 475164) (lf 14966579355) (lf 14966579355)) (node (lf 1468229559387742274) (lf 1117009263874179130) (lf 1468229559387742274) (lf 1468229559387742274)) (node (lf 7449960491) (lf 1130496974353940492) (lf 7449960491) (lf 7449960491)) (node (lf 117656804573212) (lf 74772696842248) (lf 117656804573212) (lf 117656804573212))) (node (node (lf 1450149) (lf 918828887084318764) (lf 1450149) (lf 1450149)) (node (lf 990904631520952460) (lf 8412724209487914467392) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 206716307161192) (lf 1130507970812559392) (lf 206716307161192) (lf 206716307161192)) (node (lf 109960223506504) (lf 7010483405318030360596) (lf 109960223506504) (lf 109960223506504)))) (node (node (node (lf 10268778629) (lf 981884784526180406) (lf 87966836375584) (lf 10268778629)) (node (lf 30239992635415) (lf 954862085505450036) (lf 30239992635415) (lf 30239992635415)) (node (lf 1558297154224209946) (lf 8486511196778003169364) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3522869) (lf 1130531062570352702) (lf 3522869) (lf 3522869))) (node (node (lf 152835740327954) (lf 1035951069798908000) (lf 114355115524166) (lf 152835740327954)) (node (lf 106115557105825) (lf 9150566945342316298294) (lf 106115557105825) (lf 106115557105825)) (node (lf 6778806309) (lf 136354877866086) (lf 6778806309) (lf 6778806309)) (node (lf 3424627) (lf 7674521149379438624776) (lf 3424627) (lf 3424627))) (node (node (lf 123158188531870) (lf 1008916274136809500) (lf 123158188531870) (lf 123158188531870)) (node (lf 48933166948361) (lf 125351439925306) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040902830) (lf 1130491477332590612) (lf 16040902830) (lf 16040902830)) (node (lf 864790093561856052) (lf 6272559594774731063308) (lf 864790093561856052) (lf 864790093561856052))) (node (node (lf 96218878664867) (lf 116559775957036) (lf 96218878664867) (lf 96218878664867)) (node (lf 123159329751244) (lf 1116998269160849472) (lf 123159329751244) (lf 123159329751244)) (node (lf 1810621) (lf 1103473179177041956) (lf 1810621) (lf 1810621)) (node (lf 1026938371845161046) (lf 936830091722801172) (lf 1026938371845161046) (lf 1026938371845161046))))) (node (node (node (node (lf 548883) (lf 1138794) (lf 8191210135125922136086) (lf 548883)) (node (lf 103915728511117) (lf 8043600170231632674868) (lf 103915728511117) (lf 103915728511117)) (node (lf 48933972369429) (lf 1008916274808094792) (lf 48933972369429) (lf 48933972369429)) (node (lf 3449251) (lf 1103489671985922086) (lf 3449251) (lf 3449251))) (node (node (lf 1433759) (lf 981890282084319296) (lf 1044926379994955814) (lf 1433759)) (node (lf 1482905) (lf 136351522422836) (lf 1482905) (lf 1482905)) (node (lf 69825364451415) (lf 8412724221582542372950) (lf 69825364451415) (lf 69825364451415)) (node (lf 3227973) (lf 1130525565817438282) (lf 3227973) (lf 3227973))) (node (node (lf 88520954912905) (lf 864790088797028380) (lf 88520954912905) (lf 88520954912905)) (node (lf 97926681079912863791333380) (lf 918839882200645690) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 108203214782563847118798886) (lf 1103478674856214536) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 10201686044) (lf 738665110377365512) (lf 10201686044) (lf 10201686044))) (node (node (lf 12148121765) (lf 1026938369496236060) (lf 12148121765) (lf 12148121765)) (node (lf 58829979623499) (lf 9150485886046581620800) (lf 58829979623499) (lf 58829979623499)) (node (lf 2056371) (lf 134700241305622) (lf 2056371) (lf 2056371)) (node (lf 112159514787898) (lf 738667310608580620) (lf 112159514787898) (lf 112159514787898)))) (node (node (node (lf 1597603) (lf 125354526933020) (lf 720660608680460314) (lf 1597603)) (node (lf 16040583343) (lf 7527136372163099492404) (lf 16040583343) (lf 16040583343)) (node (lf 48934106488855) (lf 8265105227498765598796) (lf 48934106488855) (lf 48934106488855)) (node (lf 3195163) (lf 1130525563669954602) (lf 3195163) (lf 3195163))) (node (node (lf 1812111379) (lf 13423018056) (lf 999895880608448560) (lf 1812111379)) (node (lf 105565801316524) (lf 7527136373262611120182) (lf 105565801316524) (lf 105565801316524)) (node (lf 53332689952801) (lf 125358956118106) (lf 53332689952801) (lf 53332689952801)) (node (lf 3359063) (lf 1130531064717836382) (lf 3359063) (lf 3359063))) (node (node (lf 18143888236557) (lf 1026920777309929500) (lf 18143888236557) (lf 18143888236557)) (node (lf 125908377182341) (lf 963882476215304250) (lf 125908377182341) (lf 125908377182341)) (node (lf 1621353597059760200) (lf 1103512759717183496) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 126454038847590) (lf 7674701293364533772296) (lf 126454038847590) (lf 126454038847590))) (node (node (lf 15503581351) (lf 15435874332) (lf 15503581351) (lf 15503581351)) (node (lf 5436448781) (lf 116561118134336) (lf 5436448781) (lf 5436448781)) (node (lf 8523800631) (lf 1130514567479771162) (lf 8523800631) (lf 8523800631)) (node (lf 1026926277217255488) (lf 5903633724897170210836) (lf 1026926277217255488) (lf 1026926277217255488)))) (node (node (node (lf 10000375941) (lf 954862087250280500) (lf 792721500045443104) (lf 10000375941)) (node (lf 12282388627) (lf 7896125296833490157620) (lf 12282388627) (lf 12282388627)) (node (lf 66526426882121) (lf 136353133035596) (lf 66526426882121) (lf 66526426882121)) (node (lf 3260711) (lf 1130531061630828592) (lf 3260711) (lf 3260711))) (node (node (lf 117108257235091) (lf 116558434123860) (lf 8781695118660283990078) (lf 117108257235091)) (node (lf 35738356162593) (lf 954863183674900534) (lf 35738356162593) (lf 35738356162593)) (node (lf 1153045214430625952) (lf 1117015860944126048) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 3391845) (lf 7231790284410349322248) (lf 3391845) (lf 3391845))) (node (node (lf 8191210140627843104918) (lf 954868679756480540) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 57729259987013) (lf 14362001466) (lf 57729259987013) (lf 57729259987013)) (node (lf 61030076604459) (lf 1103489670241091596) (lf 61030076604459) (lf 61030076604459)) (node (lf 136348502523932) (lf 8560199052099731406856) (lf 136348502523932) (lf 136348502523932))) (node (node (lf 1908901) (lf 94566456180780) (lf 1908901) (lf 1908901)) (node (lf 16040730831) (lf 1026926275271098432) (lf 16040730831) (lf 16040730831)) (node (lf 16712130793) (lf 137999447277600) (lf 16712130793) (lf 16712130793)) (node (lf 1117004866834595916) (lf 738671708655091732) (lf 1117004866834595916) (lf 1117004866834595916)))) (node (node (node (lf 1155211) (lf 12215058486) (lf 936836689329520672) (lf 1155211)) (node (lf 11437512784544503578646) (lf 8265123228703135580212) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 122610245001371) (lf 1026937270387376212) (lf 122610245001371) (lf 122610245001371)) (node (lf 3359035) (lf 134703328460868) (lf 3359035) (lf 3359035))) (node (node (lf 118207768879251) (lf 123155503890528) (lf 127550328864838) (lf 118207768879251)) (node (lf 1597507) (lf 123157516910646) (lf 1597507) (lf 1597507)) (node (lf 6778560549) (lf 1032298) (lf 6778560549) (lf 6778560549)) (node (lf 3424633) (lf 5903651732698609958920) (lf 3424633) (lf 3424633))) (node (node (lf 2617548835) (lf 954875276826345500) (lf 2617548835) (lf 2617548835)) (node (lf 57729796874249) (lf 126450951569466) (lf 57729796874249) (lf 57729796874249)) (node (lf 974931) (lf 1130500273425743892) (lf 974931) (lf 974931)) (node (lf 1116991672695062580) (lf 666609715362562060) (lf 1116991672695062580) (lf 1116991672695062580))) (node (node (lf 1417261) (lf 117659287601196) (lf 1417261) (lf 1417261)) (node (lf 5839167571) (lf 112163608428616) (lf 5839167571) (lf 5839167571)) (node (lf 1720444884563640382) (lf 1130500274499485732) (lf 1720444884563640382) (lf 1720444884563640382)) (node (lf 117656804900950) (lf 909808494495481876) (lf 117656804900950) (lf 117656804900950))))) (node (node (node (node (lf 1138821) (lf 16644104312) (lf 999881586957139990) (lf 1138821)) (node (lf 846773498580123788) (lf 9150404814656219037748) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 1531270608053633044) (lf 125357748158536) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3211529) (lf 1130517866820010022) (lf 3211529) (lf 3211529))) (node (node (lf 106505) (lf 105563317682240) (lf 7010555475006696325162) (lf 106505)) (node (lf 2040001) (lf 900819985864540214) (lf 2040001) (lf 2040001)) (node (lf 123710025162959) (lf 125358687682646) (lf 123710025162959) (lf 123710025162959)) (node (lf 3293511) (lf 1103503968455868496) (lf 3293511) (lf 3293511))) (node (node (lf 720660063086346376) (lf 981883680853491740) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 117111747289283) (lf 1026926274868150330) (lf 117111747289283) (lf 117111747289283)) (node (lf 135805726941351) (lf 1103489669972656136) (lf 135805726941351) (lf 135805726941351)) (node (lf 98966248185908) (lf 747672309632122888) (lf 98966248185908) (lf 98966248185908))) (node (node (lf 15369281669) (lf 14630469660) (lf 15369281669) (lf 15369281669)) (node (lf 1486246157188948034) (lf 8265060184905422045248) (lf 1486246157188948034) (lf 1486246157188948034)) (node (lf 9224480056518695862450) (lf 1130525562327777302) (lf 9224480056518695862450) (lf 9224480056518695862450)) (node (lf 119856096297018) (lf 7453250294686092181516) (lf 119856096297018) (lf 119856096297018)))) (node (node (node (lf 1409359877) (lf 136349643374620) (lf 6494019610548032061466) (lf 1409359877)) (node (lf 11879702701) (lf 8412580087702768582708) (lf 11879702701) (lf 11879702701)) (node (lf 103367511405016791359471638) (lf 1008918473831350348) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3391773) (lf 1130507971886301232) (lf 3391773) (lf 3391773))) (node (node (lf 10403094675) (lf 963882480644571212) (lf 936853181466984510) (lf 10403094675)) (node (lf 69823350956087) (lf 8412580088802280210486) (lf 69823350956087) (lf 69823350956087)) (node (lf 1585320401457250336) (lf 14630600794) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3391835) (lf 5460866824533992112136) (lf 3391835) (lf 3391835))) (node (node (lf 1279038238836817932) (lf 1116992771199516700) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 8412670170696942895236) (lf 112157300195386) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15638257865) (lf 1130485979237498892) (lf 15638257865) (lf 15638257865)) (node (lf 10201653374) (lf 8781505937789120135176) (lf 10201653374) (lf 10201653374))) (node (node (lf 11879637157) (lf 16643981340) (lf 11879637157) (lf 11879637157)) (node (lf 112713566560397) (lf 963875880487796800) (lf 112713566560397) (lf 112713566560397)) (node (lf 16712130775) (lf 1130531060154433562) (lf 16712130775) (lf 16712130775)) (node (lf 1116998269764829248) (lf 5903651739295679725588) (lf 1116998269764829248) (lf 1116998269764829248)))) (node (node (node (lf 13221666949) (lf 1026919681288339508) (lf 855771896036704288) (lf 13221666949)) (node (lf 169328347856932) (lf 9150503893848021368884) (lf 169328347856932) (lf 169328347856932)) (node (lf 66526963769417) (lf 8412679184486756958292) (lf 66526963769417) (lf 66526963769417)) (node (lf 3244331) (lf 138001460543550) (lf 3244331) (lf 3244331))) (node (node (lf 117110136283269) (lf 1117010365533585494) (lf 1044942872669372484) (lf 117110136283269)) (node (lf 1441187619047604256) (lf 8043744286519220420662) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 15504023779) (lf 1117015861346893920) (lf 15504023779) (lf 15504023779)) (node (lf 3391851) (lf 8191020976244990836744) (lf 3391851) (lf 3391851))) (node (node (lf 6510092321) (lf 1026926274868150300) (lf 6510092321) (lf 6510092321)) (node (lf 44535120453641) (lf 1035947767908483130) (lf 44535120453641) (lf 44535120453641)) (node (lf 876589) (lf 1130514566540247052) (lf 876589) (lf 876589)) (node (lf 819749699241558060) (lf 999873890375893000) (lf 819749699241558060) (lf 819749699241558060))) (node (node (lf 1908873) (lf 900814490588217388) (lf 1908873) (lf 1908873)) (node (lf 1712209) (lf 126456722931776) (lf 1712209) (lf 1712209)) (node (lf 2105595) (lf 1130517866417356832) (lf 2105595) (lf 2105595)) (node (lf 981901276059746388) (lf 765693306419363860) (lf 981901276059746388) (lf 981901276059746388)))) (node (node (node (lf 42334217805837) (lf 112160387203130) (lf 7010528450110397169700) (lf 42334217805837)) (node (lf 12282290327) (lf 9150566944242804670516) (lf 12282290327) (lf 12282290327)) (node (lf 9224362949183415074970) (lf 9150621005030519259220) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3522875) (lf 134704133701702) (lf 3522875) (lf 3522875))) (node (node (lf 118209782210711) (lf 1245290) (lf 1044946171204403274) (lf 118209782210711)) (node (lf 5570650179) (lf 9150611981338590085174) (lf 5570650179) (lf 5570650179)) (node (lf 128108474179749) (lf 1130480481410842632) (lf 128108474179749) (lf 128108474179749)) (node (lf 3539321) (lf 7674539163777948139528) (lf 3539321) (lf 3539321))) (node (node (lf 12013838499) (lf 112157300195356) (lf 12013838499) (lf 12013838499)) (node (lf 128107132035269) (lf 868410) (lf 128107132035269) (lf 128107132035269)) (node (lf 1666396739890462770) (lf 1103509461987557396) (lf 1666396739890462770) (lf 1666396739890462770)) (node (lf 900819990092513334) (lf 8191020978444014092300) (lf 900819990092513334) (lf 900819990092513334))) (node (node (lf 24741897609229) (lf 123156845821996) (lf 24741897609229) (lf 24741897609229)) (node (lf 6107586627) (lf 116561655005256) (lf 6107586627) (lf 6107586627)) (node (lf 17248821441) (lf 1130514568150859812) (lf 17248821441) (lf 17248821441)) (node (lf 1117012563684425818) (lf 1071938082557329428) (lf 1117012563684425818) (lf 1117012563684425818))))) (node (node (node (node (lf 1204359) (lf 100065759117340) (lf 936831191771381782) (lf 1204359)) (node (lf 11879702695) (lf 918833285130829876) (lf 11879702695) (lf 11879702695)) (node (lf 1098999269653364932) (lf 109959619362888) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3178773) (lf 1103512761730449446) (lf 3178773) (lf 3178773))) (node (node (lf 270345) (lf 918844285347528776) (lf 1071950177185087530) (lf 270345)) (node (lf 34638576050203) (lf 981884780365168694) (lf 34638576050203) (lf 34638576050203)) (node (lf 1008928926708973774) (lf 1035945570495938646) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3244363) (lf 1130534362313244752) (lf 3244363) (lf 3244363))) (node (node (lf 1270064574820999186) (lf 1116991671687872540) (lf 1270064574820999186) (lf 1270064574820999186)) (node (lf 125907840344261) (lf 1116998268757737530) (lf 125907840344261) (lf 125907840344261)) (node (lf 1108013067185963174) (lf 1130514566271811592) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 105563317919808) (lf 765686709349597192) (lf 105563317919808) (lf 105563317919808))) (node (node (lf 8412526040113556504708) (lf 1035951066443415580) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 927853687049044106) (lf 112163071557696) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2007221) (lf 1130491477735243802) (lf 2007221) (lf 2007221)) (node (lf 1138746) (lf 792710506137124876) (lf 1138746) (lf 1138746)))) (node (node (node (lf 2483134469) (lf 94568201404460) (lf 7231979445490303877146) (lf 2483134469)) (node (lf 3691421747) (lf 864790092957876276) (lf 3691421747) (lf 3691421747)) (node (lf 135254360342678) (lf 125358016593996) (lf 135254360342678) (lf 135254360342678)) (node (lf 3178785) (lf 138000521019440) (lf 3178785) (lf 3178785))) (node (node (lf 12013723795) (lf 1117004867975446604) (lf 1071961172301365310) (lf 12013723795)) (node (lf 106115691372719) (lf 9150449851752004452406) (lf 106115691372719) (lf 106115691372719)) (node (lf 123710025113761) (lf 1117012562812010586) (lf 123710025113761) (lf 123710025113761)) (node (lf 3277151) (lf 6493884492663606050824) (lf 3277151) (lf 3277151))) (node (node (lf 12819112095) (lf 112155286781980) (lf 12819112095) (lf 12819112095)) (node (lf 1468220762355195970) (lf 963886874261880890) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 16712016073) (lf 1130491476795719692) (lf 16712016073) (lf 16712016073)) (node (lf 100064886702108) (lf 882780299661443080) (lf 100064886702108) (lf 100064886702108))) (node (node (lf 15637815463) (lf 9150395803058917769260) (lf 15637815463) (lf 15637815463)) (node (lf 121509793800333) (lf 981890278997311552) (lf 121509793800333) (lf 121509793800333)) (node (lf 16577650871) (lf 1130496975696117792) (lf 16577650871) (lf 16577650871)) (node (lf 1008916276754251848) (lf 7010456383720266088468) (lf 1008916276754251848) (lf 1008916276754251848)))) (node (node (node (lf 1237127) (lf 98966248079412) (lf 882793493800976416) (lf 1237127)) (node (lf 12685058197) (lf 8412670159695316156468) (lf 12685058197) (lf 12685058197)) (node (lf 52232909905947) (lf 119860995244116) (lf 52232909905947) (lf 52232909905947)) (node (lf 3375413) (lf 138001460691006) (lf 3375413) (lf 3375413))) (node (node (lf 7822230218758660702340) (lf 14630977626) (lf 999906875724726340) (lf 7822230218758660702340)) (node (lf 12953575585) (lf 8265123229802647207990) (lf 12953575585) (lf 12953575585)) (node (lf 15504007331) (lf 136354743648356) (lf 15504007331) (lf 15504007331)) (node (lf 3342703) (lf 7010438362724686807048) (lf 3342703) (lf 3342703))) (node (node (lf 123708011454623) (lf 1116998268757737500) (lf 123708011454623) (lf 123708011454623)) (node (lf 48933703852101) (lf 119855223881786) (lf 48933703852101) (lf 48933703852101)) (node (lf 1957999) (lf 1130525561656688652) (lf 1957999) (lf 1957999)) (node (lf 1116987274648551468) (lf 5682263784414951669772) (lf 1116987274648551468) (lf 1116987274648551468))) (node (node (lf 1342104577746755618) (lf 112161729380396) (lf 1342104577746755618) (lf 1342104577746755618)) (node (lf 123709085573321) (lf 1116998268758081600) (lf 123709085573321) (lf 123709085573321)) (node (lf 2105565) (lf 1130525562998865952) (lf 2105565) (lf 2105565)) (node (lf 1117009264881107028) (lf 855765298966937620) (lf 1117009264881107028) (lf 1117009264881107028)))) (node (node (node (lf 112159649513604) (lf 125354526933050) (lf 765703202024013862) (lf 112159649513604)) (node (lf 1581239) (lf 123157382692916) (lf 1581239) (lf 1581239)) (node (lf 14832853197) (lf 14228111444) (lf 14832853197) (lf 14832853197)) (node (lf 3375425) (lf 138003608223814) (lf 3375425) (lf 3375425))) (node (node (lf 7896026205551489900678) (lf 94561892663324) (lf 1071978764487606360) (lf 7896026205551489900678)) (node (lf 15235326147) (lf 1035927978309894198) (lf 15235326147) (lf 15235326147)) (node (lf 1099005867796758692) (lf 1130488177992351752) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3359103) (lf 7231844327605877866504) (lf 3359103) (lf 3359103))) (node (node (lf 15235113123) (lf 963886874261880860) (lf 15235113123) (lf 15235113123)) (node (lf 127557309112516) (lf 1032250) (lf 127557309112516) (lf 127557309112516)) (node (lf 2007251) (lf 1130488178931875862) (lf 2007251) (lf 2007251)) (node (lf 1026920779659116598) (lf 6272586616372495335436) (lf 1026920779659116598) (lf 1026920779659116598))) (node (node (lf 97318390292645) (lf 11543593004) (lf 97318390292645) (lf 97318390292645)) (node (lf 14295916691) (lf 8265105225299742343240) (lf 14295916691) (lf 14295916691)) (node (lf 3219847) (lf 1130531060825522212) (lf 3219847) (lf 3219847)) (node (lf 15301927012) (lf 8191075027137100775446) (lf 15301927012) (lf 15301927012)))))) (node (node (node (node (node (lf 286725) (lf 15436177510) (lf 792716003695263766) (lf 286725)) (node (lf 103915460059277) (lf 7084369478396991160372) (lf 103915460059277) (lf 103915460059277)) (node (lf 14698569875) (lf 8265123239698251857992) (lf 14698569875) (lf 14698569875)) (node (lf 3318163) (lf 1130500274633703462) (lf 3318163) (lf 3318163))) (node (node (lf 1302663) (lf 900825488791502912) (lf 882796792335859750) (lf 1302663)) (node (lf 16711606425) (lf 1026919679543509044) (lf 16711606425) (lf 16711606425)) (node (lf 53332690034775) (lf 119861129461846) (lf 53332690034775) (lf 53332690034775)) (node (lf 3547567) (lf 1103496271471706186) (lf 3547567) (lf 3547567))) (node (node (lf 88520954929289) (lf 1116987273641295900) (lf 88520954929289) (lf 88520954929289)) (node (lf 46734143692867) (lf 12214845494) (lf 46734143692867) (lf 46734143692867)) (node (lf 57731273252903) (lf 1103473177297993736) (lf 57731273252903) (lf 57731273252903)) (node (lf 3506559) (lf 8191075019440519381000) (lf 3506559) (lf 3506559))) (node (node (lf 11611185315) (lf 116556688949276) (lf 11611185315) (lf 11611185315)) (node (lf 1044949476249731208) (lf 8043681241621995257920) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 2023603) (lf 1130500273559961622) (lf 2023603) (lf 2023603)) (node (lf 100064887291958) (lf 7674566187574735667212) (lf 100064887291958) (lf 100064887291958)))) (node (node (node (lf 1597579) (lf 117657945423900) (lf 6272613645666841002010) (lf 1597579)) (node (lf 16040452267) (lf 12080070708) (lf 16040452267) (lf 16040452267)) (node (lf 1761367) (lf 116561923440716) (lf 1761367) (lf 1761367)) (node (lf 3277079) (lf 138000118366250) (lf 3277079) (lf 3277079))) (node (node (lf 663601) (lf 1026930676404617288) (lf 96762929397808) (lf 663601)) (node (lf 1414162721943142426) (lf 1116992771199549494) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1843297) (lf 8412724223781565628506) (lf 1843297) (lf 1843297)) (node (lf 3424597) (lf 134706147213400) (lf 3424597) (lf 3424597))) (node (node (lf 119857170497674) (lf 954863182198259740) (lf 119857170497674) (lf 119857170497674)) (node (lf 125908377247941) (lf 1035937872303685690) (lf 125908377247941) (lf 125908377247941)) (node (lf 57731273498697) (lf 1130525561388253192) (lf 57731273498697) (lf 57731273498697)) (node (lf 117657945825366) (lf 8560081958509419560968) (lf 117657945825366) (lf 117657945825366))) (node (node (lf 1324114369164140578) (lf 15301640220) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 5436448843) (lf 8265096213702441074752) (lf 5436448843) (lf 5436448843)) (node (lf 8121147447) (lf 1130507970409906202) (lf 8121147447) (lf 8121147447)) (node (lf 954868683179196480) (lf 936825694213242892) (lf 954868683179196480) (lf 954868683179196480)))) (node (node (node (lf 10000343173) (lf 864790094702706740) (lf 738678305724858400) (lf 10000343173)) (node (lf 12148170915) (lf 8412616116499787612212) (lf 12148170915) (lf 12148170915)) (node (lf 66526426882133) (lf 1035940072937799756) (lf 66526426882133) (lf 66526426882133)) (node (lf 3162407) (lf 138000521166896) (lf 3162407) (lf 3162407))) (node (node (lf 46732801187861) (lf 1026937273474383956) (lf 1044939574134636606) (lf 46732801187861)) (node (lf 864796144030826654) (lf 112162400469046) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1013431976714698912) (lf 126458870415456) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3490145) (lf 5534689829625983565832) (lf 3490145) (lf 3490145))) (node (node (lf 12819095703) (lf 8456192028) (lf 12819095703) (lf 12819095703)) (node (lf 1646665) (lf 116556688949306) (lf 1646665) (lf 1646665)) (node (lf 7181459499) (lf 1103478675124649996) (lf 7181459499) (lf 7181459499)) (node (lf 119856096296988) (lf 999873890375745544) (lf 119856096296988) (lf 119856096296988))) (node (node (lf 11879620745) (lf 981879282807029804) (lf 11879620745) (lf 11879620745)) (node (lf 990906280989720716) (lf 1008911876761583680) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 206716307161176) (lf 1103489671583268896) (lf 206716307161176) (lf 206716307161176)) (node (lf 963882479503720524) (lf 720657308937617428) (lf 963882479503720524) (lf 963882479503720524)))) (node (node (node (lf 13490004101) (lf 1008906382290452534) (lf 999887084515278880) (lf 13490004101)) (node (lf 34638307581975) (lf 8412679166894570913844) (lf 34638307581975) (lf 34638307581975)) (node (lf 1558295504352788506) (lf 1008922871877861460) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3359031) (lf 1103512763341062206) (lf 3359031) (lf 3359031))) (node (node (lf 152837887811602) (lf 123155503726688) (lf 999913472794427462) (lf 152837887811602)) (node (lf 12953460897) (lf 981884782781349942) (lf 12953460897) (lf 12953460897)) (node (lf 7047258181) (lf 15436071014) (lf 7047258181) (lf 7047258181)) (node (lf 3252619) (lf 675614716802023432) (lf 3252619) (lf 3252619))) (node (node (lf 1008911880453079192) (lf 1026930672914726940) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 57729259970569) (lf 15301640250) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040706222) (lf 1103472078591655956) (lf 16040706222) (lf 16040706222)) (node (lf 963869285364187188) (lf 6493920523659648335884) (lf 963869285364187188) (lf 963869285364187188))) (node (node (lf 95669055742090) (lf 9150539918246993887276) (lf 95669055742090) (lf 95669055742090)) (node (lf 123159329751240) (lf 7896125307828606435400) (lf 123159329751240) (lf 123159329751240)) (node (lf 1153058959936684220) (lf 1130494776941264932) (lf 1153058959936684220) (lf 1153058959936684220)) (node (lf 1035945571099918422) (lf 81369766608916) (lf 1035945571099918422) (lf 1035945571099918422))))) (node (node (node (node (lf 548899) (lf 136348770959466) (lf 8560145016600784257046) (lf 548899)) (node (lf 103915460010125) (lf 8264961099116549947444) (lf 103915460010125) (lf 103915460010125)) (node (lf 48933972254741) (lf 9150593976835685220424) (lf 48933972254741) (lf 48933972254741)) (node (lf 3514795) (lf 134701315047462) (lf 3514795) (lf 3514795))) (node (node (lf 1695903) (lf 1008911879848591424) (lf 999890383050309670) (lf 1695903)) (node (lf 2039989) (lf 12080627764) (lf 2039989) (lf 2039989)) (node (lf 1576312652513886294) (lf 1008923971389489238) (lf 1576312652513886294) (lf 1576312652513886294)) (node (lf 3162439) (lf 1130531063375659082) (lf 3162439) (lf 3162439))) (node (node (lf 10805780629) (lf 900818886352863260) (lf 10805780629) (lf 10805780629)) (node (lf 112713432342723) (lf 954868679756480570) (lf 112713432342723) (lf 112713432342723)) (node (lf 108203214755541699262988326) (lf 1130500272620437512) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 94568201642028) (lf 7674584199774221926408) (lf 94568201642028) (lf 94568201642028))) (node (node (lf 11611185285) (lf 14362001436) (lf 11611185285) (lf 11611185285)) (node (lf 58829979607107) (lf 900825487046672448) (lf 58829979607107) (lf 58829979607107)) (node (lf 1859795) (lf 137998776188950) (lf 1859795) (lf 1859795)) (node (lf 116557292929082) (lf 747674509863337996) (lf 116557292929082) (lf 116557292929082)))) (node (node (node (lf 7158066364012550996100) (lf 126454038577180) (lf 6272631660065350516762) (lf 7158066364012550996100)) (node (lf 8781505959783715651750) (lf 7822284277342989189172) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 52232641470535) (lf 117661435084876) (lf 52232641470535) (lf 52232641470535)) (node (lf 3244315) (lf 1103509463463952426) (lf 3244315) (lf 3244315))) (node (node (lf 5570207763) (lf 1117002668952191048) (lf 1071953475720118320) (lf 5570207763)) (node (lf 1564735) (lf 7822284278442500816950) (lf 1564735) (lf 1564735)) (node (lf 53332287299617) (lf 1026940570264436826) (lf 53332287299617) (lf 53332287299617)) (node (lf 3178841) (lf 1130534363252768862) (lf 3178841) (lf 3178841))) (node (node (lf 15944730714125) (lf 1035927976698888220) (lf 15944730714125) (lf 15944730714125)) (node (lf 8412670172896167502018) (lf 1008918473160097850) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 128108608659657) (lf 1130534357481406472) (lf 128108608659657) (lf 128108608659657)) (node (lf 10201686122) (lf 855758701897170952) (lf 10201686122) (lf 10201686122))) (node (node (lf 15503646887) (lf 126452293746716) (lf 15503646887) (lf 15503646887)) (node (lf 114912724082885) (lf 9150539929242110165056) (lf 114912724082885) (lf 114912724082885)) (node (lf 7986798679) (lf 1130517866014703642) (lf 7986798679) (lf 7986798679)) (node (lf 1035933476740448320) (lf 6272568606372032331796) (lf 1035933476740448320) (lf 1035933476740448320)))) (node (node (node (lf 11074117765) (lf 963869286505037876) (lf 792721501253402656) (lf 11074117765)) (node (lf 819754100241744018) (lf 8265060178308352278580) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 53332287332425) (lf 13691240524) (lf 53332287332425) (lf 53332287332425)) (node (lf 3309863) (lf 1103512762401538096) (lf 3309863) (lf 3309863))) (node (node (lf 117110136283283) (lf 1008923974476496982) (lf 936856480001867844) (lf 117110136283283)) (node (lf 1441187619047604256) (lf 116560447045686) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1859683) (lf 123153758896224) (lf 1859683) (lf 1859683)) (node (lf 3424615) (lf 666607516339306504) (lf 3424615) (lf 3424615))) (node (node (lf 1318945) (lf 963875879145439260) (lf 1318945) (lf 1318945)) (node (lf 40136939708425) (lf 1117010363385823290) (lf 40136939708425) (lf 40136939708425)) (node (lf 13355938164155175485482) (lf 134699570216972) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 136348770959388) (lf 936823495189987336) (lf 136348770959388) (lf 136348770959388))) (node (node (lf 1450121) (lf 864785693569187884) (lf 1450121) (lf 1450121)) (node (lf 14966972619) (lf 125357211287616) (lf 14966972619) (lf 14966972619)) (node (lf 17249018089) (lf 1103492970118201376) (lf 17249018089) (lf 17249018089)) (node (lf 1117004867103031372) (lf 6272640663966070390804) (lf 1117004867103031372) (lf 1117004867103031372)))) (node (node (node (lf 1269899) (lf 100065759707190) (lf 8560226086891635212320) (lf 1269899)) (node (lf 12282388631) (lf 8412697181293080428596) (lf 12282388631) (lf 12282388631)) (node (lf 9224371956933029675210) (lf 125358553464916) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3391803) (lf 138001863344196) (lf 3391803) (lf 3391803))) (node (node (lf 118208171548823) (lf 15302066276) (lf 130849266401350) (lf 118208171548823)) (node (lf 4765294659) (lf 9150593966940080570422) (lf 4765294659) (lf 4765294659)) (node (lf 13134550210374361710628) (lf 136347898544234) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3449251) (lf 7010456377123196321800) (lf 3449251) (lf 3449251))) (node (node (lf 2885984291) (lf 963882476215304220) (lf 2885984291) (lf 2885984291)) (node (lf 57730333745161) (lf 15435874362) (lf 57730333745161) (lf 57730333745161)) (node (lf 974899) (lf 1103489670777962516) (lf 974899) (lf 974899)) (node (lf 98965107228724) (lf 7453151215494289850380) (lf 98965107228724) (lf 98965107228724))) (node (node (lf 26941055131685) (lf 8412697176895033917484) (lf 26941055131685) (lf 26941055131685)) (node (lf 6107603027) (lf 7896161336625625464904) (lf 6107603027) (lf 6107603027)) (node (lf 1720444884563509310) (lf 1103486373316771876) (lf 1720444884563509310) (lf 1720444884563509310)) (node (lf 1008926172627337306) (lf 936830092259754004) (lf 1008926172627337306) (lf 1008926172627337306))))) (node (node (node (node (lf 1204357) (lf 16644137080) (lf 1044917583901933590) (lf 1204357)) (node (lf 846771849111306380) (lf 819754096684089396) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1531272257522401300) (lf 9150611991234194735176) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3260681) (lf 1130525563401519142) (lf 3260681) (lf 3260681))) (node (node (lf 270349) (lf 12886147136) (lf 882798991359115306) (lf 270349)) (node (lf 16711688345) (lf 918834384642457654) (lf 16711688345) (lf 16711688345)) (node (lf 123710025162911) (lf 1026938371241181270) (lf 123710025162911) (lf 123710025162911)) (node (lf 3342663) (lf 1130525566220091472) (lf 3342663) (lf 3342663))) (node (node (lf 1269787) (lf 1008905279020367900) (lf 1269787) (lf 1269787)) (node (lf 125907840311491) (lf 1035933474257109050) (lf 125907840311491) (lf 125907840311491)) (node (lf 1108016365787996386) (lf 1130511267736879112) (lf 1108016365787996386) (lf 1108016365787996386)) (node (lf 100065759780918) (lf 7674593206973476683784) (lf 100065759780918) (lf 100065759780918))) (node (node (lf 99517413499013) (lf 1117012562409111580) (lf 99517413499013) (lf 99517413499013)) (node (lf 120410416455883) (lf 8412634137495366893632) (lf 120410416455883) (lf 120410416455883)) (node (lf 2040053) (lf 1103509462121775126) (lf 2040053) (lf 2040053)) (node (lf 125353654517818) (lf 765688908372852748) (lf 125353654517818) (lf 125353654517818)))) (node (node (node (lf 2483101701) (lf 10201579548) (lf 7010528444612839030810) (lf 2483101701)) (node (lf 12953460909) (lf 864790091615698996) (lf 12953460909) (lf 12953460909)) (node (lf 135254830145746) (lf 123158993305676) (lf 135254830145746) (lf 135254830145746)) (node (lf 3440925) (lf 1103489672657010736) (lf 3440925) (lf 3440925))) (node (node (lf 12013707411) (lf 1008918476918358092) (lf 104459510792254) (lf 12013707411)) (node (lf 69823216705591) (lf 8486367065097252634678) (lf 69823216705591) (lf 69823216705591)) (node (lf 1585320401054597152) (lf 119855224012890) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3440987) (lf 5534653800828964536328) (lf 3440987) (lf 3440987))) (node (node (lf 1279039888305586188) (lf 100064014286876) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 8412670172895966150788) (lf 13690830906) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 136904835899593) (lf 1103466580496564236) (lf 136904835899593) (lf 136904835899593)) (node (lf 10201686142) (lf 882780298453483528) (lf 10201686142) (lf 10201686142))) (node (node (lf 1368229) (lf 1032220) (lf 1368229) (lf 1368229)) (node (lf 121510062301381) (lf 117660629778496) (lf 121510062301381) (lf 121510062301381)) (node (lf 16712130743) (lf 1130534358689366042) (lf 16712130743) (lf 16712130743)) (node (lf 105562176995392) (lf 6051225691885624573972) (lf 105562176995392) (lf 105562176995392)))) (node (node (node (lf 13221798021) (lf 98966247915572) (lf 8191210140623480274976) (lf 13221798021)) (node (lf 169328347856916) (lf 918833288486420532) (lf 169328347856916) (lf 169328347856916)) (node (lf 12691900407449987498068) (lf 117661971955796) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 3260715) (lf 1130514569895690302) (lf 3260715) (lf 3260715))) (node (node (lf 810731505810817156) (lf 117657945751638) (lf 1071964470836248644) (lf 810731505810817156)) (node (lf 175926222913568) (lf 8412679167994082541622) (lf 175926222913568) (lf 175926222913568)) (node (lf 15369789635) (lf 126459138850916) (lf 15369789635) (lf 15369789635)) (node (lf 3244399) (lf 8559955857719852957704) (lf 3244399) (lf 3244399))) (node (node (lf 1297089473536073756) (lf 1035933474257109020) (lf 1297089473536073756) (lf 1297089473536073756)) (node (lf 57730333745223) (lf 119853881704506) (lf 57730333745223) (lf 57730333745223)) (node (lf 827469) (lf 1103496267310956556) (lf 827469) (lf 827469)) (node (lf 864785695515344940) (lf 1044909887320686600) (lf 864785695515344940) (lf 864785695515344940))) (node (node (lf 1044931881714614408) (lf 109962706092076) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 53331750395977) (lf 9150620994035402981440) (lf 53331750395977) (lf 53331750395977)) (node (lf 2056413) (lf 134700912541728) (lf 2056413) (lf 2056413)) (node (lf 981901276328181844) (lf 7010555462912068419604) (lf 981901276328181844) (lf 981901276328181844)))) (node (node (node (lf 9887797121271134789636) (lf 116558433779770) (lf 7010555471708161441828) (lf 9887797121271134789636)) (node (lf 9076653868811560468630) (lf 981883683269722164) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9224371956382669815962) (lf 14227947604) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3211583) (lf 138002668585030) (lf 3211583) (lf 3211583))) (node (node (lf 6715326495144419672198) (lf 10201579626) (lf 1044949469739286608) (lf 6715326495144419672198)) (node (lf 6644392003) (lf 1026920779055136822) (lf 6644392003) (lf 6644392003)) (node (lf 1099005867797004484) (lf 1103463281693196296) (lf 1099005867797004484) (lf 1099005867797004484)) (node (lf 3187075) (lf 693629115311538184) (lf 3187075) (lf 3187075))) (node (node (lf 15235063971) (lf 13690830876) (lf 15235063971) (lf 15235063971)) (node (lf 114912455598217) (lf 136347495776314) (lf 114912455598217) (lf 114912455598217)) (node (lf 2023669) (lf 1130531059751780372) (lf 2023669) (lf 2023669)) (node (lf 918834388602028086) (lf 8559955859918876213260) (lf 918834388602028086) (lf 918834388602028086))) (node (node (lf 3020251173) (lf 125355869110316) (lf 3020251173) (lf 3020251173)) (node (lf 14430150867) (lf 9150539933640156676168) (lf 14430150867) (lf 14430150867)) (node (lf 141303889002688) (lf 134701180977188) (lf 141303889002688) (lf 141303889002688)) (node (lf 119856096591962) (lf 6272586621870053474326) (lf 119856096591962) (lf 119856096591962))))) (node (node (node (node (lf 1335431) (lf 10201022492) (lf 8191291199919214952470) (lf 1335431)) (node (lf 12819243183) (lf 954862082686664756) (lf 12819243183) (lf 12819243183)) (node (lf 1098999269653364884) (lf 136352864600136) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3195157) (lf 1130534359494672422) (lf 3195157) (lf 3195157))) (node (node (lf 401417) (lf 954873082366558280) (lf 855780692129726512) (lf 401417)) (node (lf 32439015923739) (lf 1026920777309962294) (lf 32439015923739) (lf 32439015923739)) (node (lf 1008928926708973726) (lf 14362165334) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3293515) (lf 134705073340504) (lf 3293515) (lf 3293515))) (node (node (lf 1270064576834265106) (lf 98964502642716) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 112713432342661) (lf 105561572507706) (lf 112713432342661) (lf 112713432342661)) (node (lf 1108016365787996326) (lf 1103496267042521096) (lf 1108016365787996326) (lf 1108016365787996326)) (node (lf 105563317952576) (lf 7231916385199915925512) (lf 105563317952576) (lf 105563317952576))) (node (node (lf 1368103) (lf 15033171996) (lf 1368103) (lf 1368103)) (node (lf 981897982156300426) (lf 9150503900445091135552) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 2023543) (lf 1130493676758532122) (lf 2023543) (lf 2023543)) (node (lf 136348502523962) (lf 855760900920426508) (lf 136348502523962) (lf 136348502523962)))) (node (node (node (lf 2483200005) (lf 11543969836) (lf 855768597501820954) (lf 2483200005)) (node (lf 3959857203) (lf 7822320306140008218676) (lf 3959857203) (lf 3959857203)) (node (lf 135254830145686) (lf 9150611993433217990732) (lf 135254830145686) (lf 135254830145686)) (node (lf 3211553) (lf 1130514568956166192) (lf 3211553) (lf 3211553))) (node (node (lf 14161207443) (lf 112160387612748) (lf 909831584239665214) (lf 14161207443)) (node (lf 864796144030826654) (lf 864791192469504054) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 141302345490593) (lf 1026943867457142880) (lf 141302345490593) (lf 141302345490593)) (node (lf 3318163) (lf 7231754255613330292744) (lf 3318163) (lf 3318163))) (node (node (lf 14966595743) (lf 116553870163996) (lf 14966595743) (lf 14966595743)) (node (lf 1468229558448218178) (lf 981901273039798330) (lf 1468229558448218178) (lf 1468229558448218178)) (node (lf 1117020816129425608) (lf 1130493675819008012) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 105562444922908) (lf 8560172030501967134728) (lf 105562444922908) (lf 105562444922908))) (node (node (lf 1368201) (lf 819749697295401004) (lf 1368201) (lf 1368201)) (node (lf 990906280989769924) (lf 119859653066816) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 1117028512710705334) (lf 1103478676466827296) (lf 1117028512710705334) (lf 1117028512710705334)) (node (lf 13422878792) (lf 693635711173345300) (lf 13422878792) (lf 13422878792)))) (node (node (node (lf 1368199) (lf 100065759150134) (lf 8560172043696106668064) (lf 1368199)) (node (lf 12148056213) (lf 8486457135990288580660) (lf 12148056213) (lf 12148056213)) (node (lf 52232909840411) (lf 9150566961834990714964) (lf 52232909840411) (lf 52232909840411)) (node (lf 3391797) (lf 1103503967247908926) (lf 3391797) (lf 3391797))) (node (node (lf 954862087049461892) (lf 1117012564556841050) (lf 1044942872669519940) (lf 954862087049461892)) (node (lf 106115691323553) (lf 8486484158687564480566) (lf 106115691323553) (lf 106115691323553)) (node (lf 1035953273856082082) (lf 15301853284) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3482023) (lf 7231799291609604079624) (lf 3482023) (lf 3482023))) (node (node (lf 123708011454617) (lf 105561572507676) (lf 123708011454617) (lf 123708011454617)) (node (lf 57729796874309) (lf 123152416636986) (lf 57729796874309) (lf 57729796874309)) (node (lf 69826438324327) (lf 1103509461450686476) (lf 69826438324327) (lf 69826438324327)) (node (lf 1116987274916986924) (lf 5903624713299868942348) (lf 1116987274916986924) (lf 1116987274916986924))) (node (node (lf 1342130966025822242) (lf 9150503889449974857772) (lf 1342130966025822242) (lf 1342130966025822242)) (node (lf 123709085556937) (lf 105561572851776) (lf 123709085556937) (lf 123709085556937)) (node (lf 2105533) (lf 1103509462792863776) (lf 2105533) (lf 2105533)) (node (lf 116557293273172) (lf 8191210134026410508308) (lf 116557293273172) (lf 116557293273172)))) (node (node (node (lf 918828891447050372) (lf 10201415738) (lf 855775193363628070) (lf 918828891447050372)) (node (lf 12953510041) (lf 9150593965840568942644) (lf 12953510041) (lf 12953510041)) (node (lf 15101305045) (lf 1117009264277127252) (lf 15101305045) (lf 15101305045)) (node (lf 3408193) (lf 134705744511046) (lf 3408193) (lf 3408193))) (node (node (lf 7896026205551422750854) (lf 963864884028997660) (lf 8781695136252470034526) (lf 7896026205551422750854)) (node (lf 14161633475) (lf 12214681654) (lf 14161633475) (lf 14161633475)) (node (lf 1892455) (lf 1103469878763061256) (lf 1892455) (lf 1892455)) (node (lf 3383707) (lf 720650711867850760) (lf 3383707) (lf 3383707))) (node (node (lf 8338730055520019054755) (lf 981901273039798300) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 114362699776136) (lf 136347898544186) (lf 114362699776136) (lf 114362699776136)) (node (lf 2007219) (lf 1130491477466808342) (lf 2007219) (lf 2007219)) (node (lf 100064618692662) (lf 7010456379322219577356) (lf 100064618692662) (lf 100064618692662))) (node (node (lf 103915728511147) (lf 94566456573996) (lf 103915728511147) (lf 103915728511147)) (node (lf 14698602707) (lf 963880278534307912) (lf 14698602707) (lf 14698602707)) (node (lf 3227907) (lf 1103512761596231716) (lf 3227907) (lf 3227907)) (node (lf 15301959780) (lf 738672808166719510) (lf 15301959780) (lf 15301959780)))))) (node (node (node (node (node (lf 548869) (lf 1117019160485757030) (lf 855766397270605846) (lf 548869)) (node (lf 103915728511141) (lf 7527091336166825705524) (lf 103915728511141) (lf 103915728511141)) (node (lf 8043744303020015894674) (lf 8486484168583169130568) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3326211) (lf 1103486373450989606) (lf 3326211) (lf 3326211))) (node (node (lf 1433735) (lf 918839887301017664) (lf 91265371258918) (lf 1433735)) (node (lf 1581237) (lf 126455917625396) (lf 1581237) (lf 1581237)) (node (lf 69825498701915) (lf 9150566962934502342742) (lf 69825498701915) (lf 69825498701915)) (node (lf 3178821) (lf 1130517869235929162) (lf 3178821) (lf 3178821))) (node (node (lf 10805780631) (lf 819754091852234780) (lf 10805780631) (lf 10805780631)) (node (lf 55531042054213) (lf 1116992771602710582) (lf 55531042054213) (lf 55531042054213)) (node (lf 61029808136231) (lf 1130494775062216712) (lf 61029808136231) (lf 61029808136231)) (node (lf 3539327) (lf 8560009900915381501960) (lf 3539327) (lf 3539327))) (node (node (lf 15369281699) (lf 981902372551442460) (lf 15369281699) (lf 15369281699)) (node (lf 1663051) (lf 8265042170506912530496) (lf 1663051) (lf 1663051)) (node (lf 2056419) (lf 1130507970141470742) (lf 2056419) (lf 2056419)) (node (lf 105562444922938) (lf 720652912099065868) (lf 105562444922938) (lf 105562444922938)))) (node (node (node (lf 1335443) (lf 119856968712220) (lf 7010483408616565243930) (lf 1335443)) (node (lf 12819226791) (lf 98964502691892) (lf 12819226791) (lf 12819226791)) (node (lf 52232775721031) (lf 9150539935839179931724) (lf 52232775721031) (lf 52232775721031)) (node (lf 3293463) (lf 1130514568553513002) (lf 3293463) (lf 3293463))) (node (node (lf 1204243) (lf 1035937875659374664) (lf 999895880608301104) (lf 1204243)) (node (lf 12953559213) (lf 100064014319670) (lf 12953559213) (lf 12953559213)) (node (lf 53332690018385) (lf 123159932829786) (lf 53332690018385) (lf 53332690018385)) (node (lf 3490133) (lf 138004682096728) (lf 3490133) (lf 3490133))) (node (node (lf 981871590588432522) (lf 981884780365135900) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 117111747289221) (lf 109959619084346) (lf 117111747289221) (lf 117111747289221)) (node (lf 66527500755017) (lf 1103509461182251016) (lf 66527500755017) (lf 66527500755017)) (node (lf 119856969113690) (lf 7231979435594699227144) (lf 119856969113690) (lf 119856969113690))) (node (node (lf 15503515811) (lf 1117018059967332380) (lf 15503515811) (lf 15503515811)) (node (lf 5167996997) (lf 8412670166292385923136) (lf 5167996997) (lf 5167996997)) (node (lf 8523800679) (lf 1130511268944838682) (lf 8523800679) (lf 8523800679)) (node (lf 963875882433953856) (lf 1044912086343942156) (lf 963875882433953856) (lf 963875882433953856)))) (node (node (node (lf 11074084997) (lf 900818891721736244) (lf 747685504979615776) (lf 11074084997)) (node (lf 12148170899) (lf 109963242962996) (lf 12148170899) (lf 12148170899)) (node (lf 53332287348809) (lf 13691076684) (lf 53332287348809) (lf 53332287348809)) (node (lf 3211559) (lf 1130525564072607792) (lf 3211559) (lf 3211559))) (node (node (lf 10182836931262867980292) (lf 14228324436) (lf 1071961172301512766) (lf 10182836931262867980292)) (node (lf 105015575691422) (lf 918834387998048310) (lf 105015575691422) (lf 105015575691422)) (node (lf 1153045214564941984) (lf 9150621011627589025888) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3514795) (lf 5903624711100845686792) (lf 3514795) (lf 3514795))) (node (node (lf 14966579351) (lf 900825483422728220) (lf 14966579351) (lf 14966579351)) (node (lf 44535120453701) (lf 981902372551442490) (lf 44535120453701) (lf 44535120453701)) (node (lf 7181262891) (lf 1130500272888872972) (lf 7181262891) (lf 7181262891)) (node (lf 9329000476) (lf 1044909887320539144) (lf 9329000476) (lf 9329000476))) (node (node (lf 15637815461) (lf 94565114003500) (lf 15637815461) (lf 15637815461)) (node (lf 14027448523) (lf 123158187999296) (lf 14027448523) (lf 14027448523)) (node (lf 206716307046488) (lf 1130511269347491872) (lf 206716307046488) (lf 206716307046488)) (node (lf 13691314252) (lf 720657310145576980) (lf 13691314252) (lf 13691314252)))) (node (node (node (lf 13490135177) (lf 1035927980054724662) (lf 1044923081460072480) (lf 13490135177)) (node (lf 65424633159703) (lf 117659824472116) (lf 65424633159703) (lf 65424633159703)) (node (lf 122610245066955) (lf 123159530176596) (lf 122610245066955) (lf 122610245066955)) (node (lf 3408183) (lf 1130534361105285182) (lf 3408183) (lf 3408183))) (node (node (lf 152837888065559) (lf 15033630816) (lf 1044949469739221062) (lf 152837888065559)) (node (lf 17248559265) (lf 8486511180285328752694) (lf 17248559265) (lf 17248559265)) (node (lf 7047258149) (lf 1117019159881777254) (lf 7047258149) (lf 7047258149)) (node (lf 3375481) (lf 8191029983444245594120) (lf 3375481) (lf 3375481))) (node (node (lf 123158188531864) (lf 13422362652) (lf 123158188531864) (lf 123158188531864)) (node (lf 57730333810761) (lf 1117018059967332410) (lf 57730333810761) (lf 57730333810761)) (node (lf 131407076245678) (lf 1103473178103300116) (lf 131407076245678) (lf 131407076245678)) (node (lf 12080701492) (lf 7010429357724455305228) (lf 12080701492) (lf 12080701492))) (node (node (lf 94569476931722) (lf 8486466138791496826924) (lf 94569476931722) (lf 94569476931722)) (node (lf 123159329734856) (lf 8265060189303468556360) (lf 123159329734856) (lf 123159329734856)) (node (lf 69826438225983) (lf 1130496975964553252) (lf 69826438225983) (lf 69826438225983)) (node (lf 14362402902) (lf 999880487445512212) (lf 14362402902) (lf 14362402902))))) (node (node (node (node (lf 1161964990027153412) (lf 9060728938) (lf 882787996242837526) (lf 1161964990027153412)) (node (lf 846773498580123812) (lf 819754095341912116) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 1531272257522516036) (lf 1008916276150272072) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3383707) (lf 137999849930790) (lf 3383707) (lf 3383707))) (node (node (lf 1695919) (lf 1026926278358106176) (lf 8560289140584953397286) (lf 1695919)) (node (lf 16711590041) (lf 1116991672091082804) (lf 16711590041) (lf 16711590041)) (node (lf 1576329145188302934) (lf 123159664394326) (lf 1576329145188302934) (lf 1576329145188302934)) (node (lf 3211591) (lf 1130534361910591562) (lf 3211591) (lf 3211591))) (node (node (lf 10268876937) (lf 918833285130780700) (lf 10268876937) (lf 10268876937)) (node (lf 117111478853827) (lf 963875879145439290) (lf 117111478853827) (lf 117111478853827)) (node (lf 128108608643239) (lf 1103486371437723656) (lf 128108608643239) (lf 128108608643239)) (node (lf 94568201674796) (lf 738665111585325064) (lf 94568201674796) (lf 94568201674796))) (node (node (lf 15369347237) (lf 117656200593436) (lf 15369347237) (lf 15369347237)) (node (lf 1486237360156401730) (lf 7822338327135587500096) (lf 1486237360156401730) (lf 1486237360156401730)) (node (lf 1859763) (lf 1130514567211335702) (lf 1859763) (lf 1859763)) (node (lf 117656804573242) (lf 6494019602851450667020) (lf 117656804573242) (lf 117656804573242)))) (node (node (node (lf 1089541) (lf 10201415708) (lf 6272640667264605274138) (lf 1089541)) (node (lf 1450033) (lf 8043645206227906461748) (lf 1450033) (lf 1450033)) (node (lf 52232641372183) (lf 119860458373196) (lf 52232641372183) (lf 52232641372183)) (node (lf 3277083) (lf 1130531061228175402) (lf 3277083) (lf 3277083))) (node (node (lf 1812127763) (lf 109961364357192) (lf 882809985267433534) (lf 1812127763)) (node (lf 35738356244535) (lf 7896071254737473241142) (lf 35738356244535) (lf 35738356244535)) (node (lf 1585320401457315920) (lf 126458467762266) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3277145) (lf 1103512766159634536) (lf 3277145) (lf 3277145))) (node (node (lf 18143888187405) (lf 100062672109596) (lf 18143888187405) (lf 18143888187405)) (node (lf 7822338331541218279556) (lf 1026932871938015290) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15638257893) (lf 1103463281961631756) (lf 15638257893) (lf 15638257893)) (node (lf 1245319) (lf 8191210127429340741640) (lf 1245319) (lf 1245319))) (node (node (lf 127005875298467) (lf 868380) (lf 127005875298467) (lf 127005875298467)) (node (lf 121510062301387) (lf 954868682575216704) (lf 121510062301387) (lf 121510062301387)) (node (lf 7986798647) (lf 137999044771866) (lf 7986798647) (lf 7986798647)) (node (lf 105562445267008) (lf 7010438369321756573716) (lf 105562445267008) (lf 105562445267008)))) (node (node (node (lf 13221601413) (lf 981883685014552628) (lf 8560081971703559094304) (lf 13221601413)) (node (lf 1482805) (lf 8412634130898297126964) (lf 1482805) (lf 1482805)) (node (lf 66526963769429) (lf 1117004866230616140) (lf 66526963769429) (lf 66526963769429)) (node (lf 3326247) (lf 1130534360165761072) (lf 3326247) (lf 3326247))) (node (node (lf 117108257235077) (lf 1026938372986011734) (lf 107758045675588) (lf 117108257235077)) (node (lf 175926223028272) (lf 9150539923744552026166) (lf 175926223028272) (lf 175926223028272)) (node (lf 6913040483) (lf 136354475212896) (lf 6913040483) (lf 6913040483)) (node (lf 3457383) (lf 7674512142180183867400) (lf 3457383) (lf 3457383))) (node (node (lf 4362346525) (lf 981890277923356700) (lf 4362346525) (lf 4362346525)) (node (lf 48933703852103) (lf 117656200593466) (lf 48933703852103) (lf 48933703852103)) (node (lf 876645) (lf 137998105100300) (lf 876645) (lf 876645)) (node (lf 9060728860) (lf 8191291192222633558024) (lf 9060728860) (lf 9060728860))) (node (node (lf 1908913) (lf 105564659515436) (lf 1908913) (lf 1908913)) (node (lf 16040714443) (lf 9150611986836148224064) (lf 16040714443) (lf 16040714443)) (node (lf 1153058410315284712) (lf 1130514567882424352) (lf 1153058410315284712) (lf 1153058410315284712)) (node (lf 112159246762060) (lf 6494019607249497178132) (lf 112159246762060) (lf 112159246762060)))) (node (node (node (lf 1400971) (lf 105563317338170) (lf 1044923081460219936) (lf 1400971)) (node (lf 12819292327) (lf 8486484157588052852788) (lf 12819292327) (lf 12819292327)) (node (lf 9224371956933029675162) (lf 1026937271729553492) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3440955) (lf 1103509465208782916) (lf 3440955) (lf 3440955))) (node (node (lf 118209782161559) (lf 125354527146084) (lf 1044957166320730182) (lf 118209782161559)) (node (lf 5033730115) (lf 1026920777712959542) (lf 5033730115) (lf 5033730115)) (node (lf 128108474425541) (lf 16644030584) (lf 128108474425541) (lf 128108474425541)) (node (lf 3473785) (lf 7231817306008113594376) (lf 3473785) (lf 3473785))) (node (node (lf 2886000675) (lf 1008918473160097820) (lf 2886000675) (lf 2886000675)) (node (lf 99135754527527676485877828) (lf 1117019159478976570) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 811059) (lf 134700107087892) (lf 811059) (lf 811059)) (node (lf 864791193073483830) (lf 7674512144379207122956) (lf 864791193073483830) (lf 864791193073483830))) (node (node (lf 26941055131661) (lf 119858310889516) (lf 26941055131661) (lf 26941055131661)) (node (lf 5704933443) (lf 8265096218100487585864) (lf 5704933443) (lf 5704933443)) (node (lf 1720444884026638398) (lf 1130507971080994852) (lf 1720444884026638398) (lf 1720444884026638398)) (node (lf 14630871130) (lf 999880487445659668) (lf 14630871130) (lf 14630871130))))) (node (node (node (node (lf 1335429) (lf 136348502573176) (lf 1071939182068809750) (lf 1335429)) (node (lf 846773498580074636) (lf 864790088797077556) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 117112149942421) (lf 126457259802696) (lf 117112149942421) (lf 117112149942421)) (node (lf 3326217) (lf 1103509463195516966) (lf 3326217) (lf 3326217))) (node (node (lf 401421) (lf 1116998270905679936) (lf 93464394514474) (lf 401421)) (node (lf 2039961) (lf 954863182198292534) (lf 2039961) (lf 2039961)) (node (lf 122610245099727) (lf 126458199326806) (lf 122610245099727) (lf 122610245099727)) (node (lf 3457353) (lf 1103509466014089296) (lf 3457353) (lf 3457353))) (node (node (lf 50031738724379) (lf 1026919677798285340) (lf 50031738724379) (lf 50031738724379)) (node (lf 125908377182403) (lf 105560230330426) (lf 125908377182403) (lf 125908377182403)) (node (lf 9076870068535266394278) (lf 134699301781512) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 100065759813686) (lf 747672310840082440) (lf 100065759813686) (lf 100065759813686))) (node (node (lf 125906229502117) (lf 119855223881756) (lf 125906229502117) (lf 125906229502117)) (node (lf 120410282221763) (lf 8486421113790339317824) (lf 120410282221763) (lf 120410282221763)) (node (lf 2007269) (lf 1130534358420930582) (lf 2007269) (lf 2007269)) (node (lf 9060565050) (lf 7010555458514021908492) (lf 9060565050) (lf 9060565050)))) (node (node (node (lf 4630585349) (lf 963864888458526764) (lf 765696604954247194) (lf 4630585349)) (node (lf 105564995961004) (lf 105565196386356) (lf 105564995961004) (lf 105564995961004)) (node (lf 122060220809366) (lf 9150593979034708475980) (lf 122060220809366) (lf 122060220809366)) (node (lf 3490077) (lf 1130511270421233712) (lf 3490077) (lf 3490077))) (node (node (lf 14161191059) (lf 1026932875427872844) (lf 999903577189695550) (lf 14161191059)) (node (lf 1432179870104240182) (lf 864791191127326774) (lf 1432179870104240182) (lf 1432179870104240182)) (node (lf 123710025212113) (lf 136354072559706) (lf 123710025212113) (lf 123710025212113)) (node (lf 3490139) (lf 5682227753418909384712) (lf 3490139) (lf 3490139))) (node (node (lf 10805829787) (lf 105557411708956) (lf 10805829787) (lf 10805829787)) (node (lf 8412670172896167501956) (lf 1117004865827602490) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 16712016101) (lf 1130488178260787212) (lf 16712016101) (lf 16712016101)) (node (lf 98965106622492) (lf 7453367386077380771848) (lf 98965106622492) (lf 98965106622492))) (node (node (lf 15637733541) (lf 136347898544156) (lf 15637733541) (lf 15637733541)) (node (lf 114912724033677) (lf 963875881829974080) (lf 114912724033677) (lf 114912724033677)) (node (lf 16577781975) (lf 1130493677161185312) (lf 16577781975) (lf 16577781975)) (node (lf 105562445430848) (lf 6272586620770541846548) (lf 105562445430848) (lf 105562445430848)))) (node (node (node (lf 7231862348606289805445) (lf 12080840756) (lf 8560145022098342395936) (lf 7231862348606289805445)) (node (lf 1387137825643986964) (lf 8043735278220454035508) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 12691900403601495457864) (lf 9150548947436481200212) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 3309867) (lf 1130517868430622782) (lf 3309867) (lf 3309867))) (node (node (lf 954846693886673028) (lf 1008926173499752538) (lf 936856480538820676) (lf 954846693886673028)) (node (lf 12953575613) (lf 117659958689846) (lf 12953575613) (lf 12953575613)) (node (lf 15369789603) (lf 15301689444) (lf 15369789603) (lf 15369789603)) (node (lf 3285391) (lf 5682272789415183171592) (lf 3285391) (lf 3285391))) (node (node (lf 106113677910169) (lf 105560230330396) (lf 106113677910169) (lf 106113677910169)) (node (lf 48933166964745) (lf 14630469690) (lf 48933166964745) (lf 48933166964745)) (node (lf 827437) (lf 1130517865075179532) (lf 827437) (lf 827437)) (node (lf 94567328989228) (lf 8560289124092278980616) (lf 94567328989228) (lf 94567328989228))) (node (node (lf 1400875) (lf 8265060173910305767468) (lf 1400875) (lf 1400875)) (node (lf 6510223433) (lf 1035933475868033088) (lf 6510223433) (lf 6510223433)) (node (lf 2056381) (lf 137999447425056) (lf 2056381) (lf 2056381)) (node (lf 1008922873824018516) (lf 792714904183635988) (lf 1008922873824018516) (lf 1008922873824018516)))) (node (node (node (lf 112711552835717) (lf 119856968712250) (lf 792723700276658212) (lf 112711552835717)) (node (lf 1499317) (lf 8412724202890844700724) (lf 1499317) (lf 1499317)) (node (lf 15101305051) (lf 1117009263874359380) (lf 15101305051) (lf 15101305051)) (node (lf 3244351) (lf 16442392646) (lf 3244351) (lf 3244351))) (node (node (lf 7895918115861830975622) (lf 16644243576) (lf 1071971067906162768) (lf 7895918115861830975622)) (node (lf 13624713411) (lf 1035927976967716918) (lf 13624713411) (lf 13624713411)) (node (lf 1099005867797004452) (lf 1103464381204840456) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3219847) (lf 8559982879317617229832) (lf 3219847) (lf 3219847))) (node (node (lf 11476983971) (lf 1117004865827602460) (lf 11476983971) (lf 11476983971)) (node (lf 128106595131529) (lf 8456585274) (lf 128106595131529) (lf 128106595131529)) (node (lf 2056437) (lf 1103512760522489876) (lf 2056437) (lf 2056437)) (node (lf 963870384875814966) (lf 8781316788803793485836) (lf 963870384875814966) (lf 963870384875814966))) (node (node (lf 26941055082509) (lf 9150611975841031946284) (lf 26941055082509) (lf 26941055082509)) (node (lf 14698586323) (lf 954873080621727816) (lf 14698586323) (lf 14698586323)) (node (lf 3162371) (lf 1130525563267301412) (lf 3162371) (lf 3162371)) (node (lf 15033491552) (lf 693636811892932630) (lf 15033491552) (lf 15033491552))))) (node (node (node (node (lf 1597575) (lf 105563317338140) (lf 999881586957287446) (lf 1597575)) (node (lf 16040468655) (lf 981883680853540916) (lf 16040468655) (lf 16040468655)) (node (lf 1098995421161226388) (lf 13422805064) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3162391) (lf 1130500274902138922) (lf 3162391) (lf 3162391))) (node (node (lf 663561) (lf 963880281621315656) (lf 882802288686039088) (lf 663561)) (node (lf 1414164371814629418) (lf 1035927976698921014) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1008928926708908190) (lf 136353804124246) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3342667) (lf 138003608223832) (lf 3342667) (lf 3342667))) (node (node (lf 86871821664394) (lf 100059450884124) (lf 86871821664394) (lf 86871821664394)) (node (lf 125908377215173) (lf 954873077803057210) (lf 125908377215173) (lf 125908377215173)) (node (lf 1108016365720846502) (lf 1130517864806744072) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 109961364430920) (lf 792708305905909768) (lf 109961364430920) (lf 109961364430920))) (node (node (lf 161631833481250) (lf 123153758814236) (lf 161631833481250) (lf 161631833481250)) (node (lf 981896882577490058) (lf 918839885556187200) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 8523817079) (lf 1130494776270176282) (lf 8523817079) (lf 8523817079)) (node (lf 136348770959418) (lf 8560145011103226118156) (lf 136348770959418) (lf 136348770959418)))) (node (node (node (lf 4630683653) (lf 94568201568300) (lf 1044919782925189146) (lf 4630683653)) (node (lf 3959873587) (lf 7896107282434980642868) (lf 3959873587) (lf 3959873587)) (node (lf 1108007568553951382) (lf 1026932873683042380) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3244321) (lf 1103496269726875696) (lf 3244321) (lf 3244321))) (node (node (lf 14161240211) (lf 963886878691082324) (lf 936853182003937342) (lf 14161240211)) (node (lf 105565935550638) (lf 109963377180726) (lf 105565935550638) (lf 105565935550638)) (node (lf 123709890896033) (lf 125359358771296) (lf 123709890896033) (lf 123709890896033)) (node (lf 3342687) (lf 630578719320277000) (lf 3342687) (lf 3342687))) (node (node (lf 10671579287) (lf 119852807700508) (lf 10671579287) (lf 10671579287)) (node (lf 12027736550504451858498) (lf 1026937269984591930) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 7449960547) (lf 1103473177566429196) (lf 7449960547) (lf 7449960547)) (node (lf 116557292929052) (lf 8781532959386884407304) (lf 116557292929052) (lf 116557292929052))) (node (node (lf 1908903) (lf 100067101294636) (lf 1908903) (lf 1908903)) (node (lf 936861435992506508) (lf 9150566950839874437184) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2039929) (lf 1130500274231050272) (lf 2039929) (lf 2039929)) (node (lf 13422911560) (lf 693635712381304852) (lf 13422911560) (lf 13422911560)))) (node (node (node (lf 1122313) (lf 864791194214334518) (lf 909815090625691680) (lf 1122313)) (node (lf 9002857884217955877012) (lf 116560312827956) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1558297154224275530) (lf 981901275455766612) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3424565) (lf 1130525565012131902) (lf 3424565) (lf 3424565))) (node (node (lf 954862087250813060) (lf 119856969007194) (lf 1071964470836396100) (lf 954862087250813060)) (node (lf 12953559217) (lf 981884781439172662) (lf 12953559217) (lf 12953559217)) (node (lf 1876069) (lf 1117018060370149476) (lf 1876069) (lf 1876069)) (node (lf 3359091) (lf 675614715594063880) (lf 3359091) (lf 3359091))) (node (node (lf 105563922088088) (lf 954873077803057180) (lf 105563922088088) (lf 105563922088088)) (node (lf 44535120437257) (lf 15033172026) (lf 44535120437257) (lf 44535120437257)) (node (lf 201218077835366) (lf 1130534357749841932) (lf 201218077835366) (lf 201218077835366)) (node (lf 94567060717612) (lf 6051198665889813790732) (lf 94567060717612) (lf 94567060717612))) (node (node (lf 1342130966965354539) (lf 918828890439909420) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 1008921229322191048) (lf 136352327729216) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 2007261) (lf 1130531060557086752) (lf 2007261) (lf 2007261)) (node (lf 981902375571374166) (lf 882786895523250196) (lf 981902375571374166) (lf 981902375571374166)))) (node (node (node (lf 1302667) (lf 1245242) (lf 855775194571587622) (lf 1302667)) (node (lf 16711688375) (lf 8486529193584326639668) (lf 16711688375) (lf 16711688375)) (node (lf 15101305037) (lf 8412697199984778100822) (lf 15101305037) (lf 15101305037)) (node (lf 3440961) (lf 138004279394374) (lf 3440961) (lf 3440961))) (node (node (lf 88520954929301) (lf 981879282806915100) (lf 88520954929301) (lf 88520954929301)) (node (lf 15235375299) (lf 1116992771199942710) (lf 15235375299) (lf 15235375299)) (node (lf 61029942616163) (lf 1130491476527284232) (lf 61029942616163) (lf 61029942616163)) (node (lf 3408255) (lf 7453205256490795139080) (lf 3408255) (lf 3408255))) (node (node (lf 1351717) (lf 1008922871206674460) (lf 1351717) (lf 1351717)) (node (lf 1044949476249731208) (lf 7527172407557188288576) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 2056439) (lf 1130494776001740822) (lf 2056439) (lf 2056439)) (node (lf 12214919222) (lf 693631314334793740) (lf 12214919222) (lf 12214919222))) (node (node (lf 97318390292621) (lf 136350985551916) (lf 97318390292621) (lf 97318390292621)) (node (lf 14430134467) (lf 117661166649416) (lf 14430134467) (lf 14430134467)) (node (lf 3252619) (lf 1130534359360454692) (lf 3252619) (lf 3252619)) (node (lf 1117018060974129252) (lf 747680006213517334) (lf 1117018060974129252) (lf 1117018060974129252)))))) (node (node (node (node (node (lf 286739) (lf 126452897923174) (lf 855766398478565398) (lf 286739)) (node (lf 97318390243469) (lf 7822239241346715402292) (lf 97318390243469) (lf 97318390243469)) (node (lf 1744981) (lf 981894678385999944) (lf 1744981) (lf 1744981)) (node (lf 3416479) (lf 1130507971215212582) (lf 3416479) (lf 3416479))) (node (node (lf 1695879) (lf 954868684320047168) (lf 999890383050162214) (lf 1695879)) (node (lf 12953493657) (lf 12080463924) (lf 12953493657) (lf 12953493657)) (node (lf 69825498701911) (lf 981902374967394390) (lf 69825498701911) (lf 69825498701911)) (node (lf 3195205) (lf 138002265997386) (lf 3195205) (lf 3195205))) (node (node (lf 10268893321) (lf 98959939239964) (lf 10268893321) (lf 10268893321)) (node (lf 97926090784102505085681668) (lf 900825483422728250) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 108203214782563847118798918) (lf 1130496974085505032) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 10201653276) (lf 7231862342004387381256) (lf 10201653276) (lf 10201653276))) (node (node (lf 125905692565667) (lf 1008923970718318620) (lf 125905692565667) (lf 125905692565667)) (node (lf 50032947060803) (lf 109964048269376) (lf 50032947060803) (lf 50032947060803)) (node (lf 2056403) (lf 1130511268676403222) (lf 2056403) (lf 2056403)) (node (lf 109960491499578) (lf 7010501415318493364236) (lf 109960491499578) (lf 109960491499578)))) (node (node (node (lf 1597587) (lf 123155503644700) (lf 720660607472500762) (lf 1597587)) (node (lf 16040452263) (lf 7379562419573154644020) (lf 16040452263) (lf 16040452263)) (node (lf 52232775720983) (lf 954875279644983372) (lf 52232775720983) (lf 52232775720983)) (node (lf 3326231) (lf 1130517867088445482) (lf 3326231) (lf 3326231))) (node (node (lf 1543675923) (lf 109961364193352) (lf 936845485422542896) (lf 1543675923)) (node (lf 12685058221) (lf 7379562420672666271798) (lf 12685058221) (lf 12685058221)) (node (lf 53332690018337) (lf 9150593986731289870426) (lf 53332690018337) (lf 53332690018337)) (node (lf 3539285) (lf 1103509466953613406) (lf 3539285) (lf 3539285))) (node (node (lf 18143888236565) (lf 1008906378532012060) (lf 18143888236565) (lf 18143888236565)) (node (lf 125907840311429) (lf 954875276826345530) (lf 125907840311429) (lf 125907840311429)) (node (lf 66527500738633) (lf 1130531058946473992) (lf 66527500738633) (lf 66527500738633)) (node (lf 123155503964256) (lf 855758700689211400) (lf 123155503964256) (lf 123155503964256))) (node (node (lf 12282355879) (lf 125352782102556) (lf 12282355879) (lf 12282355879)) (node (lf 5167996941) (lf 954868681233039424) (lf 5167996941) (lf 5167996941)) (node (lf 8523800663) (lf 137999044624410) (lf 8523800663) (lf 8523800663)) (node (lf 981890281211904064) (lf 5682272796012252938260) (lf 981890281211904064) (lf 981890281211904064)))) (node (node (node (lf 13221568645) (lf 918833290231250996) (lf 765699903489130528) (lf 13221568645)) (node (lf 12282388643) (lf 9150485879449511854132) (lf 12282388643) (lf 12282388643)) (node (lf 66526963769431) (lf 112158642618444) (lf 66526963769431) (lf 66526963769431)) (node (lf 3227943) (lf 1103509463866605616) (lf 3227943) (lf 3227943))) (node (node (lf 10182981046450943836164) (lf 1117009266021957716) (lf 8560289153779092930622) (lf 10182981046450943836164)) (node (lf 1581121) (lf 8043735279319965663286) (lf 1581121) (lf 1581121)) (node (lf 1153045214564843680) (lf 15033253984) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3539297) (lf 7010429355525432049672) (lf 3539297) (lf 3539297))) (node (node (lf 14966841503) (lf 918839882200645660) (lf 14966841503) (lf 14966841503)) (node (lf 48933166964805) (lf 117654858416186) (lf 48933166964805) (lf 48933166964805)) (node (lf 61030076801067) (lf 1130507969470382092) (lf 61030076801067) (lf 61030076801067)) (node (lf 1105948) (lf 909801897425715208) (lf 1105948) (lf 1105948))) (node (node (lf 1351817) (lf 11543199788) (lf 1351817) (lf 1351817)) (node (lf 14966989007) (lf 9150593972437638709312) (lf 14966989007) (lf 14966989007)) (node (lf 17249018103) (lf 134700912394272) (lf 17249018103) (lf 17249018103)) (node (lf 13691347020) (lf 6272631656766815633428) (lf 13691347020) (lf 13691347020)))) (node (node (node (lf 900803497552822404) (lf 100065759543350) (lf 909815091565248544) (lf 900803497552822404)) (node (lf 11437512784544503578662) (lf 9150548929844295155764) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 122610245066907) (lf 9150593983432754987092) (lf 122610245066907) (lf 122610245066907)) (node (lf 3424567) (lf 134703328313412) (lf 3424567) (lf 3424567))) (node (node (lf 1252047979033059346) (lf 1117015863091724384) (lf 122052099637318) (lf 1252047979033059346)) (node (lf 9445602264933595480224) (lf 1008906379203444790) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 57731139018789) (lf 16643981418) (lf 57731139018789) (lf 57731139018789)) (node (lf 3408249) (lf 8559964864919107715080) (lf 3408249) (lf 3408249))) (node (node (lf 1335331) (lf 1117002666804314140) (lf 1335331) (lf 1335331)) (node (lf 48933703852041) (lf 125352782102586) (lf 48933703852041) (lf 48933703852041)) (node (lf 131407076245678) (lf 1103478675661520916) (lf 131407076245678) (lf 131407076245678)) (node (lf 12080734260) (lf 7231790286609372577804) (lf 12080734260) (lf 12080734260))) (node (node (lf 95668988559498) (lf 963864885371519020) (lf 95668988559498) (lf 95668988559498)) (node (lf 1728595) (lf 918844282260521032) (lf 1728595) (lf 1728595)) (node (lf 1720444884563640414) (lf 1103478676735262756) (lf 1720444884563640414) (lf 1720444884563640414)) (node (lf 1117010364392734806) (lf 1044916484390305812) (lf 1117010364392734806) (lf 1117010364392734806))))) (node (node (node (node (lf 1106053) (lf 9329164394) (lf 936831191234428950) (lf 1106053)) (node (lf 792728653582860428) (lf 100067638165556) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1531272257522515988) (lf 8486529204579442917448) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3178761) (lf 1130514568285077542) (lf 3178761) (lf 3178761))) (node (node (lf 927837191354269830) (lf 1035933477612863552) (lf 8781650069469870669862) (lf 927837191354269830)) (node (lf 1581209) (lf 864791188308705334) (lf 1581209) (lf 1581209)) (node (lf 123710025195735) (lf 9150593984532266614870) (lf 123710025195735) (lf 123710025195735)) (node (lf 3260743) (lf 134704133767248) (lf 3260743) (lf 3260743))) (node (node (lf 10805780617) (lf 954862082686615580) (lf 10805780617) (lf 10805780617)) (node (lf 125907571876035) (lf 981890277923356730) (lf 125907571876035) (lf 125907571876035)) (node (lf 131407143526567) (lf 1130507969201946632) (lf 131407143526567) (lf 131407143526567)) (node (lf 98966248153140) (lf 7231871349203642138632) (lf 98966248153140) (lf 98966248153140))) (node (node (lf 15369412773) (lf 1008926169741606940) (lf 15369412773) (lf 15369412773)) (node (lf 1486246156249423938) (lf 7896125303430559924288) (lf 1486246156249423938) (lf 1486246156249423938)) (node (lf 1728691) (lf 1130517865746268182) (lf 1728691) (lf 1728691)) (node (lf 119855827861562) (lf 7010528436916257636364) (lf 119855827861562) (lf 119855827861562)))) (node (node (node (lf 872488965) (lf 1245212) (lf 747682206444732442) (lf 872488965)) (node (lf 4362477613) (lf 8265006135112823734324) (lf 4362477613) (lf 4362477613)) (node (lf 103367511432038939215151174) (lf 8412724216084984234060) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3375389) (lf 1130534359763107882) (lf 3375389) (lf 3375389))) (node (node (lf 10134659219) (lf 954875281389813836) (lf 882809986475393086) (lf 10134659219)) (node (lf 69823350956091) (lf 8043645207327418089526) (lf 69823350956091) (lf 69823350956091)) (node (lf 1585320401457315872) (lf 1035947769519194202) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3359067) (lf 1130534363923857512) (lf 3359067) (lf 3359067))) (node (node (lf 1279039888305635348) (lf 12214255644) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 8412634141899923931268) (lf 1035940071326974010) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16712016103) (lf 1130484879725854732) (lf 16712016103) (lf 16712016103)) (node (lf 136349643497592) (lf 8560145008904202862600) (lf 136349643497592) (lf 136349643497592))) (node (node (lf 8486322024707295297670) (lf 136347495776284) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 114912724082829) (lf 8265105220901695832128) (lf 114912724082829) (lf 114912724082829)) (node (lf 16712130791) (lf 1130525562596212762) (lf 16712130791) (lf 16712130791)) (node (lf 12886007872) (lf 675621313871790100) (lf 12886007872) (lf 12886007872)))) (node (node (node (lf 11074183301) (lf 1008905282778824756) (lf 7674701306558673305632) (lf 11074183301)) (node (lf 29140480991253) (lf 112162266251316) (lf 29140480991253) (lf 29140480991253)) (node (lf 66526426865737) (lf 8265105231896812109908) (lf 66526426865737) (lf 66526426865737)) (node (lf 3195179) (lf 1130511271360757822) (lf 3195179) (lf 3195179))) (node (node (lf 117110136316053) (lf 14362542166) (lf 999906875724578884) (lf 117110136316053)) (node (lf 175926223028256) (lf 954863185017077814) (lf 175926223028256) (lf 175926223028256)) (node (lf 7181492323) (lf 15033417824) (lf 7181492323) (lf 7181492323)) (node (lf 3342697) (lf 666607517547266056) (lf 3342697) (lf 3342697))) (node (node (lf 53330676293661) (lf 1008911876090232860) (lf 53330676293661) (lf 53330676293661)) (node (lf 57729796874311) (lf 1026940568519524410) (lf 57729796874311) (lf 57729796874311)) (node (lf 876621) (lf 1103492968776024076) (lf 876621) (lf 876621)) (node (lf 810742499986800684) (lf 8560226073697495678984) (lf 810742499986800684) (lf 810742499986800684))) (node (node (lf 15637815433) (lf 7527172396562072010796) (lf 15637815433) (lf 15637815433)) (node (lf 16040845519) (lf 1026926276613275712) (lf 16040845519) (lf 16040845519)) (node (lf 2056411) (lf 1103496268653133856) (lf 2056411) (lf 2056411)) (node (lf 963886877550231636) (lf 7010528441314304147476) (lf 963886877550231636) (lf 963886877550231636)))) (node (node (node (lf 1663115) (lf 109961363914810) (lf 1071944679627096096) (lf 1663115)) (node (lf 12819292311) (lf 119858847760436) (lf 12819292311) (lf 12819292311)) (node (lf 9224371956933029609626) (lf 126458065109076) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3506491) (lf 138002265882694) (lf 3506491) (lf 3506491))) (node (node (lf 118209782145171) (lf 15436284006) (lf 1071978764487606342) (lf 118209782145171)) (node (lf 5033746499) (lf 125356540198966) (lf 5033746499) (lf 5033746499)) (node (lf 128108474425509) (lf 1103458883646619656) (lf 128108474425509) (lf 128108474425509)) (node (lf 3506553) (lf 693629114103578632) (lf 3506553) (lf 3506553))) (node (node (lf 11476967587) (lf 1026932871938015260) (lf 11476967587) (lf 11476967587)) (node (lf 99135754527527676485861384) (lf 126452293746746) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 679987) (lf 134700107235348) (lf 679987) (lf 679987)) (node (lf 864791193341919286) (lf 666609716570521612) (lf 864791193341919286) (lf 864791193341919286))) (node (node (lf 3288703019) (lf 1008900881645305900) (lf 3288703019) (lf 3288703019)) (node (lf 6107619411) (lf 8412670170690432434248) (lf 6107619411) (lf 6107619411)) (node (lf 17249018081) (lf 134701180829732) (lf 17249018081) (lf 17249018081)) (node (lf 1117012563415990362) (lf 1044916484390453268) (lf 1117012563415990362) (lf 1117012563415990362))))) (node (node (node (node (lf 1597573) (lf 98966247473180) (lf 909809594007109654) (lf 1597573)) (node (lf 11879702699) (lf 900818886352912436) (lf 11879702699) (lf 11879702699)) (node (lf 121510330671253) (lf 13422641224) (lf 121510330671253) (lf 121510330671253)) (node (lf 3195149) (lf 1130531060959739942) (lf 3195149) (lf 3195149))) (node (node (lf 663565) (lf 105563317846080) (lf 1044928579018211370) (lf 663565)) (node (lf 1116998272919437464) (lf 963870381587251254) (lf 1116998272919437464) (lf 1116998272919437464)) (node (lf 122610245099679) (lf 9150621006130030886998) (lf 122610245099679) (lf 122610245099679)) (node (lf 3195211) (lf 1130531063778312272) (lf 3195211) (lf 3195211))) (node (node (lf 1270046982634954770) (lf 12080021532) (lf 1270046982634954770) (lf 1270046982634954770)) (node (lf 117111747322053) (lf 12885426234) (lf 117111747322053) (lf 117111747322053)) (node (lf 1071984270166999206) (lf 137997836664840) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 10201686074) (lf 765686708141637640) (lf 10201686074) (lf 10201686074))) (node (node (lf 125905692565637) (lf 1026943867054456860) (lf 125905692565637) (lf 125905692565637)) (node (lf 8043708269824413548682) (lf 918839884214009920) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2007253) (lf 1103469879971020826) (lf 2007253) (lf 2007253)) (node (lf 9329000506) (lf 792710504929165324) (lf 9329000506) (lf 9329000506)))) (node (node (node (lf 1409392645) (lf 1026915283241828396) (lf 792718202718519322) (lf 1409392645)) (node (lf 1466419) (lf 9150449850652492824628) (lf 1466419) (lf 1466419)) (node (lf 1108007568553951382) (lf 1008918475173527628) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3522845) (lf 134701986136112) (lf 3522845) (lf 3522845))) (node (node (lf 10403111059) (lf 13691453516) (lf 1044939574134489150) (lf 10403111059)) (node (lf 1432213955031851062) (lf 105565330604086) (lf 1432213955031851062) (lf 1432213955031851062)) (node (lf 141302345490641) (lf 14630764634) (lf 141302345490641) (lf 141302345490641)) (node (lf 3539291) (lf 5903588682303826657288) (lf 3539291) (lf 3539291))) (node (node (lf 10805829783) (lf 109955995090972) (lf 10805829783) (lf 10805829783)) (node (lf 56630687899719) (lf 112158642372666) (lf 56630687899719) (lf 56630687899719)) (node (lf 15638241481) (lf 1103469879031496716) (lf 15638241481) (lf 15638241481)) (node (lf 100064618266652) (lf 7674728314962298044424) (lf 100064618266652) (lf 100064618266652))) (node (node (lf 1450151) (lf 98967589650476) (lf 1450151) (lf 1450151)) (node (lf 121510062301325) (lf 8412697187890150195264) (lf 121510062301325) (lf 121510062301325)) (node (lf 16577781943) (lf 1130494776672829472) (lf 16577781943) (lf 16577781943)) (node (lf 963880280480464968) (lf 6493947549655459119124) (lf 963880280480464968) (lf 963880280480464968)))) (node (node (node (lf 1122439) (lf 1116991673835913268) (lf 882793492593016864) (lf 1122439)) (node (lf 169328347742228) (lf 8265096207105371308084) (lf 169328347742228) (lf 169328347742228)) (node (lf 1794139) (lf 963886876946251860) (lf 1794139) (lf 1794139)) (node (lf 3326251) (lf 134702925807678) (lf 3326251) (lf 3326251))) (node (node (lf 954862087250813074) (lf 119856968843354) (lf 8560226106682844512324) (lf 954862087250813074)) (node (lf 12953575601) (lf 963870384271835190) (lf 12953575601) (lf 12953575601)) (node (lf 15504007363) (lf 125352782151780) (lf 15504007363) (lf 15504007363)) (node (lf 3309935) (lf 5903633718300100444168) (lf 3309935) (lf 3309935))) (node (node (lf 123705863954585) (lf 12885426204) (lf 123705863954585) (lf 123705863954585)) (node (lf 57729259986953) (lf 1117012562409111610) (lf 57729259986953) (lf 57729259986953)) (node (lf 630829) (lf 134699570364428) (lf 630829) (lf 630829)) (node (lf 11543863340) (lf 5534689831825006821388) (lf 11543863340) (lf 11543863340))) (node (node (lf 58827831877675) (lf 918828889097732140) (lf 58827831877675) (lf 58827831877675)) (node (lf 114912858317001) (lf 12885770304) (lf 114912858317001) (lf 114912858317001)) (node (lf 2105589) (lf 1103503965234642976) (lf 2105589) (lf 2105589)) (node (lf 14228185172) (lf 855765297758978068) (lf 14228185172) (lf 14228185172)))) (node (node (node (lf 94567463469188) (lf 123155503644730) (lf 1071946878650204196) (lf 94567463469188)) (node (lf 12282405017) (lf 8486511179185817124916) (lf 12282405017) (lf 12282405017)) (node (lf 14832853205) (lf 136353669906516) (lf 14832853205) (lf 14832853205)) (node (lf 3350935) (lf 134705073340486) (lf 3350935) (lf 3350935))) (node (node (lf 7896026202252887867526) (lf 1245310) (lf 1044957166320730200) (lf 7896026202252887867526)) (node (lf 14161584323) (lf 126456051843126) (lf 14161584323) (lf 14161584323)) (node (lf 1099004218327990436) (lf 1130485978969063432) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3416479) (lf 6493974564656153624584) (lf 3416479) (lf 3416479))) (node (node (lf 12013887651) (lf 112158642372636) (lf 12013887651) (lf 12013887651)) (node (lf 128107132035209) (lf 16643981370) (lf 128107132035209) (lf 128107132035209)) (node (lf 2007267) (lf 1130534358286712852) (lf 2007267) (lf 2007267)) (node (lf 981884783653765174) (lf 675616915825278988) (lf 981884783653765174) (lf 981884783653765174))) (node (node (lf 3288703013) (lf 126455380754476) (lf 3288703013) (lf 3288703013)) (node (lf 14295916739) (lf 8043744296414825070664) (lf 14295916739) (lf 14295916739)) (node (lf 3195139) (lf 1103509463061299236) (lf 3195139) (lf 3195139)) (node (lf 1117015861950873696) (lf 720658409657204758) (lf 1117015861950873696) (lf 1117015861950873696))))) (node (node (node (node (lf 1204363) (lf 109961363914780) (lf 1044917583902081046) (lf 1204363)) (node (lf 11745452199) (lf 1008905279020417076) (lf 11745452199) (lf 11745452199)) (node (lf 9003002017000365523092) (lf 7896161338824648720460) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3211543) (lf 1130507971483648042) (lf 3211543) (lf 3211543))) (node (node (lf 401441) (lf 981894680130830408) (lf 882802289893998640) (lf 401441)) (node (lf 1414164371814629402) (lf 100062672142390) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1008928926440472734) (lf 14362329174) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3375445) (lf 134705744511064) (lf 3375445) (lf 3375445))) (node (node (lf 981871590588432522) (lf 864791188308672540) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 117111478853765) (lf 963880277192015930) (lf 117111478853765) (lf 117111478853765)) (node (lf 1908841) (lf 134699301928968) (lf 1908841) (lf 1908841)) (node (lf 116558434197588) (lf 7674638242969750470664) (lf 116558434197588) (lf 116558434197588))) (node (node (lf 161635054706722) (lf 1035953265466703900) (lf 161635054706722) (lf 161635054706722)) (node (lf 981897982089117834) (lf 7896161332227578953792) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 8121147495) (lf 1130496975293464602) (lf 8121147495) (lf 8121147495)) (node (lf 900825487650652224) (lf 8781505939988143390732) (lf 900825487650652224) (lf 900825487650652224)))) (node (node (node (lf 4630814725) (lf 819754098428919860) (lf 1044919782925336602) (lf 4630814725)) (node (lf 3959840803) (lf 8043681235024925491252) (lf 3959840803) (lf 3959840803)) (node (lf 53332287348821) (lf 1035940071595622476) (lf 53332287348821) (lf 53332287348821)) (node (lf 3195173) (lf 1130517867491098672) (lf 3195173) (lf 3195173))) (node (node (lf 1220629) (lf 981901277200597076) (lf 8191291221909447508030) (lf 1220629)) (node (lf 105565935550622) (lf 900819989488533558) (lf 105565935550622) (lf 105565935550622)) (node (lf 141302345375905) (lf 9150612004428334268512) (lf 141302345375905) (lf 141302345375905)) (node (lf 3408225) (lf 630578720528236552) (lf 3408225) (lf 3408225))) (node (node (lf 12819095707) (lf 125351036928028) (lf 12819095707) (lf 12819095707)) (node (lf 1468229559387750471) (lf 14227767354) (lf 1468229559387750471) (lf 1468229559387750471)) (node (lf 7449960523) (lf 1130494775330652172) (lf 7449960523) (lf 7449960523)) (node (lf 116557561364508) (lf 936823494653034504) (lf 116557561364508) (lf 116557561364508))) (node (node (lf 15637733513) (lf 864785690750566444) (lf 15637733513) (lf 15637733513)) (node (lf 990906280989769868) (lf 981890280339488832) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 1693419988264484952) (lf 1103486373048336416) (lf 1693419988264484952) (lf 1693419988264484952)) (node (lf 1117002667811340360) (lf 6272613642368306118676) (lf 1117002667811340360) (lf 1117002667811340360)))) (node (node (node (lf 145140366778372) (lf 900819991233364022) (lf 936836688792567840) (lf 145140366778372)) (node (lf 1499191) (lf 9150539922645040398388) (lf 1499191) (lf 1499191)) (node (lf 1558297154224275482) (lf 8412724220483030745172) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3506485) (lf 1103509464806129726) (lf 3506485) (lf 3506485))) (node (node (lf 1237015) (lf 1026943870544150624) (lf 1044946171204288582) (lf 1237015)) (node (lf 12953559201) (lf 119858981978166) (lf 12953559201) (lf 12953559201)) (node (lf 57731139264549) (lf 15435907174) (lf 57731139264549) (lf 57731139264549)) (node (lf 3391859) (lf 7453160220494521352200) (lf 3391859) (lf 3391859))) (node (node (lf 123156108132504) (lf 963880277192015900) (lf 123156108132504) (lf 123156108132504)) (node (lf 57730333745221) (lf 1117015860944044090) (lf 57730333745221) (lf 57730333745221)) (node (lf 16040902862) (lf 1130485979774369812) (lf 16040902862) (lf 16040902862)) (node (lf 819754097288069172) (lf 6124985642184786214924) (lf 819754097288069172) (lf 819754097288069172))) (node (node (lf 1342130966965346338) (lf 954857686116761644) (lf 1342130966965346338) (lf 1342130966965346338)) (node (lf 114912791199944) (lf 12885934144) (lf 114912791199944) (lf 114912791199944)) (node (lf 2007229) (lf 1130534359092019232) (lf 2007229) (lf 2007229)) (node (lf 1008923973335646294) (lf 882786896731209748) (lf 1008923973335646294) (lf 1008923973335646294)))) (node (node (node (lf 1433739) (lf 136349643374650) (lf 8560145025396877279270) (lf 1433739)) (node (lf 1499289) (lf 1026919678201331764) (lf 1499289) (lf 1499289)) (node (lf 14832804045) (lf 8486484176279750525014) (lf 14832804045) (lf 14832804045)) (node (lf 3506497) (lf 134706147213382) (lf 3506497) (lf 3506497))) (node (node (lf 84122774184073) (lf 94565113888796) (lf 84122774184073) (lf 84122774184073)) (node (lf 1017928978064244931) (lf 100064014712886) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 61029942616135) (lf 1103472077786349576) (lf 61029942616135) (lf 61029942616135)) (node (lf 3441023) (lf 7674566185375712411656) (lf 3441023) (lf 3441023))) (node (node (lf 55528894341157) (lf 1026937269984591900) (lf 55528894341157) (lf 55528894341157)) (node (lf 127556839309448) (lf 7822320312737077985344) (lf 127556839309448) (lf 127556839309448)) (node (lf 2023651) (lf 1130496975025029142) (lf 2023651) (lf 2023651)) (node (lf 1116992772206690358) (lf 6272613637970259607564) (lf 1116992772206690358) (lf 1116992772206690358))) (node (node (lf 103915460059301) (lf 11543756844) (lf 103915460059301) (lf 103915460059301)) (node (lf 14430134419) (lf 9150548940839411433544) (lf 14430134419) (lf 14430134419)) (node (lf 3260675) (lf 1130496976098770982) (lf 3260675) (lf 3260675)) (node (lf 125353386295396) (lf 747680007421476886) (lf 125353386295396) (lf 125353386295396)))))))
set_option maxRecDepth 524288 in
private def p27537 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xf1c2e786d31c7612842118e39232f1414177834093cb342c04c91971b791b4e03485cf23350ae61368e031b060ae48e48e1d02da1b4c68580991b7a464c4f28da1232b067405691bf0c911b4e1368045057247242fece031c3a05b42ea85850afa07440e385151c920834280819f0c8e17f436989f70aba180e0eb8b6a8573360c15c804504da380c044808b028e04fc09c8e451b4236f405680a1013238fc6859195038e3924280804100d217546f48169033e191432585f90c0617dc34891cf00520ba40f3800d041a00fc03d83b51c69473e2e7839f1c7638e48e6c2ef239710b41a051c9844246e28e1c02503cd46560e891c293cb097c8ca42b985720af46a2809305b236f215cc26d1a8a01142c2857d13ca147415c49e58272024c6de42b9a39238fc70191b111f638740b6825f033a19142fc86971a8a173c2c3857d012602446de8d0b22360ae47228d83038e07446f48e4903e214047218437084e279215cd10f1b4201648d888fb1c3a35142e785870afa446c72280911a16040c8e591330572023c00f843301e9472e1e28e3b1c721524177845b0721472604b8d44a21f01ac88751c7a32636aa8e2c9f7238e27e2136c26d044a37f48e251c78ab627fa8e2c1bb2386025469c809919e1470e6de80991a1509b60d9826c8c431b8c31051c197be2f5c2ad8bd0a37f44dc07051bb8146026c68e518f80d2463a30ec6f30c3909b611291bb00b616142be826d035e06f428951bd9c3a027c6dc51bb802a17541128069236e083403b51b782ea079a8d5c2d7237501160228e4d234a46ac6ef4045a36e01142ea822d041a088404f8dfd1bbd46ee13682bca36f46dc02282071c9a071c04d8d2a8c871bcc32151b9858a09e416051b79aba01148d891a50126377a8dac21b05ae0b028d9c6f50c5146c62ea8211042a01b411091af82de079a8d6c6f30d15469609c821b05b60b02022d1a51bfa377c0228e4d2357072c04c8d2a9bfb04e416c82c0808b23ec717804503d637f40f68d5d009646a60348076a33f05b48cf51a7827e46228d2c04511f638bc03f821b1c9a07ac0f68dfd1aba468e0258076a34302bc079519f81c246760ce91998c461b54324461b8dea186a8c5c43301f1011602285cf13d90116022918b0436393404f82d91bbd011602282bd04fe20f28c5c2d71c9a467409c809f1bbd23ee0369198808b011447d85cf23163aac8d0919ea317011447d918b233f09bc162518b8b9e01fc046821b221e39346d9845b014602548c58e8ca3370ebc1cd518b87363a641d78d5c808b23ec2e78d95008a3aac8cf82c1011a08842508e2f0846466c05280ad2315467e0228eab0b9e467c8d0c21b1c9a027c0518ddf22363a628cfc8fb233944d60379134a33b09e4162519b857a0b0412f822501ce386c312816d033a35de301864a808b1224240804513e6161c2be843d0a9a279a47dc5870afa01f40a38143027e04e47558db31bbe12246bb843d11f51b4637b86d0a21f173c88751998442078a8cbc26f232b0b6415e51938b9e4646035812091fb05b40ce404591fa01fc10d80451c99443e05b8124808b025404d8d5d1a56011403b48fda21e173c2c28575058a01f40458147027e04e475588fd1d1a0e7c17a84f3039213da47ecdb31bbe35dc2e7845b11f935de09381291aee35748c7c04900ed01162c28575008a011c27b518d8b3a17a488585bea31746246d9510f84de443a8c4c5cf230f01ac092510f9d4a161c2be8d95087227a42148e80857f167488742bd857e022415e51858b2e0c5c23f8418a2bb45743345183881e1a942e1860b8c161bba306c60d0df1460614f856f08bd0ea61d484b0a2ff167c29285bea2fb0454097517b8d4a08ec305865f04a545e605f8110a2ef16742f55157a2ae19a28bac25322e71b9c8b8c6f70cb545be37385c28c131ba4304867d0599183630686e50b8545b62b78252a2d716742e151698c1a19e28b3c3eb08bd45962d485eaa2c7183433c82ce8cc70b3c13486790df6198a8b0c14f059d197632e82cf0c1219f28afc6f922bb1bec32c515b8472094a8acc06507011b8637085708d471bac351469f8d3e1abe37d86aea2af1bec37251558c12199c134442f885e1a7c354c6fb0d51454e31991518dd619728a7c025004e136a8a6c4ad0dd21bac360514b8b2a13ca8a4c441228f0fa4206514581fa450e05780d2a28331242908c40a27f44fc7a5834f1e8144fe89d8f4f06a63cfa89ec2a50bc544ee1b2834d1e89042602b810900cd44e634791378daa188a0b9c081010e00aa0b8c17102e6164289ac3cb073d44ce09b810302b944c61e7808e880b02d4202512f88fa0f0a896c08302c144ae25c9129878e0f8a893c08902c10b861708234a24b08742b251238afa10dc5a3443b8876160421a5121897e12f42f1511f896e12d42f1511d9a32116c69151178b32063c27c449b80de0bd488b44998936022c24c511b827612e41e3849ca233015c1b98066a22f0eac1e283968d931bdc36451158b0e15e4889c47d0bc544461ec808ea21f1704886c5e922171b94884c6fb0df1047e05e811ea20f441c63284431919441e223844d18a544162d185c2a2070fdc1fc802aa20344042a8818f150d44060c6818f136d43fe11e82ad053943f61f7845c975f2ebc223844917092ebe5c08451175d) (q (ReplayFast.packedGroup 6 0x1d523cac5cf026e04ec0ac8d791b5e098c57f8add090a2b9a3bdca0d1b4238846d185cf0f2a1dec57f8add0146023c6d591eb223636cc2f28dae8f2b1e545068e211b4601dc2ea82b304c627ec4068ceb1af203cc01281e71b3e08348eb81c9031a36c42908cd68f2b28347108da300ee17544e28795153e2dcc1318d7901e600940f38d9f041a475c0e4818d1b6214845b051699c42368c8d391691b3247ec5ba8b15056247d454f51fba2d236648d38e211b462ad48fac27f02b946e647e819d13ca367a8d3ce21234e45a409b8d98a34f36746d185890afa35e41398263156a2a7a8b4ca0d013e3682710ca0d234e38846d04bc9a36e2bf60d9820c941b01dc50691c911e128365b88afd1b4628341578ce895fb2dc42c4857d221e06dc1398afd156a08cc4ddc9fb056626ea55acab5055a0acc5ed4ab595fe0abc55a4afd8b0a15d40e081cd09ea443c2c4857d036e09cc6f68e61141a2bf42728aec95fb2dc4116823d15fa0a7a506ca0d17ad2bf616691690cd1283611989f891f70ac454f407780ee2dc2433d17304a108fe27d855e8387169c24385ea80ef01dc8f981e911f646e46fe813f1b32367c8fe809919f101de03b823f23ea19a437d8679038638c40e08ded059a48120e1c077047e368c0f488671c3e47d433486fb0cb207ac0e188538476094203bc23f10a6097c50681e910ce387c03b81eb1c62072c8fd8d0e946702646e0486780d6219a03bc06b03d237b40e08e3100ee351c0f68e1f02de0792506d1f3027e0b12429c23d04be08fc8fa86690df619640f48da311f60af46cf91c9050a0b5c6d081eb04a2214a11fd203047d219e0f281e3004a02248c4423fa3ea19a437d86e50cb208fc43382af1419219e43382ab03d2203c8ff910f1b3e481c0b381e4941b15d42c28a0d04f20a0413a8bdb17b228cc2ce85c104a2147c0be84f5179128362ba858515fe2ad4506829104a22bf40be817f0b3a1704576851f09e908fe43382ab047e482a8fad1f50556219c151823f047a482e11d9207221e47fc1578a0d146609d455a520783d2173c6cf806d03ca078c00a802902de05d40468217073e366c6ce8da11b5207d40ce8d350c9601ec35d83a10d360e3c1768da5076a4742433c867240633a4157920723fa070467c920981363682903cd9b03d63684902c5750b0a073427a8bc9156a2bb40bf8a0c979309e413a8a3302fe2f22433c86724070acc6744867a21e01ac15585d50b9e16242be85d123fe0abc43381b3038209cc55a920185ce048609a812090cf443c9008ab5051e219a900c5750b1216142be827304f206f427a8555179147fe2ba85890b0a15f457f8273036606f427a855519ad47d614f82a1047a08ec0e1d1f50386469c67c91fd8396071c6d081eb1b35070e0f48d0f0386473c6a341c383e207b46f681c31c6147d68fa8da323f702646e091f9826a464a887c13d221d01de03585cf0246004c03b51f780d6173c0588122a3eb47cc8d38a0d058204e404c8d98941b09e41428a0ca3e708a410d82b8a3e308f4159829ea3df0f242b146f98df61be48bb51ed9b3e15246d4511da23a33e28f5c3cd07920f3c0518e931d0a116c6d551e1879e158a8e2c3c9011d45d627d85609c43388411491b91cfb022c2b14e21845a0ae241cc23b1c4117e62fc88391a81180e0b68505034517e60fa81ed1bc90ae613682b90bf247842fc8045057209b42c2857d2392180c0e485151cfa3a2c28088ee9cfb071c8f54e2184a2457414f4df98df619a26f8c5010a0a39f2301c5f9057209b402285d50b0a15f48f685151c4237c46fc91ef0a0208346f28603238938862c2857509ea074c2ea917523de083403791c503d607d47118d411c5a14140208cd300f6139c1d88e20a3df01bc2e7822103ce00a41cf808b237145d62ea91ef238a45d410651ef83d207ac47d8e24a3db074415c85f923da026c68c51ed857247ae04d809523761b4c67851e781160b128bac2211bfa378e04f8dcc9a9b173c037839b1a9a0ebc7394607813e026c67e45f9857209b4022860722ea152404f809b0bf20b646f181d119f917e6303917502da01142a482b9057a097c47e86450bf2193c0f781daa3930a3c13f82bc9bc716142be85151bc637728d8d1730b8145d615c917511f6027c051809b012a36e47138d071a8204e416c8057021e0104033806900f60f6c0b151a7827e464a8bac2b90baa45d410681c70136341a8bad1b100d2181c02282b904da16142be822103ce37f401291a7013e026c6cc8cfd03a214546ee85012391378e2808cde9a77109c640483983d634ea084c0430211181e022826d0572479c6ff85490baa0aac8f58db705b20af413f828104ea181c0e4820d1bc607ac41c465ba2ea1702303c5850afa15d428a8e1719be2dc46738a872382148411d82cf19aa19ec27a860702fa196c12851eb813e0ae28f4c27f11e1479e1108dfd23cb027c6db51e39c1e141473751e1a3c2383a30bc6f50c2d4786051809523bf38443698d3ea3bb097c47e51db9b3a14146d351d98b9e027c0518db7223638428ebc16d0bfa47560ed864523a71bd432746038c06337a8e8c0a31b55473e034804100ed47262e78cad16d604544d446d3878a1b4a8dfc64b0d761a424f2c16703cd17f60b6819e857309b402282b9028647242fe89e4a337) (ReplayFast.packedGroup 6 0x12042be843d0b9e2d645a6845b085a3632342c02f02ea28cc324c07723da36ca0eec1dd0aae0e3a179c2990012002c08d838b03bd0bc621685e516990b2e2168e22856f1b4c729426585920a644df402f811602242b1802e840f022403e816702da0bca0acc5cf1c3e38942f2845b195d05262f282990a822dd201ac5cf006a37020a1c54916a500be01781370286052451980890b9e026404d8091013a36646e08dd91bbe36f469c8dd123ae1b4c6dc80359b9a0a642a4845b16a500be0178089006a35fc04d809123ea360a01ac02f011602248fd802f1afa05246c88a331af202242e780351b1a116c2a48cb30bca36146fe91fc806b05645198d79011601f42e7839b073e362c1d08027002e0ba417a85051b0e00d41a5833b0d161a3437986f50d0a17dc183800d080e02a404c8d5f1af607e608580d482b3022403e816702da079c6bf4149805e051409d91fc805f16242be80df0132480c01782650556098c13982f10136024432482630556037c51981490f2a02b4131808900fa0b2c14c8159033a059c0b481e703f237941038d4082b3173c32586470d761b8c312867501ce0adc2438489240e056456c4795855628cc0a48e4505c64844547464984c61924178ca330116022403e920b2372191c3718675056e17942b18db28597173c9068a9884cb28cc1658da30132370490180df01120994909802f232a472c17886231cc90bc65198da30f2a037c04485cf013647ac730819f0c961aec34882f10122394c6a3845b23ae2ee42a48e1e9cc314040e68e60a3970b8c04d91ea8c47022c04485628597022404c8a331bfa3664311808b01120b5c165920085e7079c6dc42cb8ab20ae2017c099146602248ff8265005e368c6fe8d9884cb04ec0a38dc0805f022404c91ff24260b1c9018623005e027472a402fa32a09941308795015a0b2c0cf864b0d761a44178802f1ca50bc6045807d0b9e0e7c72882e923950b2e045808909f6159c73285051ca100be300809b005e0b2c006867b05e20bcc36fc6f70dbe15c28cac7952329188e9018099011237f415e825f0c45484e72e8dfd1bb147fe901809901be28cc2c4857d055609cc40691ff24161924909921581363912909c263011602249088aa524261aec32581a109f6156c2b38eaaa4271894710521181120a6471491d7241f02446ac464984c604ec311ce210c461b5432489e4a41736bc09d8d98a3ff098c8ff80df0afa161c2409211241e0abc905520f9466483c2138daca41f120406f857d0b0e483a908d1ff241a0abc08a8932a41f10dc56b520d8902037c2be8587154a482e2448437152d480e04c80df1466022c044807d0b9e16242be85871b3a36dc6fe813b04e6381c7099203240a116c707839f1c1a10f4014842d03ce37fc14c8a9705622d32902c5cf23fe0ab41588b58a407022404592052405481e2e78aaf177e0acc5875205813236dc09d8e13011237f47038a331b3a17949028dff05322c6c0aa8880a40b02646db813b1c2602246fe8e070bca28cc6ce808b00fa173c0f38029073e383c22d8bbf05c6026c70152038ac6386a15ac299056900be03e802d005e00d46a392031c9d1e56044807d02ce05b43ca5203876a01e28dbc4fb0acd35868fb8d609467480c51991b6a40704d402e80990c0e06dc6de4a33826a443c8fe813500ba28cc04c86071b792796044807d11fa06744f28db8946728cc09a80890132024469c91f723ae35846dc919f814e467a900c5631bbd47fe2e78ae3055e2a62519ca33026a443c8fec0991af547ee2b18d94a3eb475c6984a33826a04fc1318a32a3d738c41318d82a35f02b414c8263022e3884315c6210c5507e66f48e1d00da46ba0b7c16f03f11a2637186888d2719dc34951d780d207f40f151d5843a158a8dbc09923f236da8d3ce1d053238c20bac06d02e9468e10f82d283f301b40fc81e4a2d32bdc1598ce2a2c716142be85189c4302b40704ceb853207625e4c3ef0906117a57ec48319812b7609f8ab584360b02506c2af059927ee10b81e693771bf4335c6f70cd523ee36a8652840f01a410391a291e746946d0421f8d4219f20bac175043e079a32ac655001a1dee35d86008c17182c35246e98b3a1702358c6f70d6119a68b186688d431bac37441a78dee1a82090c23b04a501de03b8a0d1c421dec0d38e310242027c6e0475583a23982090c7550b9e04823cac1e71c3d069e88787550baa173c2e88795034e48044dd41a78eaa17542c4857d04e6069c8db81b304f208344fd47958eaa17542c4857d058e27ec4068273034e2f223bdce211b461e543bd880d858e2ad447d8b748ef701dc7108da30f2a20345068da10baa1dec10681c7013633e23bdc5d10baa28347108da30f2a26ec173828f0ef636841118db311e6173c57e47958ef628346d08e211b4601dc12f81a71b3a09e413f879504462b745edc09f1b312b766d98da10b9e2dc456e8bdb15fb17946d78ae7a236474256ec2af11e527ee4e289fb055e272a3cacd9f02da475447e477b9c42368c50680770baa174456e8d9d22d21dec17382790f292b766d18755236e2b7457389c513f60abc13c89ca95cf175457e4add9b46175457e880c93772ad458a480d937627123bdc077141a1d5471085d50ba2066c8b482e704f20a44147877a8eab175403680690422))) (q (q (ReplayFast.packedGroup 6 0xb2c718829910ea00bc74b83c923aa026c1658e31053205242e7868500d21e3c0478227013236f42c4857d04e609e474ec10502b93a5e04e80910136052471f8e55168a0a640db821d0b9e16142be917516a2073428c4e8785922c3a43ace65051e21d273cc15d098939ae0f689c29ccb481490342cb9c3a088c1654e618532098c54c4e259a7e39126fac51d1b2137962f28505195d37367298549196136462e78cb71962156c6564d879c6235f47264cb399663a126c2c5cf1c5e387c2f287f3011d18a63148e230d2e394473c8d7d8b9e0a642f28b588d2f3a041e48e728d1b1a3437a8696891b17942464d3f8bca32da1cdcdff044a34fa0a4c02f02920e6c04c809b013a357c8da8d4c9abf173c72a911b1b8108fe34886bb0c9608fc0cf4d5d8b9e2ee6037839e965f2cc459b855b165d0e6e0a485cf013202741cd8e7322363722591c2630d17152454f4629878e39ca1cdc1490132024404e8d5f00d2026c6a68d3b053200bc02e85cf0b0a15f43148c8723aa3574345851d0da60e6c70883b10a0a2ee41bd8b22990f016c643462982920f2c3144d5f8b9e355488d8d389abb173c2c2857d23aa147415b911b1b9a377c6db854904d90ade7428e990a920ada6a6c5cf1b7a446c71f4d3b8b9e2d1488d8db9044a34e25a2cd55044a389a56cce2f044a3572314c09d0122026c0a483c7079e0bcc7428e3f1aaa0bbc1128e270532152415b81dd0dea1a343148b45067518a604d809d1c7e0d5c56c41dd8c52193c34b81dc856f16142be82b71c2132ce03785cf073e0074643c219011d2ee61aa834b1cd52da61648b1483bb0a640ee4155879e0552179c3c7079e3a620aac2270ac505260a482f302a928ce2ad8b7082ab05540a48eab1d12026404d80911bb239146ac91a51cba089471487958a920a645b8465589fe2da21e6ce131d5616142be8e79056f1474136c50516d1089610b91d6836300bc8da414982aa00bc0a481b1079a195404c8091013a0adc1128a3304d9195614c8795043219523cac05b00de00bc04d8091013a023c34583c50bca38fc3ca809d005e01bc02d808f078a39cc04d8e3f168b13fc56cc1b91d2d1e562c2857d16de06e428943cd836205240aa879515b2026c048809d056e086c1e64ad9811a15f42c2851d0532024404e8d4d0d1617945b7850523bd1e560a4802f0f2a026404d8091013a0adc1e68a3385e246946e842f180de173c178479582aa05240d882990f2a024404e868a85e30f14178839e870f140c0e68eae808b011473241b182920e1c0d882170cab026c04e83cd8d0a1b4c71f41b1813a06c21c3c14900de00bc04d8091013a0e1c0f3801b011e0f1471f91d71aa9052622d81491466116c1e68e2502aa19521e6c14908b6085c1e6414982aa116c7468ad91c4a026404d8dcd1c7646940a48e52901b3a342c2857d10192b6622d809b012238ec8eb8d50946747cc729480d8a3a478c5b747958bca2de232ac1491d190bce04e8e930da6483a0aac15505e6087490a42f3a3de055404e8e9282ab0bcc0aa821d08b619543698685813602446a24655843a0f3604d8e3a85e7055410e809d013638fa165c06d03ce006c1654155a3de0552132c1ed04c90b2e036808e82ab0b2c22d815485e3007404742cb879a158a0d8c091070d055604e8e8482870f2401ac2230ac500be044808b1466024404e802f1a6a36ac36985630d0900be04e8091011602242e78035027204ec0d88d4d02aa158c01782cb1cba3a24755829902850b2e01781550122027404581b11a9a00d409c85cf05962d4c5ac82f10bca1e52178c1550b9e0b2c044808b0ac600d409b8d9505e22d142138ea4859700bc044808b013a06c42b181550122353401a813b027204dc2e7857d0b0e0a646c28e651ca6152421b8d3b1cb100be044808b005e158c0aa8035027604e409b81750b9e387c6bf8e291c5e179417882cb190d0bc601a813b026e15f42c3843682ab024404e808b0362353401a813b027204dc0178175011215f42c38e511c46195414c85631d02055474485e5086e3a1c2138b4c82ab06c401a813b0112022c01785631d0205d471181391ca20a6409b858708b6152474e912310f605540ab8b1516b62034223828316e506c601a813b027204dc04e8091005e05d42e7857d0b0e10f431181b115b22ee414c8b53168a2d6464085490bca0bcc1788d9099033aac2168d949773161c2be843d0b9e39746c28e651caa351c21686d30f2a320256cc5870afa10f42e78e1f1afe38a4717842d0bca321a0d8c6230b0e00d409d857d026e10f409c809d0122026c0178175070e195415b829905e20bcc22d81b11c890bc634582f11ab21b4c749468b9aba1b4c74c42f39d1a3a242f2868a836300bc0ba8091013a00d409d838702720adc14c81370caa02b431182ef08b63aac2a482f3036237d215bce5d1caa351c22d82b68cab26fc69886d31b1d0e1e7148d411c4e116c3698e24806b026c04c802f1b7a46ac04c80911a7202746e886d31b9a00bc0ba8db90c46377c2a485cf1b8200d414c82ed16a637141c383b5166100d604c80911a7202746e886d31b9a00bc0ba8db90c46377c2a4809b1b7a370401a82991bb205146bd80ad05e606c46da42f3806605ac32a81de83bb152417981dc937f364422d8d8c8f2b1524729468b8b0e) (ReplayFast.packedGroup 6 0xe2458483b507b638d458383471c71078e020805700d216242c2857d0b0e399413980ef01da446417f81c703c50e7e2ea8211073e1924345c09f012a34e2324c299005e342c6de8d45025223e40f881c71bd109962e885d502b20b9c3248265237a0a64369868b08b6027c6ec468b808217442ea82e70aea173c2c485850afa399458782730592041c88c81c703a213dc6e28db50d163772369c0410aea173c2c485850afa391422d8e6504e6041c88c81c703a238d427b8de91c921a2e2738b4e84cb1754108868b05321b4c3c7845b1bb209946ac478f8b9e2c3c4e182c903da34e2369c5cf1b7a3514722812908b624f2345c5cf1c3a35046dc8e2902520b2422d894c8c9300bc2e78d071a1633f488e82991d0d0f362fc91ce847f056411f83cd0c92473a32ac5190abd19262ea85f9838e08321e6c5cf0baa174c10883bf073e0a641e68e3f1aaa07b44e289c3071227021e6c097014635121cfce1d073702546a042f18baa08442e78d451ab2116c4e181c70bf109b61368e3f013e3742136c0a3014236f211fc02f1a3a028c68541598b1215f42c3839f02b2368c6ce823f0c9236cc1128d350126482c6cc84810bca04dc1398d791b5a10dc131842715ad08fe04591d483c705ec01541cf822a2b720acc2f10afa0e7c04591d50b0a14742c481591c1e3a348f186d30116475474691e30afa161428e85cf028a3a242f2880d195e04544d54159873e022c8ea857d0b0a14742c4880704e6056409d826d047e075411281cf03c636dc049839a83c7098c6bd80931a61073e01781e3079a383468284ff039e385a1e6c1e3079a073c6f841e38b9e078a1e6c02f1a2e33c467e8505025224aa11fc57d0b0a14743c7868b039e08fc7068dff1c2e0a642a4865484db15f42c2851d005e173c6958e1b1b2a3a040e782631d5e140c0f1ca9d15b6045449541598b1215f44038273073e022c8ea808900fa0f344df8159039e09b40f14807873e022c8ea814513f51b4e1398d8d04c62bda11fc263047e0a646bf468b8da60a64345478f805e341c14c878e82b30564714439f873e0bc234bc55b160509b634b826d10e91a5e2be85850a3a173c34b8e1b1c1a384c70b845b09fe2b6a34bc5870afa10f42e7869715b62b446f88c811d011a5e22d8eab1be21a5a1cfc39f00da085c0f3801b044a23cc56c880695bb24cc48e82af123d2b661e3808e91e723cc4fdc1cb137f15f42c2851d005e173c6828d2b1a2e44746f28d2291e70b2c1cf8225100f072c403487584663992403c02f1a3a025c678426d88b626fc1318e1282df173c2be858702dd08fe1318d8b1b2a08fc136478f805e341467b8b231a550f361e686288da738bc2c2857d1c4614743c786978a7e2bd2314c5890afa09cc01785cf1a0a33dc687911d1cc10e7e1cf86290c910f3614c86970a922dd42f283cc8d2f15f42c2851d1d023aac22d81cf0da518a61cf862903961a5a15bc2b71ce51b4e2e782991afa2d4470d85031d5d1a5e01785850afa34146878d191a560a642a4851d04da345a327c64f005e3414687816d053215140ef4685805e33f40508d1c8c5300bc0e58d0682b338bc2c2857d1c4614743c78158873f08740e682f3a2c61582178c02f0396343a017c875005d052616b8adc805f026c04c802f029223cc6cc423f95b236520d8ce3b1c3a1524726402f805e21d40a4920882df10e42504125847e0ce2017c14900ee00bc2e7868502de368c022806b024a009c0d885491ca60e7c1e28628836305bc0d882171c3d05be342802f05e205bc0ba919305e601bc643416f82de00bc8c98b4482df1a141788149005e173c34b84a1084605bc037839f0052009c17491891b6636748ed83410d221aec32589fb029217f46cf416f85e2173c01786970942108c342857d0b0e05bc887843882df05246d98d9d1b520bcc28282ef02de0d046cd869102d21aec325819e8d2f0bc40a4802f0b9e1a5c037839f004e462404886290da634d234bc68505e200bc8c9857d0b0a14740a4802f1b6636746d782f30bca14140368217100e023a179c1490c910bc60db8149013a0bcc046808100ee00bc2e78b530d2e369c092802503ce388c2a48e6f05e239ca179c08d0102052403b802f0b9e0f1c17983cb1b563a140928549004a079c7134b538afa1a142c2851d013a02340a4802f0b0e2d4c1788e991b5638447498505221e17946c7843d085a32625a9c685005e464c0a480771b6647b411280911a692d160a48da695b315246bf4875805e464a3c7ce2f0a0a37fa342c2cb0c530524017809d238d0e1e8d6860e85970f248ea41b1829200bc2e78da31c3e01ac8e181248293026404d8149036236f415c82291bf906c60d88149813a026c04c8149059618a41c38d4d1b0e39121c3c1b70c5200bc0a4809b0122027416586850b9e0e1c6a380450da637321c3c5cf029218a414c82cb16b22d4c2c2857d0a3a2d442ad8e1b070e3a02314c1490136027416580990b9e18a46a68e311c4a3932314c02f0292026c048809d05961a1404c85850afa2b6469d878f00b605d410c8e2905e2361431481b91c5a144c27f81588f1f02441658ad902920b2c2c2857d1be91a162e785850afa38fc72a8e99168a0a646be8b5316b23a4c2a4855b1d0a2d441e58cb30a390b2e04d8149005e173c74b83c923aa)) (q (ReplayFast.packedGroup 6 0x8fe0178d26845f016409b810501e5089609b805901fa4682103c3b507bd040e02c8137020603ca0f1c2e50bc5073e2d885cc82cf098c7104155893a127c1fd8470829323ec3164143856a23f432386e30ce901de022814900ed01ee33b869c80ef072c03b804504360b5c1608147005e173c88e91c911ad01de02291a500ee08940e5802f028633f203bc045234a072c0178d070a9201ec6954045808a47e40228155045e08fc0dd81c723f2059c2e885d505ce443c2c4857d04e6044c03b8e65071609b48c981e31b6e36d4131820713ca192c35d86011ac2029c0e741e3a21e47dc04f81e2856f00343bd864a83c7380c6b48de923d605a48ce81e284db443c6bd809f1b0508fe8fc802f0c0e342a0f1c0a701c107760138332839f00ec0064155808a47e40aa41b1898a0f8a0aac045039605520acc0b1005505560898077005e346467e807b1a56152468382250287024c678407b85961a12022c02f008a01ec0dd8cf880f70114017807b008a06ec0ac8299028601140ba81cf02aa06cc0178d0b0baa173c680820d0361055601781552239073e0178d19047e34aa0acc04502ea00bc0dd8d06828706dc0224125826e023a03dc1bb1a1d01162e78159008a368403d8ae700f601140ac8da31b5e073c6d985e5028600bc67c85750b0a043c0e3812504ca366c6d884f51b4a139c66d41cf828636840178cf9021e025469a804103c5050e8e88da0824b00bc0e88cf880f701140ac8bdb1b4101160ac807b1ca638c40e7814b008a028c6af4045808a052c703802f1a1e050c09d8d5f1cb204940e38dec824b173c1e784a1084605a472882ef069a04920a1ce5d08b600bc68785750b0a043c0e381dd04ca393c27b81431bda38c40178d0f0baa173c70f820d03d627ac273875484cb011c88c41dd9c62028c72a41cf80f605640b34045805e343c72e845b03a201142c2857d0a2a36420b3cdc1013e38c203dc15900f6059c0e781dd02760adc132826d0b9e446c8dd42b7805e34ac136c10f02b907762e7911b0b0a15f40ee82652376074428a91d903a209e41368df119c509b613682b314662daa136caf70ab62bea132c02f0aea16142be8d0b1c06071c0e88de90a2a13d4724850109ca334a11fc02f0f2a341a0eec5cf223639340518e98839f01ec01781cf1a323a3474485e503a23a3470785850afa07720e7c1cf02ce01ec017823f04ca348c0e88e130b0a15f428a8ea90a0247045b582af19c509962c4857d08b6399413981371d3908fe01785890afa34ac755845b1cca44cc13941cf80f600bc2c2857d039e34647078e8d1d1217940e881dd8a2a3a2c2808ce2839f059c03d802f0b0a15f40e7823f1a0a384c0e8851503b908fe0e785850afa26fc0e882790a2a07747548501040345a45b541dd88b636420e7c02f0b9e34ac70d8eab021e116c13c8adf04c6365409b802f1a56015c2be8587231506c60f589c282cf056411781670ba217540ac82e70b1215f40d8814504e607746db8d7b04c6073a0eec09f0b1215f41398e0323d6073e55081cf1cc906c62e885d502b20b9c03d802f0402342c72681dd1c89059e0ac822f02b201ec2e781b102ce0804345809f047e127425085d10ba600bc67e80410992377c6db85750b0a15f42c3851d1b9210e42828107223207440e384f31b8a37746da84e719a508fe1e380a31ba1080603d809f0b9e377c6ec845b1a7d059e2e885d505ce00bc2e985cf1a16380c6de8e4d03ba391411f8265093a13240b38e390a0a466c0f2d1bf033d059e036816702d207941008de884cb36f41e380a11c7d08fe0498d4483bb173c2c4857d08b617947328273020e23720d8c5d10baa0564173807b0b0a15f411581b103ba08fc02b826500d2023c1e3851d04da0a6405182b684db38bc6dc82c9238109960ac839e847f00bc6958d0719fa152414c8b6883bb0564132826c836306c47018e1d234e39345ba8b150562077437a86450c0638e203dc23f00f6088c73e423f82b201ec036822303ce006c04783c905e608fc0e891ba847f00bc0e88d0a80f7188c0ac802f0baa01ec68c83cd047d078e1e4805703c6019a11fce3b012a3542117cde31c75078e2c2857d045d01ee0ac85cf0b0a15f411f83c903c6446c1cd85f905e201ec02b8041021e0bfa03dc5cf223600bc6828629223a05b432781050dea1914339807b23ba399203dc05900d20a6401785750b0a0b1c15a825f01e6009400980a5023618b436a865303b207a40f5807b1a020ed40e4828509e60662178c29902b217541088649012a0bc2324c02f0b9e44747358cf08bf30a642e7911b005e17542c38d0b1c8a015c22d8791021e071c1068de9138607c46a2804100f6463c0339119230a35a471a8e4308162cea1cdc3c9005e16142be8d071c3a015c087839b00820bfe033822f86ee19520f1c15903c6479470141e38ba217540ac82e7047e0f242e78265093a12841cf91bd053205b417f864903c6027c6ea86d3045e076432886e30c8e067415885f913911b4e58a838916120ed41ed8dc5160e0d1c6e44649805e173c67e8d2105922c54587838916120ed41ed8d13160e0d1c68b42ff82b208fc13285d10baa0b9c1e485cf094212741cf91bd053201a40178d0b1b7a390c02b804103c60bfc0a691af1b06041c03381c707b6083403d42ff962a) (ReplayFast.packedGroup 6 0x4414280d30ede075c39541f180d201ac7ac81ed03e23edc0e08fb29af30acc15f4d5f80d201b47c6812b1f9935660f881eb1f293556373917110a51fee7c381ed20e51dbe036876f0ff604a40958fbe8ff71dbc034806d1ec2049c7bf42c580fe01f403782c500891fae28f84f28fa70fac207473f80de01ac23b873e8e431f4c3f582d91f591c46384871101861c823f5cfa71eae04a47d447d39f560a647d34799881e1e3e12987838c8e1a9a39fc3f508e108be034806d042508466bd822f0422007c03e80f300fe0aec39f82950e951cfe082873e845f1e646bd822e8eef0a94034806d0eed084610887568edf01a4036806b1ef2408c0968fb4845f35e43c182af0edd0846117806d00d2178410981c104211d162a887448eaf20242a887568eef08cc10847438ff61534404473f820201a403587399aaa3562117c07d003e03ec6af879900fe1e3c11787430e720b1403e801f01f6357c3bb8b3b01e61fac034873f1aaa056c3e98d7f9fb204ac7cd4d559aaa3f040958f808e7f01a4035903b1f723dec3e9812d02b6409239cc7990e861ddc2d1823d01be01fc03e806905761e9c156866304d2355414f866b0cc908be03e801f01f61e3c59d879900fe01a40358d7b05761cfc39c876f022a1e0c1578fb91ef604b411790248e7f1cfc6bcc2ad1af11cfe06f873f022a01a40358fb91ef604b4812913301223baa39fc5a3047a1cfc39d83eb055a09a4332866b0dbe43fc2a187449afb455437f4d599ab240926bdc07d003e0a3c0794d7985661ed26b4c3e3077d1e3e00f807d0f1d3586242845e9abf01bc03587f387f611c23f5c2b30fe51f4e3e9844d0fd5198e2d1823d055a198a6accfb9025a3dea6aac12702523d923c9c12b1f091e263c485530f251afe076817987e610e20bbc17702f21642346c6b10d7e12ba1c8c2ef06821a341c844f582d213d26a8c095013e3ada6a6c4a709563d326a3c5a50bd1351609d808e85370a6c36f4d418a4e305269fc55519b534ee2928521182134e666c855513f91be637c86e49a6b016421d407b93864412006c07b0019195e80990150a023ff2300c6010cad1a9601e86a49a6301b4110808e8c57086c1614117822e18ac0714d2b80a600aa693c4d71a4716dc2c84d2189fe0cea68ec13d016e03ea68cd1510cf9345e1f4843f081d344e31f87029a1f11ec1e64d0b87f611b206ec0b10239035e06e801301ad341e180840c9a0b0f34680c58b229533f61fa918499f30fd41e643358a6a11ca195c32b002e0cd267bc04d07620bd41964cf18b1a107a659c485095d32be23b83f5083532061f481a708192f6e1fa839e85430abc1504b75832a09725b4c323073d10f62dc843c96b30c745a9c3f308312d462438447095d2d1618e841c96770fcc20d4b238646107a336c66d162b45440904af58886460a573c1a7090e2b7635f84ac95b716e4076843695a30c748a54a3389aa00aa1c1c065070527ee11082c093d71afc36081a70d42103c2b485c293cb1354269802a939316542f149c3843e0b3a4e0c0c3026126fe6fc862e927b08ec151492b87d6118a47dc069011d23e62f083ba91e711e42384875809a01e2406c13b15b1201e21691cd2272039a3cac79521460d8484e479586960d5484f4791892a0fec2354467827a02dc08e411f88ce047a263c4c70bb2130a3c7c10101e5038613180e08ef702c409a811c8eab44840b242db826e0b6c0b146fb89b6164237bc08902b91bd610d823482cf098c8ce81668de7098c8cf46eb87e60f32371c4b902c51b8608080d28db704dc36d46dd828a03ca36dc2e31d391b6610e823485af0b5c15d412580b2049236bc08d07b91b5623f85e28da70a6408b46cf8436051c56c46c5828e1b12320c16b03b619040c046cd87e64612365c0af01f51b1611491308d8708ec14e46bd88fe106a35dc14b02211ae6014832e8d6b038c30e86188d5b10b407346a58816031a34ec0e30c56046234ac10b02b91a2e2cc8593052d1a1e25c81608d0b02d48c2404b8096082c8d444f189e20cc2341c2f905ee1642340c13902b9190632086508cef44841f141a1834219d68df833a8ce7147c89f4671805e4472333c3672275073e2c981ce8cc31bac37046558dd61b2a327c6eb0ccd18c637b863089f31b8c27c46418dc6190227ac6f309e9192e34186808c931a0c33846478d06198231bc6830c6d18fe36286c28c6b1b1435a462d8d8a1a92314c6c50c69181636d86cc8c071b6c34a45718df615c2300c6770db117fe33b86ce8bf719dc35e45f98d761b5a2fbc6d50d7117d636a86ac89ef1bd427b45e58dea1a1a2e6c6f50c7d15c636e8570801b181400645758bfe003227cc5fb001913de2fb800c89eb17d4006439780de0e5a279c59509e909762cc825c873301bc1cc439d80de0e720d7c05b035d079e03681e688e7164c2e6441b8b2e106a236c5cf08d911be2e7846e88e3173c238446b8b9e11aa079c05901e503e602c80f881f7016407d406780ae019a03cc06900f103de02c80f681eb016407a44218b2a13e220fc59509ed10762cb84208833165c20e43cd8b2e10621cfc597083d047e035811e823b01ac08e412380d6048a1cdc5cf08e501de1c28076871700bc69042ff805e3462179c02f1a2d0bc60178d0a859700bc67e42b5805e33da136c02f19f1)))) (q (q (q (ReplayFast.packedGroup 6 0x16402b8dae85bb1b046ea84b9076a380c16e81c10eb238e26d7cee31e2a3c0475f8ef31e3238fc79542dd9b4e1b046ea83b5068638bc70182dd02de447c12c84b9010a020c00c800f1b5e037471c823503f6034c042808300ae09fc15d8e431c763c040498ebe9c87016c02c80571dba3c4477d8ebd1dde3c5c7938e3f825246ba71dc05706a63c140498ec09c73015c71c4daf9c06016c02b8dae85bb12e43ac82dc82df021c041805902dd38d612d8019001e0a3c06942dd80ae38d488f82dd1c733c8c78e83531e41380e1a18e2f076a1b046ea84b900ae380c3ac8e35223e0b7477b80931d7138d602b807705e11d6602b8d508e9f1d3c14a827f0eb21d44718c5a32362456a701cda7068638bc3608dd5075638c488f8259010603740438e35082a0c8c47984a11bbf380c6ef853a9c6b006400780da9c63021404182c1008938be00e800f0b2e16541984dd59a6a37543f242ff803a003c1d984170659036600c800f0b32165c06c4077810e015c00e8d5d00ee0bfa0f8c1f102411b0636087f49c5b020c085815e9c531b9c713d17122b536b66d6836706d243a26d6d0e106d643926d3cda700ae3b2c6d68e1d9fc20d9c7f14df5834e104a6d6c0571b4e3b2c7f280590686021c6f684b91fc604441b08fdd1bea1c8c220871f195e378c1038fbb1b5a3f0a6fac05700b212e40888fc3003a003c0f6848f065a378c1da8fbb1b5b38747b44da79bea0d5c1aa8fef1bea0d0c6d68da71c4b0d541a88fea9b5b0d0c6fa834b06aa0d447128fed1fd6021c041805900ae12e47ef81111b5a389c65784a09c4f0074007852d066138967f681ed091e3fac02b8059003a003c25c8fdf1f8a044419683b51bc63dbc7de8e1d82521c1a6fac6c100ae3b446fa8e251c3a0d0c6d38e169c3b016402b8e1d0221389602b8e25069a0d1c7668ec90e4e015c1a1801d001e07b470e832d1d8a0ed40498eb09c4b015c7674df59bea015c02c8ec31c3e3b3a711c5710dc9387e21487229c3b12e470bcecf069a3b326fac0571da2016476186c10d763b14767834d08523b3425c87de8d77015c02c86ba8d830d0c043805709460f546fa86c107c63b32360c4a307aa1c4c70b84510d821cbc1478e0e9c2f0f546fa8e169c370d2479b4e178686021c02b83e31e951b06228844b088a1cbc3ec87e7019e37443b485b90efe12c4360915a9c2713442794e118b1615fc21c4e0f8e92053c3d84dfd839a429a6facdfd06aa37d41ea8343010e0f8c706c1cd1c0f026c8534dfd8e2637f422888109bfb0f541a18dfc9c0716d46e84dfd810e380a6fac3d50686021c6fa8dfd06d6380e1f190e09bff0a2406d4dfd8686021c1f190e49beb0d541ab83d50686021c1f190f28a3745c412b45178a3615fc28b4df188fe2cea6f6c3431b4d13c600e800f09e12da61f9847f16d137a62ce85e69bcb0abc8bb438d85de0e326f1c0830032461a16ac08501060b541614ddda2e2094238bc7170b8937266e48eb702563ba26e4c12d024e3ad238ec65d02411c4e6ee87130e3a372402b8f5106a2439a38ec71307a2378c14a871c9bbb1c4c1e882951bc637742d88dd89bc7015c29c83809bbf16c46e847b98f7210fc22587b68f731ee422087de8e2737243894ddd8e4e376438e8dd108961c7a6e2c0870106016424f8dc509393766393871d088a1c8a6e8c05902f11c4e148805b1ba2422c02c901d010a020c14a82810e26098c16190c09ba3374402c8dd920360a546ea805920220d5438e8727087e1c7c04380570a720dfc18b83e09bb30a446e88429052a0a04041805b210e02143898263058642d26eac05900ae3d4477284291e85374602c843b1b9b0a543914dc9810e020c02c849f093a16c46e2c3fb0871370600c800f01a936f66de908d210e13fc8474dbd9b7a43b428090ee9b7b140c28290fa9b730ac48b28db7859a36d632587049b6745c41294daf845a074a360d1510d8136b6394871d066e1c8a6d5c05b09a214626d4c5350661369e04383e29b4b162c2c7817a8d370bac1a383388d3305a40cf40418082019a344c6890d3117e61c7855d0bf21a6a6d1c0ad01cd03f607e80f49b4301441c0832e8f23115c08a91911de10e4e23c83930f211a7605681270d39367e194804f083d36762a78ac29b37130469a91109b3331142ab89f89b2b153c6204c238a9e308a6c8c54f116d362e6c5866e9b1f214441480c31185363602c805702b60442387c7070e3e030c3874d8b8c6a117a6c3c3f31b0b16e42c84d838be244f23ccc5690ad61e626bdc1391a6135a62ce85be8e8b13443a24321848a032c12e430f861e0c8401541dd802607726afc2b1059d1dde034806d032a084a3b7c31d06fd1d16295914a8e57020403780691ad11c961ed84c88e4314c41bf47178dce45c4090470d829604ba0f1c1e30eee0a3c386471184a607c632386f10b85078e0f181f0858b16d421c41f1851e1c5a0f6c47b1675078e142828f058a084403e801f0022034c39582e305b20b7c0af87450e4207b40f887110b2e11ec0f141ed803e00440698069022a0a643928f6503da3f4a390c2d905c61c5400f801101a601a4036806b0ede04546af87251ec207d439047258e221cfc39247218e423f3c7e3826303663f2a3b7cf791fe640c4819826303ea40b40d9902a8e570a3c384801f051e) (ReplayFast.packedGroup 6 0xd3c70d41b1891617ec313407782d20672017c077005e120469a8343003a006400781b108fa11ec19681f9050e036c14480d484b316842e141f98032003c0fc80db01aa0a3438587cf089e1f9a0fcc05703f23b2c1b08fdc83f30d541a38ec8836306c403b802f090234d41a1808700b2015c1ee83b308fe07e41438dd904b20444149912c850f015c7678fe306963f7a0fcc077068606c404383dd08fe0ecc1e8802f090234d402c80570032003c7168dc101b60a34143825903f20b242168ee306964032164c7df0f9e1d043f387a513d6053c259425986861ee438587ce83f3015c3ae8f40836301dc01784811a6a006400781b103f238b412c82ff05924384830835d0952433439384171bfd0b261a180590f720d841b390cb201e105c21387ce84b312040fc8e2d1a6a0d0c02b82590f720d541a68425068e1f3c20b8f3684b3066425a83511c1907e600c800f098e11ec0fc4077805e015c03b82c9036212dc12c8f2101463d2a12cc4c3090234d41a18057069a109425f8dd90fbe042c12c44bf9a6a12fa261c057090234d402c8f3f1e823b7425284270fbe12fe261810b0e4512de2408d3500b212dc25f8367201e109c391829502161f9c26384510fbd12fe24084bf1c5a1d7225fc0830982130c2f88694896f0d541a88e06859301dc02c82c9096e0d5425f809b200512fe01784b7085a120425f44b780ee0b2402c84b70136400225bc02f00ee120469a874f096e428a3a7c09b059337b4017848100b2015c1648f411dc610b425fcd350fc90b26017874f00ee0b2216ec35306be3cca164c48105ba34d402c80570eb20bcc68a8f1d1dba109c2f180850106015c2f884bf0f4a3bec1648daf0e451d662408d35084a1f923a8c58b083d0b762ed82dd09891d3e01784811a6a016402b8ecb0ea23b0a16ac08707c617c42f182df098901de02b807705aa3b2c7678353039a3b4a16ac07705aa0d5c1aa81cd1fdd0b567f1836b039a3f9a0d8c1b11c4a38720d8c0571c2e3b2a03bc02f00ee06c416a4259894e3bfa0d8c5db09020d0c04382dd036101de03b82d48333015c08f867304b20d347a74077805e01dc1a18087039a0f8c2f784bf03321d3c1ab83550f5d1d3e01784811a6a016402b874f1dc61d4621687e48e9f00bc02c8057084a0d4c3f387e91dce1ba470f86e7051209fc8b8876322b61dd20ccc4811a6a016402b81991e823b7425bc4270fc906663a8836b0eb9036606c90cd06d6434206cc36106c643a203bc4810686021c03b80d91c5e042c0cc84c507c612da360c34b06ae0d5486d44b7896e0d441a5835521a912de738835d1ccd01de03b85e2823f0d5408f44b5890234d402c80571e023d2c77184a9085a1f7a17fc4811a6a016402b8efb1e82353476e84270fbd0b561168057039a0b5433382ff0eb23cfa17fc35306aa3d3a16ac259023e1d6212cc0570ce63d4a08fc35106ae43ca017c3431b4e1b0408f825906a20d2c1aa82d505fe0d0c1a8834b06aa0b543a78357096e00bc2f182dd039a1eba16ac2d521b212d486a4dd5813241623d7c09920d90bfe360811f04b20bfc6d3811f04b20d5416e87af0132412a3d7c09b023d0bfe1a1834b06aa1d3c25b82fe8e9f38bc73442ff805e178a12ccda70d82047c25b802f068609643a7836106ce432c73882fe8e9f00bc1a190e11cea0d7486682ff85aa1d3a12ccda70d82047c17f84b904b21d7604c906084b3047c1b586c11b4e0bfc25c82590ea3026483246bf8b721afa12cc11f06c21b046d382ff0972096404c905684b30d0c04383df0d82369c08f82ff096a12dc0178e2f04b2178a385c44908821f6212cc3431b4e096400c800f01b6034c1918ddf052a1f94224881085ff12dc017834321ce39dc1b08367219e438c17f870b098912de04d87510eb212dc87390a506d6073487647599b5a0734850836721451d461a8835706aa05bc25b8dfd21e505be87b81cd2151047e3608da70686015c6ea816f023e19cc3a88f411e7e3d141ac8f330eba17c42f784bb039a3bec78e87591c060b243d74e0380ae02140418daf9e4e09fc161475d80ae0b5468a874e8ea3015c6ea816f06861d4468f8f4b068a3ce416a874f00ae12ec0508f008ea3015c3398dd502de0d0c1a683471e9e3cdc3a884bb039a3bfc04f8f1e8eb31c64398872f05921d4e37c86e88ea30b5402b8d1b0e9f1324385c5e305bb042c00c800f04b2034a16ac01d001e105c12dc47d0659047e1a18087023e0f7a0ffcf45068e3cea08fc6c11baa12e402b82dd023e3d047808f3906923d4c0e6809f1e41047e6d386c11baa0b740cc811f096e12d40b7805703fe3ccc1af85e300ae016c7888f0902d2096412d80571e8a073478e8019001e034c8d48ebd03ea1d3a12dc25900b6015c78880591dba02140418019001e360c06e80d31dde09fc0b382bb1e4d07fe25a80850106016c02c80570032003c1a383531e1e3b6c7838f3b02d2073478d911f04b207fc6c180dd01a63bb413f816705763c920ffc057001e07fc0fa91a91d7507fe02b870b051e09fc16a875d0ea61d441588f248333015c68f8d15068e344208fc0570392047c6928d1f06a6345208fc4b902de447c71a81c904b6021404180570032003c00d80db01a6343c13f858b023e452c0cc81ff04160aec7218759068e0d4c79d475980b6)) (q (ReplayFast.packedGroup 6 0x1ca62a68a868e4f35643fd46c1878e0f82218c5a10861130e1e884c283f30d5c0fc40d98d820362385c5971b0d1ad62908d40822f02b408b42e582820b92070c1ed01c103f609b80fc8d2b026c6a846878562459233bc13b0d0d04fe2e78123004e46440458bb9027e0112339c2a70eed199e1e78223011d189e175833c8c2f051c24e460d82da068a304c5fb19aa154c62245fb8a9e153461c443188860fa421845ab9afe40ea2b0c821103e113c41842bb85761e4c814455f88f6106a278c5ab0b42169c67244c386a20b7a25fc11f0ce512f608f8f4f0cce3d4a25dca4317de030c4b1411f823e36b225bcc131a76303a072d19901c9035602180af01fe035225ac3f508d9122e0a080dc85e7136401542e18abe02342b042d58b9a191215ac15f1b060572146c28d0faa111c3e7428d889a110c3ef425b87c20dea103c4cd0a42012e71185c0805f14140cf401d80b20074025802f04b60d541a1835120320d2c806820701223dda12dc05900ae0ad405f8343010633d4771834d068e3b8476d82f3040e3b7c7598ded04b60b8469a82d51dca109414687e70bde131414a815c851b016402b8ee301060064227828d0fba116c8c38ed485c3016402b80bf097204441708ed688d311fc1cf440d87d610321a0c60d0bcd0cb630485c485cb11a48c34199810a0a3c11a416f8b2a360a00ec04b003a0d441aa8199003a012c0b7834b06aa3754025802f003a05bc1a18355040e0b940488f8485cb130c02b80bf00b2044438382bb825a049c7be416f8576012c00e84b91a6a0b94391842d02dd0b9601780bf0576363425c8d350296012c00e835506ae05bc21682e50f4a1714378864b01360b4a0b7c04b06ae0d5404d816e85cb10b424542bb809600741aa83511bda0666706819881c3016421d8087010612da00ec04b005e02fc02b82bb069a0d1c21482e51e6e0d0400e87df08a212d200ec343010e020c02c801d001e10ec070832d096f32bc24e44b58686122c6ec434180960aec1a3834d00ae0b9479b8199005e10a405f8343068212d46e6801d001e07b46d444b580ae020c02c87e70876123c3a487ef0f221e6a1a0c34300960aec1a3834d00ae0b9479b805b1e2606640178353085202fc04180590032113c1468341087607b424084f10fb63c2c3a9918702d2059c77843418106015c3ee87410f221e32172c02f0576012c1a98429017e016c02c82e502960d0425a84bd0972363469a87a5052a1f9c22787cf083616042c784b7059e0aac139877505621fa225bc67d0d421ba43f444b58686021c1ee80e10fbe1144245c2950fcd038602c843b1be2120438980e10896113c3fb434180b21c8c21d84810972122a172c429068e029c05f834300b2015c088872308761204245848f06823be407186270d260b921a0c2071bc60d02245c7270e261144397434180ae372438342e5868e0d0c043808500b6015c78782e50e5214142b28f3c85cb021c02b84fb06820f7c17780931e6a0ebc75d42bb80ae00bc05f80590576044439642e1825a1c1a15dc04b00ae0aec0cc8f4b00ae028c0e68f208577012c0178343010e0f8c053808300ae006400784a3097234d47a8842d00e6189c2fd87410916115c8c38ef30256116c75f8f47075e01e2149c5810b1e09ca103c087040d01ce21680e2809701cc025802f05760b8414990a306ce428417280911f2d0bfe0fb818085e7007400783ab093632bc19642e5801e0ed403c42e180e6012c01782bb01361e5215dc2bb039a0b9216fc2df06ba0d8c87242dfa1960da486842bb839a0b8c16f805705e60d0c042808300b601646d684b502ba0b840fd827f05760bfc1b590892026425c37990b6896b021c33b42ff81223e8216fc2df039a36b41da80d885cb0d0c7178e7b06c6399a16fc00f00f101ce02580730526412416f836b20c10b7e0e690648527026c02540738132012e02b802f00963d0402b83430106007400782ff080e112c205844f1e660cb416f807308fa05840af82930fed0b7e02b8059017e020c00c8111096a1c8c3938eef0876123c8c3407380ae345417980730bc60b9489684bb0bde031669a87e680e7015c041801905be12fc02b80591dba029c071861f0c36185c00e800f065a0e840398ebd076a46a479f820901463c72039c0a7006e04ac03980c503d2093415442ff80ae02fc0418019051a0bfc8c38eee85ff015c05f828d05fe3af40078079096e1a543ee81150f191a566f887d1022a1e2a25bc7411be21cf225ac05700b202fc77d8111024e1c1a17fc05700b23b740538de31dde1ad4385428d80b232bc3e7843b0902123c38980e18faa11443ec404b805e015c02c8edd017e0d0c0418019051a0bfc79f8f410cce109c224844106b23d0c799825b096e132425a86951e4e12fc02b80591dba029c02d8f1101c2187c30d91d3001e1c2c75e804b2352080c78481e91e2e05a4675470b806e04ac063469585be021404182c08987020c00c811c897f047477744b584b6015c25a44b780b2015c2e584bb02221cba12dc01d001e11ec12d44b59a2a0bcc2f142ff805e015c02c828d05fe3bec05f8343010e0f7c23e8f410222110438f841d076a024c75e42ff80ae016476e84b91e86109c7a042c98b160e7a146c05700b23b747a08427088a112438987f6850f11fc1f9839e83f3) (ReplayFast.packedGroup 6 0x2dfe5bf8443089e2e027e1c48f1a153f0624784c49f7f0c541fb839e9f77155c2a88b309f6f15ac2f54f8f8aae15445cb47278e4e42447c781f520e13eae0378faa9f6b0abc14f4fb3878e127a7d6c5810a3136161fd8d8482ab0554237413d827a03d27d5c2f500553ea605380e29abb08840f3465d9aba0112128c65d04a1116633586df08b20a7a64bc4f1192d3e9e83680991ea53e5e5bd82ad16093e5615782ce9f1b0d247a04f438b6e3e1c2c84c859e863212769c2af15213b467698ed0897f16e425f4243848609140154f87848e092401548a1913611344504eeb8b3a3baa1a0c59d0681321658c82b315710f4e1e984b2978f121c6424b8986420974121802a970b16e41ff82490b212a5e15782b1152d28ee51d8b891756112c5e34a3b9476113c2268b84963f113c58f4f81855e0a727bfc2ad11013d3658582b315553d0e15882af154510f6078843c9e7b2ef42428bc6816702cc05a859082c7022c0b14d559aaa1ba264cc59f1931303e6078de8915722ac4634b9f889e22f25bfcb7f08922e7a468c24f082122ae455844111a11b7621c86dd08653cd62ce8f238b42327a78fc52115093c762c083cc992f169464b4f1b8a46338278bc4810d0d3c4e15882cc9e2336d42f44f0f888e2332628c44718a1135e2da859105e7135c1794da989b236a2513ca290d9a289a6bfc59d1afd3c2e2db81ab1e13135c28c4f0780ca0dfa77bc6af22cd3a262d18e889197110c4654eaf9d5e19624fcc9f90aa215344f94ef18d0e457c7394d199a32094a777c3d7011d3bb629c81ce9dd744342e143dd81160f72773c533039d3b9605d80f69dc3058c76fc08b07c13b761fe85909d5f1abc22f4ae788962b9c8a4439987960e626d4c1a50a3135868a685c29a4716542688d22991f0fac6b049d593aa3aba627c19108412e8e226844f114129ee639855113c1290611c85a304cd089611284349477313c5d1474f8e9e291c53d844b14bd1d3e520874f08a228ea520ca41089e295a627c45116fd302e47388ab0896231a21fcc0b087e36a476e4c0b989e323c6054c4f989e319c2248bec991f110c2278bf89817302c2208c8e9dbb31542228bf29db716742d1859f15f12f2626a8185083d2b765e4848315b93b5e28c85130352158a76ac84f088e212a769c44708a22272768c8a10892232a252c4a5217e12ac82944a5894e129482744a9a0a242f425490c09d9b168c2d08aac9c5f38bc1e04ecb99d215444ff4d999b32153c2a889d8996332c42a889ec9d93339c2a889fc9d8b15444de452d8b6e06ac268852d0a293b0e2c084729b6f36dc2f44ec1891237a24eac5510a9e275275ec0bf0e213aee2a889f09d7316f44d68eb59cca339a67cc47719f10e7617a839c9b930fcc6e449f999aa15544fc4eb3829e12ba757cc310aae27ba5fdc44708a22fea63ec48518f93aae2db84d90b213aa62448485191d3a961e984ac9b1b053c6c6436586ca0d7c1a990ca9d3b12246444e998892322274bc47707ea0f3465782f51d2701441974e8d89aa06142794c438b3a167c6214ac18a9e2b02745c55b0b4a179a744c2390dbe45ba743c14f1ca53a162b985770a251e3e3c784129d03121c2f34d59866e149422485c30dda181428345ad847216b42b84a77889a29da519c4cf0ab63562193c42109e60c9c5194e7d8b6e3952433c86722091c36314870c9ca3167c7284e7384720942737c443089a3222735ccc11ccb1134730c0c31bb13976116820c9cb311346ec4e55835614626ecc7991bb1394e1588dd69977394c65d85531861394e2a7854d185d394629085c094ff29342a78a7e9c9f45b42084d478ab6351a726c18d04193926221898690cf08e44334e4588fe0eac1e283cd07ee0fd45dc4e43878a0f8a71fc12104a608e454d4e3b829e237a6a6c2a51a9938e62938a449c6b149c4b24e2f97720f141e14e2d81160b0a714c5690bd520b60a7882c82b301bc1e6841b05ea056263ec48718f91dee3bd84c4991711442248c8a99eb33d46734e25855a01ea3dfc01d0f7d388e158807a9c3f3074671852319b52b763588adc9c3b153466d4e1b82960b3a70bd1a30b853836076843a9c0f16a415885e89c0716d4219404b899e167c0254dffa2ba1b0a6fec12122e61ba2607cc0f0dfd37b61ff802a9bc7162c2bf84329bbf0c643a24dd98b861d763739171034e1d726ebc65d22b5375629a87ee9b9b18b46e647dd84661f726e6c44b081d37262d884329b83156c60a4daf8ab631ba6d6c0c3106536a6223845117d512fe1ff8590897b12fc25e4da7818620726c6c2d3043e170257ac3e915e9361e15785e89aff1be42e14d59866e141a5a4c2af16912d961578b649aa30c148a44d4d8466085257ac0c315e9350618c841e9a7714b42794cf58a9a336257ac5a115e9339671491049827065c20f4c0f8d421ba25ffc9b1018631da521c135011d258e8a8915a8ff7030c41347f7831a107a3f7c18d08411f7e0c684f28fbb063410a47db829e04ba3eac5310a2d1f4603281108f9f1e444d647b98a6e10823d7c79317ad1e6e2a68c90887f112c226843f17fd1e5622388bc8f2715345e547918a9a268a3c6c54d19791d663ac84a50956375a3c5c54d18d51dde542855b15151d768b6840e8eb3374c2548e9a8e9f112c2268a468e7b113442b472f9502))) (q (q (ReplayFast.packedGroup 6 0x2c4c5eac52718d52d262ca85970b32113c25d85991c72030c4b24b138b2e2fc20d4c8150a3e06a41088a7d079d2b6e2c9859718ed2ace2488d9a94fb16544cfc8eb0a4223ba43dc44d11c90f3e2c988f4842321ec2bb85730af2144c28c8439086606ac1138145079e084404741a98a3e15dc2b98ab3133e06a428c499f8b262c4c67085950b322b6c5a48a7d0186267a5a4cadb0b323c7c06189a89627208c2908adb162616544d14b138b2a16640618a8095672054559882295b716542cb8c6b0a4231ba559c51f00ca21ec2b985970af210e4219838101da03ac1089111051e2acc4cd844d13012ace24080df0b322acc22680c314f12ace2cb859915962ea452e8c7904720ac438948bd8ae615e421983c7070121ee2b985792059208e2c989b10b26165c2cc8c7701862a2240ac8150b322994061898a902b165c62948058b2e16644258823018622f23fec5b704e5119615690ff059a075472e42fb85f611945dc448b891611aa35cc0150d711fd605f8b3a8fd311fc19183cc897f12fc01547e783a6019414b47e38136027c0518efe8fc303b421c47d98b2e173c8124689890a37a21c7c82104fe248a184c2ed071e1a2418447cd8532152443d465d8cba0bd402247c187e62cec1e680510dc11efe1f98ada8f6f07b423d87b380a20f32217d14707d210ba3d8c2b3047a0a720d0c50303411ea65ea8b1305662aca3d2c47f08391e8e6da8d5e8f432ecc5a48c9e825704ac6cb812d1a6504ae09581271a6d04a67b78fbd02523f123cfc02501a51e0605680e28eff02cc069477588ae461a136c13f04d91b8605786e08ee7022c1ef40fb817603ea3b5c0130ed51dc611e829e8edb050408e476b804e0cba125c029004e092c34144a987560f7a252c4a5095104f605b813c8bff010c8a145298a021a6432685ff0a511da644b88e9029e20ca3b1c4d11a7503862a180e08ea7040407bc0af01ed182e8a3860b04b11d2605f855e85fb162c236847105fa0e623a0c58f0b0610da39bc47f07851c0630287008e6b0ffc21c4723a26a10ca38fc5ef08e51c662218c8122d51c4e2d48d7d22c915d6176803f0ae91c1e2138fa88d770bbc19c42e5816e0b92183c2eb068e102c1834397878a0ebc03c8017072d15963db867a896b11dc25a425b82421e0c68b40e189c21902043ce270df9021604290310b621c4c3fa805900ae44b404381110e45021e0428019001e0a540694085810a40c43fa808701061594223844d08a203843d287a30f3e34d4366849d0f4233e418e85530f5103863fa80850aca111c12d9031225a1fd4042856508a2113404380830032003c2dc8d35093a1aec06980e10e3d1aee69a848100b2015c00c800f0222036c67c87070d761dc4366831d0ee51c1e3e086cd0f991aee02d805705621a1c6dc87530e0a08b428f864b03a61cd40be8ef08acb40c43fa8e0f0ac9179e8af81208acb1da48188707010a1d2489685650fce1fd4043808300b21ff424f8ff90852418a2b2c5b90efe205472987bf01861f62062cdb51f29021604290310d76031404384230106127c38988150fea1c1c02d805921ce422c80e85e70e0618fc7598748810b40c435d8707018a1c4c04380850106016c3f385b90b6a1dfc402881505860ac4859907d0a0a159486240c5a0621aec38387f5010a020c02d84810e3203142d985af0b620b0c3c087e30fd20ac4859907d0b92140c86147198d761fd421187fd052a1fd421187228e0f1fd43d887130b621c1a35dd0310d761c6424087f51a6a1c1e3d284870f651aee3b187f5029e1c1c3fa87190e6e166c3b1814f0e8208e438880bf0d751d3602c805702211d063fa84810e82121c3a647418e82016421d87748e8316e43a047638b361fd42e186f10c960b4c3b0c6ef0c7e1d7e05184b28e6f1c6439b876a8e6b458439a473789021fd402c848708761d8a38cc71904fe166c2e186e522121d8439b876b0d0e1d7a39bc7610fea166c2e186ef0c7e3acc38c903100b2015c8968737022208e475e47618e3240c42cd805900ae1d843b68239225a45e438847c38b7a0a5a38cc7f52062166c38c85c30dde18fc75987068ceb05a433a47b78cd61ffa146c0c322b5096e00e87b70b02021c02b828d230a1f0c12d801d0f6e0c743f047ff84760a7a3f0c5530fc11f3618e87cd0aa61ffa2f3c59b0bd6179c13185050efe16dc40247318696435a391c731090e1c8a3fec815090e1f9a3c0c775090e1e023e4c66b05391efe2d8808701061efc3668d350f92127467c831d0aa61ff23bcc47f07991dce3b985530ef140ce06d8110a0630a3c396502d80b210e2815c23b0ae1409623b85e299033204373502382ee079a15bc169056e01da3eec2a50fb93c2e2988f0a9f8711d47e140fd815e03f233ac5050cea00ba80dc47b099140660c68e12a02b010c0335013a2963a34187501181860482807c2a70bc540068a981209387270c2e04d199a323e527f9cce70a9e312237cc6f91ad13fb6034806f07813f9e035806f08e13e3606c8f391f1a3d4a7f2c0ef1c213f860778438897f3e1c25f4fdd8646452a7e7c4d11cf93f36269831522953f2e0db8272992f167464b45118a2216427e3c48109893e5e157885a9dbb0fd41fc91869d5313540c384f2978f3aa45e38ca699333e5c5f04b818b723b72278c4f11931) (ReplayFast.packedGroup 6 0x3dcc13e805703463d9c1af86011eda0f247b482eb00163d846bd82231eca04947ab82630341002e7af81d11ee63da428180e30c023db40d18f6706be09f402b800b011208a47b2810f09f617f47ab864d0d26189c211842501f204f47b8825f1eb21b8c163814289f7098c47e864d0d2610a4313400b9ebe05b41e491c5101a049409c81351eae3dc47b28f59084e098c8db800a81c7038c0d1c10f04ca18047b640e383a23dcc7af8f751ece3dbc1af81c71eba13ec294400b834646646d140098012002c0719199033d001e3478691226e35dc0718007033d276e3418d2a828b051407a49c388523dba300c0a303963d8a1c8c4ff0a920e442aec4251edd0f2e0ed86010ab90bee1e582fa805f00bc7b4466d8cda1ffa4b3c9671e720d4486a4967868a0d2c7a548a1981622845d18451118125864108827089a20c24afcb6517991ea63d48b6f055a2be24aecaf3179e0ab45b348f391e62ac41598b1091e70ac41578a9a912f1ea415882af153921ae3e38f7f112d1f1e3e3886a90bb321464c4815889a28bc22680c3129d204e5d58959018628da404c55313b51e8e3d188c8900b3ab473d85051c29200e02880da8fc71f8c28085031cfd1f8e70c84ff1c151f1e7cb885c8f4736b442c4155893a0554047479785623b4a3b6cacf16860ab45d64733969a2b5c1568bb48e370d441a28f3a8e2b0d6c8704709829e45f213ec7430eae147c13e818d08420c6435d427d8f7a09f428f85252032200a364c18f0ec51aee3e3854f10110aee1f48443081d075e882915721fd01c60eb806f00d201b403580711f223de41c481150f2d04a615d81288d3711fc1918fec8d330c74375461188f62d122fac7a30d0d0efe0378069077d05562e7808100fa01bc03581548bcb01a403685db042509f613e828b102509f6409829504f9159611d8d1885bf147c1ab82de84fb09f403e815d0ac909f613e81e28acb004400f80d300fe01f4034806b0e121ccc14082910e2a0b0c38d82b10e7113ee7ae84e71ecd13ae2ec81ce859311fc19182c9164512ae013840111e61db423543878652304a19ec07904250ce626a818716450cce1578f111f290c1e15785651f290ba628e853a85cb15dc2b98e5484233c7c54042078d9237742b684ea83cb027404d8e3c836b321c28a412b8b4646c4739403d9c8e02546ad4031806204ac01e41a98ae615e424b80f1086d04ae0d48031100a04ac2cb80c3118904ae2cb85990b2a363c2c988211062158440b840b081204ac41584cd0b3e170410386e7049e1b24275412b8a620842055c5dd0bae2acc047403d8b322152018c1a9006207440e5810f1c8e027c6ed40379cda0d1c73d4031815600dc01e80310b2a164c095805f0c1e18448d686430bca06d429d81bd039213ec0f28e0b0d3237ba0f2c627067a3824005819e836b06a42ca85971cda39ec20583070aa62fba095c9c301b100f60188301025606d4082912b007a079430783550c3a36243838e76836b165c2ca832b076a06d41aa8dc70126352a0dac5970b2a0cac1da83ab00be183c8d685f501262fca095c5970b2a0cac0da836703ca04ac67b86ba8257177409583be83cb15cc2cb85990af2041421c8beb147a030c4af412b817e17742b985d70b26165c2cc8579022213243a7843f12ce0794219844d05ca04ac4ae41b580620c0401e860f035239c474a8355036907965f680c312c100f62ca859700be0d9c1aa80911ce2399c01e8d4a836b46b42ca85930a7613ec19f4037815606d401b8cff0b2a164c0d48d250a7613ec0de8d0302d2067c32686931a2234544e18626806f06d467f80ab0b2a164c0d48d250a7613ec0de81cd1a0634240b4819f0c9a1a4c04a8cef009a00dc68a41b58352072469240378b2a165c01b8347069a344468d803d876a0caa01bc5950b2e189c19e8d1105d20cc2018c1a90b2a164c2cb8003006200dc01e803b1a4a34446778cff0a760cac0da84fb076a34546818d1b069a079419f40ab80ca02ac64081c9066600c401d8cfe8667019440a80ab1902073434d837b0b2a165c02683430fc60ccc68b8d33095639c468d8339070e017a699c065102a02ac64081cd0d360dec1a187e30bba175c26485951975347663287591a3a373a34dc34306e234cc01e869a9a67344404c8dc28d371a6c68a80991b8d1a6e34d805f19f6027c684469b8c1e46b434d47e387621aec3f18d088d7700c402f860f235a34cc35d809d1ce134ce04e8e829a2f01342ca85971b8e33ec018805f0c1e46b435d83391a2e372a68ec4a709563a4268bc3b106653206032897f86fe0e04096c3b510e902ae1a181a900ca2054096803100be183c8d680ab12fd2fce6e386bb1b9525fe04883430beb353c35d8d4a825b177c6928cfb19de07240e6812d19fe085468481f5120102ae05584558122352a055c815017e019413f81110ae615e40558d1d05ca10ca055c81502560d0c0d480ab081602446ad8d4906e202746a940ab8062017c30985f50c22186c30791ad035216542cb859908aa0e3c487897f018e168c2e0800901561b9419e84cd0b590ce61748338902b20542b98579020a10e25a4c5dd0bae2c4e0ab84930989259e2c985970b322fcc52380c312cd270e4e18e6706aa074468849c3868e0d840e88d149047168c4e141a98352208c2ca85971692)) (q (ReplayFast.packedGroup 6 0x53c090865f0c5218fc1d48132919738d44d1411d823a11c245cc4871d4922ce15991648f371e6c64d48af8b46167456b48ab978e32e2452c0c9019a00aa112c47b044914262d285088e37169c74044ab869e1c6a172c53105c90e561ca84aa8dc704ec37145ff8b163eb202ec2a700b903fe07f85fe913b16d478444f18b7a13c23dbc3f30f6d15f62be85850a320b8244dc47b083922462d08d5890d7173c6c244f18b3a13c22fec5fd11551c9623e8724905b091c755480797ee301c2438c02836306c47d447ef81a6035c0288cf88fab043480a42f5809a0bd41d8832e89530f1425441498292259c1aa834d068e3cda0a4c1490faa0d841ac8f3e8fab432c1b38f328293052486647c988f617bc26047c788fa0f6c18c83ba8f2b20b444846cb829e17d207dc0fb0d96106a14cc53705311c6618683cc8d9f0c6435ac5370fdd1ab629b83d88d270634348cb230b161fa2347c59522251a3623d84c08c9b0ab43b8812700f508963df81ed07e60892321c21f1f2905260a490e08c4f0a941198e4c8c4b030c0974615996e04544d94613997204544da460f99c2156c67343c987920f8a284c4cf0ab61422306cbad0186256a300c4d903cd17f62fe8449173d17f644d8443113917de13f827501ad089611284c48abb10e405786dc8a2708ec12a4511834e234436f450f8e261bf438291710cd6192c0908f950d3a3ed227dc6cd161112de5d58283110d1236228916a891715043e441c3855e070a234c1a109b6453c00a80d287b30c64210439da2ee1bf433586b123010e6e76780991f89047608e8123028211aa1c8c2ad05662e2a1aec5530a9e335a19fc48b0fe50cee4f28195083d0b6e1538195171101e60248078824b06542f0812519e2097216bca9715590b1e242868d08bd0ade5e38cd08007000c15b85270a4a334a15bcf1b19b10a668098e8d13ca0c3c6274223864a11a210cc5d90785077e0d587d4838b176c2f08b128373167465b41a3854e2dd20d0c027002e034a0cec3db225d064e61685531951059e47a8167119623020b3c44d0f29058e45788b3089a22e20a4c96706ba3d020a1c3f30fd104f6061917b0825049618a8329082e2e2208dc599201d04668f982c081e70c5c3d240e78afe2b42071cc290aa6322205bd15f22c9029e506809f1f2901ce3d891f103b6052408c405f86021c6202ec19301a20972017c18d0ec5002e1d8839c80131f1c43582b1056621b2003c0a7000b098c15b4003896e1ad460d4001867e3d8c002800b1d62000c0004005839a3dca001c0991eb6041413e833f1ec604f47b6800300ba00147b4835700b207147ba84ff15b202647ad81250a3e00bc07a80f301c6058c2dc84332222162c28988a480033da47ab89c31eae09f409e8f6d000601740028f6906ae00047b88ad900b63d7c2818009000e0cea000cf5700ba00147b48357000202dc0d0805b0a063d7a000c3570d1e1a4c89b861500e6000402f40e3867e3d8c04c82e31eb50016758833f1ec6087410c82171eea3d7c7b085010bfa3da41ab8004816f000c09e8f6d04fa0cfc7b181c51eea023c7b483c5016e0bbc7b540b786ae3482017c0e31ee2046c046819d016e3d7c0718f711ed200bc7ab80a5027a0cfc7b68f6302ce087410b80e71eea3d843128505028502de0d18219016d068e071811b1ee106767b4802f13863d5a08dc019003e000c09e808f078e3db2071c11b01c63d7a08dc33f1ec63da40dc8f750a0a046c0178f570006067412f81a282373da40178f57014a085c10d8f611eca098c08d86ac83730cfc7b1821d0445068e13182d71ec906767b4802f1eae029400c801f000604f40478f6d078e0f147b888071ed5059e0178f570032007c00186cf1eca321c1318f5e8237466430640bb84c60672017c0bb005e3dd410e80b7867e3d8a017c0b70c8a02ec19f8f6304323d7c10b802e816f02dc7ac80bb067e3d8c10d8f65042e3d8414c82191ebe05b404680a5004e474c8d981df02361524163402f9ec205b401740bb803e0064001808f03463d940dc8f5f016e3d6405d813d04463db47ba83c7078a3da47b8839b1ed6141422d800b1d62026c04c8f631eb63dbc212835502ce31fc60280e907b20b6a163c45717723daa0d1c1a30447006400f8003027a023c1e48f6c834702dc7ac81b91ebe006400f80031eea04f40478f6d078e0f147b48f711ed6116c2ae9197034612320dcc2711ed234b469780bb017200940d782231eea02dc7ac82c703763ac4012813d01363db47b183c5078e06e47b58f711ee6116c1c881e71ec10b1e00c801f0006023a111c50f0a21071610e91c482cf15640e68516800b193432186930c1e0cec002805e8017002c7ad81cb013e3d8a0a1cd770c1904f604e80a1058d000e09e8f630006072c758413d80063ac400581428007000c7b281390279000e0018f57026e04f2001c0e31ebe098c0018223027b02647ad40038c4a35dc0718f5f04c6000c7b9807701363d740e28f628007038c7af80991eb604dc09a81391eae3d647b282630446059c89b80030c2604f21eec3ab07b90cfe04f809b058f3d6c0058eb08287027c7ad40e38286026c071413d827a017a111c137026a3d5c7108f58834717dc34741a1885a0cfa0a1c1bb1d6104f61ab8f6881c706dc7b1400b83763dbc0718f5f03a2) (ReplayFast.packedGroup 6 0x24b608a88dc91fb124c471c5e10bbe175415a48a18b7205e2435c3f316691f8659a81790b720a5a3e0c5db0baa177c2f084c5056a1d1609b843a8df3052c7e344bba2f61f4a24aca1523e2280a187d151061d119e6f289bb11a10ea67db8fb4861f204c0908a3684e30ab43b8426f855e0ab4499422b928a112c4a741639f2a1db416740b7829e3e5200dc0b70502259c2478481016e006c1d483fb054e0a94138822b04de24b40b180ed058a310c233830f171a11345c8430f8a3e17043729109061e37943e04467964e1134595430f94323794529426f925a147c37c830f04de2e345938969029e238a187cb91092a2caa137c51f0df23994137422b84e208ac4b3848f090202dc2dc801b07520fec2f08fe7054e0a942338ea9061e1f840b1826f11fa310c2e186ef0c7e12ec442430f8baa1d146918dab04920c3a25dc4951d662caa24aca2915661f02233c60904e308ac4b3848f00360a9c15286cf04e108ae05b85b907f61f8411542718e5e28f42a689ad18e63ad4663422b875208ac45b426f9272251c486897712ea08ec51d422b845609ae017833e845717844b3848f054e02dc5178497092a270c15281650036035c24085b907f63f9c2ef843908ce03bc3f9828104d609bc13888a110d62a4c0948203041633dc03a8a5102aa2794115855909761da41a08941148d12ee7e2904320b213a425d4a939142207c52881651526412c04a8f84953b027c7ea4a938126027c7cc4a5180820ebc67b8148949b0c1409e4a3b8b3a2acc3888b27018624e2514ca191566294a502c54d188d25064a08a050242204c0618c7118ce31d463d85a50ab6053c1994a0596be2c645bd8b7316da3acc6898e8a9283196432f91090c7e25047598bd317b23a2c5f04941998a33247458cd0925b25d447ecc2514a2030c54e48e38c861f0661b89771cca309a37cca291432294c52882af0df11dee2a68b708c87190c8b546cba0021892287c0c3110d0ec629a87de866b250c5a18e6516f50a7640d80c310e502de00d82a7054a0a7405b8b170bc21dec19a8395967e25040618a22866b2d745bc89411d0e288a05bc29d054a178400d83a9054e0cd45ef839505662e34514894711fa030c24080b702410e5614e82a5066a2f7c159823d07f60e542bf8e110a1e10ca1cac3950d9e006c15285e1072a0cd414e82a717be0acc3bd823d07f61b2c51d818d0fbe107c28f83010762459437c86fd102637d45d546cb8b6210cc21c850f8902037c38943358bc20a7419a842308ae23f4240850f091e1b2c667450f855a08f428786868d97178414e82ad066a23f4240801b0d960e6634387050c960e62365cc791366053c0618dd6866b0a9c14e83350bc20ec454586cb122d0cd62f0877b14f10a761538a0f00360e543e085db053a2a5448e8e65066a2a8a14ec01b072a1f042ed829d159e24cc732833516090a761528ab700361f04157823b07f61784496892f029e030c18382cf022619ec33c846d0cd644242408ac911c60a72496c2af0476094c2b28659029e44246fc829f053a044c2368481125a238e2a085ec8f831784574877b891e23f21cac2a50bc20e52394cb3d051a24fa1cac395086b387467443958f5e0e541d8c48111f90e561ca87050c960e4c1ccc2b11b72027c16743958d0e0e4e577854d15f5006e1fd85e1054e2cd4394801a867f23c40f0c54d11d5006e1cc83930bc20e541fd8fe7054e0a942ed82971676238c1e6877b0f820cfc00d8183076210d424b89c3041e0784047496f80ea034a394c2a715890e661fd85e1152632bc19f80bf0bb61dec375830d140a073c58983a9054e0a9454e8399165a1534598439987521ca41528399172625bc61e8565029e30ba1ccc1210c8e1bc41d483fb0a9a39441cc8e03187d1ca6153872914992a4e58985e11d2e0fec19f811d0ed60e7a502c3a9054e0a942f085db0a3e0fec657877b017e2b1459a8a9d140a2a4a59ac5b116131f0421c4ac5995e0fec2dc86bf087202bc3f74a93973a28a46fe8b08940b2a4c529890d140a286452582af029e208a549cac5166e2cac5498e8712712b1611d8dfd0cb6168c5624a9d94a225d459a8b9b186a2a746264b138bc233e41918b131675270e118815491c70fec7f38b3b0ef62294042c0851ba11e563ca88e28753270c1d48cae968b2394449814f105d0ea61d489c307422c4e1fd85e1079a0c5419f82a70f820e6421a4ad18b0610e24e1c3a91386176c19ac5b10669270e2a78ad113862c4c5b849c3854e2a2452e844d14f23f0c24789c296272b442a782a50bc2176c58989b118ee2f740618ced0aca052c0a78fc119992c4e1528c73089a259c240848f178a266c66780c30bcf179c6f24af9824e3e52568cad115f2153c6398e6113592be62a78ce695af0c0409e4ad18a9e0a9c5434ab3855e35fa556c9a3150231ac7308cd8953b053c2b2495d98da39ac4d348f391e625721d4c2a5054e154c1d48967091e28f64d18bcb1502336c6358cbd029e39940618e5319b22bbc14188ea945f02146e249bf8fb626fc46849c388ce10ea1d4c5db0bc232bc3bd896709020ea24b3c5e111fb0fec685846708691dee7e1848f0ef5234615787fe8753154c15382a5195e02fc1d48cbd134632bc05f82a7054a2f2c540814f0aca2d8a1d4c553179e2d9c4d38cc11506))))) (q (q (q (ReplayFast.packedGroup 6 0xabc27a84b710ad13d62f388c71062236c08a83eb1b16234225bc8170412213224ac7b703da034c05788a089232dc41cbc54f16650be613f887c846f2794248422587e62c22082cb330aa62d8a01cc0f1087500862ea82a50072041401082370bb6177c2f082a7003621ac0f680bf0f6e089412986590c8e37e437882f9072e12544ac439784a6191c378865f0c52196435786e912b62efc8be811502961314240845f0ad2196a17ccb1b0dd22c6211bc237047208ec3858a8e844b0a942f082a7007221ac1128b1905f22c44293855309f62c1a112c2a5003600e40f680bf0baa177c2f082a710d6041401087b7024219646fc8225072e12565de8be1022a1ffc6428491970a1afc0694397807207b405f85e1054a0a9c00d886b020a008411281210cb237e417c83970d9a2f2c1cdc55317310e5e5c38527111a2edc13f811511e61ffa17cc51f00421f7a112c51f054a256411287df12a108962938553128a1b344a340818372196a010c397007215fc6e8894f05f2176c2ea85df0bc20a94153801b03da1edc1f980210102136c234817702e207141128179228a1324096820f04622b62040c57f1ba227940578e1080430be4035802100fe020413e873b0f0a1e9c3da87ab0f5a136c2b381150ab613b48204397854a13443d74105854e0a9451a40e18876131408281371cf100e601c85e10bb6131415280e10e89054e08a80c30d95038601c85e10bb6054a01cc01b054e0a94240803901c2222215aceed17050386443881d01c221b2113ceed160d03861f580e080730a945ef82a500362eec01c80ed0b72089c1f38438844f089c15380390506120415282b5175628ac4a4859d0476045422f86b30d6e1984324893d0a862e9a15ac227054e0a94240895701c328d408a80e08073006c24082a7054a0ad414a8038858304541f58eaf0241095608a83eb053900e615382a503d2089c4ab8255155e00e45554255856609545d58209174109562d482b3007228b42f580c3010d038622f80c3162a1aca01cc3eb022a117c35986b722a218dc32491f1092a24f455c823b018627042ce82550cc200e407042b59576256c58d8a39177e2eb430683eb022a117c4b186b2853b362c3b8426f951e0a3450a4227854a2c5a104c115073904a603a831b0339045e25b8a37177a204c25d4005800a09fc09440ad854e0e52002c1290bc2176c00284c902961304240801b038a464415382a5057a042c08781ed015a045c0fd82090bea082e500891d01862a52104ca251286030c5a14117822e082c10282ad0411082e1578208840b284c49980c3159d045e7de8fd9022e0abc156811515c502b610280ad0416247c5018aaf1556030c25d420b8566082685e809d1e5508165858935142a030c0fdcecf013a3faa056cbbf14722eb430684ba800b006c09481c5232200140fd82091efa02b40499028815b04a415280ac83f704a400d81c5232200140fd9036815b19dc05641fb813e40a4087809b1de5060e0c1818b0055001609485db0bc200140a9c4c5015b041421d4005844e12e400280ad0132001208bc26f053a256a056cf850412026c8254005844e12e40948423015a001489b878102a502b609484b9044e02b4054801b08460a9431e863b0c7218848d98781022e049c0fd80ed020e0af475f8f2b04061b4c78c41fb9dc63ddc1cb820b025a405c7fd900d05da00ec27a81bb1ffd001609484b9044e02b40028153822e027c16081071eee082480141179e02041c7fb40058ca602a405f82270972124c09484a30036108c15280df022208140fd839704160824096827f03760af4002811702a6419c821857520b1054e0a9809f04de426a0fdc2a503d23e1404f8f9903f63e4c6758ab51f35081615a8f85013e3e640fd82051f2605ac7c442b5817e037c0888203041608240dd82b52086027c83a42b582d605a483c40ad8036108c15a8781226e02b41cd810d1d7e080c1058f1902d63c321cdc0010406082c7e8816b1f9102b61cd82b5015a1244086809f1f89124675f8397041604b47a38f0d0aea3ce21cdc2c1021a00041048fd485833afc1048f20844f024c11342b5856a04040868ee2856b3ebc0838ece844f12e411381cb012a412a14ec2b3123d089e04980911e0104a615282a7025217840f687b701a602bc1f987e082532204417801b054e035c3e08493092246441138059053a238c0948fc504122a7214ed191054e035c152829d0dee23ec1cd82c10b550a76153829d045204548c880d70252082447e4229917e030c426422780361f042499191054e035c41782a50bc2176c11382c113f6086c0ae8229099204a41cb870f053a23f408a812711ae411c837854920cd089e3e08493092220bc2f085df0baa176c11382b509910e6e14e82af0a1e210a14ec29d1081089e00d9191054e035c88d812900d20e5c101820b041204b41cd808f0de6089c4a08fbd1fb23fc47f487cd1fa1250647e812720a2419c82387cd20dd23f6814809f206d1bce38780051fea40ec81a86f3205d001609380a91fee4144833904320b24114176803b00091c3e54e8fc48737035c02b870f0735220615285e10bb6220426287458e8a39e2440c82f00360a9c2f085db0926464447e84c91102237408a8941129e035c3d18fbc929f0fcc687494184ca04b477980911ef9) (q (ReplayFast.packedGroup 6 0x282c0a780ad022a11341f582c7142508168c881410879076e48a85531219071615181db038a11820edc545174d07162428bac82c7058c03982a5038a030c48f827f1039071604382a51752058e0b180bf00e6178459d80c31596058c05f85e11676030c13f88c4836314ac709419b855e087a0b5cc2318e5058e0b180bf0bc22cec039816b089a0e3a0b5c005017e178459d8073124e25f413f87fa82c702b40028163133a190c8b586f10c960a820b1c0ad003600140b181391365058e4c7899502a2190a0a5c02f119504e62428ab2825f149c2928997005e2662056c0bf0bc22cec05640c799662892039c5e1017e2cec1538073072902a605f8935142a030c59d8b0a80e700141528073017e0a9c2f080a9167620545d440a980360a9403985a3054e02a4063894d12120fac4338e890b8605f427084cb0dce25440d38d07083d031e0618a3481530a940398ba9010f17843fa4073855a01cc156823d0b4602fc0028423054e17840f48b3b010e19ac87f877101520b3c331867d0cf21e04327861f04ce474c0b681db0a8615c4204801b1302045462c40a9847a168c15680870cd61dc487f85bd024e258405482690c9e19f410240a9824e052c0549171017e037c7d4869d0222187c30d85cd00ca1a943a78e73007605ac0c084f7018e13841f88510810f0ab414f4073a20a01ec378864b040900e604f8f128043295c2428a54800b006c21182a7054a07a42518005004200e4112812f010e0ab409c80bf03da0b442d1825502c6119c8b8866b1ce643fc3b8816b015206c40cd897b0812102c288854300e5066e15684670cd61dc405491711ce643fc0b5803b0b4608f40e2829b0bea066c22c429b8bc2176c0a584c5018e120430c87130c3a3ea20e2c2ad08ce45c4739866b21fe05ac2d185e10bb60fac20585110752066e2a185a3055a0ccc41184fd0795058e2ed85e1017e07b416882ad02c626544c183eb0c2a0bb414e41638846176c2f080bf03da09542d182ad057a15242ba80c3073a199433d86e7038a058c08a8a41059a17048c8814b1072066c116851f09921ce40be87e7025a2fd41af903884ab0ab42f085db0536246c5398a61022a09543b884810cd6131433d8e1a8537168c15684a308ce19ac87f87710362243c48883eb0536150c54341b1822a049c2fa81b10cc50b4605f81ed055a176c2f082bd11ea07148c884b7151a29c448c8a5f022a095420591f1090240e433584c1098a04b433d814b1ef6025416844b7896e31ec06189b4896f0ab411e85a907523e5418383330bea19ec25b899308b214f44d743a98296131424083a8827304bc0108087055a08f42ed85e1044a006c15384fb0272094c32c91711bf219ec3b886130542159209cca8d14e2246408a91f10cde1924314870502721be434344fb825e0084043801b0bb6178411282a708be2a2c27d814b0582198c24080df087513ee262848107520b02233c5e10bb619ec37e82cf0df2379222fc2ad047a094c1ccd171053f19ec1678205813e0b32070ce5322b6052c32c84c522123c5a043c205004204bc0708481054e2de451180870d0d038615285db0bc20382102c2a7017e07b41ca412f80420a9c01c801b044a2a842ed85e1025e0abc102848107320a7c2f3893115c204542b388d0853f0abc1cc80bf03da0a7a1ccca09120a0824508429f8732030c14f8acd024e119a1ccc9311bca1c14053c64b014d0a8604f8a0c840b176c2f084c50296081405f81ed141e24bc14fc0c3158e04541834205855e15945048905142204548be859d0c5e44246fc85e905421504543412f95c624cc5098205022a048432c865f0d5e37e4314893d025e052c262848108c2151457f42258072006c15382a50bc2176c1128399154a2b8c4998a13022a0814090829f0cbe1c342624205817e07b4102429f8902284c11d893315c6045409086590d5e37e422f829f07ce0fac59a876c87330894010801b054e0e6414a8859055a15d409086591bf213ec3b84575817e07b43d14549847a45c433582530ee202fc08a81ed07390e665bc8225854a17842ed822505db120407042258b620a9c2f0822500420e6417643a9813e36e2176c03900420bb4157829510b50bb601c802100360a9c1d482ed052a035a1d4c20b0a9228244828a07022a0fac22f86b70c6a192438183a88a9308ec2a48923158e04547da85678cde192431a87051c52117a2a4c0c3052a2062176c0390042006c1768a99123a2a541f585490cf205341674549a2121abc2f6845d0a7e2a7a176c03900360a9c2a48925120a048432c865f22121abc31685ed0bd6169449183eb08ba104429f82ed074a17e22a4c039054a0af400d8fdb092646447dc8115052a2182287c493087913ee496883289eb01a410744b7822a316c0618a70843f0b3c10f86e8807309fc01c439d98ba030c53942f98a9e293a160c2af0aca0b3c33d86790c6244248bb813994e245f448c403985f2006c15382a50bc2176c24a8139073a00e4240883311ba23241608858873b0a9c3d14139854e006c01082f90502125409c88f5096e120415791770e0a192c7ca882f0452049c1ce44b7854a17842ed8039807239e209cc2f900420abc15382a500360a0424a80d70b7217842ed84b70902131473c80f102721d0413981bb036e3b1c04d8fd2896f) (ReplayFast.packedGroup 6 0x8443f85e1167602fc0438021015201cc35f8132810f02a4039800500360a9c15285e110d6024c08b8139052a059406b85db052a3bb40a7814b02a2030c0a9886f10be0454043415387d6112c20786a70c6e1c2443e4151852a23120a5c14f0472052c0b1887282970fac061815304a621bc6e6865e82730a5441741178036045c14a8824822f1784153886b0036045c14a88be822f176c00d8eed052a227c15385e110d60a5406b80730186024c054814f054a00140b2844b1f89024e00d8005054e01cc049829511a9024e2f0886b01260a5443b409381260a54413409381260a544604093822a054c808865f0c52024c4e040a9800a0a945e2801b054a01cc01082a70bc2176c0548bbd129a2c3c4358ba1022e2edc15a844b1499045e054801b054a176c2f082a700422ef44358ba1161e25340398ee71706112c56b8dd4815300841528bdd0bc20a9415380a910d62ea2054c005054a01cc2ed80a90896045c2d88473044e04e429c822a827304540a99011094e3bdc32c4117880e0084002801b054e0a9458c8959022a04e48b3830f0d6502a6039802100360a9c15284070bc202a40a58283022e2c620a5c14b0d4e191c6d3812110d9052e6d387d28153101c05484bb0296204a054c935015209bc3c187d28297030c14a881c80e70a9c152814b00e60a544214073854e052c002801b02a2288c53c8a6f029e045442a828300e6283a0b1c11500e50546153891682970a9c0108a8882733cf45f0413395463a1c5bd4131a0021c22097cca7022a048c57586bf11c9048e8ad915d04e104161f587d3125610442258545074a13a401f8308818f23443ed8cd0815b0c1c63d40859676319a039c2ad0cd209c2010c0ad020a00840428073018e114438b85250a4e048c1528bd082470a940178bca815b04140108085047601cc002801b024219643578df9024604bc0568dfd0cb615a40dc8115127a118c2a28cca815b006c0398021010a0414091812f08be00142928527015a113c0988c6115ca1afc4704131805e32f2056c105003601cc0108085024604bc09086591bf200140f881b9022a02b2097c1210c8e1bc432f8629091a18543ed4123804201cc0428105000a048c0978dfd1339048e0108073010a048432386f1020a0d0c228848d0b8a45fc0a589aa820b0084042807300361784063810508be048c09881330d32037a099c9210d7e207a098c12122e219ec32f8629016e1c2460385e10d321b340c94123804201cc04281050242197c31480c7003604c43848122826301cc01080c71cb22602091ce59024245c433d897b016e3172082c0c7004201cc15281051cb22e1c5d4802100e6021400d82a50d9a04c4091839b0d7e2232098c1210cbe18a432c86af04760a942d18711073625445db8b93022a45f409884a7074e1182091cab10aa62aa2082c01b054a031c010808500e617840828699170d041672c81210cb237e4357823b1742252408a81c4818f00141528bc5004201cc04281210cb237e4002801b133602b408a8ca4815b23446674085800a2d74063808500e60084056844d167d02b66ec893b029e02b2063c085004201cc1528e59161502161528b17004201cc2f08085018e114449b86cd0d3224e42a9893e818f206c06386e722e2094c11c86bf1239037e3668608818f45ac4a14085804201cc0a78085015b02b41698e170cf615ac6d940ad829e031c2e1856b04a6197c31480ac818f1b9c31880ad812a04ca042c451018e178459d82a708a2037c0648005010a0fcc1e68051004201cc2ef85d5015a458433d867d22e21a848ad825304ae15ac2e084e5020a2a4411b8b20820b1a6435f8e3e81bf21bc366869910e2154c43c40c78bc21e1c36686990f1102b635f80ad017b1e5c59240ad8bc21b3434c810480f7154c599402180e6001400d82a7054a178405681230042287c50a8a1d017a286c03d8451142e1b3434c8a190aa6288203dc14f01be0b3c03d867f140218fc06387be81bf1afc50082b11449031e2408eb2817b053c22689eb018d0086153800514f2048c056801b054e0a942de8073004228b40a780bd01be12041608a7281bf0fcc3df8a09055a198c411807b059e037c28f84510cfa10dc51f86a10b6a039c5368e5114d502f6056801b054e0a940108a2d029e0014112864314e5008609180ad000a006c15382a500e60454010814f017a04e4515844d0fa61a7c8b34139854a0a9c0398005015a048c00d8021017a053c09c86bf14060acc51c4139854a0a9c0568209147102f60a78150804304548be86330c5e18dc31486a30d5e1b1c33f80bd004228ac09c8151890a28e209cc4af08c212c422883a3144d008605b82cf05a60ab401084810271008601087bf142504e605184b0824702b4002801b054e0a940398841109a213c42181150fb618a433f80b710b1021e0438fb0817b11343e940ad800a0a9c2f08913015a1144226890b121e1b3434c81da815b0a9c0028913120e0a9448480ad120a0ab40a8807a815b0a9c13f8816810f048c05e820480e7021c0b1801b054e01cc09c80ad0452244209cc2a702c6021c0398848815b0a9c002816300e6213c05685bd054a1cf4421813910b101ce13f8072844b29a42268a54804329841578021041101ce0b18073054e24140438a070036282415280051406))) (q (q (ReplayFast.packedGroup 6 0x14ae0c2851791e2154441d44b7896e293a281c8b70a9e23c21c4c87b118908265278a87071229ba0c8ce651351061607680630b2a09f42818191030a0822289cc170aa2274a281c0ed00c6147c70884f289f7165428f84d1035614b444e857d170a13ea27ec191030a00aa27dc27d0a3e1d8c7468191005513de1ff8fe089c7147c21040cb89a6135406544df99be15444fb44d7811a0f82261c4d10fd5130606582da897f39244be44bb8b723f8225bc54f150d12c605780d3009e12c20edc51f1f9a09f48a5858b09aa076a258c27d0a3e1084279832905d90c4e1918d010fd10b1e13e851f08420c4c16344ab890e3aca0b0c08b02c1123646f844d118511d623a85e288cf121c6b041238246328a231c4690efd11865fd8c08823b0fd423b811d016211c222fc5970b22174c20d444b8b2e173c1fa85908877147c28b4411880200aa207c301228d10166288c5e84430884300415988020562065c0d10195100e23f83f7053e0ccc192841c8283127c0a0847088031ecc20d43cb889e21121cdc59d090a358217ec527073507c646984431191018e1e580630a4209fc47740638796149c031827f1151018e03181f084b3153463941f184f20f2c0f8852111de0f2c0f8852117a216f400182fd18de0a2478f8b6b0a42325479a85bd080232b41f7843b0dfa0964671440199fa104217ec1f10796148464a8443080507c613f840f04f207c413f88ce83e30f2c293827f1152101413f824d0b6e07c407282fd1126236443e83ef07963cd421d86fd11ee09662448de483e3100413f844b0796101479a82590dce1b948b881f110f9112e13f8af5118910ee8b8823b10a6137c36f41f183e20d7c21d440384b21b9c0d384028877214c26f902a8823154c8a0440584fe239413f88cf04f2100413f83fd0809103e13a8854880b224c2d0814f04b21d8470b440389c6451a200c27f105d0ff64728447119d0fc62a68c9a83a703bc10440638b7209f428f81ab1e1639f40ef8da91fca378c01591e100c608741bf805303a50f2e13f88ea8197032c01543a9853e0ccc2af42fd88ea173c2cb8cfd195e1fbc05882fd01650e9e1578eea874b121c22383408747268c6358e65150102b624780ac873b201c242848917f10e6e2a68c18872b0acc8848df922ca12043b8811309690e4612e8c10871f0a2445440bd817a2a9c05e8391160d02f605e82ad0f2e2afa1afc3e70e910c3e1f9830e86770a7c20d43358462023a098c08b02b9003e007813084ab003c12a4209801e08220b1c00f02c5076e00781da838b003c0e24183801e060a199c00f11490b6e00782da824b003c0924327801e0cea179c00f05e50c3e00784d68613003c4ed40ab801e02aa183c00f1e850bb600789e482ab003c0aa4299801e0a62175c00f1f55090e007824285a7003c7c342d1801e3bba163c00f064d056600781588583003c6a242b5801e34c2151c00f10190a8600786c4811f003c047402b801e00aa14fc00f220509762a68c16840b04d40ae419986221de203cc07901a61a1406b411185d619d2007c72d051e003a06dc1950429020e2c78ad080af015c12e405b88ee2f6a02cc71f0b02157a02bc58f073d007686490810a0642e2007c72d04fe007400787ba80330814804400f853e1f5c14f800f0032072402b837f062e0a8200cc1c90fae015c3b7400f80b6016402b8019001e020c06d82890a6e074c0cc86b5063a40ca06dc2a10106016402b82890546147c08880570032003c06d831706fd0a8e14482950efa0ad405f82a2856b020c3a642a38eca38c440840838106042c0b082a301e6184415042a3853e1f5a150c7f90aa61f1214fc2890efa0a7c15085a30546147c2e086e722e2456c3b242a3880e003c00c80db00ae0164088838106fe19dc180843b053a1f92150c74701861d9214fc29510210a76221860a853710b48104283840a401a137c9f30aae30e2134c2691e9e1cc48724269898612ac7a242678a660c7423985d91a09098e4c789870912267212ac06b148508de12a8df1046d09567098330846f384c197422b86921c52114d0db21d20d1487942279002153440742098b7210e470885870b1e0822112c5a1115d08265c084be840b081421684272165081685a84292181076e452841882c7100c0b141c5858a0ff46f64163880200aa0a9c4c9027613020a8c4150809052e22488ce8273327419b8ce0826731dc09e8a8881cb110c46240bb84c6039405d413180da199a097c08b07c5048e74e8cc0822f12142418c00820b165c36a40c7a20a442c70340ad87f610da054c82f01862152049c60f19d9021e2128427200902160428c3b0aae27d2042c555101101ce2aa855313b1006e1fc896e800b021c01089b1000a008400d8087015201cc0498b5f0bc202b4633812f017e0212056cca7022a030c80886590cbe37e431480c68127006c0438021196a021c0108093022a2dda049c0730126030c20380a9029e008400d80870c4a18cc31791510d461abc6fc80ad191e0cd42898105127902b68088b56812702a40a780210036021c0498c5b16820454010808701522d040568072812702a4010801b010e01cc2f08093022e053c091811515c22cec15680bf0e39048e59d80bf137e048c5824117812602a4010801b010e01cc2f086bf11b61fd40984093810e) (ReplayFast.packedGroup 6 0x15c0b2869107ca2d14068405d854e0c8416a841f0b1a0172068d06903a202747804057831a1304339859708f616ec02b8315065213b416d8243089605442c881d10715015e153832105aa034402b44c18ce63f34754842106521302112c537044914ce2988e7c85ef14cc073415185ee0542193c5d504250b6e33982da824b19cc09242d58ce60c9a0c0c2d5030114b613587c28a531e542a68527905238ec44644bf897e1134223897884d70a241354521802e01d40288e2e89cf01d4109c215042608c40f3426b84d61b244fc44df889e2322268c44f1189119e2338c0108862fd2233c449089e315a21dcc6b0a8a2a021f0cf0f11bd0b1e0c68d9880430b1c01043d78a9e2e62112c3db04490b1e14482c68747336c2908ce2871333546698cdb018f156c06343838eee2a1a163c2c700420cfc28f818f068614b2010c021058e0e0c19f86cf0a2d0e0e01085028637153466f430b88862622010c021058e147c8ac415b8be2056c39240e581ca233a112c319070503a60b5844d0449037e1f4898a8043037c074851f0626037c16380e90a3e0f641ed802100be44040e28c731d72331a0e2c1c50aa224020e2ca7b1d761544061844d19ca26f2074c0211b31037e4fc8021858e037c074802081bf0b1c2938021058e037c074c6b5025a1f7206fc2c701d2037c0e28021051e0ff2112cc330a9e331a0e2c2c701d2037c07483d1058e017c112830b15022bbc6728609017e03ca074c60901d2441c16383a3071214841eb81911e3d03a618d860907460b1c0e28f1f0b6a03a442a43d78b6a03a218dc3d100be0e8c112830b838a29e453284671515071602f84de81d309f428f8f071b520c2c18d802b01d2071217ecc6b0886324214eca79089a297201ac5a10b462b4a010c03500420b1c1ed829d062e147c1bf806503490a7616386cf09ce0bf40c885210745008601082c70c120c7435a4021853a008428f86090b2a1f7c2c28de3078e447c1f0429d858e017c30486b5060204b41b982bd053a0ecc1eb429d80be1e8414e8b3f0eda0abc7a643d79e5602447cd43b382d6110c199cc2b0a9e326a01ac3b3058e134401a81a5862e11fc8c280f319fa0fdc1fc896f1c5d00d61eb827d01e6461406483f7030609f419981a51b4a00d421d43b3805e0b1c1d9852787b618221d9c2c70b7a147c2f984d107ae149c01085b51dae16142bb85e307663c1c1c4802f09cd149e017910709cf017c2de872f155a137e272854d10ce2bea268c02f0c1112c62738528880b106c38c8332824731f409142fd85fa148453a844d14b10e9644b87a8871f39bc20242fd94ee296a122c58f048a1b72163c2c7071e0bf41638525051223ba163c2fd0a3e0b1c1d2839109a20634258842089a3144c1d2c2fd0a4a149c66982c70a3e137c0c684210646076a163c2fd0a3e159c2ba83910a7a2fc40c687df08420c044b282fd09a208e41c88569088622a41d282c717fa15f60748e108aeb159c17e805f0a3e149c2928cd3150a2bdc637818d0472113c2108301135215a6061878e8acf144c26fc52505fa137a268c05f15790646637819119850bf6268802f05fa0e4208ec11d195d0c3e18789cf0a9e2742187c5510aae2f9a17ec2fd0a4e0c3c2688567089200bc02f8aef192223ac0f682890a92336c05f88cb15022f2c0a68e528acf1344017852700be159a268cd990a3e0bf44fc84d11fb90c3e187802f0a3e0c3c17e84d11fba3662259c45111c90c3e293805f15de32f41878bcb13460f5622891050dde18fc0a783d509650c3e293854885bf165c18741f985be07e4799835b1e7d130e1f9847f03320ccc59d42fd85fa00bc53d84c3089e144a261c4c302fa0bf402f910110ce3b1457d44c389860bf22b3ccdb15de159c2a4c28f11d5151673089a289c7149c66d42fd85fa151447542fd89c60bf466d44e38a92151427183908a93151414785490acf45ac378864b179600e601c8e228a93017c57743a3874632f22a2c5270721138e2278c6a89630c8c1d2c3a503b7365466f406387fe12ea02fc06300be12c418e84e303b60c742a443a794462a2c1d38a348a7b29142928a8489c7063c27143a58a4a0e92295c6b51b310e962a28c1683b714f4126805f00c609f428f81db09620c7429588f711e223bc467855b074a2394687842107ee13f61fc84fc8a570c7478344b18a7a09fc29541db80be018c2dc83f30ace0c745ac81db096210e22b3c05f0d7e14ae47785251151017e13a806300be14ac5428525148a2a1c2a4831905f1152654386b506f913ee2ab8a4e885f2a1c1bec551136d06162ab8c4a80bf14f40c280630a3e10bc02f8c6f0a4a2fc41be816a80bf017c64f8af51365017e27d805f0a3e018c1be85251b32063413f852c86fb1b3c18c83db06fa019428b405f8a4a2ff402f8c168a8b153c5f4405f80c6147c2a8805f13a513ee64a80630a3e137c02fc18d00be1082217c53d030a10bc6328c7918e636bc27d442f8a7a018c28f8545085e09fc2928517031a14b22a2cce319d2149460e8ecb0a9e1b3c625416382c611aa217c185220e3cd4031851f19be3254661848709be153c0c68c4108420f641808c1515ce0d3c217453d80c614ae28f8fce89f70e94629418580c606140c6852a830b018c0c284fb0a3e23bc292852d91e222a42a783d9116d)) (q (ReplayFast.packedGroup 6 0x1b9488486e70cd6153421a8b6321fe150470340e980720a24063805d00421e4c0a1824480bb366406385a3004200141eb85c10dce1bc4335864b0c1201740ca8465072d01762d180210b821b9c8b880c700ba03a42d180210b821b9c8b8831903d903a62a7826105f101766cc830b00720d7c074805d0bf50d7e18580e90a9e30cc01085a30b821b9c8b8830b018e153c228860917d22d6418cc0bf22b60be2185c30b07ad0bf62a682fc83af033c0c8c3230f490176067805c824b153c59640c786da00e40eb80c7024a06440d18a5d088629920c8c2f9024b031c0eb85a3004217043739171007204ac0be81910d22049411280df051a113c4b24313963a112459c4125825605f409241918b4600842e086e722e206442a7826182d60a344b941918042075c06381910b461704373917122b602fc308854f038b0ccc2248be88323168c2e086e722e2456c05f812b02fa064425f854f051a30842238c1e8323153c0c881a5863a1d4420c4191832211442248c2883232f8c2238be4824b1a442de86ad087d037e629844917e1031e063837d03ae037c18980c700720694017802114ba08940c840c783ae0c4c06f81a5024a008401c812b02fa031c1308a7b0ec639840e2426186320f6c0ce91cf06f5031e0638e61044a00bc0e2c5a30b821b9435486ed0c0a262c4b282611351031e01780c68323168c2e086e50d521bb43028a65148a098454240df824a008406f85a30b821bbc31f891714f2053c3af8e1681bf0c4c0d281d7024a00840e285a30b821b9401786cf0322133c2d6835f1cc2037a1afc98118ca0f545f84313834a0be42a7816b1cc225ca0d2c1d7007206940d182f8834b075c2d180210b821b9c8b8812b22b605f405f82c906260694267876303b50c4e2d1812500421704373917122b602fc0eb812b02fa0b24185c0210b461704377863f0a9e25cc6198d8d029e1d7a0f0c3ef0b59075e01081d703c20c2c2a68a6308862962185c5a30b821b9c8b8854d0f160a3418541e183ae153421d41d783ae153439785a300421704373917122b602fc3048c9101e611241c841d78a9a0784092872f0b4600842e086e722e206942a181d716c5078639785a3024a00842e086e722e2456c05f860901e60e443c683d50f2106968ad835f1d1104961b68793034a00e401081250712078401783d883c3168c2e086e50d521bb430286e722e20c4c0f08a34871308941eb42438d360ce420187e8824b04941ec41a38d360c8c3f48bc9080504963c9818d0d220f5a02ec1250ce6065402e81a31f7e0ca412141a5834a0db61448038834b06940108793048a28d42d18baf0b7e1b9c8b8915b1ce602fc0be82c907ad0c4e4a2894b129209844a9426b8dde18fc3768603095a10ac1b641a580420694122ca350b461704373917112ae07861468ba8834b06941eb8537062506960d281e1146906962d180210b821b9c8b883d7034a03ca0f0c54d17822e947328950807323c401c88688363153456040398072145a0d2c0bf0a9a456c51840398b46008401c82a703c2065444985c10dce1bc4335864b0895063e26888a8807300e4010818f034a06c4424854f0a9a0f2c42386cf10a106c62d185c10dce45c411c812b22b605f42a68d8f03620a3446241b18b7a158441081b10812012c41541a584d6153c42381a5108a11244258143048909ae2d1802108f608e432d80bf03da10742a6826b0c220c8c2a788b108922262135c8cd0892153c45181a51169063e2de85a3007200842e086e722e2063c4b088c5051a09aa0c7c18f08fe3642135c44d109d063e0c7884f1daa11441f98845079a0c74122c54d10a1063e2d185c10dce45c48ad80bf083a2cec768854d063a0f8206dc187083d00e601c886881972a8457b8b03055e351a01cc03911e1015e4f783d313ad00e62d180210b7e1bc43258057019600e476540cb87b2015e02b838907d209ac01085a30b7e1b9c0d380cb081e09140c7841f01b6031a207c0cb00ae0e2401085a307d216fc37381a7031e2ea406d841f048b162c2c6857f0aba068a06dc301082602fc12281a281970e241f48057000a063c065805d0982073443a80da87d3145c01085a30b7e1b9c8b883e90152456c42a40a9815223121f4c0210b460e242df889300ae00bc37291090dce45c41c1854f22b602fc5b488b6818f31e40638c6e87070e0c7038a8a87b315444e643898f8609ac1c48792848b160c122405791e2015c13583e907b22af456a8865099e1a5c448405787d2015c56a8acb125e2bd441f43e9881e145a130c3e90b460982207c7c3081e10c488286f10c960a9c0c786e70cd6112e232887c881f112c3e143d98f86103c6ce83930a6e063c1ec440f881e153c2a68551116223343678834881f441437381a700ae1f0c462833f0a6e103a225c43104d60e262a68388881f103c88b4431956e16f4218826b052d10c65d980571d9a00842df844b0dca1aa43768605110e223c44183e904c3133c02583370a160984218444b8f861e4c29b818f07b20f5a1c5c54f171d0c861ed8d0f0bb623e417d868c80af015c16dc33f02a314dc18e837f038e1082068c3e70835015e02b87c281972c8c34d80ca80af015c068818f02a10b567dd89c482a31d5c6cc8b230197032c16440d193f2015e2de8297067e063429685bd0982) (ReplayFast.packedGroup 6 0xe9435f84b30876153c45341db81d212441d28275092a12ac0e2c1c50a9e0ccc2248c1681d31244074831d0a5503a623082750982008424883d303b6312c62185c50de2192c377863f0dca442437686050dce19ac8b880e883b716f42f985c50dca44246cc81db000a1f646258c450ab630cc3448c2c87a711841d284c100421714377863f09220f4c35f854f097e0ccc60b88b9198d0f4e2e286ef0c7e153c60b8cc70f2a0f4a230c49108c212ae18e87511a1d11862308c4b08c209d41d28491092a076c62284cf0ab60ccc4488be888c312fc13a84c10042171437386f10c9619ac8b884b70a9e2f5c4d6805716e10e2e645846081d3137c074838b0956140c0e1805712d9140e5958b2f0e35137e5cb8971186202dc598438b89be25ac02b8a4881d3153c074838a892b1afc24a44ab949612ac48644df9652153c5a3438b87162ec21f7c3ef2055124613a802109be124227dc319089e062226fc27f0749124625b80a9092237f447b44d186520c5409344bb87e62cec20084bb01a5130613c83a4897f153c67444ad89f626da23ac0c30f321d742df43a580720a3c281414b829622a205ec22b017a0cdc1d2444d839a0852225c55713fd10ee5f48451186510c6616855713d910ae22688e88827137c45642d58be20b52206c44f08190e067dd89c686db1a0c17743659a720db41b2844d18d50b461688380871b11fc079872b053d0bbe0b886fa801b0bbc006838c881f26f42ab8ac2881332fc4d2814f17990fa60af82e687470e8c4fe43d9809a084a09cc13918350f5e18e87b887ab11ec0a9407190161d2c3ce875b0f9601c43f843cb8d721a0c26d43a38aae312206fc0df0886113c5fe436586ca155422689e085132d8c2aa89c684eb09d4144439d8d2a412a145c3170e6d0a26145828500720a2447a4397939a15545e543938aa622ea1c8c0e511e90c1e1838830871317fc20d4245848a3afa1c1c04700cd0db665e83658aaa27c21afc13701f5054e0a9815d099105860b083e286b3390c1e04321811a38b218ccc791b5e31ca16bc50109fe41ea115c73305ae0acc54b8b0c845308a41b2831921ae0d348684229845208ac86a834f21990c661ac834721c90c3e1dc821286170e8c676430791ce053c44a42f9916e154c47542dd9586312c1598b3285ab173c23a42cd8aa62b0a15dc089046909c6138883a856f2bf465542ad812643e2137cc490aa63362039c07304dd0a365e382b71156120c65042718aaa23aa122c2451f4507de22d8f4881b33e3406c82dd03ed09a6013833084c33c848538351214505ee0bd800f0a3909161b383511f4106260c48c16843f11fc1e041ff9e2a420c1a5908482d705ac1f1415f8112057a08bc39d100e045c60641f983f209a20fbc0d903fd07be1e384c483af327465a848919d9069619183e48313370460e416b811a479a056c5b901da02b2093c2ed05a61c2a074cb7d14662e52068c4491199032e03283db06f5031e18b832080bb349c179830680af234457c81208073015c57d80390512015c02e80c70042032c4978acb141e034455e40cb9b3a377c76d85c10dca2adc88480ca81a3113c73040c98d360b2459180c9019a0bb202ec057018e3b1401c824300b9031e02b839280bb367402bc05701d2034402e85a3007200840c480c70b821b9c378866b0c9605ac0938b7119d243fc0f78a0c824f075c2d180210b821bc432586e7034e19ac47f89df138a0ab413882cf022604540938cb105763f0c4f3418981d2034402e85a300422a1c11c816b0256170432d817d0dce02fc164917114f60a344d6416b81a2366202bc0d100ba015c07485a3007200840c480c70b821b9c378866b0c96075c0d28b5b02d627ba0d2ca7b089a26b40a78e2516e10626068805d0b46008406385c10dce1bc4335864b05aa275415690ff059e0b340a781ef11fd015e02e80d101d22a1c2d180210b8208e432d80bf0dce45c4739817d03121bbc31f80570aae07dc0d282c9135a0a346c68c62834b00844ea8d8d12e1015e4f788ff1cca053c4ef82c9034a0c3c22880568313272c5e189551cca2e9c1648f8e82d70ab487f81ef059903a64fc80d18b46017406882a7018e00842e086f10c961b9c3358b7103121192068c0e900ba168c01c8021150e08e4068824302d6196a068c05d150e08e407485a30042196c068816b935a030c63940d1950e3354010812b08fe08e42d1865b017e170437384e101a21b7a074c05d0b46031c01085c10dce03a4304866b054e1bc43258195048903a62d180210b821b9c8b8805d150e05ac07485a3018e00842e086e722e20174543915b017e07b43048611135a00842d185c10dce45c48ad866b1936305c224864d16e103a6010805d150e168c2e086e722e203a40b5c21f051a05aa074c60900ba031c0108a87025605f42d185c10dce45c48ad80bf034a03a400285a3018e00842e086e70cd60174543812b02fa1bc4325824588ca2dc210fc05d135903a662289ad198e168c01085c10dde18fc0a78bfb07a6305a063cbd700bb03a402e85a300421704378864b043e3b2a02ec0390512008406380e9048a01740a185a30b821b94884826105f200bc1c142f98b461704378864b0dce45c4146821f136509862d185c10de2192c63c821f85623c4c04f821e848b168c07480210b82)))) (q (q (q (ReplayFast.packedGroup 6 0x1a247608a7914ca0014056814c80df2a1c29f806e829b2a2c052825d055601140a6820900dd05363978595029a444c2f883a6815b0e14037ca8b0b3a288c0528a6f00de297448b811512561acc35b86a10c9217048f881e6814b1cbc05680a506250536397806f14ba113c14e87c7031d02b60378a5d029a113c14e8443031e2154532815b015a00e20a6ca23029a283c11e8021150e2a2c6b482b30dce122c8c6414d9516053453c8a230042171448b86f10c9602dc51a827b10a905365438a230042245c1be84790e5e173c2ca8d83146a2a2c0a6819a814b0634256406f83f612b40378a8103f60292037c06f03f71cbc543837d0ece0a7a0f3c05f141d075e1088a8883a704548f841b5856236da0c4c01f004a074a0b6c21d036905060a08498827b115c24d413980ca059a099c361031d02d606b80d3016a0f3208bc27501a504166b98d710bc50326010812a814b0634189403f84ea0634367803f0fbe15fc06480a508e612dc06b8421000a17f408b80a91fdd02960c6803f084203242ca800b014a0a54002818d096e1b3c0178421020a037c289410584ea041408bc301004204ca082c00521d209fc01c813881931654005818d007e1084754830f0bc502961528233077100fe367818d005e002c2ca8535027a029401f82a50fba178c3478105045e01d423c82ed02da15f447a403f822e029429a802f19c204f4265851f0d9e002c2ca8093007e11e42f18005183633b464b80c90bd21bfc32a8507066e3272064c27f10b900fe29a802f027a0b840528093031a338427684d30a3e1b3c0f484dd019217840028e2f19da080c60d8c9d066e434c83b9099007e19040eb84aa8193063408b80c9014a04f426a85350d9e00bc005868f045e11bc2be816d887e087a08bc0a50a6a23d2052c13d09aa063400580a5000a1a3c117846f022e018c01c411789aa08cc3138d5d03ce0a3c1f440a5831a1a4401786cf027a13b429a800b0b2a0294170816d054a1f742f1868f08f20edc21f849921ea437487590f9068a045a0b6c2e1007209d413f85f70bfa02a47f840a5839a00bc09e86cf09f613540c68275014a083c3ee803903ce09fc37b81d10bee02a454e839c814b0634036802f027a1b3c27d8319031213b428f827500160e842ca807505da02940e88149076e0ebc2f182a5040600e427385c50dce06f413f85f7034e07fc05487d302da3f247f48fe31fbe00fc006413d8d9e0634017800b0b2a2c8c20f81cd07720014152850b076a04f401c82eb09f609d40e8827f0bee07ea175c51f05c213c42e086e52212145c2338b7f1b0e0baa28bd0f5014642aa09ec18d083e142c1da8595001607341dc8b230d9e00bc1808535027a144e0028c1b193a110463b413d936233840028275183604f419b90a30146438209ec13d18a9142e0e685350a160744289413d969604f45334513831a1654005841f07720a94017803905c20af442e80931f3e0244798450b831a07342ca800b083e0ee40028b230a6a1b3c285827f0bf9142e0c68b2304ea09fc2fb850a826726c40998b768a1702a400080951fa907ee05481fa8a0b2ffc54443b98bc60ee410a400b8b0a173c2ea802f031a1f7c170841f05720114005844c8573073415c4503831a084a141cd8f077a23d200cc019050513f600a879e89eb017c1de44ef89de13d477f834d1e0113d61a8835520d113be82f8efb06ce418226fcb0106b30ef457742bf88ae126215ac3591371097601082be828f051c15a418f92ca137c2778c1b031e112c5f485530aae30440c689d2831f13bc60d825d17e2030c27a8475031e38c413f8abc89eb13bc0108c1a84bb097460887bd053e144a19ccdff02410a7e19c829f0fd113be14a88a8818b03140e144df84ea291221dc1a722e210ea216c425085a407a1ecc64b0c8e192402b4363a10a109c7fe42b780a60f62146c28d077a048e15b812319250d2626f834906c63bea15bc123056d0eb61d685e2810f23a443182b111150066043801889cf3c6484a834b2125137e82b83571df1130682c906106963c02134c01304d112fe23f807281d31ab407444b786461082164c2c901d112ce8d88256843f126410f448581b60a7c687446f85da13bc273421f851a087a1c3c48508dd036e26a80da853f162c1c3829e8753060c107431588f60ea414f8315079912ae2d38e8b0e0228ca248c1990d2213f43f44419934e2a0c0618c6c86b3278c0618902865f0d641f242ad846634e210fc2e10559067635e832f083105de0bb833c80c346a410f405580c20152011c01100460cc47f640cb89ba1eba02ac075019a0c9402a406d80da13d200dc275062e4614079819d0196006a215c42b1191101685b850520fd100e23f840308090ef6248803885f70f6c18b868d1a1e226c17d918f077910d626e84348923153414788f088df121c4c2440d860a1032230c6e70de245c4335864b00ad0aa600282a888970c4c304443b8186095c2748e4e87ef09d41ebc06f15010bde20d8401079a1dac069419987ee0662133c2f704cd001e01d800680f3012403c43d3889e11d21d2c553189501be2a98a4e80d701ac037846e862703a40178d9885d70c4c2218b1e83df112c4ee416385d6058a0edc0fd028a13120e2c1ef099103a624880e903b60f5c0e241db8922076c07483d70922) (ReplayFast.packedGroup 6 0x16543a141ed838237da0dac5950b262f3457881b519b9079e095821d1c61077e1de8cbc837329e410c89968363071c0e884f2835b1ca4105409784ea025c256419193c2155463540ed889e03b2094c17d0251008e23e802307b60efa0c5c27500dd062687890f708b640fa03dc3d710a601ea0c2c44b02fa45c41eb885316c5060e010844b02fa04ac0bdc1b115d904a609484ac82ef15444d64171884a0a6a00ec019192a05c400e41738322098c1c3898c82e30b5c202416fa18e129c82a415f88fa002c0b7412990a60e02041c05f0dd2020c791829c8107020c00b805f0dd227fc094805f0dd234fa094c0830286020c00b805f0dd207bc02f86e9030903b62288c6481070a742cf805f0dd2338c02f85c50dd2020c13f841281073c2c02f81730dd205c40af8177010603b4094818281db057c0bb8005045e0a742cd84f705e614ca041c005045e0a742cd80ed1c1a020c39a8493031200ac0d6817a831304a42254183872623b20bbc17300be1ba40af82e50312089c0c14173805e057a0b8c05f0b8a1ba413f842a82bf017c3748eca824f15dc2ca82e88103030c0404119831a03a208bc0c304ae06e48d840ef8bae177c173868a814b23d402f8282812f219c20740639a820c4a02ec15f0545014e0be844a809f035c2cb877e809b2154090887c808b0bac53c403f807e1b3435a8608807f1b3418e8608802f0fcc2dc80a5007e005c35f804500a601342c2821308bd013600f80a5007e005c35f8045061a014c2dc83f30b2e05c41b682c501de0c240b9807f0ac6077a022c6eb16a6174c027870b008a0fcc09382c4803f09e435f859707e616e4052803f002e007c140804d06da253c0e381650382072400185291e0a026c826404d84ea12540b281c703920b2c026805f060d01360e3823e803f005c0c580a500c6013400f805c809b018c026847f014a1afc16f872b022e07b2031c0170b0a16e40d981c90a31005e35f80170d9a013601f8608808b09d4234401784f2018c00b8281050e112c7f94017808a005c052806303da0a041f985970232174c23f8d2702ca112c11b8307009a011c1f2809682330fcc031841a808b018c01f800507e605dc2e9839f089a079c17a80450232188c15c41e78466085402082f505e2011416c860682ef00140bb81cd041905de002822f002e0294385850d07e6165c416803f0502018c0bb82df044609020bbc5b901de35741394017807e0a0429d801707e6018c35e4017800a029403181ed007e16e41f9859703f20e7c2e9818f0e1605dc0f380170dae408c19e41f980c600fc14080a5048e000c0fc42478b72165c1e5870a83f30fcc2e9823f07060e7a0f3c03f014a16e42cb870b07960294385803f0b7200141f9859703f2019c00b817680c7079c450405d87e6165c031805c83cf0a7c01f828119f2049c120847f0a41049e0778116807f002c140800507e6063409383290f6e00fc4e4839f0092079a01fc2810bb211fc01f8ff2824f00140c6822f014a002c38584d300c6049a109c27500c6034a0bbc4db05de00540bb40a58b1a02943fb82128483112c13742138482091c12480a50c1211fc7f682130986034c14340a5856e091c12480a500d200ac188858909a21822052c241092a091c12480a50c12091c0028502814b0fcc366847f0e56029215bc247000a0ada109c00507e601d4111804f04250a7e13a826b81ae105c25d417b8b6a05ea0c8c42304c6121c14f4043883a010c13d402787e61b7401384388173215419c887c804f02e41ff802700262d4c22f84ed0339052e06c818e823712f40c740c7854a1bdc0988255018e1cfc16084b4818f031c2ed82a502ca17840a940c7818e176c2ea82a502ca178408d84b904f6226c73c852103221dca063c2a502ca052c25c80c70bb617841528e790ee60c8c19f42438a46063a063c31d018e18220a5c2a50bb60f540b240e58b0e197468740df81be03940a5879b03460cca0a5c4490296037c0c7801b0323182435d826b1b31006e18b801a81bf06442218c730a9a064422180df05fa31a20c8c0df05fa326a06fc0df0296039411283b28297441c13a8021029602fc0c88a871936111c2d0865b04762d720c8c54d03223244223878c832303940a580bf04ea00840d0817d048615440c84243888e16842598a7883230ccc12189e8829706441768cbb01e6052a0c8c2ed034206440c689d485db11442238bfd01e60cca0c8c0f30322052e1c5854d05d903961fe88f701ca0cfc0d0817d004216f437486e722e2052c30880bf04ae082613a824a8037226c00d820885db3a640c742eb82422d72164c27514f10a7e2418994813b0fcc2ae4097853e027404b8eb6853f3bfc0488f82852f09d414b429d80be170213dc0b5083906863488312816701440d080d31d2613b405941fb869207ea0c4c013031109ae18e848481d31d8c074425d8d361242125c06f151105ee26c817a847b111413541db871a1af20b1c0af03b501ae0358162843f13ac59d421d82fa02fc3b182c8807f063401f831284330f4c63242118c862d72104c31707b60bec8c78218840733b41578bdc83ff349473d834b1cd907ee832905b06963c120f3cd4d0be5066e1258e92829b02d42c58d9e815b3cbc0488f9c814b0664208406f885e01bc54580210dd21b9488480a514de)) (q (ReplayFast.packedGroup 6 0x267a014c4ff19c1003e00080230ae6164c0df8126800f074401140018b26000447a807d004617742ef85d7031e003c08681d1000e35bc08283531ad9001e0008adb00d2001c0c780711ba6027c720400f80020f3a003c0010046164c08788f48003008c000810f000e003c2ca84f511d9003e0118001021e001c0e8800f0b2e15cc2bc8e9f086607c2003c0290112001c01480230002071c08785950b26165c2cc84f5005a00f403c80a51add00f603485df042a01a42ca8e411aae07d441b402d8046071c6f940078ab200a477580230002071c087818f0212019c0208013005a011c0e881bb00ba040c1de803d0a4a01fc6f9806900d638cc6c08d671c020c0c003406b80d6025469e406b82d2067c32285cd05fd00f6034803c80bb01a402f803c8053003c0118001021e15cc2c985970af210cc1c8400f8ab212040078021181d003e03485df004600040e3813b001e0834087859511da13d441e81d100b900062cb85590b3200a42408001011a303c3d1807d00d502360358029004601a413e805f05420194077406b800200a424085590b2a063c035808d0682138a046c001031e01ac044c02303a23a7a035c4490061000601185dd0bbe175c035818f000204346b7844f00fe0744082407f8b2a165c5ea4001804601a4020808d1ace0254000406b805212042cb8559004617742ef85d7011a35bc0358021020a303c1bb84c9085501ae046808f004500a603f80230ae615e4014808d00d60ddc219808901363a9c74f8e7b084a00c204dc08d0b2e008c2ca85930b320294047c1070fa1022601185930b2e04e46b7406b805201fc034806b0112023c72080a31d1d023e2cb840b1a390226046802300ca35bc2b985930b2e15e4219816680d70224035408d8046165c2cc810d01ad02262cb80230ae6164c2bc8433027101ae01185951d1e39a43ac83751d3e017c0ef402980fe165c01185dd0b2a15cc2cc8579031e03b41e48e9b1d1e02243ac8e6918ca29e402382690662200c01484331ade01ac06181728113165c07685950b323a3c3ac835b18ca0c140dc407f8bba175c262407d80ca008a038c441006101b6211839080bb01a47238df703d638aa011c05d00d2342401180a31a350176011806903c9008e011851f00ba0dfc03680230a3e25fc02e406d80da008c02e851f12fe01c40478cff00d2342467781f50bbe08542ca859703ba164c2cc880308960ad4679407180d201c4684402380ba008c03e85311a4901f602e806900fa0dc4046407d80461c8402ec0690b2a165c0c7805d1a3e390473a834b1cd20cac1da80951aad01760c780690b2a165c02e8d091a2a0d1c688832b00e30ed404a8cee80bb063c2ca859706c20d54733832b076a1152011c0230b2a1822011c08f00d216542ef85930156085410683b500fa15cc01182e1011e01a42bc8343086601740ba809b00e2392a03ec18f0a7607fa038c0691c6638dc6f381111c0101b6034809b0122350a02ec2e10b26347c0448d288047023c03485dd0b2a164c2cb8579078e017403e807f1fce01b40aa8023089601c203cc10b00f1017602e80eb0136027c67d40eb80d2342404c8dba80bb12e4151805d051e449a05dc27f0779023e0e481b30b2615cc2bb8519011e338417080938fc62012047c1c900d20084692808d8136391a045c5930b2e0e42044c0df012501a60db808b0a3e01a42ca85770ae6164c044408b81160734034818f011a39ec1aa8e9e811b01a40c7836b06ae39d2045c1cd03963492044c519000501a6044827d00d2072c0e6808a81130734044808d0396023c6ed80991a49023e2c988f50b2a017c345823304e1023604481b70b260b8c14b85730af61b6c3408272811734940488d5a8113023c0328089011602342c982d11fe6037c0108e9e81130a3c044827f00710226044828f0b2a175c2c980bb066a055c392826e817715dc2b98593057608d437a86d902da024c13f885d1cc502260448335015716544fc408984fe0a3c03281c1057a023c2ca859701120ef41c78e570b2a23ca044c0890b2602ac09d885d1a1a02646df40ab8b26217472d40898112023c2ee85950b2615e424080ab08da095401c885d1cbe36fc6f584e5081102ae2ca85930519023e04785770ae607340db8518811f07342ca859303f20ab40fc808f0b260b840498eac811f02ac2c981f919c207bc11685950ae615e4001830b011e06dc0e081cb0d1622f489280bb066a03ac21b84970c2e321470285011cc502ee2c98ce10b2a0c2c2d2859903ae27f405d85011bc205fc66c40bb9bf605fc0da408f817608c405581ef0ae615ec2bc8101011e03c40d4843d0c2e3f2a080c5950b26000c0e588bc817716542c981f91a7102ae0fc81ef0b2a164c2bc80bb00060c2c080868b0a1e02ac36c81ec815708c405541ed8b3216542c981d713fa08d410d860f038237ec731817f12bd04062c981f919c2165405d830b0b4a08b413f860f190a36dc5ee40bb884617742ef85d703da06dc70a816903fa09fc5a48e9f0c5600c472f8105017604046c941fd884617742ef85d703fa04140188e9e83fb165c2cc80d683f3165401082e11d5a07e410b820b04260ef413c81cb1a4a02446ad81fd0469084e66a855b19b5082e2ca831b19a507e601082e11d5a008471585410b2a33548f483bc83df) (ReplayFast.packedGroup 6 0x33e420e852104fe02d2018c3f50051008e12e8006804309d4094844a801f09e40f18007001e00c401080070a6e2d640738299015e05e2010c0310042001c00780df01d205f402d8096804309e4006c007001a016c13a844b02fa008a003c07d00e2008408c818f000e062c46283d3105d01f6003804911d5001e0388089051e001c024807c811309fc00640719d96008437486e722e229ec0c5807102fa095c061808880e3008453d8071031603a40c783d3011305dc48040718322022c04480708117062c06180491345022603985bd06ca09c4227818f0092056c003807d84fe2bba038cdd90315003608c800c80cb012404186ef0c7e149c032801707c2048c257807080cb01242938029091a019203dc04919b501964768cb300e1016e00d800e80a701242de89a3049611845e540238042012453f80231aaa04945b04049877a09d404186e722e2012426e805300f5012602d854d03160ef404186e700ca012400b843b18e501262a68c9b0092016e26e87ce80930ef404186e7034e02240c78d51031645c42a68c73009202fc02d4049831615341de80830dce45c4024805b82422dc2024c3bd00be062c21a80830dce01f402d8301040e13842a68089031e1684377863f0dca1bc4032824f0ae22dc41ec80cb054a01246638b51014208f203ec18b077a020c37391710dca00a43bd88530116138403e408b81160ef4032801707e1022e1de80830dce00a40d38089031e103412c40898176022400d83bd01061b9c0c5851b22e20484129856d0ade15ac2748511167d022600d818b049a02a2032c06504f20ef2040c46b005101fe25a802880cb155426e839700ca0ef203ec5a107dd019604184dd051201944ff40798452063a038cbc104223302037c0c30cd901b60a4837b031d01ae2a988cc800300043aa40698002118a031c0010335018600080b2809700041d6404980020b52023c0010bc5006e13a801a806b19b45ae401b80360a54023401b84ea01a402486cd0036018c1de803519fa01841f08029062e11fc14685c30dce1ac4025406980c20c5c23f83cd029a03ca031c8f500c301ac024801b00d20ef418b80f3019a018c030838508fe0f341f380bf19fa00a4366825d051a117435991511c7d01ae03480f3019e01ba034c25d1a72018e23f83171fda100c06d80f3017e033c02486cd19ea037c1ac8ce50495017613a84fc80970f8446f8d6107a20eec1c290fd1199012613f8275008f0c5c23f8047002609ea023c27501e611fc18b80d300920a2c72283c0807b11fc13a827f04f500360c6800c801f00f412e800e807b0034163800e80770f940a4818e801b003c0d0800d00720a3c462400d801e1d8c010818f089e0c4c1d082751db616fc37686050dce1b442de824b08ea26b449789a9136608e40958e31099e156c284804b007603042838d7902d20fb41f584f9001a19442a881d90a9500de23c8028801f0ef4007800715dd003e007828f04e100c61de8548801f0a140188037001e063c11980ed0b7a0ef415284df10ce33944ae916b02fa1b9c10691710cd607543d881ac801f0ef401b8cbd031e003c023803d0051011e00785bd077a137c0c7845122d61b941ca8b62807b11448b586ef0c7e32cc050839a806f17c41528031077a0a14010803715e608e42d1812b0cb605f405f8419007a112a01bc001004217c41528031077a0a1401b8047222a0b54014805d0dd238c437391710cd6074c05f855f035901760008031006e0a9402382d5005211f46c1813f077a008454d811504da07446d84047877a060a01bc021077a24a44d082390dd21b9c3729109000219ac2ce82a505aa24fc0148d7911660acc3d8854708b100c61de8285150100b6158865922e2442433d86870df20b3a014c029196a0a5446c402991b200a40188083005a264401b86e7195210ec62c4037806226440168c5900be00a40238e61022e113c0be818f0896018c3e3858b0afe134c39180de8063011c01b8029005a316401889911cc2113c112818e805b2d5402e83bd010600b465b8bbb00cb029c378405d84ea29bc4c8805d00ca1a4c03280470896065c0c387ed062a2362032c4310346236202ec03701061bc40168bb7169e0f6465b4047994a09d45378b55047600b45dd8991029e32dc05b82af018a159433d8251190602fc061866b02fa0aa462c8f8116a607540f98df113da064c194833c805b09e4016403da22a157a016c291005a32d401bc3bd195100b6148802d196900c6225817d01922b7a016c02915be2644010823903ce020462c402984ea29ba011c35d140a30f2007c3bd19b5001e12f80388003003c01180650b2e166406b8023001e01942c98597000e01b4011800f00520d0c00380010bba177c2eb80311aea35ac0e381bb03a2358c6b284b1020900a6011800f06ea000474280070bba15cc2ef85d70b26165c2bc8065005a108c21c803101aa35d46b6810514fa00a2016c023001e01940458006801f001c00080230ae6164c2bc802d001e00dc13281071d0a10e40dd80df0126338201bc001004616542bb85730b26003c01e818f006e001a016c001031e001c2ca8593001e3a140018e7b069a3a52003c001004616542bb85730b2600b40038e9f007b000c0dd8514805b001c0008ea3004616542c98e9f1cea3a1427f8ce100ca))) (q (q (ReplayFast.packedGroup 6 0x11fc14a80110a6a0be2008c001052a11fc2ec84730afe0ec417c400f83a201b2006c00104ce0f92003c5c90003001c04880008017022c8744005806200b2000c00d000e082403b8043003e00140118115000201ba002c00f002200140058077006e2724011807b0086007c00085f300de020c014400f8046003c01c804b003e09d4125805f04b5003e0098551009600f400a8043004600cc00085a7001e17a42a082750496017c19c400f80921bf438291710cd6192c007802100ae092a010c2a7032a119413b8020802f005c013800680773ca485e80952161009e00b802716d20032013c017004e0c8c00640278dd6009c20b847f08f600fc13a80ff0075009e029847f004d014e70884170fed00fe01f801b004f016c00bc29500a62cec2ec8eed043e16c400b802680a70a542d8809d002f0a0400b814300a5005e00b805a80a709d4140809308fe014a049cb3b0dd61afc1354053802e014a048c00f03460032040c08b15b901f61488077851e003a02acf5503ee3bd2017c02f20be41ac0488efe805f00bc04b80a31e0900be77d809320c9009628f8003005e16bc38f80b3004a006c3044025804a0f1c28f802f000616bc38f8473025e12a42ec849f00ee037410f40258a3e00bc00185af0e3e00941488160804b00940178055052a00ba02ac2910a3e00bc00185af0e3e2d12012c02f1b920094017807d00fe04f402a407d852a099202ac08100aa024482e845b204d0156774845b1df9009628f802f000616bc38f83e5025e015403e8775004a02c40ed40819e060244831407d8a3e00bc00185af0e3e04bc76e84a91f6600b202ac51f005e000c2d7871f063e0c941f2402f800e0c8c001802f00b500b603e8080800702ac01680b300aa000a055c291005a02dc1f2847f025e02cc057825f0a3e030c05d80ab1f6603ec00c80c0818700b405980b7018602bc1588e1e81872f441218bca818332541218c9081770c841f140b7805a02cc057801b016e0a5447540b78522147c12f8edf09ae0b0c05582951f6603e405a889305620e9205ac019119d02be0168281016602bc57740b3863a0692057c281015e090c00d82cc815f0a0457b40ab852a087c2d8809c814f02fc052c03100fa106a016c0a5063a02ac016801b07ed00b628f805500b202fc14885ef039e11ec0168bcb01c2336a016c291005a0a54449402d8a3e016405f82910bde11ec8ad802d193e338c2668295017e456c32c910908f6078405384c509021a1c47b40ab814a0c74055828100ab006c02a40ab80360b340bd40a5814a0a5447780a5052217bc23d8243015e1dcc05584b91cf102be19188ea815717bc0e283de814f12e4102807e814b000c007832904fa147c74683148053044c01440a3869e063a04fc34d031d026e1a5818e812f0d440c7409586aa063a049c369031d02461ab818e811f0d1c0c7408d86ce063a045c445031d022622b84a0805311b4014408588e200a2041c48f005101f623b802880f70fec01440798b9e00a203bc49f0fe6127203ad0c30852402a038c07500ee01c432b407789fe10b203ac1710cae109c875407186c6109c28090e880d707ec0c7406786f201e2032c06b116100d601a8a7880030004101405f8002141202dc00107450156000826e80a70004042404f8002114a025c001193901260008bdc808700044d8403d800227f201cc001199900ce0008cec804700045bb402180022c0200fc00118ed0056000800d02be33d2009c00119cd00460008ec8801f000447a400d80023fca003ccf50003003c01c8007001a09740078083000209d403d80530511003604186e722e20084000c27500920004225818d001a020c0c286e6800300440c680070036063c02d801f009201f4068805f0392071c7d3800700b6017c008818d0036063c00f804900fa03440e381c91ea63a84007811f018e0002008c015000e004c02d8023006609fc0084033800e006c0c784bd039a02541304011800e004400d80668047004c003805b00be006c0c7807d004609140e88fa4804709d4003801108fe09ec009804f0046016c00d800f02a60bd408e806480270044003802300b6020c376860300be097c00d801f031e07a402483d100260c04096807d01a20dbc01e8fa51f1206f40198f8b02d2060403b403d800e006c0c7805b00be004400f801306020f4404186ed0c06008c024807d01a202441b74015800e016c00d801f01bd004e003803d00b500460038199009e008c02d801b003e063c23f800f04ea012400a80110026015419280750802034402183c30782107419380d9078a012c06384c1037a073429383a902c613140a38292809f001c02d8089035616dc2f28071064a0c4416985db0ba2008c02f801b003e063c13a804900fa034404586e1009e1ff4155808d001e0124116832d111902360d587fd04420832045c00700b6006c00f85e500e20c9418882d3011206ac03e808b0bb6008c04186e70cd611fc13a819d06760e241fc8da5039a075410a812d011a1ff415588550d8621f2046c18f001e01240a280f5026e13bc26385268117001c02d8071064a006c0454089800e01c4192802300b6006c044808b84fe019a044c07d000e006c02d801f00be063c02485bd01a214ec0c784bd1ea604b40488fa480fb001c13f805a80e3001c02d847f04ea) (ReplayFast.packedGroup 5 0x448948018808b012c0228025008e009e00f8027067d001e1b88275000e012c001847b038a039405f801f004e07340e480b900c607541da8727041e20ea023c017000242dc3a98074808b012c001889b1a1e16040378029005f1f5400940238096008c017801d808e0004033801d004100be011804b00e200bc01b803b0083043c1c1402f801a005c1e68031057e0062011c035059200d4025824d005e008c667848920a6028485f4023806a01fc0528113017e008a01ac003203500be00b82bf0902093466785a70bd61bf48b880a70089000e001801f05b500ae00d815105ba154c0424023894a00d2001c5d900be007c00180410046000c00f806d0706019a001c00300be007c024806d012200ba001c003003e0124036805f00b636a4015809100d500ae02f85d907ca1cac0cc8017025e3ecc0368325004a0eac015833b000a02c402a4003802e00b400f806d00be046c1e8816b025e0f947d9814b00060eac1da800500aa02b408980870102233a024c01f012d011e01481d1007500de00f8039003b0054006841b0b0200a403b4015821600541b98059006e01fc09d8048802b008400d830d02a200a46d0810b0036011c02b807b002e09d400a82e1021603f404484fd035e0072023c077014500860108323021209d4085809307be00dc08d8079000e0182010c0150212008408d800704ea0144085804700f201a2023c021021600de00b8039006e023a010c08d02121054085800d0756009403d805900420154338806d008e031c138408d84ea1054085800d05ed01560c48055012a023200ac015003e014c037809780be00e2046d0df21da116c81e4071801a005c1af401d8096007201dc03b00e2023404f8f2680e33cac04b90b2803b0074100809d00e236f203ec07d0179028e03e8ee0810f01f4043409d80fa08aa049c07d0261016603e820480030164000409180fa2d12047c7c90001022603e86f6810b01f4479400980fa0022041c07d0ed101ee03e86e280ef1c7c00040739d860002037c473000101b62e5800080bf17bc000405b8b8e000202bc5b30001014e2d78000809701f415e404980fa0572021c07d110900fe03e888c807b01f4449403980fa059201bc07d026204ec0444033803e2152016c281000100a629c8000804f14d4000402384ca0cba010c0370109004e00980211e4e04cc8594021811e026c7954013a15e3c9404a90ac8023003407b8ee50835003623f847b0022004c006807280270004009801108fe008408d826700e5008600085d9002611cc23f857f036200440394013800214d4009401f852a000200ac52f0001004e25f80118002)) (q (ReplayFast.packedGroup 4 0xa40014005800e00340008017013a120c018807f000a056400f805d0149001e00480010096001c2529053001602647964003894a0034001806f001e160401283cc80170034001837706e63c74037400980060034004806f0b02106c00587d50235002e001800900de014c0068581079a0004251804b002e0124012800f013a01f4005400f82de430a004c0170002128c0258009000e003c15f801f002e004405a400f801a0004251804b002e00c405281d10076012403f800507ba0372004c00d0002128c0258017079a00c40e882bf0026027404584831ea2436404d90e680030004003c01f001100060258019001e000400a840708f601c400e84b9000e029420e855f027a008c01380410041009e85d90c108b640ea011c1351db9008602786ab0c3a008404a90b5200a1c1c7eb40219e5a3b643838ec6800f00840174001801e012c0118015000200bc3ea8025000e3cbc8618095216d00060138000804700d400ac01700323232007c0170032054400d8015001e00d4071400f801a000c01b83cd0b02003c0374015809600a4006800300de160420d83cd002a00941b98f2f0132415200cc04b0006005c0118045008e003400c8753083a106c1b880728033006c3608018808f011c0114049878e3ecc1ee8140808f005c022804b003e) (ReplayFast.packedGroup 2 0x275000200b400f8033007a21a447b80a905620e648ad4001805a007c0008003094600e2001c0090056002400d8151003e000c01f85530085000e0008003002e128c15f80a5000a007c05f887d04ea013432c9171221219ec0e18083059d001600480170036054400f806480070024000804b000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27537 : (runProg 6 (evenMask 217) (s27537,get4 s27537 0) p27537).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2614 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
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
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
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
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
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
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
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
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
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
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h8 h12 h23 h28 h30 h46 h54 h56 h64 h78 h84 h92 h93 h99 h108 h117 h120 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u5 := (R u8 (R u7 Z302 7) 8)
  have u3 := (R u8 (R u7 Z303 7) 8)
  have u15 := (R u8 (R u7 Z304 7) 8)
  have u39 := (R u8 (R u7 Z306 7) 8)
  have u72 := (R u8 Z334 8)
  have u20 := (R u84 Z970 84)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have good : Claims4 f s27537 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4692 u127 127),(R Z7241 u99 99),(R u1 Z5 1)⟩,⟨Z1108,(R Z5313 u93 93),Z1108,Z1108⟩,⟨(R u121 Z2126 121),(R Z5679 u127 127),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3325,Z6406,Z3325,Z3325⟩⟩,⟨⟨(R u71 Z326 71),(R (R (R Z4825 u12 12) u93 93) u127 127),Z7604,(R u71 Z326 71)⟩,⟨(R u92 (R u84 Z1429 84) 92),(R (R Z5405 u56 56) u120 120),(R u92 (R u84 Z1429 84) 92),(R u92 (R u84 Z1429 84) 92)⟩,⟨Z2401,(R Z5792 u117 117),Z2401,Z2401⟩,⟨Z3619,(R Z6652 u99 99),Z3619,Z3619⟩⟩,⟨⟨(R u92 Z575 92),(R (R (R Z4934 u56 56) u78 78) u120 120),(R u92 Z575 92),(R u92 Z575 92)⟩,⟨Z1712,(R (R Z5506 u56 56) u120 120),Z1712,Z1712⟩,⟨Z2620,Z5976,Z2620,Z2620⟩,⟨Z3884,(R Z6789 u108 108),Z3884,Z3884⟩⟩,⟨⟨(R Z887 u20 20),(R (R (R Z5018 u56 56) u78 78) u120 120),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R (R Z1869 u99 99) u108 108),Z5589,(R (R Z1869 u99 99) u108 108),(R (R Z1869 u99 99) u108 108)⟩,⟨(R u121 Z2956 121),Z6190,(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨(R Z4366 u127 127),Z6937,(R Z4366 u127 127),(R Z4366 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4741 u12 12) u78 78),(R Z7289 u108 108),(R u65 Z29 65)⟩,⟨(R u71 Z1169 71),(R Z5334 u93 93),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2188 u108 108),Z5710,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3425,Z6464,Z3425,Z3425⟩⟩,⟨⟨(R u8 (R u7 Z343 7) 8),(R Z4842 u12 12),(R Z7713 u99 99),(R u8 (R u7 Z343 7) 8)⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R (R Z5428 u56 56) u93 93) u120 120),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R Z2453 u127 127),(R Z5816 u127 127),(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3708,(R Z6696 u108 108),Z3708,Z3708⟩⟩,⟨⟨(R (R Z649 u78 78) u93 93),(R Z4954 u78 78),(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,⟨Z1754,(R Z5526 u93 93),Z1754,Z1754⟩,⟨Z2668,(R Z6016 u108 108),Z2668,Z2668⟩,⟨(R Z4012 u12 12),(R Z6835 u108 108),(R Z4012 u12 12),(R Z4012 u12 12)⟩⟩,⟨⟨(R (R (R Z942 u3 3) u20 20) u23 23),(R (R Z5043 u78 78) u117 117),(R (R (R Z942 u3 3) u20 20) u23 23),(R (R (R Z942 u3 3) u20 20) u23 23)⟩,⟨Z1924,Z5609,Z1924,Z1924⟩,⟨(R u57 Z3021 57),Z6252,(R u57 Z3021 57),(R u57 Z3021 57)⟩,⟨Z4426,(R (R Z7018 u99 99) u108 108),Z4426,Z4426⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4785 u12 12) u93 93),Z7397,(R u65 Z62 65)⟩,⟨(R u121 Z1265 121),Z5356,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2244,(R (R Z5744 u56 56) u120 120),Z2244,Z2244⟩,⟨Z3491,(R Z6518 u108 108),Z3491,Z3491⟩⟩,⟨⟨Z450,(R Z4861 u12 12),(R Z7791 u108 108),Z450⟩,⟨(R (R Z1603 u93 93) u127 127),Z5458,(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R Z2501 u108 108),(R Z5842 u127 127),(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3760,Z6729,Z3760,Z3760⟩⟩,⟨⟨(R u71 Z746 71),(R (R (R (R Z4976 u56 56) u78 78) u93 93) u120 120),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R Z1791 u3 3) u39 39),(R Z5549 u93 93),(R (R Z1791 u3 3) u39 39),(R (R Z1791 u3 3) u39 39)⟩,⟨(R u54 Z2723 54),Z6056,(R u54 Z2723 54),(R u54 Z2723 54)⟩,⟨(R Z4086 u78 78),(R (R Z6865 u99 99) u108 108),(R Z4086 u78 78),(R Z4086 u78 78)⟩⟩,⟨⟨(R u92 (R u84 Z1007 84) 92),(R Z5224 u93 93),(R u92 (R u84 Z1007 84) 92),(R u92 (R u84 Z1007 84) 92)⟩,⟨(R Z1975 u118 118),Z5632,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z6316,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,⟨(R Z4510 u127 127),Z7073,(R Z4510 u127 127),(R Z4510 u127 127)⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),(R Z4805 u12 12),(R (R Z7470 u99 99) u108 108),(R u84 Z181 84)⟩,⟨Z1355,(R Z5381 u127 127),Z1355,Z1355⟩,⟨(R (R Z2319 u46 46) u61 61),Z5769,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3570,Z6596,Z3570,Z3570⟩⟩,⟨⟨(R (R (R Z514 u3 3) u12 12) u15 15),(R Z4884 u12 12),(R (R Z7823 u99 99) u108 108),(R (R (R Z514 u3 3) u12 12) u15 15)⟩,⟨Z1646,Z5486,Z1646,Z1646⟩,⟨(R u54 Z2567 54),(R (R Z5866 u56 56) u120 120),(R u54 Z2567 54),(R u54 Z2567 54)⟩,⟨Z3837,Z6759,Z3837,Z3837⟩⟩,⟨⟨(R (R Z808 u72 72) u78 78),(R Z4995 u78 78),(R (R Z808 u72 72) u78 78),(R (R Z808 u72 72) u78 78)⟩,⟨Z1833,(R (R Z5573 u93 93) u117 117),Z1833,Z1833⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),Z6112,(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩,⟨Z4262,Z6889,Z4262,Z4262⟩⟩,⟨⟨Z1050,(R (R Z5274 u56 56) u120 120),Z1050,Z1050⟩,⟨(R (R Z2080 u72 72) u120 120),(R Z5652 u127 127),(R (R Z2080 u72 72) u120 120),(R (R Z2080 u72 72) u120 120)⟩,⟨(R u126 Z3209 126),Z6350,(R u126 Z3209 126),(R u126 Z3209 126)⟩,⟨Z4598,(R Z7153 u99 99),Z4598,Z4598⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z4712 u56 56) u117 117) u120 120),Z7262,(R u1 Z16 1)⟩,⟨Z1116,Z5319,Z1116,Z1116⟩,⟨Z2140,(R Z5689 u117 117),Z2140,Z2140⟩,⟨Z3333,Z6418,Z3333,Z3333⟩⟩,⟨⟨(R u71 Z330 71),(R Z4830 u12 12),(R Z7616 u99 99),(R u71 Z330 71)⟩,⟨(R u92 (R u84 Z1434 84) 92),(R (R Z5415 u56 56) u120 120),(R u92 (R u84 Z1434 84) 92),(R u92 (R u84 Z1434 84) 92)⟩,⟨Z2413,Z5796,Z2413,Z2413⟩,⟨Z3635,Z6664,Z3635,Z3635⟩⟩,⟨⟨Z583,(R Z4939 u78 78),Z583,Z583⟩,⟨Z1735,(R Z5510 u93 93),Z1735,Z1735⟩,⟨Z2635,Z5986,Z2635,Z2635⟩,⟨(R (R Z3976 u12 12) u78 78),(R Z6799 u99 99),(R (R Z3976 u12 12) u78 78),(R (R Z3976 u12 12) u78 78)⟩⟩,⟨⟨(R u84 Z901 84),(R Z5023 u78 78),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1879,Z5596,Z1879,Z1879⟩,⟨(R u121 Z2960 121),(R Z6206 u99 99),(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨(R Z4380 u93 93),(R Z6955 u108 108),(R Z4380 u93 93),(R Z4380 u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4745 u12 12) u78 78),(R Z7303 u108 108),(R u65 Z33 65)⟩,⟨(R u71 Z1175 71),Z5341,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2198,Z5718,Z2198,Z2198⟩,⟨Z3443,Z6484,Z3443,Z3443⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4846 u12 12) u56 56) u120 120),(R Z7727 u108 108),(R u1 Z392 1)⟩,⟨(R (R Z1547 u78 78) u93 93),Z5432,(R (R Z1547 u78 78) u93 93),(R (R Z1547 u78 78) u93 93)⟩,⟨Z2463,(R (R Z5825 u56 56) u120 120),Z2463,Z2463⟩,⟨Z3716,Z6704,Z3716,Z3716⟩⟩,⟨⟨Z654,(R Z4960 u78 78),Z654,Z654⟩,⟨Z1758,(R Z5533 u93 93),Z1758,Z1758⟩,⟨(R (R Z2689 u20 20) u56 56),Z6026,(R (R Z2689 u20 20) u56 56),(R (R Z2689 u20 20) u56 56)⟩,⟨(R Z4030 u12 12),Z6851,(R Z4030 u12 12),(R Z4030 u12 12)⟩⟩,⟨⟨(R u84 Z950 84),(R (R (R Z5048 u56 56) u78 78) u120 120),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u54 Z1940 54),(R (R Z5614 u56 56) u120 120),(R u54 Z1940 54),(R u54 Z1940 54)⟩,⟨(R u57 Z3031 57),Z6272,(R u57 Z3031 57),(R u57 Z3031 57)⟩,⟨Z4446,Z7038,Z4446,Z4446⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4789 u12 12),(R Z7437 u99 99),(R u65 Z66 65)⟩,⟨(R u121 Z1277 121),Z5364,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2250,(R (R Z5750 u56 56) u120 120),Z2250,Z2250⟩,⟨Z3503,Z6528,Z3503,Z3503⟩⟩,⟨⟨Z470,(R (R Z4867 u12 12) u127 127),Z7796,Z470⟩,⟨Z1614,(R Z5469 u117 117),Z1614,Z1614⟩,⟨(R Z2506 u108 108),(R Z5848 u117 117),(R Z2506 u108 108),(R Z2506 u108 108)⟩,⟨Z3776,Z6740,Z3776,Z3776⟩⟩,⟨⟨Z754,(R Z4981 u78 78),Z754,Z754⟩,⟨Z1821,(R (R (R Z5556 u56 56) u93 93) u120 120),Z1821,Z1821⟩,⟨Z2735,Z6070,Z2735,Z2735⟩,⟨(R Z4114 u78 78),Z6872,(R Z4114 u78 78),(R Z4114 u78 78)⟩⟩,⟨⟨(R u92 (R u84 Z1011 84) 92),(R (R Z5234 u93 93) u127 127),(R u92 (R u84 Z1011 84) 92),(R u92 (R u84 Z1011 84) 92)⟩,⟨(R u71 Z2013 71),(R Z5639 u117 117),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u92 Z3106 92),(R Z6324 u99 99),(R u92 Z3106 92),(R u92 Z3106 92)⟩,⟨Z4546,(R Z7091 u108 108),Z4546,Z4546⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z4810 u12 12) u56 56) u120 120),(R Z7479 u108 108),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1364 u28 28),Z5390,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2336,(R Z5775 u117 117),Z2336,Z2336⟩,⟨Z3589,(R Z6614 u108 108),Z3589,Z3589⟩⟩,⟨⟨Z523,(R (R Z4888 u12 12) u127 127),(R (R Z7828 u99 99) u108 108),Z523⟩,⟨Z1659,(R (R Z5491 u56 56) u120 120),Z1659,Z1659⟩,⟨(R u54 Z2579 54),(R (R (R (R Z5870 u56 56) u117 117) u120 120) u127 127),(R u54 Z2579 54),(R u54 Z2579 54)⟩,⟨Z3860,Z6764,Z3860,Z3860⟩⟩,⟨⟨(R u1 Z814 1),(R Z5002 u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1837,(R (R Z5577 u93 93) u117 117),Z1837,Z1837⟩,⟨(R u57 Z2940 57),Z6128,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨Z4306,(R Z6894 u99 99),Z4306,Z4306⟩⟩,⟨⟨Z1076,(R (R Z5282 u56 56) u120 120),Z1076,Z1076⟩,⟨(R u57 Z2086 57),(R (R Z5660 u56 56) u120 120),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R Z3233 u61 61) u64 64),Z6360,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩,⟨(R Z4618 u127 127),(R Z7159 u108 108),(R Z4618 u127 127),(R Z4618 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4722 u56 56) u120 120),(R Z7275 u99 99),(R u65 Z20 65)⟩,⟨(R Z1126 u118 118),Z5325,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R (R Z2161 u46 46) u58 58),(R (R Z5695 u56 56) u120 120),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3352,Z6432,Z3352,Z3352⟩⟩,⟨⟨(R u8 (R u7 Z335 7) 8),(R (R Z4834 u12 12) u117 117),Z7634,(R u8 (R u7 Z335 7) 8)⟩,⟨(R u92 (R u84 Z1438 84) 92),(R Z5419 u93 93),(R u92 (R u84 Z1438 84) 92),(R u92 (R u84 Z1438 84) 92)⟩,⟨Z2432,(R (R Z5804 u56 56) u120 120),Z2432,Z2432⟩,⟨Z3649,Z6678,Z3649,Z3649⟩⟩,⟨⟨(R Z594 u108 108),(R Z4944 u78 78),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨Z1743,(R Z5515 u93 93),Z1743,Z1743⟩,⟨Z2657,Z5998,Z2657,Z2657⟩,⟨(R Z3988 u12 12),(R Z6811 u99 99),(R Z3988 u12 12),(R Z3988 u12 12)⟩⟩,⟨⟨(R u84 Z906 84),(R (R (R Z5033 u56 56) u78 78) u120 120),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R (R Z1897 u5 5) u39 39),Z5601,(R (R Z1897 u5 5) u39 39),(R (R Z1897 u5 5) u39 39)⟩,⟨(R u121 Z2964 121),Z6224,(R u121 Z2964 121),(R u121 Z2964 121)⟩,⟨(R Z4392 u93 93),Z6976,(R Z4392 u93 93),(R Z4392 u93 93)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4749 u12 12) u78 78),Z7332,(R u1 Z37 1)⟩,⟨(R u84 Z1209 84),Z5346,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2213,(R Z5734 u117 117),Z2213,Z2213⟩,⟨Z3452,Z6500,Z3452,Z3452⟩⟩,⟨⟨(R u65 Z418 65),(R Z4850 u12 12),(R Z7777 u99 99),(R u65 Z418 65)⟩,⟨Z1560,Z5437,Z1560,Z1560⟩,⟨(R (R Z2478 u46 46) u64 64),(R (R (R Z5832 u56 56) u117 117) u120 120),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3735,Z6713,Z3735,Z3735⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4964 u78 78),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1762,(R (R Z5538 u93 93) u117 117),Z1762,Z1762⟩,⟨(R u84 Z2702 84),Z6036,(R u84 Z2702 84),(R u84 Z2702 84)⟩,⟨(R (R Z4046 u12 12) u127 127),Z6855,(R (R Z4046 u12 12) u127 127),(R (R Z4046 u12 12) u127 127)⟩⟩,⟨⟨(R u84 Z997 84),(R (R (R Z5054 u56 56) u78 78) u120 120),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1957,(R Z5621 u117 117),Z1957,Z1957⟩,⟨(R u121 Z3047 121),Z6288,(R u121 Z3047 121),(R u121 Z3047 121)⟩,⟨Z4462,Z7053,Z4462,Z4462⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4793 u12 12),(R Z7457 u108 108),(R u65 Z70 65)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5371,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2259,Z5755,Z2259,Z2259⟩,⟨Z3521,(R Z6576 u99 99),Z3521,Z3521⟩⟩,⟨⟨Z486,(R Z4874 u12 12),(R Z7801 u99 99),Z486⟩,⟨(R (R Z1630 u30 30) u64 64),Z5473,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R u121 Z2535 121),(R Z5852 u127 127),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3803,Z6745,Z3803,Z3803⟩⟩,⟨⟨(R u8 Z778 8),(R Z4985 u78 78),(R u8 Z778 8),(R u8 Z778 8)⟩,⟨Z1825,(R Z5561 u93 93),Z1825,Z1825⟩,⟨(R u62 (R u54 Z2781 54) 62),Z6080,(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩,⟨Z4194,(R Z6878 u108 108),Z4194,Z4194⟩⟩,⟨⟨(R u92 (R u84 Z1016 84) 92),(R Z5254 u117 117),(R u92 (R u84 Z1016 84) 92),(R u92 (R u84 Z1016 84) 92)⟩,⟨Z2030,(R (R Z5644 u56 56) u120 120),Z2030,Z2030⟩,⟨(R u126 Z3195 126),Z6332,(R u126 Z3195 126),(R u126 Z3195 126)⟩,⟨Z4558,(R Z7114 u108 108),Z4558,Z4558⟩⟩⟩,⟨⟨⟨Z267,(R (R Z4815 u12 12) u93 93),Z7503,Z267⟩,⟨(R u92 Z1375 92),Z5395,(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨Z2346,Z5781,Z2346,Z2346⟩,⟨Z3596,(R Z6634 u99 99),Z3596,Z3596⟩⟩,⟨⟨Z538,(R (R (R (R Z4898 u12 12) u56 56) u117 117) u120 120),(R Z7838 u108 108),Z538⟩,⟨(R u1 Z1677 1),Z5497,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2602,Z5956,Z2602,Z2602⟩,⟨Z3864,Z6774,Z3864,Z3864⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5008 u78 78) u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1856,(R (R (R (R Z5581 u56 56) u93 93) u117 117) u120 120),Z1856,Z1856⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6162,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨Z4322,Z6898,Z4322,Z4322⟩⟩,⟨⟨Z1082,(R (R Z5295 u56 56) u120 120),Z1082,Z1082⟩,⟨(R u57 Z2100 57),(R (R Z5669 u56 56) u120 120),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u126 Z3306 126),Z6380,(R u126 Z3306 126),(R u126 Z3306 126)⟩,⟨Z4644,(R Z7169 u108 108),Z4644,Z4644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4736 u12 12) u78 78),(R Z7283 u108 108),(R u65 Z25 65)⟩,⟨(R u71 Z1161 71),(R Z5329 u93 93),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2183 u108 108),(R (R Z5704 u117 117) u127 127),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3412,Z6446,Z3412,Z3412⟩⟩,⟨⟨(R u8 (R u7 Z339 7) 8),(R Z4838 u12 12),(R Z7672 u99 99),(R u8 (R u7 Z339 7) 8)⟩,⟨Z1461,(R Z5423 u93 93),Z1461,Z1461⟩,⟨(R Z2448 u127 127),(R Z5810 u127 127),(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3665,Z6688,Z3665,Z3665⟩⟩,⟨⟨(R (R Z621 u5 5) u15 15),(R Z4950 u78 78),(R (R Z621 u5 5) u15 15),(R (R Z621 u5 5) u15 15)⟩,⟨Z1750,(R Z5519 u93 93),Z1750,Z1750⟩,⟨(R Z2663 u99 99),Z6008,(R Z2663 u99 99),(R Z2663 u99 99)⟩,⟨(R Z3998 u12 12),(R Z6825 u108 108),(R Z3998 u12 12),(R Z3998 u12 12)⟩⟩,⟨⟨Z915,(R Z5037 u78 78),Z915,Z915⟩,⟨(R Z1920 u117 117),(R (R Z5605 u56 56) u120 120),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6236,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,⟨(R (R (R Z4412 u56 56) u93 93) u120 120),(R Z6988 u108 108),(R (R (R Z4412 u56 56) u93 93) u120 120),(R (R (R Z4412 u56 56) u93 93) u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4780 u12 12) u117 117),Z7362,(R u1 Z41 1)⟩,⟨(R u57 Z1239 57),(R Z5351 u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2239 u99 99) u108 108),(R (R Z5740 u56 56) u120 120),(R (R Z2239 u99 99) u108 108),(R (R Z2239 u99 99) u108 108)⟩,⟨Z3469,(R Z6508 u99 99),Z3469,Z3469⟩⟩,⟨⟨(R u65 Z427 65),(R Z4857 u12 12),(R Z7781 u99 99),(R u65 Z427 65)⟩,⟨Z1584,Z5441,Z1584,Z1584⟩,⟨Z2489,(R Z5837 u127 127),Z2489,Z2489⟩,⟨Z3754,Z6720,Z3754,Z3754⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z4968 u78 78) u93 93),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R Z1787 u3 3) u39 39),(R Z5542 u93 93),(R (R Z1787 u3 3) u39 39),(R (R Z1787 u3 3) u39 39)⟩,⟨(R u84 Z2712 84),Z6044,(R u84 Z2712 84),(R u84 Z2712 84)⟩,⟨(R Z4064 u78 78),(R Z6859 u108 108),(R Z4064 u78 78),(R Z4064 u78 78)⟩⟩,⟨⟨(R u84 Z1003 84),Z5206,(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨Z1968,(R Z5628 u117 117),Z1968,Z1968⟩,⟨(R u121 Z3060 121),Z6304,(R u121 Z3060 121),(R u121 Z3060 121)⟩,⟨Z4486,Z7059,Z4486,Z4486⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4798 u12 12) u127 127),(R Z7464 u108 108),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u92 Z1326 92),Z5376,(R u92 Z1326 92),(R u92 Z1326 92)⟩,⟨Z2308,(R (R Z5765 u56 56) u120 120),Z2308,Z2308⟩,⟨Z3563,(R Z6588 u108 108),Z3563,Z3563⟩⟩,⟨⟨Z490,(R (R (R Z4880 u12 12) u56 56) u120 120),(R Z7812 u108 108),Z490⟩,⟨(R u92 Z1638 92),Z5481,(R u92 Z1638 92),(R u92 Z1638 92)⟩,⟨(R u121 Z2548 121),(R (R Z5860 u56 56) u120 120),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3825,Z6755,Z3825,Z3825⟩⟩,⟨⟨Z794,(R Z4989 u78 78),Z794,Z794⟩,⟨Z1829,(R (R Z5565 u93 93) u127 127),Z1829,Z1829⟩,⟨Z2825,Z6092,Z2825,Z2825⟩,⟨Z4246,Z6885,Z4246,Z4246⟩⟩,⟨⟨(R (R Z1044 u5 5) u23 23),(R (R Z5265 u56 56) u120 120),(R (R Z1044 u5 5) u23 23),(R (R Z1044 u5 5) u23 23)⟩,⟨Z2061,(R Z5648 u117 117),Z2061,Z2061⟩,⟨(R u126 Z3202 126),Z6340,(R u126 Z3202 126),(R u126 Z3202 126)⟩,⟨Z4582,(R Z7141 u108 108),Z4582,Z4582⟩⟩⟩,⟨⟨⟨(R (R Z295 u72 72) u78 78),(R (R Z4820 u12 12) u93 93),(R Z7574 u108 108),(R (R Z295 u72 72) u78 78)⟩,⟨(R u92 (R u84 Z1425 84) 92),(R (R Z5400 u56 56) u120 120),(R u92 (R u84 Z1425 84) 92),(R u92 (R u84 Z1425 84) 92)⟩,⟨(R u126 Z2382 126),(R (R (R Z5787 u56 56) u120 120) u127 127),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3614,(R Z6644 u99 99),Z3614,Z3614⟩⟩,⟨⟨Z544,(R (R Z4923 u78 78) u93 93),(R Z7850 u108 108),Z544⟩,⟨(R u65 Z1695 65),(R Z5502 u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2612 u118 118),Z5968,(R Z2612 u118 118),(R Z2612 u118 118)⟩,⟨Z3880,Z6785,Z3880,Z3880⟩⟩,⟨⟨(R u65 Z856 65),(R Z5012 u78 78),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1865 u99 99) u108 108),(R (R (R (R Z5585 u56 56) u93 93) u120 120) u127 127),(R (R Z1865 u99 99) u108 108),(R (R Z1865 u99 99) u108 108)⟩,⟨(R u121 Z2952 121),Z6172,(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨Z4346,Z6920,Z4346,Z4346⟩⟩,⟨⟨Z1103,(R (R (R Z5307 u56 56) u117 117) u120 120),Z1103,Z1103⟩,⟨(R u121 Z2119 121),Z5673,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3320,Z6396,Z3320,Z3320⟩,⟨(R (R Z4682 u56 56) u120 120),Z7199,(R (R Z4682 u56 56) u120 120),(R (R Z4682 u56 56) u120 120)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4700 u56 56) u120 120),(R Z7244 u108 108),(R u1 Z6 1)⟩,⟨Z1110,Z5314,Z1110,Z1110⟩,⟨(R u121 Z2128 121),Z5680,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3326,Z6408,Z3326,Z3326⟩⟩,⟨⟨(R u71 Z327 71),(R Z4826 u12 12),(R Z7608 u108 108),(R u71 Z327 71)⟩,⟨(R u92 Z1430 92),(R Z5407 u127 127),(R u92 Z1430 92),(R u92 Z1430 92)⟩,⟨Z2402,(R (R Z5793 u56 56) u120 120),Z2402,Z2402⟩,⟨Z3620,Z6654,Z3620,Z3620⟩⟩,⟨⟨Z577,(R Z4935 u78 78),Z577,Z577⟩,⟨Z1714,(R (R (R Z5507 u56 56) u120 120) u127 127),Z1714,Z1714⟩,⟨Z2623,Z5978,Z2623,Z2623⟩,⟨Z3885,Z6790,Z3885,Z3885⟩⟩,⟨⟨(R u84 Z891 84),(R (R Z5020 u78 78) u127 127),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R Z1870 u108 108),Z5590,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u121 Z2957 121),Z6192,(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨(R Z4368 u127 127),Z6941,(R Z4368 u127 127),(R Z4368 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4742 u12 12) u78 78),Z7295,(R u65 Z30 65)⟩,⟨(R u71 Z1171 71),(R (R (R Z5337 u56 56) u93 93) u120 120),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2189,(R (R Z5714 u56 56) u120 120),Z2189,Z2189⟩,⟨Z3427,(R Z6468 u99 99),Z3427,Z3427⟩⟩,⟨⟨(R u8 (R u7 Z344 7) 8),(R Z4843 u12 12),(R (R Z7714 u99 99) u108 108),(R u8 (R u7 Z344 7) 8)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5429 u93 93),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2454,Z5817,Z2454,Z2454⟩,⟨Z3710,(R Z6698 u108 108),Z3710,Z3710⟩⟩,⟨⟨(R (R Z650 u78 78) u93 93),(R Z4956 u78 78),(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨Z1755,(R Z5527 u93 93),Z1755,Z1755⟩,⟨Z2669,Z6020,Z2669,Z2669⟩,⟨(R Z4014 u12 12),Z6837,(R Z4014 u12 12),(R Z4014 u12 12)⟩⟩,⟨⟨(R (R Z943 u3 3) u23 23),(R (R (R Z5044 u56 56) u78 78) u120 120),(R (R Z943 u3 3) u23 23),(R (R Z943 u3 3) u23 23)⟩,⟨(R u54 Z1927 54),Z5610,(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨(R u57 Z3022 57),Z6260,(R u57 Z3022 57),(R u57 Z3022 57)⟩,⟨Z4430,(R Z7027 u108 108),Z4430,Z4430⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4786 u12 12),(R Z7407 u108 108),(R u65 Z63 65)⟩,⟨(R u121 Z1270 121),Z5357,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2245,(R Z5746 u127 127),Z2245,Z2245⟩,⟨Z3498,(R Z6520 u108 108),Z3498,Z3498⟩⟩,⟨⟨Z459,(R Z4862 u12 12),(R Z7792 u108 108),Z459⟩,⟨(R Z1604 u127 127),(R (R Z5461 u56 56) u120 120),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R Z2502 u108 108),(R (R Z5844 u56 56) u120 120),(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨Z3762,Z6731,Z3762,Z3762⟩⟩,⟨⟨(R u71 Z748 71),(R (R (R Z4978 u78 78) u93 93) u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1818,(R (R Z5550 u93 93) u127 127),Z1818,Z1818⟩,⟨(R u54 Z2726 54),Z6058,(R u54 Z2726 54),(R u54 Z2726 54)⟩,⟨(R Z4092 u78 78),(R Z6866 u99 99),(R Z4092 u78 78),(R Z4092 u78 78)⟩⟩,⟨⟨(R u84 Z1008 84),(R Z5227 u93 93),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R Z1976 u118 118),(R Z5634 u117 117),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6318,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,⟨Z4518,(R Z7075 u99 99),Z4518,Z4518⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z4806 u12 12),(R Z7471 u99 99),(R u84 Z183 84)⟩,⟨Z1358,Z5384,Z1358,Z1358⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5770 u117 117),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3572,Z6598,Z3572,Z3572⟩⟩,⟨⟨(R (R (R Z515 u3 3) u12 12) u15 15),(R (R Z4885 u12 12) u117 117),(R Z7824 u99 99),(R (R (R Z515 u3 3) u12 12) u15 15)⟩,⟨(R u92 Z1649 92),(R Z5487 u127 127),(R u92 Z1649 92),(R u92 Z1649 92)⟩,⟨(R u54 Z2572 54),(R (R (R Z5867 u56 56) u120 120) u127 127),(R u54 Z2572 54),(R u54 Z2572 54)⟩,⟨Z3854,(R Z6760 u108 108),Z3854,Z3854⟩⟩,⟨⟨(R Z809 u72 72),(R Z4996 u78 78),(R Z809 u72 72),(R Z809 u72 72)⟩,⟨Z1834,(R (R (R Z5574 u56 56) u93 93) u120 120),Z1834,Z1834⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),Z6114,(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩,⟨Z4278,Z6890,Z4278,Z4278⟩⟩,⟨⟨(R (R Z1073 u93 93) u117 117),Z5275,(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R (R Z2081 u72 72) u120 120),Z5654,(R (R Z2081 u72 72) u120 120),(R (R Z2081 u72 72) u120 120)⟩,⟨(R u126 (R Z3210 u118 118) 126),Z6352,(R u126 (R Z3210 u118 118) 126),(R u126 (R Z3210 u118 118) 126)⟩,⟨Z4602,(R (R Z7154 u99 99) u108 108),Z4602,Z4602⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4716 u117 117),Z7263,(R u1 Z17 1)⟩,⟨Z1119,Z5320,Z1119,Z1119⟩,⟨Z2151,Z5691,Z2151,Z2151⟩,⟨Z3337,(R Z6422 u99 99),Z3337,Z3337⟩⟩,⟨⟨(R u71 Z331 71),(R Z4831 u12 12),(R Z7627 u108 108),(R u71 Z331 71)⟩,⟨(R u92 (R u84 Z1435 84) 92),(R (R (R Z5416 u56 56) u120 120) u127 127),(R u92 (R u84 Z1435 84) 92),(R u92 (R u84 Z1435 84) 92)⟩,⟨(R (R Z2423 u15 15) u39 39),(R Z5798 u117 117),(R (R Z2423 u15 15) u39 39),(R (R Z2423 u15 15) u39 39)⟩,⟨Z3642,Z6668,Z3642,Z3642⟩⟩,⟨⟨(R u92 Z584 92),(R Z4940 u78 78),(R u92 Z584 92),(R u92 Z584 92)⟩,⟨Z1739,(R Z5511 u93 93),Z1739,Z1739⟩,⟨Z2637,Z5988,Z2637,Z2637⟩,⟨(R Z3982 u12 12),Z6801,(R Z3982 u12 12),(R Z3982 u12 12)⟩⟩,⟨⟨(R u84 Z902 84),(R (R (R Z5026 u56 56) u78 78) u120 120),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1888,(R Z5597 u127 127),Z1888,Z1888⟩,⟨(R u121 Z2961 121),(R Z6208 u99 99),(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨(R Z4382 u93 93),(R Z6967 u108 108),(R Z4382 u93 93),(R Z4382 u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4746 u12 12) u78 78),Z7308,(R u65 Z34 65)⟩,⟨Z1177,Z5342,Z1177,Z1177⟩,⟨Z2200,(R (R Z5722 u56 56) u120 120),Z2200,Z2200⟩,⟨Z3445,Z6486,Z3445,Z3445⟩⟩,⟨⟨(R u1 Z396 1),(R Z4847 u12 12),(R Z7729 u108 108),(R u1 Z396 1)⟩,⟨Z1553,Z5433,Z1553,Z1553⟩,⟨Z2472,(R Z5827 u127 127),Z2472,Z2472⟩,⟨Z3725,Z6708,Z3725,Z3725⟩⟩,⟨⟨Z657,(R Z4961 u78 78),Z657,Z657⟩,⟨Z1759,(R Z5535 u93 93),Z1759,Z1759⟩,⟨Z2695,Z6028,Z2695,Z2695⟩,⟨(R (R Z4036 u12 12) u117 117),(R Z6852 u108 108),(R (R Z4036 u12 12) u117 117),(R (R Z4036 u12 12) u117 117)⟩⟩,⟨⟨(R u84 Z952 84),(R (R Z5050 u78 78) u127 127),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1951,Z5615,Z1951,Z1951⟩,⟨(R u57 Z3032 57),Z6276,(R u57 Z3032 57),(R u57 Z3032 57)⟩,⟨Z4452,Z7041,Z4452,Z4452⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4790 u12 12),(R Z7440 u108 108),(R u65 Z67 65)⟩,⟨(R Z1282 u93 93),Z5366,(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2253,(R (R (R Z5751 u56 56) u120 120) u127 127),Z2253,Z2253⟩,⟨Z3505,Z6530,Z3505,Z3505⟩⟩,⟨⟨Z476,(R Z4869 u12 12),(R Z7798 u99 99),Z476⟩,⟨(R (R Z1627 u28 28) u30 30),(R (R Z5470 u56 56) u120 120),(R (R Z1627 u28 28) u30 30),(R (R Z1627 u28 28) u30 30)⟩,⟨Z2507,(R (R Z5849 u117 117) u127 127),Z2507,Z2507⟩,⟨Z3787,(R Z6741 u99 99),Z3787,Z3787⟩⟩,⟨⟨Z758,(R Z4982 u78 78),Z758,Z758⟩,⟨Z1822,(R Z5557 u93 93),Z1822,Z1822⟩,⟨(R Z2745 u61 61),(R Z6074 u99 99),(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨(R Z4116 u78 78),(R Z6874 u108 108),(R Z4116 u78 78),(R Z4116 u78 78)⟩⟩,⟨⟨(R u92 (R u84 Z1013 84) 92),(R Z5243 u117 117),(R u92 (R u84 Z1013 84) 92),(R u92 (R u84 Z1013 84) 92)⟩,⟨(R u71 Z2018 71),(R (R Z5640 u56 56) u120 120),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u92 Z3115 92),Z6326,(R u92 Z3115 92),(R u92 Z3115 92)⟩,⟨Z4548,Z7095,Z4548,Z4548⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4812 u12 12) u127 127),Z7481,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u92 Z1370 92),Z5391,(R u92 Z1370 92),(R u92 Z1370 92)⟩,⟨Z2342,(R (R Z5776 u56 56) u120 120),Z2342,Z2342⟩,⟨Z3591,(R Z6616 u108 108),Z3591,Z3591⟩⟩,⟨⟨Z526,(R (R (R Z4891 u12 12) u56 56) u120 120),(R (R Z7829 u99 99) u108 108),Z526⟩,⟨(R u1 Z1663 1),Z5492,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2584 u58 58),(R (R Z5871 u117 117) u127 127),(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3861,Z6770,Z3861,Z3861⟩⟩,⟨⟨(R u1 Z817 1),(R Z5003 u78 78),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1838,(R (R (R Z5578 u56 56) u93 93) u120 120),Z1838,Z1838⟩,⟨(R u57 Z2941 57),Z6138,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨(R Z4310 u127 127),Z6895,(R Z4310 u127 127),(R Z4310 u127 127)⟩⟩,⟨⟨Z1077,Z5286,Z1077,Z1077⟩,⟨(R u57 Z2089 57),Z5663,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R Z3234 u61 61) u64 64),Z6366,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩,⟨Z4624,(R Z7163 u108 108),Z4624,Z4624⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4724 u56 56) u120 120),(R Z7276 u99 99),(R u65 Z21 65)⟩,⟨(R Z1127 u118 118),(R Z5326 u127 127),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R (R Z2162 u46 46) u58 58),Z5696,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3355,Z6440,Z3355,Z3355⟩⟩,⟨⟨(R u8 (R u7 Z336 7) 8),(R (R (R Z4835 u12 12) u56 56) u120 120),(R Z7663 u108 108),(R u8 (R u7 Z336 7) 8)⟩,⟨(R u92 Z1439 92),(R Z5420 u93 93),(R u92 Z1439 92),(R u92 Z1439 92)⟩,⟨Z2434,(R Z5806 u127 127),Z2434,Z2434⟩,⟨Z3651,Z6680,Z3651,Z3651⟩⟩,⟨⟨Z599,(R Z4945 u78 78),Z599,Z599⟩,⟨Z1744,(R Z5516 u93 93),Z1744,Z1744⟩,⟨(R Z2660 u99 99),Z6000,(R Z2660 u99 99),(R Z2660 u99 99)⟩,⟨(R Z3990 u12 12),Z6813,(R Z3990 u12 12),(R Z3990 u12 12)⟩⟩,⟨⟨Z907,(R Z5034 u78 78),Z907,Z907⟩,⟨Z1899,Z5602,Z1899,Z1899⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6226,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,⟨(R Z4400 u93 93),(R Z6978 u108 108),(R Z4400 u93 93),(R Z4400 u93 93)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4750 u12 12) u78 78) u127 127),Z7334,(R u1 Z38 1)⟩,⟨(R u84 Z1219 84),(R Z5348 u117 117),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R (R Z2236 u99 99) u108 108),(R (R Z5735 u56 56) u120 120),(R (R Z2236 u99 99) u108 108),(R (R Z2236 u99 99) u108 108)⟩,⟨Z3454,Z6502,Z3454,Z3454⟩⟩,⟨⟨(R u65 Z421 65),(R Z4852 u12 12),(R (R Z7778 u99 99) u108 108),(R u65 Z421 65)⟩,⟨Z1566,Z5438,Z1566,Z1566⟩,⟨(R (R Z2480 u46 46) u64 64),(R (R Z5834 u117 117) u127 127),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3737,Z6714,Z3737,Z3737⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z4965 u78 78) u127 127),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1763,(R (R (R Z5539 u56 56) u93 93) u120 120),Z1763,Z1763⟩,⟨Z2706,Z6038,Z2706,Z2706⟩,⟨(R (R Z4048 u12 12) u127 127),(R Z6856 u99 99),(R (R Z4048 u12 12) u127 127),(R (R Z4048 u12 12) u127 127)⟩⟩,⟨⟨(R u92 (R u84 Z998 84) 92),(R (R (R (R Z5055 u56 56) u78 78) u120 120) u127 127),(R u92 (R u84 Z998 84) 92),(R u92 (R u84 Z998 84) 92)⟩,⟨Z1961,(R (R Z5622 u56 56) u120 120),Z1961,Z1961⟩,⟨(R u121 Z3048 121),Z6292,(R u121 Z3048 121),(R u121 Z3048 121)⟩,⟨(R Z4466 u127 127),Z7054,(R Z4466 u127 127),(R Z4466 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4795 u12 12) u117 117),Z7458,(R u65 Z71 65)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5372 u127 127),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R Z2265 u12 12),(R (R Z5758 u56 56) u120 120),(R Z2265 u12 12),(R Z2265 u12 12)⟩,⟨Z3522,Z6580,Z3522,Z3522⟩⟩,⟨⟨(R Z487 u78 78),(R (R Z4875 u12 12) u127 127),(R Z7802 u99 99),(R Z487 u78 78)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5475,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2541 121),(R (R Z5854 u56 56) u120 120),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3821,Z6746,Z3821,Z3821⟩⟩,⟨⟨(R (R Z781 u12 12) u15 15),(R Z4986 u78 78),(R (R Z781 u12 12) u15 15),(R (R Z781 u12 12) u15 15)⟩,⟨Z1826,(R (R Z5562 u93 93) u117 117),Z1826,Z1826⟩,⟨(R u62 (R u54 Z2789 54) 62),Z6082,(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩,⟨Z4202,(R Z6879 u108 108),Z4202,Z4202⟩⟩,⟨⟨(R u84 Z1019 84),(R (R Z5255 u56 56) u120 120),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z2041,Z5645,Z2041,Z2041⟩,⟨(R u126 Z3198 126),(R Z6334 u108 108),(R u126 Z3198 126),(R u126 Z3198 126)⟩,⟨Z4560,Z7119,Z4560,Z4560⟩⟩⟩,⟨⟨⟨(R Z272 u5 5),(R (R Z4816 u12 12) u93 93),Z7513,(R Z272 u5 5)⟩,⟨Z1393,(R Z5396 u127 127),Z1393,Z1393⟩,⟨Z2347,(R (R (R Z5783 u56 56) u117 117) u120 120),Z2347,Z2347⟩,⟨Z3608,(R Z6636 u99 99),Z3608,Z3608⟩⟩,⟨⟨Z540,(R (R (R Z4900 u12 12) u117 117) u127 127),(R Z7844 u108 108),Z540⟩,⟨(R u1 Z1678 1),(R Z5498 u127 127),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R Z2607 u118 118),Z5958,(R Z2607 u118 118),(R Z2607 u118 118)⟩,⟨Z3866,(R Z6775 u108 108),Z3866,Z3866⟩⟩,⟨⟨(R u65 Z847 65),(R (R (R Z5009 u56 56) u78 78) u120 120),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1857,(R (R Z5582 u93 93) u117 117),Z1857,Z1857⟩,⟨(R u121 Z2949 121),Z6164,(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨Z4326,Z6899,Z4326,Z4326⟩⟩,⟨⟨(R u54 Z1083 54),(R (R Z5300 u56 56) u120 120),(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨(R u121 Z2112 121),Z5670,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R (R Z3315 u120 120) u127 127),(R Z6386 u108 108),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩,⟨(R Z4648 u127 127),Z7176,(R Z4648 u127 127),(R Z4648 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z4737 u12 12) u78 78) u93 93),Z7284,(R u65 Z26 65)⟩,⟨(R u71 Z1163 71),(R Z5330 u93 93),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2185 u108 108),(R (R Z5705 u56 56) u120 120),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3413,Z6448,Z3413,Z3413⟩⟩,⟨⟨(R u8 (R u7 Z340 7) 8),(R Z4839 u12 12),(R Z7701 u108 108),(R u8 (R u7 Z340 7) 8)⟩,⟨Z1464,(R Z5425 u93 93),Z1464,Z1464⟩,⟨(R Z2450 u127 127),(R (R (R Z5811 u56 56) u117 117) u120 120),(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨Z3668,(R Z6690 u108 108),Z3668,Z3668⟩⟩,⟨⟨(R (R Z625 u5 5) u15 15),(R (R Z4951 u78 78) u127 127),(R (R Z625 u5 5) u15 15),(R (R Z625 u5 5) u15 15)⟩,⟨Z1751,(R (R Z5520 u93 93) u127 127),Z1751,Z1751⟩,⟨(R Z2664 u99 99),Z6010,(R Z2664 u99 99),(R Z2664 u99 99)⟩,⟨(R Z4000 u12 12),Z6831,(R Z4000 u12 12),(R Z4000 u12 12)⟩⟩,⟨⟨Z917,(R (R (R Z5039 u56 56) u78 78) u120 120),Z917,Z917⟩,⟨(R Z1921 u117 117),Z5606,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨Z3018,Z6240,Z3018,Z3018⟩,⟨(R Z4414 u93 93),(R Z7005 u108 108),(R Z4414 u93 93),(R Z4414 u93 93)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z4781 u12 12) u56 56) u120 120),(R Z7366 u108 108),(R u1 Z43 1)⟩,⟨(R u57 Z1242 57),Z5353,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2240 u99 99) u108 108),Z5741,(R (R Z2240 u99 99) u108 108),(R (R Z2240 u99 99) u108 108)⟩,⟨Z3470,Z6512,Z3470,Z3470⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4858 u12 12) u127 127),(R Z7783 u108 108),(R u65 Z428 65)⟩,⟨(R Z1600 u93 93),(R Z5442 u127 127),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2490,(R Z5839 u117 117),Z2490,Z2490⟩,⟨Z3756,Z6723,Z3756,Z3756⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z4969 u78 78) u93 93),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R Z1788 u3 3) u39 39),(R Z5543 u93 93),(R (R Z1788 u3 3) u39 39),(R (R Z1788 u3 3) u39 39)⟩,⟨(R Z2713 u120 120),Z6048,(R Z2713 u120 120),(R Z2713 u120 120)⟩,⟨(R Z4072 u78 78),Z6861,(R Z4072 u78 78),(R Z4072 u78 78)⟩⟩,⟨⟨(R u92 (R u84 Z1004 84) 92),(R Z5218 u117 117),(R u92 (R u84 Z1004 84) 92),(R u92 (R u84 Z1004 84) 92)⟩,⟨(R Z1971 u118 118),(R (R Z5629 u56 56) u120 120),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R Z3069 u127 127),Z6306,(R Z3069 u127 127),(R Z3069 u127 127)⟩,⟨(R (R Z4502 u56 56) u120 120),(R Z7061 u99 99),(R (R Z4502 u56 56) u120 120),(R (R Z4502 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4799 u12 12) u93 93),Z7466,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u92 Z1328 92),Z5377,(R u92 Z1328 92),(R u92 Z1328 92)⟩,⟨Z2310,Z5766,Z2310,Z2310⟩,⟨Z3564,Z6590,Z3564,Z3564⟩⟩,⟨⟨(R Z491 u78 78),(R Z4881 u12 12),(R Z7813 u108 108),(R Z491 u78 78)⟩,⟨Z1640,Z5483,Z1640,Z1640⟩,⟨(R Z2556 u117 117),(R (R (R Z5861 u56 56) u120 120) u127 127),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3830,Z6756,Z3830,Z3830⟩⟩,⟨⟨Z803,(R (R Z4990 u78 78) u127 127),Z803,Z803⟩,⟨Z1830,(R (R Z5568 u93 93) u117 117),Z1830,Z1830⟩,⟨Z2836,Z6094,Z2836,Z2836⟩,⟨Z4248,Z6886,Z4248,Z4248⟩⟩,⟨⟨(R (R Z1046 u5 5) u23 23),Z5266,(R (R Z1046 u5 5) u23 23),(R (R Z1046 u5 5) u23 23)⟩,⟨Z2067,(R (R Z5649 u117 117) u127 127),Z2067,Z2067⟩,⟨(R u126 Z3203 126),Z6342,(R u126 Z3203 126),(R u126 Z3203 126)⟩,⟨(R Z4586 u127 127),Z7142,(R Z4586 u127 127),(R Z4586 u127 127)⟩⟩⟩,⟨⟨⟨(R Z296 u72 72),(R (R (R Z4822 u12 12) u93 93) u117 117),(R Z7598 u99 99),(R Z296 u72 72)⟩,⟨(R u92 Z1426 92),Z5401,(R u92 Z1426 92),(R u92 Z1426 92)⟩,⟨(R u126 Z2386 126),(R Z5788 u127 127),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3615,(R Z6646 u99 99),Z3615,Z3615⟩⟩,⟨⟨Z545,(R Z4928 u78 78),Z7852,Z545⟩,⟨(R u65 Z1703 65),(R (R (R Z5503 u56 56) u117 117) u120 120),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2613,Z5970,Z2613,Z2613⟩,⟨Z3881,(R Z6786 u99 99),Z3881,Z3881⟩⟩,⟨⟨Z859,(R Z5013 u78 78),Z859,Z859⟩,⟨(R (R Z1866 u99 99) u108 108),(R (R Z5586 u93 93) u127 127),(R (R Z1866 u99 99) u108 108),(R (R Z1866 u99 99) u108 108)⟩,⟨(R u121 Z2953 121),Z6176,(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨(R Z4354 u117 117),Z6923,(R Z4354 u117 117),(R Z4354 u117 117)⟩⟩,⟨⟨Z1104,(R (R Z5309 u117 117) u127 127),Z1104,Z1104⟩,⟨(R u121 Z2121 121),(R Z5676 u117 117),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3321,Z6398,Z3321,Z3321⟩,⟨(R (R Z4684 u56 56) u120 120),(R Z7211 u108 108),(R (R Z4684 u56 56) u120 120),(R (R Z4684 u56 56) u120 120)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4702,(R Z7258 u99 99),(R u1 Z7 1)⟩,⟨Z1113,Z5316,Z1113,Z1113⟩,⟨Z2131,Z5682,Z2131,Z2131⟩,⟨Z3327,Z6414,Z3327,Z3327⟩⟩,⟨⟨(R u71 Z328 71),(R Z4827 u12 12),(R (R Z7614 u99 99) u108 108),(R u71 Z328 71)⟩,⟨(R u92 (R u84 Z1431 84) 92),(R (R Z5409 u56 56) u120 120),(R u92 (R u84 Z1431 84) 92),(R u92 (R u84 Z1431 84) 92)⟩,⟨Z2404,Z5794,Z2404,Z2404⟩,⟨Z3632,Z6656,Z3632,Z3632⟩⟩,⟨⟨(R u92 Z578 92),(R Z4937 u78 78),(R u92 Z578 92),(R u92 Z578 92)⟩,⟨Z1726,(R Z5508 u127 127),Z1726,Z1726⟩,⟨Z2632,Z5980,Z2632,Z2632⟩,⟨Z3886,Z6791,Z3886,Z3886⟩⟩,⟨⟨(R u84 Z894 84),(R Z5021 u78 78),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1871,Z5591,Z1871,Z1871⟩,⟨(R u121 Z2958 121),Z6200,(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨(R Z4372 u93 93),(R Z6942 u108 108),(R Z4372 u93 93),(R Z4372 u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4743 u12 12) u78 78),Z7298,(R u65 Z31 65)⟩,⟨(R u71 Z1172 71),(R (R Z5339 u93 93) u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2194,Z5715,Z2194,Z2194⟩,⟨Z3428,Z6472,Z3428,Z3428⟩⟩,⟨⟨Z387,(R Z4844 u12 12),(R Z7715 u99 99),Z387⟩,⟨(R u126 Z1541 126),(R (R Z5430 u93 93) u127 127),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2459,(R (R Z5820 u56 56) u120 120),Z2459,Z2459⟩,⟨Z3713,(R Z6700 u108 108),Z3713,Z3713⟩⟩,⟨⟨(R Z651 u93 93),(R Z4958 u78 78),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1756,(R (R Z5531 u93 93) u127 127),Z1756,Z1756⟩,⟨Z2674,Z6022,Z2674,Z2674⟩,⟨(R Z4020 u12 12),Z6848,(R Z4020 u12 12),(R Z4020 u12 12)⟩⟩,⟨⟨(R u84 Z947 84),(R Z5045 u78 78),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u54 Z1930 54),Z5611,(R u54 Z1930 54),(R u54 Z1930 54)⟩,⟨(R u57 Z3029 57),Z6264,(R u57 Z3029 57),(R u57 Z3029 57)⟩,⟨Z4434,(R Z7032 u108 108),Z4434,Z4434⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4787 u12 12),(R Z7419 u108 108),(R u65 Z64 65)⟩,⟨(R u121 Z1271 121),(R (R Z5360 u56 56) u120 120),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2247,(R (R (R Z5747 u56 56) u117 117) u120 120),Z2247,Z2247⟩,⟨Z3500,Z6524,Z3500,Z3500⟩⟩,⟨⟨(R Z461 u12 12),(R (R (R Z4865 u12 12) u56 56) u120 120),(R Z7793 u108 108),(R Z461 u12 12)⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z5463 u127 127),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R Z2503 u108 108),Z5845,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3763,Z6733,Z3763,Z3763⟩⟩,⟨⟨(R u71 Z749 71),(R Z4979 u78 78),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1819,(R Z5551 u93 93),Z1819,Z1819⟩,⟨(R u54 Z2729 54),Z6060,(R u54 Z2729 54),(R u54 Z2729 54)⟩,⟨(R (R Z4108 u78 78) u117 117),(R Z6867 u99 99),(R (R Z4108 u78 78) u117 117),(R (R Z4108 u78 78) u117 117)⟩⟩,⟨⟨(R u84 Z1009 84),(R (R Z5231 u93 93) u117 117),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R u71 Z2007 71),(R (R Z5635 u56 56) u120 120),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),Z6320,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩,⟨(R (R Z4542 u56 56) u120 120),(R Z7078 u108 108),(R (R Z4542 u56 56) u120 120),(R (R Z4542 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨(R u84 Z187 84),(R Z4808 u12 12),(R Z7472 u99 99),(R u84 Z187 84)⟩,⟨Z1361,(R (R Z5387 u56 56) u120 120),Z1361,Z1361⟩,⟨Z2332,(R (R Z5771 u56 56) u120 120),Z2332,Z2332⟩,⟨Z3574,Z6600,Z3574,Z3574⟩⟩,⟨⟨(R (R (R Z518 u3 3) u12 12) u15 15),(R (R (R Z4886 u12 12) u56 56) u120 120),(R Z7825 u99 99),(R (R (R Z518 u3 3) u12 12) u15 15)⟩,⟨(R u92 Z1651 92),Z5489,(R u92 Z1651 92),(R u92 Z1651 92)⟩,⟨(R u54 Z2573 54),(R Z5868 u127 127),(R u54 Z2573 54),(R u54 Z2573 54)⟩,⟨Z3858,Z6761,Z3858,Z3858⟩⟩,⟨⟨(R (R Z810 u72 72) u78 78),(R (R (R Z4999 u56 56) u78 78) u120 120),(R (R Z810 u72 72) u78 78),(R (R Z810 u72 72) u78 78)⟩,⟨Z1835,(R Z5575 u93 93),Z1835,Z1835⟩,⟨(R (R Z2876 u120 120) u127 127),Z6118,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩,⟨(R (R Z4302 u56 56) u120 120),Z6892,(R (R Z4302 u56 56) u120 120),(R (R Z4302 u56 56) u120 120)⟩⟩,⟨⟨(R (R Z1074 u93 93) u117 117),Z5280,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R (R Z2082 u72 72) u120 120),Z5656,(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,⟨Z3231,Z6356,Z3231,Z3231⟩,⟨(R (R Z4610 u56 56) u120 120),(R Z7155 u99 99),(R (R Z4610 u56 56) u120 120),(R (R Z4610 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R (R Z4718 u117 117) u127 127),(R Z7268 u108 108),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R Z1124 u118 118),(R Z5323 u117 117),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z5692 u127 127),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3341,(R Z6424 u99 99),Z3341,Z3341⟩⟩,⟨⟨(R u71 Z332 71),(R Z4832 u12 12),Z7630,(R u71 Z332 71)⟩,⟨(R u92 Z1436 92),(R Z5417 u127 127),(R u92 Z1436 92),(R u92 Z1436 92)⟩,⟨(R (R Z2427 u15 15) u39 39),(R (R Z5799 u56 56) u120 120),(R (R Z2427 u15 15) u39 39),(R (R Z2427 u15 15) u39 39)⟩,⟨Z3644,Z6672,Z3644,Z3644⟩⟩,⟨⟨(R u92 Z586 92),(R Z4941 u78 78),(R u92 Z586 92),(R u92 Z586 92)⟩,⟨Z1740,(R Z5512 u93 93),Z1740,Z1740⟩,⟨Z2643,Z5994,Z2643,Z2643⟩,⟨(R Z3984 u12 12),(R Z6802 u108 108),(R Z3984 u12 12),(R Z3984 u12 12)⟩⟩,⟨⟨(R u84 Z903 84),(R (R Z5028 u78 78) u127 127),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R (R Z1893 u5 5) u39 39),Z5598,(R (R Z1893 u5 5) u39 39),(R (R Z1893 u5 5) u39 39)⟩,⟨(R u121 Z2962 121),Z6212,(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨(R Z4386 u93 93),Z6971,(R Z4386 u93 93),(R Z4386 u93 93)⟩⟩⟩,⟨⟨⟨Z35,(R (R (R Z4747 u12 12) u78 78) u117 117),Z7320,Z35⟩,⟨Z1182,Z5344,Z1182,Z1182⟩,⟨Z2207,(R (R Z5729 u56 56) u120 120),Z2207,Z2207⟩,⟨Z3446,Z6488,Z3446,Z3446⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4848 u12 12) u127 127),(R Z7769 u99 99),(R u1 Z398 1)⟩,⟨Z1554,Z5434,Z1554,Z1554⟩,⟨(R (R Z2475 u46 46) u64 64),(R (R Z5829 u56 56) u120 120),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3729,Z6710,Z3729,Z3729⟩⟩,⟨⟨Z663,(R (R Z4962 u78 78) u117 117),Z663,Z663⟩,⟨Z1760,(R Z5536 u93 93),Z1760,Z1760⟩,⟨(R u84 Z2696 84),Z6030,(R u84 Z2696 84),(R u84 Z2696 84)⟩,⟨(R (R (R Z4038 u12 12) u56 56) u120 120),Z6853,(R (R (R Z4038 u12 12) u56 56) u120 120),(R (R (R Z4038 u12 12) u56 56) u120 120)⟩⟩,⟨⟨Z958,(R (R (R (R Z5051 u56 56) u78 78) u117 117) u120 120),Z958,Z958⟩,⟨Z1952,(R Z5616 u127 127),Z1952,Z1952⟩,⟨(R u57 Z3033 57),(R Z6280 u108 108),(R u57 Z3033 57),(R u57 Z3033 57)⟩,⟨(R Z4456 u117 117),Z7044,(R Z4456 u117 117),(R Z4456 u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4791 u12 12),Z7442,(R u65 Z68 65)⟩,⟨Z1288,Z5367,Z1288,Z1288⟩,⟨Z2254,(R Z5752 u127 127),Z2254,Z2254⟩,⟨Z3506,Z6532,Z3506,Z3506⟩⟩,⟨⟨Z481,(R Z4870 u12 12),(R (R Z7799 u99 99) u108 108),Z481⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5471,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2509 57),(R (R Z5850 u56 56) u120 120),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3789,Z6743,Z3789,Z3789⟩⟩,⟨⟨(R u8 Z772 8),(R Z4983 u78 78),(R u8 Z772 8),(R u8 Z772 8)⟩,⟨Z1823,(R (R Z5558 u93 93) u127 127),Z1823,Z1823⟩,⟨(R u62 (R u54 Z2777 54) 62),(R Z6076 u99 99),(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩,⟨(R (R Z4118 u78 78) u127 127),Z6875,(R (R Z4118 u78 78) u127 127),(R (R Z4118 u78 78) u127 127)⟩⟩,⟨⟨(R u92 (R u84 Z1014 84) 92),(R (R Z5244 u56 56) u120 120),(R u92 (R u84 Z1014 84) 92),(R u92 (R u84 Z1014 84) 92)⟩,⟨(R u71 Z2019 71),Z5641,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R Z3118 u108 108),Z6328,(R Z3118 u108 108),(R Z3118 u108 108)⟩,⟨(R Z4550 u127 127),Z7107,(R Z4550 u127 127),(R Z4550 u127 127)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4813 u12 12) u93 93),(R Z7484 u108 108),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u92 Z1372 92),Z5392,(R u92 Z1372 92),(R u92 Z1372 92)⟩,⟨Z2344,(R Z5778 u127 127),Z2344,Z2344⟩,⟨Z3593,Z6622,Z3593,Z3593⟩⟩,⟨⟨Z529,(R (R Z4893 u12 12) u127 127),(R Z7830 u99 99),Z529⟩,⟨(R u1 Z1666 1),(R Z5495 u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2589,(R (R (R Z5872 u56 56) u120 120) u127 127),Z2589,Z2589⟩,⟨Z3862,Z6771,Z3862,Z3862⟩⟩,⟨⟨(R u1 Z823 1),(R Z5005 u78 78),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1839,(R Z5579 u93 93),Z1839,Z1839⟩,⟨(R u57 Z2946 57),(R Z6142 u99 99),(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨Z4318,Z6896,Z4318,Z4318⟩⟩,⟨⟨Z1079,(R (R Z5289 u56 56) u120 120),Z1079,Z1079⟩,⟨(R u57 Z2091 57),Z5665,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R (R Z3235 u61 61) u64 64),Z6368,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩,⟨(R (R Z4640 u56 56) u120 120),(R Z7167 u108 108),(R (R Z4640 u56 56) u120 120),(R (R Z4640 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4730 u127 127),(R Z7277 u99 99),(R u65 Z22 65)⟩,⟨(R Z1128 u118 118),(R Z5327 u93 93),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2171,(R (R Z5699 u56 56) u120 120),Z2171,Z2171⟩,⟨Z3359,Z6442,Z3359,Z3359⟩⟩,⟨⟨(R u8 (R u7 Z337 7) 8),(R Z4836 u12 12),(R (R Z7669 u99 99) u108 108),(R u8 (R u7 Z337 7) 8)⟩,⟨(R u92 (R u84 Z1440 84) 92),(R Z5421 u93 93),(R u92 (R u84 Z1440 84) 92),(R u92 (R u84 Z1440 84) 92)⟩,⟨Z2438,(R (R Z5808 u56 56) u120 120),Z2438,Z2438⟩,⟨Z3656,Z6682,Z3656,Z3656⟩⟩,⟨⟨Z609,(R Z4946 u78 78),Z609,Z609⟩,⟨Z1746,(R (R Z5517 u93 93) u117 117),Z1746,Z1746⟩,⟨Z2661,(R Z6002 u99 99),Z2661,Z2661⟩,⟨(R Z3992 u12 12),(R Z6814 u108 108),(R Z3992 u12 12),(R Z3992 u12 12)⟩⟩,⟨⟨Z908,(R (R Z5035 u78 78) u127 127),Z908,Z908⟩,⟨Z1902,Z5603,Z1902,Z1902⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6232,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,⟨(R (R Z4406 u93 93) u117 117),Z6983,(R (R Z4406 u93 93) u117 117),(R (R Z4406 u93 93) u117 117)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4775 u12 12),(R Z7339 u108 108),(R u1 Z39 1)⟩,⟨(R (R Z1232 u72 72) u120 120),(R (R Z5349 u56 56) u120 120),(R (R Z1232 u72 72) u120 120),(R (R Z1232 u72 72) u120 120)⟩,⟨(R (R Z2237 u99 99) u108 108),Z5736,(R (R Z2237 u99 99) u108 108),(R (R Z2237 u99 99) u108 108)⟩,⟨Z3456,Z6504,Z3456,Z3456⟩⟩,⟨⟨(R u65 Z422 65),(R Z4853 u12 12),(R Z7779 u99 99),(R u65 Z422 65)⟩,⟨(R (R Z1574 u15 15) u23 23),(R Z5439 u117 117),(R (R Z1574 u15 15) u23 23),(R (R Z1574 u15 15) u23 23)⟩,⟨Z2482,(R (R Z5835 u56 56) u120 120),Z2482,Z2482⟩,⟨Z3739,Z6715,Z3739,Z3739⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4966 u78 78) u93 93),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1764,(R Z5540 u93 93),Z1764,Z1764⟩,⟨(R u84 Z2707 84),Z6040,(R u84 Z2707 84),(R u84 Z2707 84)⟩,⟨(R Z4058 u78 78),Z6857,(R Z4058 u78 78),(R Z4058 u78 78)⟩⟩,⟨⟨(R u84 Z1000 84),(R (R Z5056 u78 78) u127 127),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z1963,(R Z5624 u127 127),Z1963,Z1963⟩,⟨(R u121 Z3058 121),Z6296,(R u121 Z3058 121),(R u121 Z3058 121)⟩,⟨(R Z4468 u127 127),Z7056,(R Z4468 u127 127),(R Z4468 u127 127)⟩⟩⟩,⟨⟨⟨Z87,(R (R (R Z4796 u12 12) u56 56) u120 120),Z7459,Z87⟩,⟨(R (R Z1312 u28 28) u58 58),Z5374,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R Z2266 u12 12),Z5759,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z3524,Z6584,Z3524,Z3524⟩⟩,⟨⟨(R Z488 u78 78),(R Z4876 u12 12),(R Z7808 u108 108),(R Z488 u78 78)⟩,⟨(R u92 Z1633 92),(R (R Z5478 u56 56) u120 120),(R u92 Z1633 92),(R u92 Z1633 92)⟩,⟨(R u121 Z2542 121),(R (R (R Z5857 u56 56) u117 117) u120 120),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3823,Z6748,Z3823,Z3823⟩⟩,⟨⟨Z790,(R (R Z4987 u78 78) u117 117),Z790,Z790⟩,⟨Z1827,(R (R (R Z5563 u56 56) u93 93) u120 120),Z1827,Z1827⟩,⟨(R u62 (R u54 Z2790 54) 62),Z6084,(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩,⟨(R Z4240 u117 117),Z6881,(R Z4240 u117 117),(R Z4240 u117 117)⟩⟩,⟨⟨Z1023,Z5261,Z1023,Z1023⟩,⟨(R u8 Z2048 8),(R Z5646 u127 127),(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨(R u126 Z3199 126),(R Z6336 u108 108),(R u126 Z3199 126),(R u126 Z3199 126)⟩,⟨Z4562,(R Z7124 u108 108),Z4562,Z4562⟩⟩⟩,⟨⟨⟨Z292,(R (R Z4818 u12 12) u93 93),(R Z7518 u108 108),Z292⟩,⟨(R u92 (R u84 Z1422 84) 92),Z5397,(R u92 (R u84 Z1422 84) 92),(R u92 (R u84 Z1422 84) 92)⟩,⟨(R u126 Z2377 126),(R Z5784 u117 117),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3609,(R (R Z6638 u99 99) u108 108),Z3609,Z3609⟩⟩,⟨⟨Z541,(R (R (R Z4901 u12 12) u56 56) u120 120),(R Z7845 u108 108),Z541⟩,⟨(R u65 Z1692 65),(R Z5499 u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2608 u118 118),Z5962,(R Z2608 u118 118),(R Z2608 u118 118)⟩,⟨Z3868,Z6777,Z3868,Z3868⟩⟩,⟨⟨(R u65 Z849 65),(R Z5010 u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1860,(R (R (R Z5583 u93 93) u117 117) u127 127),Z1860,Z1860⟩,⟨(R u121 Z2950 121),Z6166,(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨Z4334,Z6900,Z4334,Z4334⟩⟩,⟨⟨Z1088,Z5301,Z1088,Z1088⟩,⟨(R u121 Z2115 121),(R Z5671 u127 127),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3317,Z6392,Z3317,Z3317⟩,⟨(R (R Z4662 u56 56) u120 120),(R Z7184 u108 108),(R (R Z4662 u56 56) u120 120),(R (R Z4662 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4738 u12 12) u78 78),(R Z7287 u108 108),(R u65 Z27 65)⟩,⟨(R u71 Z1165 71),(R Z5332 u93 93),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2186 u108 108),(R (R (R Z5706 u56 56) u120 120) u127 127),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3422,Z6452,Z3422,Z3422⟩⟩,⟨⟨(R u8 (R u7 Z341 7) 8),(R Z4840 u12 12),(R Z7705 u99 99),(R u8 (R u7 Z341 7) 8)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5426 u93 93),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R Z2451 u127 127),(R (R Z5814 u56 56) u120 120),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3670,(R Z6692 u108 108),Z3670,Z3670⟩⟩,⟨⟨(R (R Z646 u78 78) u93 93),(R (R Z4952 u78 78) u93 93),(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨Z1752,(R Z5522 u93 93),Z1752,Z1752⟩,⟨(R Z2665 u99 99),Z6012,(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨(R Z4002 u12 12),(R Z6832 u99 99),(R Z4002 u12 12),(R Z4002 u12 12)⟩⟩,⟨⟨(R (R (R Z938 u3 3) u20 20) u23 23),(R (R Z5041 u78 78) u127 127),(R (R (R Z938 u3 3) u20 20) u23 23),(R (R (R Z938 u3 3) u20 20) u23 23)⟩,⟨(R Z1922 u117 117),(R Z5607 u127 127),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u57 Z3019 57),Z6244,(R u57 Z3019 57),(R u57 Z3019 57)⟩,⟨(R Z4416 u93 93),Z7007,(R Z4416 u93 93),(R Z4416 u93 93)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4783 u12 12) u127 127),(R Z7381 u99 99),(R u1 Z44 1)⟩,⟨(R u57 Z1248 57),Z5354,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2241 u99 99),(R Z5742 u127 127),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3471,Z6514,Z3471,Z3471⟩⟩,⟨⟨(R u65 Z431 65),(R Z4859 u12 12),(R Z7787 u108 108),(R u65 Z431 65)⟩,⟨(R (R Z1601 u93 93) u127 127),(R (R Z5451 u56 56) u120 120),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨Z2495,(R (R Z5840 u56 56) u120 120),Z2495,Z2495⟩,⟨Z3757,(R Z6724 u99 99),Z3757,Z3757⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4971 u78 78) u93 93),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1789 u3 3),(R Z5545 u93 93),(R Z1789 u3 3),(R Z1789 u3 3)⟩,⟨(R u54 Z2720 54),Z6050,(R u54 Z2720 54),(R u54 Z2720 54)⟩,⟨(R Z4082 u78 78),Z6862,(R Z4082 u78 78),(R Z4082 u78 78)⟩⟩,⟨⟨(R u92 (R u84 Z1005 84) 92),(R (R Z5219 u56 56) u120 120),(R u92 (R u84 Z1005 84) 92),(R u92 (R u84 Z1005 84) 92)⟩,⟨(R Z1973 u118 118),Z5630,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z3071,Z6308,Z3071,Z3071⟩,⟨(R (R Z4504 u56 56) u120 120),(R Z7064 u108 108),(R (R Z4504 u56 56) u120 120),(R (R Z4504 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨Z141,(R Z4800 u12 12),(R Z7468 u99 99),Z141⟩,⟨Z1339,(R (R Z5379 u56 56) u120 120),Z1339,Z1339⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z5767 u127 127),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3566,Z6592,Z3566,Z3566⟩⟩,⟨⟨(R Z492 u78 78),(R (R Z4882 u12 12) u127 127),(R Z7814 u108 108),(R Z492 u78 78)⟩,⟨(R u92 Z1643 92),(R Z5484 u117 117),(R u92 Z1643 92),(R u92 Z1643 92)⟩,⟨Z2560,(R Z5862 u127 127),Z2560,Z2560⟩,⟨Z3833,(R Z6757 u99 99),Z3833,Z3833⟩⟩,⟨⟨(R (R Z805 u72 72) u78 78),(R Z4992 u78 78),(R (R Z805 u72 72) u78 78),(R (R Z805 u72 72) u78 78)⟩,⟨Z1831,(R (R (R Z5569 u56 56) u93 93) u120 120),Z1831,Z1831⟩,⟨(R (R (R Z2848 u23 23) u39 39) u56 56),Z6100,(R (R (R Z2848 u23 23) u39 39) u56 56),(R (R (R Z2848 u23 23) u39 39) u56 56)⟩,⟨(R Z4250 u127 127),Z6887,(R Z4250 u127 127),(R Z4250 u127 127)⟩⟩,⟨⟨(R (R Z1047 u5 5) u23 23),(R Z5267 u127 127),(R (R Z1047 u5 5) u23 23),(R (R Z1047 u5 5) u23 23)⟩,⟨(R Z2078 u72 72),(R (R Z5650 u56 56) u120 120),(R Z2078 u72 72),(R Z2078 u72 72)⟩,⟨(R u126 Z3205 126),Z6344,(R u126 Z3205 126),(R u126 Z3205 126)⟩,⟨Z4590,(R Z7145 u99 99),Z4590,Z4590⟩⟩⟩,⟨⟨⟨(R u71 Z324 71),(R (R (R (R Z4823 u12 12) u56 56) u93 93) u120 120),(R Z7601 u108 108),(R u71 Z324 71)⟩,⟨(R u92 Z1427 92),Z5403,(R u92 Z1427 92),(R u92 Z1427 92)⟩,⟨(R u126 Z2388 126),Z5790,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3616,(R Z6648 u99 99),Z3616,Z3616⟩⟩,⟨⟨Z573,(R Z4929 u78 78),Z573,Z573⟩,⟨(R u65 Z1704 65),(R Z5504 u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2614,Z5972,Z2614,Z2614⟩,⟨Z3882,Z6787,Z3882,Z3882⟩⟩,⟨⟨Z864,(R Z5014 u78 78),Z864,Z864⟩,⟨(R Z1867 u99 99),Z5587,(R Z1867 u99 99),(R Z1867 u99 99)⟩,⟨(R u121 Z2954 121),Z6184,(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨(R (R Z4358 u56 56) u120 120),(R Z6928 u108 108),(R (R Z4358 u56 56) u120 120),(R (R Z4358 u56 56) u120 120)⟩⟩,⟨⟨Z1105,(R (R Z5310 u56 56) u120 120),Z1105,Z1105⟩,⟨(R u121 Z2123 121),(R (R Z5677 u56 56) u120 120),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3322,Z6400,Z3322,Z3322⟩,⟨Z4686,(R Z7220 u99 99),Z4686,Z4686⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4706 u127 127),(R Z7261 u108 108),(R u1 Z15 1)⟩,⟨Z1114,Z5317,Z1114,Z1114⟩,⟨Z2136,(R Z5686 u127 127),Z2136,Z2136⟩,⟨Z3331,Z6416,Z3331,Z3331⟩⟩,⟨⟨(R u71 Z329 71),(R Z4828 u12 12),(R Z7615 u99 99),(R u71 Z329 71)⟩,⟨(R u92 Z1432 92),(R (R (R Z5412 u56 56) u117 117) u120 120),(R u92 Z1432 92),(R u92 Z1432 92)⟩,⟨Z2407,(R Z5795 u127 127),Z2407,Z2407⟩,⟨Z3633,(R Z6660 u108 108),Z3633,Z3633⟩⟩,⟨⟨(R u92 Z580 92),(R (R Z4938 u78 78) u93 93),(R u92 Z580 92),(R u92 Z580 92)⟩,⟨Z1734,(R Z5509 u93 93),Z1734,Z1734⟩,⟨Z2634,Z5984,Z2634,Z2634⟩,⟨(R (R Z3974 u12 12) u78 78),Z6798,(R (R Z3974 u12 12) u78 78),(R (R Z3974 u12 12) u78 78)⟩⟩,⟨⟨Z897,(R Z5022 u78 78),Z897,Z897⟩,⟨Z1876,(R (R Z5595 u56 56) u120 120),Z1876,Z1876⟩,⟨(R u121 Z2959 121),Z6204,(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨(R Z4376 u93 93),Z6950,(R Z4376 u93 93),(R Z4376 u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4744 u12 12) u78 78),(R Z7300 u99 99),(R u65 Z32 65)⟩,⟨(R u71 Z1174 71),Z5340,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2196,(R Z5716 u127 127),Z2196,Z2196⟩,⟨Z3430,Z6476,Z3430,Z3430⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4845 u12 12) u117 117),(R Z7723 u108 108),(R u1 Z389 1)⟩,⟨(R u126 Z1544 126),Z5431,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2461,Z5821,Z2461,Z2461⟩,⟨Z3715,Z6702,Z3715,Z3715⟩⟩,⟨⟨Z653,(R Z4959 u78 78),Z653,Z653⟩,⟨Z1757,(R Z5532 u93 93),Z1757,Z1757⟩,⟨Z2680,Z6024,Z2680,Z2680⟩,⟨(R Z4022 u12 12),(R Z6849 u99 99),(R Z4022 u12 12),(R Z4022 u12 12)⟩⟩,⟨⟨(R u84 Z948 84),(R (R Z5046 u78 78) u127 127),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u54 Z1934 54),(R Z5613 u117 117),(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨(R u57 Z3030 57),(R Z6268 u99 99),(R u57 Z3030 57),(R u57 Z3030 57)⟩,⟨Z4440,Z7037,Z4440,Z4440⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4788 u12 12),(R Z7430 u108 108),(R u65 Z65 65)⟩,⟨(R u121 Z1276 121),Z5361,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2248,(R (R Z5749 u117 117) u127 127),Z2248,Z2248⟩,⟨Z3501,Z6526,Z3501,Z3501⟩⟩,⟨⟨(R Z462 u12 12),(R Z4866 u12 12),Z7794,(R Z462 u12 12)⟩,⟨Z1606,Z5465,Z1606,Z1606⟩,⟨(R Z2505 u108 108),(R (R (R Z5847 u56 56) u117 117) u120 120),(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨Z3764,Z6739,Z3764,Z3764⟩⟩,⟨⟨(R u71 Z751 71),(R Z4980 u78 78),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1820,(R (R Z5555 u93 93) u117 117),Z1820,Z1820⟩,⟨Z2732,Z6068,Z2732,Z2732⟩,⟨(R (R (R Z4110 u56 56) u78 78) u120 120),(R Z6870 u108 108),(R (R (R Z4110 u56 56) u78 78) u120 120),(R (R (R Z4110 u56 56) u78 78) u120 120)⟩⟩,⟨⟨(R u92 (R u84 Z1010 84) 92),(R (R (R Z5232 u56 56) u93 93) u120 120),(R u92 (R u84 Z1010 84) 92),(R u92 (R u84 Z1010 84) 92)⟩,⟨(R u71 Z2012 71),Z5636,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u92 Z3104 92),(R Z6322 u99 99),(R u92 Z3104 92),(R u92 Z3104 92)⟩,⟨(R (R Z4544 u56 56) u120 120),Z7083,(R (R Z4544 u56 56) u120 120),(R (R Z4544 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨(R Z189 u72 72),(R (R Z4809 u12 12) u117 117),(R Z7475 u108 108),(R Z189 u72 72)⟩,⟨(R Z1363 u28 28),Z5388,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2334,Z5772,Z2334,Z2334⟩,⟨Z3575,(R Z6602 u99 99),Z3575,Z3575⟩⟩,⟨⟨(R (R Z519 u3 3) u15 15),(R Z4887 u12 12),(R (R Z7827 u99 99) u108 108),(R (R Z519 u3 3) u15 15)⟩,⟨Z1656,(R Z5490 u117 117),Z1656,Z1656⟩,⟨Z2576,(R (R (R Z5869 u56 56) u117 117) u120 120),Z2576,Z2576⟩,⟨Z3859,Z6762,Z3859,Z3859⟩⟩,⟨⟨Z811,(R Z5000 u78 78),Z811,Z811⟩,⟨Z1836,(R (R Z5576 u93 93) u127 127),Z1836,Z1836⟩,⟨(R (R Z2877 u117 117) u127 127),Z6126,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,⟨(R (R Z4304 u56 56) u120 120),Z6893,(R (R Z4304 u56 56) u120 120),(R (R Z4304 u56 56) u120 120)⟩⟩,⟨⟨(R (R Z1075 u93 93) u117 117),(R Z5281 u117 117),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z2083,(R Z5659 u117 117),Z2083,Z2083⟩,⟨(R (R Z3232 u61 61) u64 64),Z6358,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩,⟨Z4614,(R Z7156 u99 99),Z4614,Z4614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4720 u117 117) u127 127),(R Z7273 u99 99),(R u65 Z19 65)⟩,⟨(R Z1125 u118 118),(R (R Z5324 u56 56) u120 120),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R (R Z2159 u46 46) u58 58),Z5693,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3351,Z6428,Z3351,Z3351⟩⟩,⟨⟨(R (R u71 Z333 71) u72 72),(R Z4833 u12 12),Z7631,(R (R u71 Z333 71) u72 72)⟩,⟨(R u92 (R u84 Z1437 84) 92),(R Z5418 u93 93),(R u92 (R u84 Z1437 84) 92),(R u92 (R u84 Z1437 84) 92)⟩,⟨Z2428,Z5800,Z2428,Z2428⟩,⟨Z3647,(R Z6674 u108 108),Z3647,Z3647⟩⟩,⟨⟨(R u92 Z589 92),(R Z4942 u78 78),(R u92 Z589 92),(R u92 Z589 92)⟩,⟨Z1741,(R Z5513 u93 93),Z1741,Z1741⟩,⟨Z2652,Z5996,Z2652,Z2652⟩,⟨(R Z3986 u12 12),Z6810,(R Z3986 u12 12),(R Z3986 u12 12)⟩⟩,⟨⟨(R u84 Z905 84),(R Z5029 u78 78),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R (R Z1894 u5 5) u39 39),Z5599,(R (R Z1894 u5 5) u39 39),(R (R Z1894 u5 5) u39 39)⟩,⟨(R u121 Z2963 121),Z6216,(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨(R Z4390 u93 93),Z6973,(R Z4390 u93 93),(R Z4390 u93 93)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R (R Z4748 u12 12) u56 56) u78 78) u120 120),(R Z7328 u108 108),(R u1 Z36 1)⟩,⟨(R u8 Z1196 8),Z5345,(R u8 Z1196 8),(R u8 Z1196 8)⟩,⟨Z2210,Z5732,Z2210,Z2210⟩,⟨Z3451,Z6492,Z3451,Z3451⟩⟩,⟨⟨(R u65 Z415 65),(R Z4849 u12 12),(R Z7772 u108 108),(R u65 Z415 65)⟩,⟨Z1557,Z5435,Z1557,Z1557⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z5831 u127 127),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3733,Z6712,Z3733,Z3733⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R (R Z4963 u56 56) u78 78) u120 120),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1761,(R Z5537 u93 93),Z1761,Z1761⟩,⟨(R u84 Z2701 84),Z6032,(R u84 Z2701 84),(R u84 Z2701 84)⟩,⟨(R Z4042 u12 12),Z6854,(R Z4042 u12 12),(R Z4042 u12 12)⟩⟩,⟨⟨Z969,(R (R Z5052 u78 78) u117 117),Z969,Z969⟩,⟨Z1954,Z5618,Z1954,Z1954⟩,⟨(R u121 Z3046 121),Z6284,(R u121 Z3046 121),(R u121 Z3046 121)⟩,⟨(R (R Z4458 u56 56) u120 120),(R Z7049 u108 108),(R (R Z4458 u56 56) u120 120),(R (R Z4458 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4792 u12 12),Z7456,(R u65 Z69 65)⟩,⟨Z1296,(R (R Z5370 u56 56) u120 120),Z1296,Z1296⟩,⟨Z2256,Z5754,Z2256,Z2256⟩,⟨Z3519,Z6572,Z3519,Z3519⟩⟩,⟨⟨Z482,(R (R (R Z4873 u12 12) u56 56) u120 120),(R Z7800 u99 99),Z482⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5472 u127 127),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2518 57),(R (R (R Z5851 u56 56) u120 120) u127 127),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3800,(R Z6744 u108 108),Z3800,Z3800⟩⟩,⟨⟨Z774,(R Z4984 u78 78),Z774,Z774⟩,⟨Z1824,(R Z5560 u93 93),Z1824,Z1824⟩,⟨(R u62 (R u54 Z2780 54) 62),Z6078,(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩,⟨Z4190,Z6876,Z4190,Z4190⟩⟩,⟨⟨(R u84 Z1015 84),Z5247,(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R u71 Z2023 71),(R Z5642 u127 127),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6330,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,⟨Z4554,Z7109,Z4554,Z4554⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4814 u12 12) u93 93),(R Z7485 u108 108),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u92 Z1373 92),(R (R Z5394 u56 56) u120 120),(R u92 Z1373 92),(R u92 Z1373 92)⟩,⟨Z2345,(R (R Z5780 u56 56) u120 120),Z2345,Z2345⟩,⟨Z3595,(R Z6632 u99 99),Z3595,Z3595⟩⟩,⟨⟨Z535,(R (R (R Z4895 u12 12) u56 56) u120 120),(R Z7831 u99 99),Z535⟩,⟨(R u1 Z1672 1),(R (R Z5496 u56 56) u120 120),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2590,Z5954,Z2590,Z2590⟩,⟨Z3863,(R Z6772 u99 99),Z3863,Z3863⟩⟩,⟨⟨(R u65 Z843 65),(R Z5006 u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1844,(R (R Z5580 u93 93) u127 127),Z1844,Z1844⟩,⟨(R u57 Z2947 57),(R Z6154 u108 108),(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨Z4320,(R Z6897 u108 108),Z4320,Z4320⟩⟩,⟨⟨(R u54 Z1080 54),(R Z5294 u117 117),(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨(R u57 Z2095 57),Z5666,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z3302 126),(R Z6374 u99 99),(R u126 Z3302 126),(R u126 Z3302 126)⟩,⟨Z4642,(R Z7168 u108 108),Z4642,Z4642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4735 u12 12) u78 78),(R Z7279 u108 108),(R u65 Z23 65)⟩,⟨(R u71 Z1158 71),(R Z5328 u93 93),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2180,(R (R (R Z5702 u56 56) u117 117) u120 120),Z2180,Z2180⟩,⟨Z3373,Z6444,Z3373,Z3373⟩⟩,⟨⟨(R u8 (R u7 Z338 7) 8),(R (R Z4837 u12 12) u127 127),(R Z7671 u99 99),(R u8 (R u7 Z338 7) 8)⟩,⟨(R u92 Z1443 92),(R Z5422 u93 93),(R u92 Z1443 92),(R u92 Z1443 92)⟩,⟨Z2440,Z5809,Z2440,Z2440⟩,⟨Z3663,Z6684,Z3663,Z3663⟩⟩,⟨⟨(R (R Z620 u5 5) u15 15),(R (R (R Z4949 u56 56) u78 78) u120 120),(R (R Z620 u5 5) u15 15),(R (R Z620 u5 5) u15 15)⟩,⟨Z1749,(R (R (R Z5518 u56 56) u93 93) u120 120),Z1749,Z1749⟩,⟨(R Z2662 u99 99),(R Z6004 u99 99),(R Z2662 u99 99),(R Z2662 u99 99)⟩,⟨(R (R Z3996 u12 12) u93 93),(R Z6822 u99 99),(R (R Z3996 u12 12) u93 93),(R (R Z3996 u12 12) u93 93)⟩⟩,⟨⟨Z909,(R Z5036 u78 78),Z909,Z909⟩,⟨Z1919,(R Z5604 u117 117),Z1919,Z1919⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6234,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,⟨(R (R Z4408 u93 93) u117 117),(R Z6985 u99 99),(R (R Z4408 u93 93) u117 117),(R (R Z4408 u93 93) u117 117)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4778 u12 12),(R Z7349 u108 108),(R u1 Z40 1)⟩,⟨Z1235,Z5350,Z1235,Z1235⟩,⟨(R Z2238 u108 108),(R Z5737 u127 127),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3458,(R Z6506 u99 99),Z3458,Z3458⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4856 u12 12) u56 56) u120 120),(R Z7780 u99 99),(R u65 Z424 65)⟩,⟨(R (R Z1578 u15 15) u23 23),(R (R Z5440 u56 56) u120 120),(R (R Z1578 u15 15) u23 23),(R (R Z1578 u15 15) u23 23)⟩,⟨Z2488,(R (R (R Z5836 u56 56) u120 120) u127 127),Z2488,Z2488⟩,⟨Z3741,Z6716,Z3741,Z3741⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4967 u78 78) u93 93),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1773,(R (R Z5541 u93 93) u127 127),Z1773,Z1773⟩,⟨(R u84 Z2708 84),Z6042,(R u84 Z2708 84),(R u84 Z2708 84)⟩,⟨(R Z4062 u78 78),Z6858,(R Z4062 u78 78),(R Z4062 u78 78)⟩⟩,⟨⟨(R u92 (R u84 Z1001 84) 92),(R (R Z5205 u56 56) u120 120),(R u92 (R u84 Z1001 84) 92),(R u92 (R u84 Z1001 84) 92)⟩,⟨Z1965,Z5626,Z1965,Z1965⟩,⟨(R u121 Z3059 121),Z6300,(R u121 Z3059 121),(R u121 Z3059 121)⟩,⟨Z4478,Z7057,Z4478,Z4478⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4797 u12 12),(R Z7461 u99 99),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5375,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2295,(R Z5760 u127 127),Z2295,Z2295⟩,⟨Z3525,(R Z6586 u108 108),Z3525,Z3525⟩⟩,⟨⟨(R Z489 u78 78),(R (R Z4879 u12 12) u117 117),Z7810,(R Z489 u78 78)⟩,⟨(R u92 Z1637 92),(R Z5480 u127 127),(R u92 Z1637 92),(R u92 Z1637 92)⟩,⟨(R u121 Z2547 121),(R (R Z5859 u117 117) u127 127),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3824,Z6749,Z3824,Z3824⟩⟩,⟨⟨Z791,(R (R (R Z4988 u56 56) u78 78) u120 120),Z791,Z791⟩,⟨Z1828,(R Z5564 u93 93),Z1828,Z1828⟩,⟨(R u62 (R u54 Z2792 54) 62),(R Z6086 u108 108),(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩,⟨(R (R Z4244 u56 56) u120 120),Z6884,(R (R Z4244 u56 56) u120 120),(R (R Z4244 u56 56) u120 120)⟩⟩,⟨⟨Z1032,(R Z5264 u117 117),Z1032,Z1032⟩,⟨Z2057,(R (R (R Z5647 u56 56) u117 117) u120 120),Z2057,Z2057⟩,⟨(R u126 Z3200 126),Z6338,(R u126 Z3200 126),(R u126 Z3200 126)⟩,⟨(R (R Z4578 u56 56) u120 120),(R Z7138 u99 99),(R (R Z4578 u56 56) u120 120),(R (R Z4578 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨(R (R Z294 u72 72) u78 78),(R (R Z4819 u12 12) u93 93),(R Z7551 u99 99),(R (R Z294 u72 72) u78 78)⟩,⟨(R u92 Z1423 92),Z5398,(R u92 Z1423 92),(R u92 Z1423 92)⟩,⟨(R u126 Z2380 126),(R (R Z5786 u56 56) u120 120),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3613,(R Z6642 u99 99),Z3613,Z3613⟩⟩,⟨⟨Z543,(R (R (R (R Z4902 u12 12) u56 56) u120 120) u127 127),(R Z7849 u108 108),Z543⟩,⟨(R u65 Z1694 65),(R (R Z5500 u56 56) u120 120),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2611 u118 118),Z5964,(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3875,Z6782,Z3875,Z3875⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z5011 u78 78) u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1863,(R (R (R Z5584 u56 56) u93 93) u120 120),Z1863,Z1863⟩,⟨(R u121 Z2951 121),Z6168,(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨Z4340,(R Z6913 u108 108),Z4340,Z4340⟩⟩,⟨⟨(R u54 Z1089 54),(R (R Z5304 u56 56) u120 120),(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨(R u121 Z2117 121),Z5672,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3319,Z6394,Z3319,Z3319⟩,⟨Z4666,(R Z7198 u108 108),Z4666,Z4666⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4739 u12 12) u78 78),(R Z7288 u108 108),(R u65 Z28 65)⟩,⟨(R u71 Z1167 71),(R Z5333 u93 93),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2187,Z5708,Z2187,Z2187⟩,⟨Z3424,Z6460,Z3424,Z3424⟩⟩,⟨⟨(R u8 (R u7 Z342 7) 8),(R Z4841 u12 12),(R Z7708 u108 108),(R u8 (R u7 Z342 7) 8)⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5427 u93 93) u117 117),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R Z2452 u127 127),(R (R (R Z5815 u56 56) u120 120) u127 127),(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3707,(R Z6694 u108 108),Z3707,Z3707⟩⟩,⟨⟨(R Z647 u78 78),(R Z4953 u78 78),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1753,(R Z5523 u93 93),Z1753,Z1753⟩,⟨Z2666,(R Z6014 u108 108),Z2666,Z2666⟩,⟨(R Z4010 u12 12),Z6834,(R Z4010 u12 12),(R Z4010 u12 12)⟩⟩,⟨⟨(R (R (R Z940 u3 3) u20 20) u23 23),(R Z5042 u78 78),(R (R (R Z940 u3 3) u20 20) u23 23),(R (R (R Z940 u3 3) u20 20) u23 23)⟩,⟨(R Z1923 u117 117),Z5608,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u57 Z3020 57),Z6248,(R u57 Z3020 57),(R u57 Z3020 57)⟩,⟨Z4422,Z7008,Z4422,Z4422⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4784 u12 12),(R Z7393 u108 108),(R u1 Z45 1)⟩,⟨(R u57 Z1253 57),Z5355,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2243,(R Z5743 u117 117),Z2243,Z2243⟩,⟨Z3489,Z6516,Z3489,Z3489⟩⟩,⟨⟨Z440,(R Z4860 u12 12),Z7788,Z440⟩,⟨(R (R Z1602 u93 93) u127 127),(R Z5453 u127 127),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨Z2500,Z5841,Z2500,Z2500⟩,⟨Z3759,(R Z6727 u108 108),Z3759,Z3759⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4973 u78 78) u93 93),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R Z1790 u3 3) u39 39),(R (R (R Z5548 u56 56) u93 93) u120 120),(R (R Z1790 u3 3) u39 39),(R (R Z1790 u3 3) u39 39)⟩,⟨(R u54 Z2722 54),Z6052,(R u54 Z2722 54),(R u54 Z2722 54)⟩,⟨(R Z4084 u78 78),(R Z6864 u99 99),(R Z4084 u78 78),(R Z4084 u78 78)⟩⟩,⟨⟨(R u84 Z1006 84),(R Z5222 u93 93),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R Z1974 u118 118),(R Z5631 u127 127),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R (R Z3092 u58 58) u64 64),Z6314,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩,⟨Z4506,Z7070,Z4506,Z4506⟩⟩⟩,⟨⟨⟨(R (R (R Z165 u3 3) u12 12) u20 20),(R Z4801 u12 12),(R Z7469 u99 99),(R (R (R Z165 u3 3) u12 12) u20 20)⟩,⟨Z1341,Z5380,Z1341,Z1341⟩,⟨(R (R Z2318 u46 46) u61 61),Z5768,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3569,Z6594,Z3569,Z3569⟩⟩,⟨⟨Z493,(R Z4883 u12 12),(R Z7821 u99 99),Z493⟩,⟨(R u92 Z1644 92),(R (R Z5485 u56 56) u120 120),(R u92 Z1644 92),(R u92 Z1644 92)⟩,⟨Z2564,(R (R (R Z5863 u56 56) u117 117) u120 120),Z2564,Z2564⟩,⟨Z3835,Z6758,Z3835,Z3835⟩⟩,⟨⟨(R (R Z806 u72 72) u78 78),(R Z4993 u78 78),(R (R Z806 u72 72) u78 78),(R (R Z806 u72 72) u78 78)⟩,⟨Z1832,(R Z5570 u93 93),Z1832,Z1832⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),Z6104,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩,⟨Z4254,Z6888,Z4254,Z4254⟩⟩,⟨⟨(R (R Z1049 u5 5) u23 23),(R Z5273 u117 117),(R (R Z1049 u5 5) u23 23),(R (R Z1049 u5 5) u23 23)⟩,⟨(R (R Z2079 u72 72) u120 120),(R (R (R Z5651 u56 56) u120 120) u127 127),(R (R Z2079 u72 72) u120 120),(R (R Z2079 u72 72) u120 120)⟩,⟨(R u126 Z3206 126),Z6348,(R u126 Z3206 126),(R u126 Z3206 126)⟩,⟨Z4594,(R Z7148 u108 108),Z4594,Z4594⟩⟩⟩,⟨⟨⟨(R u71 Z325 71),(R (R Z4824 u12 12) u93 93),Z7603,(R u71 Z325 71)⟩,⟨(R u92 (R u84 Z1428 84) 92),(R Z5404 u117 117),(R u92 (R u84 Z1428 84) 92),(R u92 (R u84 Z1428 84) 92)⟩,⟨(R u126 Z2391 126),Z5791,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3618,(R Z6650 u99 99),Z3618,Z3618⟩⟩,⟨⟨Z574,(R (R Z4933 u78 78) u117 117),Z574,Z574⟩,⟨(R Z1706 u99 99),(R (R Z5505 u117 117) u127 127),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨Z2619,Z5974,Z2619,Z2619⟩,⟨Z3883,Z6788,Z3883,Z3883⟩⟩,⟨⟨Z882,(R Z5015 u78 78),Z882,Z882⟩,⟨(R (R Z1868 u99 99) u108 108),Z5588,(R (R Z1868 u99 99) u108 108),(R (R Z1868 u99 99) u108 108)⟩,⟨(R u121 Z2955 121),Z6188,(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨Z4362,Z6934,Z4362,Z4362⟩⟩,⟨⟨Z1107,(R (R (R Z5311 u56 56) u120 120) u127 127),Z1107,Z1107⟩,⟨(R u121 Z2125 121),Z5678,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3323,Z6404,Z3323,Z3323⟩,⟨(R Z4690 u127 127),(R Z7223 u108 108),(R Z4690 u127 127),(R Z4690 u127 127)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27537 ok27537)
