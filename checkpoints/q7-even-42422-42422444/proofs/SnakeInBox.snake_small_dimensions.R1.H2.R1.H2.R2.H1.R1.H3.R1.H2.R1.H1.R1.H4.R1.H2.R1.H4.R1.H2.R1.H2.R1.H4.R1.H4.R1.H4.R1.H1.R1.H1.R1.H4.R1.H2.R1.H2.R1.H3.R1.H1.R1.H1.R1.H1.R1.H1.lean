import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s40666 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3359103) (lf 1044946176975650878) (lf 155653)) (node (lf 11745419427) (lf 9372062976718496792620) (lf 11745419427) (lf 11745419427)) (node (lf 1495239061920104516) (lf 9372062999808240975958) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 130857655943338) (lf 1044946174291296278) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 1695879) (lf 15033491552) (lf 1695879) (lf 1695879)) (node (lf 3288719399) (lf 9150639001836842729524) (lf 3288719399) (lf 3288719399)) (node (lf 14295916739) (lf 7674566185375712411656) (lf 14295916739) (lf 14295916739)) (node (lf 9372063017957162926262) (lf 7674728328156437577760) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 118209782161559) (lf 117657945423896) (lf 118209782161559) (lf 118209782161559)) (node (lf 16711622809) (lf 8043699252721969889338) (lf 16711622809) (lf 16711622809)) (node (lf 52232909840411) (lf 7674755336560062316552) (lf 52232909840411) (lf 52232909840411)) (node (lf 3162391) (lf 828759099599880230) (lf 3162391) (lf 3162391))) (node (node (lf 6375612447) (lf 6715425585324827770924) (lf 6375612447) (lf 6375612447)) (node (lf 55531042086981) (lf 15704391786) (lf 55531042086981) (lf 55531042086981)) (node (lf 7181475939) (lf 7453376395475658784780) (lf 7181475939) (lf 7181475939)) (node (lf 3490125) (lf 1044939578966261808) (lf 3490125) (lf 3490125)))) (node (node (node (lf 2483101701) (lf 9060614155) (lf 1044946177378304068) (lf 2483101701)) (node (lf 15637815433) (lf 125356405981236) (lf 15637815433) (lf 15637815433)) (node (lf 6376005711) (lf 9150639026026098540640) (lf 6376005711) (lf 6376005711)) (node (lf 140203773485287) (lf 1044928582373425178) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 9731940489) (lf 17046757502) (lf 9731940489) (lf 9731940489)) (node (lf 16040452263) (lf 136351656640566) (lf 16040452263) (lf 16040452263)) (node (lf 14295916741) (lf 7453232278088559411208) (lf 14295916741) (lf 14295916741)) (node (lf 1720444884563640414) (lf 999917875270238240) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 14563877015) (lf 9150539907251877609496) (lf 14563877015) (lf 14563877015)) (node (lf 368669) (lf 117661435084876) (lf 368669) (lf 368669)) (node (lf 69825498701915) (lf 6493929530858903093260) (lf 69825498701915) (lf 69825498701915)) (node (lf 3244321) (lf 7305793449980110340134) (lf 3244321) (lf 3244321))) (node (node (lf 14966841503) (lf 8412535047308448284716) (lf 14966841503) (lf 14966841503)) (node (lf 47834057990211) (lf 9150566957436944203852) (lf 47834057990211) (lf 47834057990211)) (node (lf 195719848296484) (lf 972865490508840982) (lf 195719848296484) (lf 195719848296484)) (node (lf 3162463) (lf 1071975470382039088) (lf 3162463) (lf 3162463)))) (node (node (node (lf 1677860873) (lf 1008892087498440732) (lf 999917877820375110) (lf 1677860873)) (node (lf 129204361732267) (lf 8265096207105371308084) (lf 129204361732267) (lf 129204361732267)) (node (lf 16040714439) (lf 1144040757645934694) (lf 16040714439) (lf 16040714439)) (node (lf 202317723467824) (lf 8191264180520473935898) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 1237139) (lf 1144031961552699403) (lf 1237139) (lf 1237139)) (node (lf 1482805) (lf 9150548930943806783542) (lf 1482805) (lf 1482805)) (node (lf 135804250415303) (lf 8191147077034557440008) (lf 135804250415303) (lf 135804250415303)) (node (lf 2089185) (lf 111063023042596) (lf 2089185) (lf 2089185))) (node (node (lf 1269787) (lf 1116976278525575192) (lf 1269787) (lf 1269787)) (node (lf 140200551866527) (lf 136353669906516) (lf 140200551866527) (lf 140200551866527)) (node (lf 122610245099727) (lf 118756651335692) (lf 122610245099727) (lf 122610245099727)) (node (lf 3260715) (lf 1071984265803972646) (lf 3260715) (lf 3260715))) (node (node (lf 725166411895472272) (lf 126455380754476) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 5436383241) (lf 9371909876321398472788) (lf 5436383241) (lf 5436383241)) (node (lf 135805726957799) (lf 7674638250666331865110) (lf 135805726957799) (lf 135805726957799)) (node (lf 3408231) (lf 118760544862278) (lf 3408231) (lf 3408231)))) (node (node (node (lf 112711552868493) (lf 1008906381149601846) (lf 1071984268622544976) (lf 112711552868493)) (node (lf 26941055131661) (lf 8634058110177997701172) (lf 26941055131661) (lf 26941055131661)) (node (lf 123709085556881) (lf 7674521149379438624776) (lf 123709085556881) (lf 123709085556881)) (node (lf 8523800679) (lf 7453277327278972731424) (lf 8523800679) (lf 8523800679))) (node (node (lf 98966516727954) (lf 1144042956669141003) (lf 98966516727954) (lf 98966516727954)) (node (lf 105015777091735) (lf 1116992771199991862) (lf 105015777091735) (lf 105015777091735)) (node (lf 136904298930391) (lf 8191210127429340741640) (lf 136904298930391) (lf 136904298930391)) (node (lf 3227913) (lf 118760543928356) (lf 3227913) (lf 3227913))) (node (node (lf 981886983818403986) (lf 123155772080156) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 14161584323) (lf 139652607492186) (lf 14161584323) (lf 14161584323)) (node (lf 193520556818464) (lf 972874285930905612) (lf 193520556818464) (lf 193520556818464)) (node (lf 3309887) (lf 8191264189316566958122) (lf 3309887) (lf 3309887))) (node (node (lf 55528894275619) (lf 8265123224305089069100) (lf 55528894275619) (lf 55528894275619)) (node (lf 129206375243971) (lf 9372062998708729348180) (lf 129206375243971) (lf 129206375243971)) (node (lf 136904835916005) (lf 7305793441184017317910) (lf 136904835916005) (lf 136904835916005)) (node (lf 3359091) (lf 1071978769453793374) (lf 3359091) (lf 3359091))))) (node (node (node (node (lf 548875) (lf 3473791) (lf 999917877283504190) (lf 548875)) (node (lf 15503581351) (lf 8264961099116549947444) (lf 15503581351) (lf 15503581351)) (node (lf 114912724082829) (lf 9150612001129799385178) (lf 114912724082829) (lf 114912724082829)) (node (lf 62129856929895) (lf 1044949472826228758) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 927837191354318982) (lf 15436144742) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 4228243499) (lf 8486340043499488362550) (lf 4228243499) (lf 4228243499)) (node (lf 14430134419) (lf 8781370829800298774536) (lf 14430134419) (lf 14430134419)) (node (lf 25233924214) (lf 7674737335355692335136) (lf 25233924214) (lf 25233924214))) (node (node (lf 7895918115861830975622) (lf 126454038577176) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 34638576050203) (lf 8634031091878768312378) (lf 34638576050203) (lf 34638576050203)) (node (lf 1558297154224209946) (lf 8781559980984648679432) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3293463) (lf 891813892429758502) (lf 3293463) (lf 3293463))) (node (node (lf 4228112407) (lf 8264952087519248678956) (lf 4228112407) (lf 4228112407)) (node (lf 125908377182403) (lf 17046683760) (lf 125908377182403) (lf 125908377182403)) (node (lf 15772459235) (lf 8191264172823892541452) (lf 15772459235) (lf 15772459235)) (node (lf 3424597) (lf 7674728336952530599984) (lf 3424597) (lf 3424597)))) (node (node (node (lf 4630814725) (lf 10200743943) (lf 999917877686157380) (lf 4630814725)) (node (lf 127555161342088) (lf 136351522422836) (lf 127555161342088) (lf 127555161342088)) (node (lf 7449731147) (lf 8634112179761805312100) (lf 7449731147) (lf 7449731147)) (node (lf 140203773485231) (lf 909828290133966874) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 10805715081) (lf 981901276059746388) (lf 10805715081) (lf 10805715081)) (node (lf 1369121227842879504) (lf 8633995060882726027318) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 52232641372183) (lf 1044926382142177288) (lf 52232641372183) (lf 52232641372183)) (node (lf 17114783983) (lf 909818389160312868) (lf 17114783983) (lf 17114783983))) (node (node (lf 119307280507017) (lf 9150548914451132366872) (lf 119307280507017) (lf 119307280507017)) (node (lf 34638576148511) (lf 126457528238156) (lf 34638576148511) (lf 34638576148511)) (node (lf 52232909938767) (lf 1044917586317459468) (lf 52232909938767) (lf 52232909938767)) (node (lf 3227941) (lf 7453376409769309945894) (lf 3227941) (lf 3227941))) (node (node (lf 18143888220177) (lf 9371765739143089799212) (lf 18143888220177) (lf 18143888220177)) (node (lf 98531217821735768159698950) (lf 9371972922318135263308) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 127558718603460) (lf 936831191234150422) (lf 127558718603460) (lf 127558718603460)) (node (lf 3375457) (lf 909831590682116158) (lf 3375457) (lf 3375457)))) (node (node (node (lf 106507) (lf 981879282806915083) (lf 1071984267951456326) (lf 106507)) (node (lf 102816082649251) (lf 954862084565925940) (lf 102816082649251) (lf 102816082649251)) (node (lf 53331750412365) (lf 1144050653250650224) (lf 53331750412365) (lf 53331750412365)) (node (lf 811091) (lf 999917874867585050) (lf 811091) (lf 811091))) (node (node (lf 14161207443) (lf 1117012563415990362) (lf 14161207443) (lf 14161207443)) (node (lf 1499191) (lf 8486511180285328752694) (lf 1499191) (lf 1499191)) (node (lf 118211661586583) (lf 891813890416492552) (lf 118211661586583) (lf 118211661586583)) (node (lf 3195139) (lf 15570763812) (lf 3195139) (lf 3195139))) (node (node (lf 85232590957989897410068490) (lf 98966515908636) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1144019321196298398) (lf 125358687682646) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 140202699612319) (lf 972868788372684812) (lf 140202699612319) (lf 140202699612319)) (node (lf 3244337) (lf 1044931881982099498) (lf 3244337) (lf 3244337))) (node (node (lf 1008894837821472912) (lf 139649520484396) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 180325276221448) (lf 981901274516242516) (lf 180325276221448) (lf 180325276221448)) (node (lf 131407143526599) (lf 891813891356016662) (lf 131407143526599) (lf 131407143526599)) (node (lf 3391851) (lf 936859785516154954) (lf 3391851) (lf 3391851)))) (node (node (node (lf 112161729937549) (lf 13690830855) (lf 1071984269562069086) (lf 112161729937549)) (node (lf 3288703013) (lf 8634085131775761973300) (lf 3288703013) (lf 3288703013)) (node (lf 1008921229322190992) (lf 8781325793804024987656) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 7986798647) (lf 882806692772347936) (lf 7986798647) (lf 7986798647))) (node (node (lf 116560313417880) (lf 9150287705672744402968) (lf 116560313417880) (lf 116560313417880)) (node (lf 1107989974287311014) (lf 116560715481146) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 123709622493337) (lf 7453367386077380771848) (lf 123709622493337) (lf 123709622493337)) (node (lf 3178765) (lf 999910174259494948) (lf 3178765) (lf 3178765))) (node (node (lf 2214830107) (lf 10469900316) (lf 2214830107) (lf 2214830107)) (node (lf 15235342531) (lf 15033303136) (lf 15235342531) (lf 15235342531)) (node (lf 15101321433) (lf 909828289194442764) (lf 15101321433) (lf 15101321433)) (node (lf 3227975) (lf 127557845729322) (lf 3227975) (lf 3227975))) (node (node (lf 10773132750418740527108) (lf 981879284283686956) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 129207314800843) (lf 9150566962934502342742) (lf 129207314800843) (lf 129207314800843)) (node (lf 136355080093924) (lf 8191237156723686408214) (lf 136355080093924) (lf 136355080093924)) (node (lf 3506547) (lf 7674728344649111994430) (lf 3506547) (lf 3506547))))) (node (node (node (node (lf 1204359) (lf 1105931) (lf 1071984267414585406) (lf 1204359)) (node (lf 12416589991) (lf 7822257255745224917044) (lf 12416589991) (lf 12416589991)) (node (lf 936861435992506508) (lf 9150639022727563657306) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 69826572574823) (lf 1071984264730230806) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 3288473613) (lf 15704342539) (lf 3288473613) (lf 3288473613)) (node (lf 11879702699) (lf 116560447045686) (lf 11879702699) (lf 11879702699)) (node (lf 1744981) (lf 936823494652755976) (lf 1744981) (lf 1744981)) (node (lf 136905775456473) (lf 7674755349754201849888) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1253401) (lf 139648178307096) (lf 1253401) (lf 1253401)) (node (lf 12752216218) (lf 8265123232001670463546) (lf 12752216218) (lf 12752216218)) (node (lf 120410684874907) (lf 8781587002582412951560) (lf 120410684874907) (lf 120410684874907)) (node (lf 3522841) (lf 999900283486847014) (lf 3522841) (lf 3522841))) (node (node (lf 10805829783) (lf 9150395803058917769260) (lf 10805829783) (lf 10805829783)) (node (lf 125358554259650) (lf 8412670172889455689804) (lf 125358554259650) (lf 125358554259650)) (node (lf 15504007363) (lf 999917873928060940) (lf 15504007363) (lf 15504007363)) (node (lf 3359063) (lf 7674737344151785357360) (lf 3359063) (lf 3359063)))) (node (node (node (lf 319495) (lf 981868290710913048) (lf 1071984267817238596) (lf 319495)) (node (lf 1400875) (lf 8265060178308352278580) (lf 1400875) (lf 1400875)) (node (lf 14027448523) (lf 1053967664647323748) (lf 14027448523) (lf 14027448523)) (node (lf 1144045712696787118) (lf 7453340374375221149722) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 14027071633) (lf 1053958870097805396) (lf 14027071633) (lf 14027071633)) (node (lf 11879702701) (lf 8634031089679745056822) (lf 11879702701) (lf 11879702701)) (node (lf 12618104419007622332438) (lf 1044928581165465608) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 17114718399) (lf 909820588183601188) (lf 17114718399) (lf 17114718399))) (node (node (lf 14563942553) (lf 9371927857734559154200) (lf 14563942553) (lf 14563942553)) (node (lf 11732412989545260630046) (lf 139651667968076) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 105784551419033653416149022) (lf 828750301761896460) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3211559) (lf 972888581327110182) (lf 3211559) (lf 3211559))) (node (node (lf 87046200935750735069642768) (lf 9150422824656682041388) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 963883583311200390) (lf 1144026463994773580) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 56631493189671) (lf 7674593214670058078230) (lf 56631493189671) (lf 56631493189671)) (node (lf 3490145) (lf 909834889216999492) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1155085) (lf 918833289090400308) (lf 999917878088810570) (lf 1155085)) (node (lf 837765199746654370) (lf 8265105214304626065460) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 7583965261) (lf 7674476113383164837896) (lf 7583965261) (lf 7583965261)) (node (lf 2023635) (lf 118757993512992) (lf 2023635) (lf 2023635))) (node (node (lf 14295441555) (lf 1035951068658057312) (lf 14295441555) (lf 14295441555)) (node (lf 65425170161687) (lf 8634103147273783115830) (lf 65425170161687) (lf 65425170161687)) (node (lf 8191327264458147414166) (lf 999900281473581064) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3350935) (lf 127556100014116) (lf 3350935) (lf 3350935))) (node (node (lf 120407060603027) (lf 819740901605031964) (lf 120407060603027) (lf 120407060603027)) (node (lf 1597507) (lf 136353804124246) (lf 1597507) (lf 1597507)) (node (lf 8265145767599913156766) (lf 7453250294686092181516) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3359031) (lf 127555698245674) (lf 3359031) (lf 3359031))) (node (node (lf 2885984291) (lf 918828889500385324) (lf 2885984291) (lf 2885984291)) (node (lf 58829979607107) (lf 9150611997831264501844) (lf 58829979607107) (lf 58829979607107)) (node (lf 135805726941351) (lf 999900282413105174) (lf 135805726941351) (lf 135805726941351)) (node (lf 3285391) (lf 118761215950928) (lf 3285391) (lf 3285391)))) (node (node (node (lf 647179) (lf 14228185172) (lf 647179) (lf 647179)) (node (lf 97318390292621) (lf 8486529193584326639668) (lf 97318390292621) (lf 97318390292621)) (node (lf 5839167571) (lf 7674539163777948139528) (lf 5839167571) (lf 5839167571)) (node (lf 16712130775) (lf 118759605141536) (lf 16712130775) (lf 16712130775))) (node (node (lf 47832447000599) (lf 9371720692151699734552) (lf 47832447000599) (lf 47832447000599)) (node (lf 12416639157) (lf 125356808634426) (lf 12416639157) (lf 12416639157)) (node (lf 1008925627905638552) (lf 1044942874816839688) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3293453) (lf 999913472794427428) (lf 3293453) (lf 3293453))) (node (node (lf 88521223397517) (lf 8412679153700431380508) (lf 88521223397517) (lf 88521223397517)) (node (lf 1613893) (lf 128658162139236) (lf 1613893) (lf 1613893)) (node (lf 15101321377) (lf 127555697999884) (lf 15101321377) (lf 15101321377)) (node (lf 3457353) (lf 936849889374634032) (lf 3457353) (lf 3457353))) (node (node (lf 10773348927599370608644) (lf 9150593961442522431532) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 1053962173398221003) (lf 9150593984532266614870) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 1630363545429098538) (lf 7674737329858134196246) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3424633) (lf 7453376422963449479230) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 1597587) (lf 119855827861515) (lf 8191246189211708604484) (lf 1597587)) (node (lf 15637880999) (lf 116560312827956) (lf 15637880999) (lf 15637880999)) (node (lf 114362968211596) (lf 1035951067114553440) (lf 114362968211596) (lf 114362968211596)) (node (lf 61030076833839) (lf 828753601236353050) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 5435957257) (lf 16643981319) (lf 5435957257) (lf 5435957257)) (node (lf 11745452199) (lf 125356540198966) (lf 11745452199) (lf 11745452199)) (node (lf 186922681647172) (lf 828753600028393480) (lf 186922681647172) (lf 186922681647172)) (node (lf 136904835801273) (lf 8781559994178788212768) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 153933775577096) (lf 9150503878454858579992) (lf 153933775577096) (lf 153933775577096)) (node (lf 483373) (lf 9371999934020294885434) (lf 483373) (lf 483373)) (node (lf 120410617757850) (lf 1044957168468213768) (lf 120410617757850) (lf 120410617757850)) (node (lf 3277083) (lf 7453340380972290916390) (lf 3277083) (lf 3277083))) (node (node (lf 12819095707) (lf 7822239236948668891180) (lf 12819095707) (lf 12819095707)) (node (lf 5302181955) (lf 9371900864724097204300) (lf 5302181955) (lf 5302181955)) (node (lf 8634112179769926238370) (lf 7453178242589612261398) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3391835) (lf 8191264192615101841456) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1368199) (lf 1116976279532273688) (lf 972891882009526342) (lf 1368199)) (node (lf 90068884532267570048622602) (lf 9150503893848021368884) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 13893198023) (lf 1144039658134306916) (lf 13893198023) (lf 13893198023)) (node (lf 202317723713616) (lf 1044942876024799258) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 1812127763) (lf 1053959967663112203) (lf 1812127763) (lf 1812127763)) (node (lf 3959873587) (lf 8265105215404137693238) (lf 3959873587) (lf 3959873587)) (node (lf 119311441748119) (lf 7305703361494888349704) (lf 119311441748119) (lf 119311441748119)) (node (lf 140204310257855) (lf 909823886718533668) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 101715631349897) (lf 1026904285441196056) (lf 101715631349897) (lf 101715631349897)) (node (lf 105015911309487) (lf 125358553464916) (lf 105015911309487) (lf 105015911309487)) (node (lf 140202833862875) (lf 101164465291276) (lf 140202833862875) (lf 140202833862875)) (node (lf 3326247) (lf 1044949473899970598) (lf 3326247) (lf 3326247))) (node (node (lf 123705863954589) (lf 117659287601196) (lf 123705863954589) (lf 123705863954589)) (node (lf 8486466157489704943750) (lf 8412679184486756958292) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13208400242012121219110) (lf 828755799991205910) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3424613) (lf 127556503666756) (lf 3424613) (lf 3424613)))) (node (node (node (lf 81000834017453136398098442) (lf 12214919222) (lf 999917878491463760) (lf 81000834017453136398098442)) (node (lf 1053944579064422562) (lf 9150548929844295155764) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 7583965201) (lf 7010438362724686807048) (lf 7583965201) (lf 7583965201)) (node (lf 8523817079) (lf 7674593220167616217120) (lf 8523817079) (lf 8523817079))) (node (node (lf 12147990681) (lf 1144039658134208523) (lf 12147990681) (lf 12147990681)) (node (lf 11437512784544503578646) (lf 9371981917422762115126) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 9076798001593970114710) (lf 7305766411889671651336) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3547567) (lf 118760409694244) (lf 3547567) (lf 3547567))) (node (node (lf 120409073868947) (lf 112160655638556) (lf 120409073868947) (lf 120409073868947)) (node (lf 5570617411) (lf 126458467762266) (lf 5570617411) (lf 5570617411)) (node (lf 9371950412022486253726) (lf 7010555458514021908492) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3277117) (lf 7453367404769078444074) (lf 3277117) (lf 3277117))) (node (node (lf 15235080355) (lf 8265105209906579554348) (lf 15235080355) (lf 15235080355)) (node (lf 113813212455107) (lf 9150639019429028773972) (lf 113813212455107) (lf 113813212455107)) (node (lf 8781695141208057757862) (lf 7305766419586253045782) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3441009) (lf 122060287705182) (lf 3441009) (lf 3441009)))) (node (node (node (lf 1433745) (lf 14630469639) (lf 1433745) (lf 1433745)) (node (lf 11611226252) (lf 8634112153373526245428) (lf 11611226252) (lf 11611226252)) (node (lf 5839151171) (lf 828750301493461000) (lf 5839151171) (lf 5839151171)) (node (lf 17114783927) (lf 7453340377673756033056) (lf 17114783927) (lf 17114783927))) (node (node (lf 84023517546408279848181766) (lf 102264782405656) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 136901614297241) (lf 136351925076026) (lf 136901614297241) (lf 136901614297241)) (node (lf 1117015867454554264) (lf 972886380290555912) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 3244303) (lf 130856380121124) (lf 3244303) (lf 3244303))) (node (node (lf 1302559) (lf 9150611967044938924060) (lf 1302559) (lf 1302559)) (node (lf 5704884293) (lf 128658296356966) (lf 5704884293) (lf 5704884293)) (node (lf 15101206689) (lf 1044939576550342668) (lf 15101206689) (lf 15101206689)) (node (lf 3375437) (lf 7231979457584931782704) (lf 3375437) (lf 3375437))) (node (node (lf 10846928735012479320070) (lf 9150638997438796218412) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 44535388921925) (lf 9371981935014948159574) (lf 44535388921925) (lf 44535388921925)) (node (lf 131407411765419) (lf 8781541974282720559126) (lf 131407411765419) (lf 131407411765419)) (node (lf 3539321) (lf 8781541996272953114686) (lf 3539321) (lf 3539321)))))) (node (node (node (node (node (lf 286725) (lf 3383707) (lf 972891881472655422) (lf 286725)) (node (lf 12282290339) (lf 6863008549512073887796) (lf 12282290339) (lf 12282290339)) (node (lf 1495239061920104460) (lf 8412724223781565628506) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 129207784521898) (lf 8781559988681230073878) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 1433759) (lf 15033171979) (lf 1433759) (lf 1433759)) (node (lf 4228259887) (lf 9371999930721760002100) (lf 4228259887) (lf 4228259887)) (node (lf 14295916691) (lf 972865489569316872) (lf 14295916691) (lf 14295916691)) (node (lf 2039929) (lf 972885282389524512) (lf 2039929) (lf 2039929))) (node (node (lf 118209782145171) (lf 119856968712216) (lf 118209782145171) (lf 118209782145171)) (node (lf 1116994424628740248) (lf 8633995063081749282874) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 50033349713947) (lf 972888579313844232) (lf 50033349713947) (lf 50033349713947)) (node (lf 3211543) (lf 7453277330577507614758) (lf 3211543) (lf 3211543))) (node (node (lf 2080595991) (lf 98967589650476) (lf 2080595991) (lf 2080595991)) (node (lf 55531042021381) (lf 136355146301546) (lf 55531042021381) (lf 55531042021381)) (node (lf 7181492323) (lf 972886380558991372) (lf 7181492323) (lf 7181492323)) (node (lf 3342673) (lf 8781505959779352690736) (lf 3342673) (lf 3342673)))) (node (node (node (lf 4630585349) (lf 136348502523915) (lf 972891881875308612) (lf 4630585349)) (node (lf 15637880969) (lf 126455917625396) (lf 15637880969) (lf 15637880969)) (node (lf 7449747535) (lf 1117015860944175200) (lf 7449747535) (lf 7449747535)) (node (lf 131407411994831) (lf 7453277323980437848090) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 10805715085) (lf 17046683659) (lf 10805715085) (lf 10805715085)) (node (lf 16040583343) (lf 139650191573046) (lf 16040583343) (lf 16040583343)) (node (lf 14564368581) (lf 7674593206973476683784) (lf 14564368581) (lf 14564368581)) (node (lf 1720444884563640382) (lf 127557845647392) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 88520954929289) (lf 8043744270026546003992) (lf 88520954929289) (lf 88520954929289)) (node (lf 1423169371576303644) (lf 119860458373196) (lf 1423169371576303644) (lf 1423169371576303644)) (node (lf 69825498701911) (lf 828744804203675660) (lf 69825498701911) (lf 69825498701911)) (node (lf 3277089) (lf 7453367402570055188518) (lf 3277089) (lf 3277089))) (node (node (lf 8191210140627843104918) (lf 8633895976193365557292) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 56630151012419) (lf 9150593979034708475980) (lf 56630151012419) (lf 56630151012419)) (node (lf 128108474425541) (lf 765694402843934742) (lf 128108474425541) (lf 128108474425541)) (node (lf 3277151) (lf 1071984266475061296) (lf 3277151) (lf 3277151)))) (node (node (node (lf 9739988966106397196292) (lf 11543085063) (lf 127557845958726) (lf 9739988966106397196292)) (node (lf 102815948431523) (lf 8412670159695316156468) (lf 102815948431523) (lf 102815948431523)) (node (lf 16040845519) (lf 9372063008604333998182) (lf 16040845519) (lf 16040845519)) (node (lf 974947) (lf 1044946174559731738) (lf 974947) (lf 974947))) (node (node (lf 1269907) (lf 1035947770123173978) (lf 1269907) (lf 1269907)) (node (lf 3557187621) (lf 9371909859828724056118) (lf 3557187621) (lf 3557187621)) (node (lf 119311441649815) (lf 8781442887394336833544) (lf 119311441649815) (lf 119311441649815)) (node (lf 2040033) (lf 114361557975076) (lf 2040033) (lf 2040033))) (node (node (lf 85231410240267290920763402) (lf 9372062965723380514840) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 140200551833775) (lf 139652204838996) (lf 140200551833775) (lf 140200551833775)) (node (lf 140202699612375) (lf 127552744357900) (lf 140202699612375) (lf 140202699612375)) (node (lf 3309867) (lf 7010555475006696325162) (lf 3309867) (lf 3309867))) (node (node (lf 8264866511433774596240) (lf 128654404042796) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 180325276237892) (lf 8265123246295321624660) (lf 180325276237892) (lf 180325276237892)) (node (lf 131407277777095) (lf 972874286601994262) (lf 131407277777095) (lf 131407277777095)) (node (lf 3424615) (lf 999907981276201030) (lf 3424615) (lf 3424615)))) (node (node (node (lf 112711552966797) (lf 1035927978913873974) (lf 127558248759390) (lf 112711552966797)) (node (lf 3020251173) (lf 981883682330198068) (lf 3020251173) (lf 3020251173)) (node (lf 123159329751244) (lf 972859992011096072) (lf 123159329751244) (lf 123159329751244)) (node (lf 8523800663) (lf 7674638256163890004000) (lf 8523800663) (lf 8523800663))) (node (node (lf 116558702772370) (lf 139646433361931) (lf 116558702772370) (lf 116558702772370)) (node (lf 135802505339063) (lf 1144014369366868022) (lf 135802505339063) (lf 135802505339063)) (node (lf 123709622509721) (lf 1044939576281907208) (lf 123709622509721) (lf 123709622509721)) (node (lf 3260681) (lf 999907975236206628) (lf 3260681) (lf 3260681))) (node (node (lf 981886983952621714) (lf 125354795368476) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 15235326147) (lf 125359358771296) (lf 15235326147) (lf 15235326147)) (node (lf 1585320401457250336) (lf 1044931879968833548) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3350935) (lf 1044946175633473578) (lf 3350935) (lf 3350935))) (node (node (lf 55528894341157) (lf 8412697176895033917484) (lf 55528894341157) (lf 55528894341157)) (node (lf 129207314784459) (lf 8265123247394833252438) (lf 129207314784459) (lf 129207314784459)) (node (lf 15638257893) (lf 7453367393773962166294) (lf 15638257893) (lf 15638257893)) (node (lf 3391859) (lf 130857454469230) (lf 3391859) (lf 3391859))))) (node (node (node (node (lf 286739) (lf 3506559) (lf 127557845893182) (lf 286739)) (node (lf 15503646887) (lf 8633895980591412068404) (lf 15503646887) (lf 15503646887)) (node (lf 112713566560397) (lf 8634112174264247173210) (lf 112713566560397) (lf 112713566560397)) (node (lf 69826572574827) (lf 999917874599149590) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1187857) (lf 15435874315) (lf 1187857) (lf 1187857)) (node (lf 4228243495) (lf 8633913996089433210934) (lf 4228243495) (lf 4228243495)) (node (lf 14698569923) (lf 882780298319003656) (lf 14698569923) (lf 14698569923)) (node (lf 3080313) (lf 972886381901168672) (lf 3080313) (lf 3080313))) (node (node (lf 7896026202252887867526) (lf 128653061865496) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 32439015923739) (lf 954865383100809274) (lf 32439015923739) (lf 32439015923739)) (node (lf 1558295504352788506) (lf 972891877848776712) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3326231) (lf 909828290939273254) (lf 3326231) (lf 3326231))) (node (node (lf 6375596055) (lf 8412526040109193527340) (lf 6375596055) (lf 6375596055)) (node (lf 125908377247941) (lf 139654620758136) (lf 125908377247941) (lf 125908377247941)) (node (lf 15369789635) (lf 1044946173620207628) (lf 15369789635) (lf 15369789635)) (node (lf 3473749) (lf 972885283463266352) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1105927) (lf 10201653272) (lf 127557845942340) (lf 1105927)) (node (lf 127555698213000) (lf 139650057355316) (lf 127555698213000) (lf 127555698213000)) (node (lf 6375989319) (lf 1035953266137808996) (lf 6375989319) (lf 6375989319)) (node (lf 1144045712696983758) (lf 118759605092378) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 11879456905) (lf 1008922873824018516) (lf 11879456905) (lf 11879456905)) (node (lf 11216124826914795126800) (lf 918834387058524214) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 65426780905495) (lf 8781397851398063046664) (lf 65426780905495) (lf 65426780905495)) (node (lf 17114783967) (lf 118758396182564) (lf 17114783967) (lf 17114783967))) (node (node (lf 119309428007063) (lf 9371909843336049639448) (lf 119309428007063) (lf 119309428007063)) (node (lf 69823216705591) (lf 128656551526476) (lf 69823216705591) (lf 69823216705591)) (node (lf 69825364451415) (lf 6272586616372495335436) (lf 69825364451415) (lf 69825364451415)) (node (lf 3260709) (lf 7674737338654227218470) (lf 3260709) (lf 3260709))) (node (node (lf 53328528777241) (lf 102266124582956) (lf 53328528777241) (lf 53328528777241)) (node (lf 127007486173379) (lf 9150639015030982262860) (lf 127007486173379) (lf 127007486173379)) (node (lf 15369781444) (lf 118757322424342) (lf 15369781444) (lf 15369781444)) (node (lf 3408225) (lf 118760007991358) (lf 3408225) (lf 3408225)))) (node (node (node (lf 221195) (lf 12080021511) (lf 972891882277961802) (lf 221195)) (node (lf 129204361715875) (lf 9150539922645040398388) (lf 129204361715875) (lf 129204361715875)) (node (lf 62127843434573) (lf 828739306377019400) (lf 62127843434573) (lf 62127843434573)) (node (lf 679987) (lf 127557845598234) (lf 679987) (lf 679987))) (node (node (lf 14161240211) (lf 1144034161180262490) (lf 14161240211) (lf 14161240211)) (node (lf 34638307680295) (lf 1008906379606097974) (lf 34638307680295) (lf 34638307680295)) (node (lf 135804653068487) (lf 909828288926007304) (lf 135804653068487) (lf 135804653068487)) (node (lf 3227907) (lf 882809985133166628) (lf 3227907) (lf 3227907))) (node (node (lf 102815008792731) (lf 9150395794262824747036) (lf 102815008792731) (lf 102815008792731)) (node (lf 1144019321196232862) (lf 126458199326806) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 140202699579599) (lf 828755799320117260) (lf 140202699579599) (lf 140202699579599)) (node (lf 3309873) (lf 909828291207708714) (lf 3309873) (lf 3309873))) (node (node (lf 1008894837687255184) (lf 8043699245025388494892) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 1663051) (lf 9150566961834990714964) (lf 1663051) (lf 1663051)) (node (lf 131407143526567) (lf 909828289865531414) (lf 131407143526567) (lf 131407143526567)) (node (lf 3441003) (lf 118760813297738) (lf 3441003) (lf 3441003)))) (node (node (node (lf 112161730035853) (lf 13691314252) (lf 112161730035853) (lf 112161730035853)) (node (lf 26941055082509) (lf 1008905280094470196) (lf 26941055082509) (lf 26941055082509)) (node (lf 123159329751184) (lf 828747002958528520) (lf 123159329751184) (lf 123159329751184)) (node (lf 7986667575) (lf 891813892027105312) (lf 7986667575) (lf 7986667575))) (node (node (lf 1237015) (lf 94568200896536) (lf 1237015) (lf 1237015)) (node (lf 1107989974287310998) (lf 117660227125306) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 136903762026649) (lf 7674728314962298044424) (lf 136903762026649) (lf 136903762026649)) (node (lf 3195149) (lf 127556905418788) (lf 3195149) (lf 3195149))) (node (node (lf 1946378253) (lf 136349911810076) (lf 1946378253) (lf 1946378253)) (node (lf 14161633475) (lf 136354475212896) (lf 14161633475) (lf 14161633475)) (node (lf 123710025179297) (lf 936849886958714892) (lf 123710025179297) (lf 123710025179297)) (node (lf 3293511) (lf 882806693846089776) (lf 3293511) (lf 3293511))) (node (node (lf 10773348927599370608674) (lf 9150566939844758159404) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 129207314768067) (lf 9371927891819419615318) (lf 129207314768067) (lf 129207314768067)) (node (lf 1925227) (lf 1044942875756363798) (lf 1925227) (lf 1925227)) (node (lf 3252619) (lf 972885284402790462) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1335431) (lf 112159246352395) (lf 7453376426261984362564) (lf 1335431)) (node (lf 11879637129) (lf 8486340042399976734772) (lf 11879637129) (lf 11879637129)) (node (lf 936861435992506508) (lf 1117012562409291866) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 62129856897103) (lf 7453205266386399789082) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 5435957261) (lf 917511) (lf 5435957261) (lf 5435957261)) (node (lf 11879702695) (lf 117659958689846) (lf 11879702695) (lf 11879702695)) (node (lf 186922681647172) (lf 118756382900232) (lf 186922681647172) (lf 186922681647172)) (node (lf 16712016089) (lf 972888580924456992) (lf 16712016089) (lf 16712016089))) (node (node (lf 18143619768329) (lf 8265060162915189489688) (lf 18143619768329) (lf 18143619768329)) (node (lf 104466155389082) (lf 981886980865081402) (lf 104466155389082) (lf 104466155389082)) (node (lf 122060489244874) (lf 999917873659625480) (lf 122060489244874) (lf 122060489244874)) (node (lf 3162395) (lf 127555698212902) (lf 3162395) (lf 3162395))) (node (node (lf 12819112095) (lf 9371756731943835041836) (lf 12819112095) (lf 12819112095)) (node (lf 1026937276964839618) (lf 8486457149184428113996) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 15504007331) (lf 127557845483532) (lf 15504007331) (lf 15504007331)) (node (lf 3424599) (lf 972886382974910512) (lf 3424599) (lf 3424599)))) (node (node (node (lf 581639) (lf 1008889888475185176) (lf 7674755370644922777670) (lf 581639)) (node (lf 58827831877675) (lf 8412634130898297126964) (lf 58827831877675) (lf 58827831877675)) (node (lf 14027448519) (lf 9150639028225121796196) (lf 14027448519) (lf 14027448519)) (node (lf 1144045712428351662) (lf 972881983451938842) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 14027202705) (lf 1144030862645379156) (lf 14027202705) (lf 14027202705)) (node (lf 11879686289) (lf 954863184077553718) (lf 11879686289) (lf 11879686289)) (node (lf 12618104422856248573974) (lf 8781415865796572561416) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 17114587327) (lf 127554757672996) (lf 17114587327) (lf 17114587327))) (node (node (lf 12416393353) (lf 8486511163792654336024) (lf 12416393353) (lf 12416393353)) (node (lf 11732696719070832476190) (lf 117661971955796) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 105785658228184424395685918) (lf 7453205258689818394636) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3227943) (lf 8191264187117543702566) (lf 3227943) (lf 3227943))) (node (node (lf 10625756950164884652048) (lf 9371783753541599313964) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 1035941177349128326) (lf 9372062994310682837068) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 61029808136231) (lf 972868789043773462) (lf 61029808136231) (lf 61029808136231)) (node (lf 3514795) (lf 936856486981271620) (lf 3514795) (lf 3514795)))) (node (node (node (lf 80999653353768227677749252) (lf 1008905281637974068) (lf 127557845991498) (lf 80999653353768227677749252)) (node (lf 1053937981860438178) (lf 8412679166894570913844) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 62128917192781) (lf 972854494452875272) (lf 62128917192781) (lf 62128917192781)) (node (lf 1859795) (lf 828753601639006240) (lf 1859795) (lf 1859795))) (node (node (lf 12147990675) (lf 123154362925152) (lf 12147990675) (lf 12147990675)) (node (lf 65424633159703) (lf 1026920778115612726) (lf 65424633159703) (lf 65424633159703)) (node (lf 9076798002144061571222) (lf 127555697967112) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3449251) (lf 1071961172301299748) (lf 3449251) (lf 3449251))) (node (node (lf 120409073885339) (lf 9150404801462079504412) (lf 120409073885339) (lf 120409073885339)) (node (lf 4765294659) (lf 139652339056726) (lf 4765294659) (lf 4765294659)) (node (lf 9371954918371161194654) (lf 972870987395973132) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 3408183) (lf 7453340383171314171946) (lf 3408183) (lf 3408183))) (node (node (lf 3422855203) (lf 9150503889449974857772) (lf 3422855203) (lf 3422855203)) (node (lf 99739700883462732043010058) (lf 9371972926716181774420) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 135805189808295) (lf 127555698081814) (lf 135805189808295) (lf 135805189808295)) (node (lf 3309935) (lf 999913478834339920) (lf 3309935) (lf 3309935)))) (node (node (node (lf 81605370723245044590002182) (lf 14227767307) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 96768634470540) (lf 1026919678603984948) (lf 96768634470540) (lf 96768634470540)) (node (lf 6107603027) (lf 972862191034384392) (lf 6107603027) (lf 6107603027)) (node (lf 16712130743) (lf 999900283084193824) (lf 16712130743) (lf 16712130743))) (node (node (lf 84022336846697872777953286) (lf 98966247473176) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 136901614297269) (lf 126456320278586) (lf 136901614297269) (lf 136901614297269)) (node (lf 9150593986187843240088) (lf 8781532959386884407304) (lf 9150593986187843240088) (lf 9150593986187843240088)) (node (lf 3326221) (lf 127557308121124) (lf 3326221) (lf 3326221))) (node (node (lf 10537361549) (lf 9150548916650155622428) (lf 10537361549) (lf 10537361549)) (node (lf 5167947843) (lf 15301738596) (lf 5167947843) (lf 5167947843)) (node (lf 15101272273) (lf 1071957875780075532) (lf 15101272273) (lf 15101272273)) (node (lf 3490121) (lf 118759605272624) (lf 3490121) (lf 3490121))) (node (node (lf 1368103) (lf 1035922479812231212) (lf 1368103) (lf 1368103)) (node (lf 1053962173263995074) (lf 8634103164865969160278) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 1630363545428901930) (lf 972886381230080022) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3449251) (lf 7674737351848366751806) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1597603) (lf 123154362793995) (lf 1044943978355015748) (lf 1597603)) (node (lf 15637733513) (lf 117659824472116) (lf 15637733513) (lf 15637733513)) (node (lf 1695823) (lf 9150621011627589025888) (lf 1695823) (lf 1695823)) (node (lf 69826438291535) (lf 7453232287984164061210) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 3288604689) (lf 16644104312) (lf 3288604689) (lf 3288604689)) (node (lf 12819226795) (lf 126456051843126) (lf 12819226795) (lf 12819226795)) (node (lf 22817710148) (lf 7010510420318724866056) (lf 22817710148) (lf 22817710148)) (node (lf 1121531562716496056) (lf 972891879459389472) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 10805780631) (lf 8412670144302153367576) (lf 10805780631) (lf 10805780631)) (node (lf 483357) (lf 1116994970223247418) (lf 483357) (lf 483357)) (node (lf 1826911) (lf 1071984263790706696) (lf 1826911) (lf 1826911)) (node (lf 3293467) (lf 972881984257245222) (lf 3293467) (lf 3293467))) (node (node (lf 14966579355) (lf 7896026213243641315372) (lf 14966579355) (lf 14966579355)) (node (lf 6912794691) (lf 8634040108973627719756) (lf 6912794691) (lf 6912794691)) (node (lf 1876069) (lf 828750302432985110) (lf 1876069) (lf 1876069)) (node (lf 3440987) (lf 972891880533131312) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1630343) (lf 1143997877296545816) (lf 8191291226307494019142) (lf 1630343)) (node (lf 90068884532267569981440010) (lf 9371864822732938641460) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14966972619) (lf 9150639029324633423974) (lf 14966972619) (lf 14966972619)) (node (lf 202317723713584) (lf 7453376403172240179226) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 3422740499) (lf 117656804786262) (lf 3422740499) (lf 3422740499)) (node (lf 3691405347) (lf 8412679167994082541622) (lf 3691405347) (lf 3691405347)) (node (lf 122610110881991) (lf 7453277314084833198088) (lf 122610110881991) (lf 122610110881991)) (node (lf 140203773386943) (lf 127555160375332) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 119307817394313) (lf 9150611964845915668504) (lf 119307817394313) (lf 119307817394313)) (node (lf 105015911309471) (lf 126458065109076) (lf 105015911309471) (lf 105015911309471)) (node (lf 123710025195679) (lf 855760899175383052) (lf 123710025195679) (lf 123710025195679)) (node (lf 3162411) (lf 999917875672891430) (lf 3162411) (lf 3162411))) (node (node (lf 88521223381137) (lf 119858310889516) (lf 88521223381137) (lf 88521223381137)) (node (lf 5436399685) (lf 8634040113371674230868) (lf 5436399685) (lf 5436399685)) (node (lf 13208400238163494748198) (lf 7453250300183650320406) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3457381) (lf 1071964475802632260) (lf 3457381) (lf 3457381)))) (node (node (node (lf 81000834017453136196747268) (lf 12214255627) (lf 127557846040656) (lf 81000834017453136196747268)) (node (lf 1417261) (lf 9371909858729212428340) (lf 1417261) (lf 1417261)) (node (lf 62128917192721) (lf 7231799291609604079624) (lf 62128917192721) (lf 62128917192721)) (node (lf 8121147495) (lf 972868789714862112) (lf 8121147495) (lf 8121147495))) (node (node (lf 14295474329) (lf 1117019160485757030) (lf 14295474329) (lf 14295474329)) (node (lf 11437512780695877238806) (lf 1053942375879884854) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 123709622509781) (lf 7453340364479616499720) (lf 123709622509781) (lf 123709622509781)) (node (lf 3383707) (lf 127556502716452) (lf 3383707) (lf 3383707))) (node (node (lf 837756402579759250) (lf 116558702215196) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 6644359235) (lf 128657491050586) (lf 6644359235) (lf 6644359235)) (node (lf 1843297) (lf 7305703363693911605260) (lf 1843297) (lf 1843297)) (node (lf 3211583) (lf 7453376411968333201450) (lf 3211583) (lf 3211583))) (node (node (lf 15235113123) (lf 8412679162496524402732) (lf 15235113123) (lf 15235113123)) (node (lf 120410416455883) (lf 9371999948313946046548) (lf 120410416455883) (lf 120410416455883)) (node (lf 9076843046387410583718) (lf 7453340372176197894166) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3457393) (lf 15571026104) (lf 3457393) (lf 3457393)))) (node (node (node (lf 1695889) (lf 14630838362) (lf 1695889) (lf 1695889)) (node (lf 11812577420) (lf 1035926877858742324) (lf 11812577420) (lf 11812577420)) (node (lf 5839151123) (lf 7231844327605877866504) (lf 5839151123) (lf 5839151123)) (node (lf 16577781975) (lf 972881983854592032) (lf 16577781975) (lf 16577781975))) (node (node (lf 84023517546408279781031942) (lf 8633913979596758794264) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12416622745) (lf 139650460008506) (lf 12416622745) (lf 12416622745)) (node (lf 1794139) (lf 8191246156226359771144) (lf 1794139) (lf 1794139)) (node (lf 3260687) (lf 130857453862948) (lf 3260687) (lf 3260687))) (node (node (lf 2214846491) (lf 9150638988642703196188) (lf 2214846491) (lf 2214846491)) (node (lf 6778626117) (lf 15435956326) (lf 6778626117) (lf 6778626117)) (node (lf 1013431976446263456) (lf 7453367388276404027404) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3391821) (lf 7305766433879904206896) (lf 3391821) (lf 3391821))) (node (node (lf 10847144907794593103878) (lf 9371999926323713490988) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 44535388921869) (lf 9150639020528540401750) (lf 44535388921869) (lf 44535388921869)) (node (lf 129207851638955) (lf 7674755344256643710998) (lf 129207851638955) (lf 129207851638955)) (node (lf 3187075) (lf 7674755366246876266558) (lf 3187075) (lf 3187075)))))) (node (node (node (node (node (lf 155659) (lf 3408255) (lf 1044949475510583358) (lf 155659)) (node (lf 15503515811) (lf 100067638165556) (lf 15503515811) (lf 15503515811)) (node (lf 1495239061920055308) (lf 8634103167064992415834) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 1071985919098699946) (lf 972891878788300822) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 1695903) (lf 15301640199) (lf 1695903) (lf 1695903)) (node (lf 7449485359) (lf 1144013269855240244) (lf 7449485359) (lf 7449485359)) (node (lf 14698602707) (lf 8191075019440519381000) (lf 14698602707) (lf 14698602707)) (node (lf 25233924214) (lf 1044942876427452448) (lf 25233924214) (lf 25233924214))) (node (node (lf 118209782210711) (lf 123155503644696) (lf 118209782210711) (lf 118209782210711)) (node (lf 1531963) (lf 918836586081779770) (lf 1531963) (lf 1531963)) (node (lf 1558297154224275530) (lf 8191264170624869285896) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3227927) (lf 855785095410728998) (lf 3227927) (lf 3227927))) (node (node (lf 4228112411) (lf 7822230229749414133804) (lf 4228112411) (lf 4228112411)) (node (lf 117111747289283) (lf 139653681234026) (lf 117111747289283) (lf 117111747289283)) (node (lf 7181459523) (lf 7674755338759085572108) (lf 7181459523) (lf 7181459523)) (node (lf 3375445) (lf 7305793455477668479024) (lf 3375445) (lf 3375445)))) (node (node (node (lf 2483134469) (lf 139647037456395) (lf 8191291225207982391364) (lf 2483134469)) (node (lf 101166882275464) (lf 128654940913716) (lf 101166882275464) (lf 101166882275464)) (node (lf 5302214727) (lf 1144037459111051360) (lf 5302214727) (lf 5302214727)) (node (lf 131407411994799) (lf 882806692369694746) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 11879456909) (lf 954875280248963148) (lf 11879456909) (lf 11879456909)) (node (lf 1450033) (lf 7822338321638029361206) (lf 1450033) (lf 1450033)) (node (lf 118761551708356) (lf 972868788104249352) (lf 118761551708356) (lf 118761551708356)) (node (lf 1720444884563509310) (lf 1071984265401319456) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 101715631349911) (lf 8265105198911463276568) (lf 101715631349911) (lf 101715631349911)) (node (lf 1564735) (lf 123158993305676) (lf 1564735) (lf 1564735)) (node (lf 53332690001951) (lf 7453160222693544607756) (lf 53332690001951) (lf 53332690001951)) (node (lf 3178789) (lf 7674728331454972461094) (lf 3178789) (lf 3178789))) (node (node (lf 1318945) (lf 819749697698054188) (lf 1318945) (lf 1318945)) (node (lf 56630687883331) (lf 8486529206778466173004) (lf 56630687883331) (lf 56630687883331)) (node (lf 127558718603460) (lf 792716001010810902) (lf 127558718603460) (lf 127558718603460)) (node (lf 3318163) (lf 882809992917844030) (lf 3318163) (lf 3318163)))) (node (node (node (lf 10268844169) (lf 11543830572) (lf 1071975471858434118) (lf 10268844169)) (node (lf 129204227498147) (lf 8486457135990288580660) (lf 129204227498147) (lf 129204227498147)) (node (lf 1712209) (lf 1117021358502314090) (lf 1712209) (lf 1712209)) (node (lf 974931) (lf 972891879056736282) (lf 974931) (lf 974931))) (node (node (lf 1728659) (lf 1053962166686400523) (lf 1728659) (lf 1728659)) (node (lf 169328347856932) (lf 981884781841825846) (lf 169328347856932) (lf 169328347856932)) (node (lf 135804250415255) (lf 855785093397463048) (lf 135804250415255) (lf 135804250415255)) (node (lf 17047683296) (lf 14497021988) (lf 17047683296) (lf 17047683296))) (node (node (lf 85232590831888008332066826) (lf 94568469331996) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 860289795624386718) (lf 119861129461846) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 122610245099679) (lf 828753600296828940) (lf 122610245099679) (lf 122610245099679)) (node (lf 3178801) (lf 7305703380186586021930) (lf 3178801) (lf 3178801))) (node (node (lf 1008894837821505688) (lf 11543642156) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 180324605132808) (lf 8412697198885266473044) (lf 180324605132808) (lf 180324605132808)) (node (lf 135805324288199) (lf 855785094336987158) (lf 135805324288199) (lf 135805324288199)) (node (lf 3457383) (lf 127556637884486) (lf 3457383) (lf 3457383)))) (node (node (node (lf 94568470151309) (lf 12483354682) (lf 1071978771601277022) (lf 94568470151309)) (node (lf 24741897609229) (lf 9150566944242804670516) (lf 24741897609229) (lf 24741897609229)) (node (lf 1008921229322190992) (lf 8191029983444245594120) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 8523800631) (lf 972874287273082912) (lf 8523800631) (lf 8523800631))) (node (node (lf 116560313385106) (lf 1144050653854679160) (lf 116560313385106) (lf 116560313385106)) (node (lf 135802102669463) (lf 9372062982216054931510) (lf 135802102669463) (lf 135802102669463)) (node (lf 136903762043033) (lf 8781505937789120135176) (lf 136903762043033) (lf 136903762043033)) (node (lf 3293449) (lf 936859778536783908) (lf 3293449) (lf 3293449))) (node (node (lf 1286173) (lf 126454307012636) (lf 1286173) (lf 1286173)) (node (lf 13624729795) (lf 126458870415456) (lf 13624729795) (lf 13624729795)) (node (lf 193520556703776) (lf 882806691430170636) (lf 193520556703776) (lf 193520556703776)) (node (lf 3547567) (lf 8781559999676346351658) (lf 3547567) (lf 3547567))) (node (node (lf 55528357404677) (lf 8486484153190006341676) (lf 55528357404677) (lf 55528357404677)) (node (lf 120410416439491) (lf 8412697199984778100822) (lf 120410416439491) (lf 120410416439491)) (node (lf 16712016103) (lf 7674728322658879438870) (lf 16712016103) (lf 16712016103)) (node (lf 3424627) (lf 7305793463174249873470) (lf 3424627) (lf 3424627))))) (node (node (node (node (lf 548883) (lf 83571943604235) (lf 1071975471321563198) (lf 548883)) (node (lf 127005875298467) (lf 9150404814656219037748) (lf 127005875298467) (lf 127005875298467)) (node (lf 114912724033677) (lf 9150621008329054142554) (lf 114912724033677) (lf 114912724033677)) (node (lf 62129856929871) (lf 127557845565462) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 1140957193) (lf 15704342535) (lf 1140957193) (lf 1140957193)) (node (lf 7449468967) (lf 9150422830154240180278) (lf 7449468967) (lf 7449468967)) (node (lf 14698569875) (lf 891787497707962376) (lf 14698569875) (lf 14698569875)) (node (lf 16712130793) (lf 8191246169420499304480) (lf 16712130793) (lf 16712130793))) (node (node (lf 7896026205551489900678) (lf 10201464856) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 105015911211163) (lf 8412679170193105797178) (lf 105015911211163) (lf 105015911211163)) (node (lf 122610245066955) (lf 8191291192222633558024) (lf 122610245066955) (lf 122610245066955)) (node (lf 3424537) (lf 936849888703545382) (lf 3424537) (lf 3424537))) (node (node (lf 6375858207) (lf 8486313016404165951532) (lf 6375858207) (lf 6375858207)) (node (lf 116561924366530) (lf 7896161338824648720460) (lf 116561924366530) (lf 116561924366530)) (node (lf 15369789603) (lf 8781559983183671934988) (lf 15369789603) (lf 15369789603)) (node (lf 3490133) (lf 1044942877501194288) (lf 3490133) (lf 3490133)))) (node (node (node (lf 73735) (lf 954846692946640920) (lf 1071975471724216388) (lf 73735)) (node (lf 1044936280432230536) (lf 7822338320538517733428) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 7449731143) (lf 9150621013826612281444) (lf 7449731143) (lf 7449731143)) (node (lf 1144045712696983726) (lf 999900282681540634) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 14026940553) (lf 1026937272333533268) (lf 14026940553) (lf 14026940553)) (node (lf 11216124826914795126800) (lf 9150503894947532996662) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 12618104422856248672326) (lf 828755799051681800) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 17114783935) (lf 855777391849848868) (lf 17114783935) (lf 17114783935))) (node (node (lf 10805780617) (lf 8265123213309972791320) (lf 10805780617) (lf 10805780617)) (node (lf 69823216672815) (lf 13691125836) (lf 69823216672815) (lf 69823216672815)) (node (lf 69825364451407) (lf 828747003226963980) (lf 69825364451407) (lf 69825364451407)) (node (lf 3309861) (lf 972886382303821862) (lf 3309861) (lf 3309861))) (node (node (lf 53328528744465) (lf 7822257251347178405932) (lf 53328528744465) (lf 53328528744465)) (node (lf 127008023044291) (lf 9371999943915899535436) (lf 127008023044291) (lf 127008023044291)) (node (lf 15571132612) (lf 828753600967917590) (lf 15571132612) (lf 15571132612)) (node (lf 3440993) (lf 127556101013566) (lf 3440993) (lf 3440993)))) (node (node (node (lf 352267) (lf 12080701492) (lf 8191291228506517274698) (lf 352267)) (node (lf 129205167055019) (lf 9371900851529957670964) (lf 129205167055019) (lf 129205167055019)) (node (lf 7583965263) (lf 7305541231908302716936) (lf 7583965263) (lf 7583965263)) (node (lf 1666396739890462770) (lf 909815090625413152) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 10537345171) (lf 1144034160575987723) (lf 10537345171) (lf 10537345171)) (node (lf 30239992635415) (lf 9150593966940080570422) (lf 30239992635415) (lf 30239992635415)) (node (lf 122609976533143) (lf 936849886690279432) (lf 122609976533143) (lf 122609976533143)) (node (lf 3293443) (lf 909831583300042788) (lf 3293443) (lf 3293443))) (node (node (lf 120407194837147) (lf 100066027552796) (lf 120407194837147) (lf 120407194837147)) (node (lf 1144019320927797406) (lf 128657222615126) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 140202699579551) (lf 7010528436916257636364) (lf 140202699579551) (lf 140202699579551)) (node (lf 3309875) (lf 936849888971980842) (lf 3309875) (lf 3309875))) (node (node (lf 1335331) (lf 8265060173910305767468) (lf 1335331) (lf 1335331)) (node (lf 58829979623499) (lf 8486529211176512684116) (lf 58829979623499) (lf 58829979623499)) (node (lf 127008828350631) (lf 936849887629803542) (lf 127008828350631) (lf 127008828350631)) (node (lf 3457387) (lf 999910180299456586) (lf 3457387) (lf 3457387)))) (node (node (node (lf 253969) (lf 13690830859) (lf 253969) (lf 253969)) (node (lf 3288702989) (lf 9150593965840568942644) (lf 3288702989) (lf 3288702989)) (node (lf 123159329734800) (lf 7305604282303086018568) (lf 123159329734800) (lf 123159329734800)) (node (lf 17114800375) (lf 909828290536620064) (lf 17114800375) (lf 17114800375))) (node (node (lf 30238247673875) (lf 8633850929201975492632) (lf 30238247673875) (lf 30238247673875)) (node (lf 1107986675685179542) (lf 119859250413626) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 136904298930329) (lf 972885280778911752) (lf 136904298930329) (lf 136904298930329)) (node (lf 3244301) (lf 1071967769371164708) (lf 3244301) (lf 3244301))) (node (node (lf 2214830093) (lf 139648446742556) (lf 2214830093) (lf 2214830093)) (node (lf 15235375299) (lf 139653010145376) (lf 15235375299) (lf 15235375299)) (node (lf 15101321425) (lf 118759604977676) (lf 15101321425) (lf 15101321425)) (node (lf 3342663) (lf 891813893100847152) (lf 3342663) (lf 3342663))) (node (node (lf 10773348923200854310916) (lf 9371927868729675431980) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 981897982156300482) (lf 8486511197877514797142) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 61030076604459) (lf 8781532967083465801750) (lf 61030076604459) (lf 61030076604459)) (node (lf 3375481) (lf 1044942878440718398) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 1597575) (lf 116557292929035) (lf 7674737355146901635140) (lf 1597575)) (node (lf 15637815463) (lf 9150422829054728552500) (lf 15637815463) (lf 15637815463)) (node (lf 114362968260748) (lf 9150612004428334268512) (lf 114362968260748) (lf 114362968260748)) (node (lf 69826572574799) (lf 972865490777276442) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 2214731785) (lf 1106032) (lf 2214731785) (lf 2214731785)) (node (lf 12819243183) (lf 119858981978166) (lf 12819243183) (lf 12819243183)) (node (lf 22817710162) (lf 999873890375467016) (lf 22817710162) (lf 22817710162)) (node (lf 16712016057) (lf 8191264183819008819232) (lf 16712016057) (lf 16712016057))) (node (node (lf 153933775577110) (lf 8633995044390051610648) (lf 153933775577110) (lf 153933775577110)) (node (lf 12550750362) (lf 9150611983537613340730) (lf 12550750362) (lf 12550750362)) (node (lf 122060489244826) (lf 127557845450760) (lf 122060489244826) (lf 122060489244826)) (node (lf 3195163) (lf 1071957877524906022) (lf 3195163) (lf 3195163))) (node (node (lf 14966595743) (lf 6863008545114027376684) (lf 14966595743) (lf 14966595743)) (node (lf 125358554316997) (lf 954875278705459276) (lf 125358554316997) (lf 125358554316997)) (node (lf 15772442819) (lf 1071984264059142156) (lf 15772442819) (lf 15772442819)) (node (lf 3490135) (lf 7674755358550294872112) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1122439) (lf 1035911486239457304) (lf 8191264204709729747014) (lf 1122439)) (node (lf 90067113590792198824411146) (lf 8486421107193269551156) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14966989007) (lf 9371999957110039068772) (lf 14966989007) (lf 14966989007)) (node (lf 9372022478413690945710) (lf 8191210137324945391642) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 7674638256168252833928) (lf 1008923973335646294) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 97318457409680) (lf 9150539923744552026166) (lf 97318457409680) (lf 97318457409680)) (node (lf 122610110882003) (lf 7010555456314998652936) (lf 122610110882003) (lf 122610110882003)) (node (lf 140204310388959) (lf 855780690384781348) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 14563877001) (lf 1008889886931681304) (lf 14563877001) (lf 14563877001)) (node (lf 11732696719070564040734) (lf 119860995244116) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 123710025195735) (lf 7674566187574735667212) (lf 123710025195735) (lf 123710025195735)) (node (lf 3260711) (lf 1044946175365038118) (lf 3260711) (lf 3260711))) (node (node (lf 10625756950164884619280) (lf 112161729380396) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 1035945575395639430) (lf 8043744303011894837332) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 65427854647335) (lf 1044926383081701398) (lf 65427854647335) (lf 65427854647335)) (node (lf 3375461) (lf 118760410644548) (lf 3375461) (lf 3375461)))) (node (node (node (lf 81000833945388945089052676) (lf 1116991672695062580) (lf 1071975472126869578) (lf 81000833945388945089052676)) (node (lf 1053944579064430763) (lf 8634040095779488186420) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 7584096337) (lf 5903633718300100444168) (lf 7584096337) (lf 7584096337)) (node (lf 16510632146) (lf 7305658338692754096160) (lf 16510632146) (lf 16510632146))) (node (node (lf 14295474323) (lf 1117015861950873696) (lf 14295474323) (lf 14295474323)) (node (lf 11437260579116744491030) (lf 9371972910223507357750) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 9076770979996205891734) (lf 1071957875511640072) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3482023) (lf 909834881834975268) (lf 3482023) (lf 3482023))) (node (node (lf 102815008776339) (lf 102265050841116) (lf 102815008776339) (lf 102815008776339)) (node (lf 5033730115) (lf 123159932829786) (lf 5033730115) (lf 5033730115)) (node (lf 9371954918371161129118) (lf 1044928581433901068) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3424567) (lf 972881984525680682) (lf 3424567) (lf 3424567))) (node (node (lf 2886000675) (lf 9371864818334892130348) (lf 2886000675) (lf 2886000675)) (node (lf 99740291179273090748661770) (lf 9150621005030519259220) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 9076870068535266394310) (lf 1071957876451164182) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3375473) (lf 127557308973136) (lf 3375473) (lf 3375473)))) (node (node (node (lf 1187975) (lf 14362402902) (lf 1187975) (lf 1187975)) (node (lf 11812577450) (lf 9150611980239078457396) (lf 11812577450) (lf 11812577450)) (node (lf 5704933395) (lf 1044919785072312328) (lf 5704933395) (lf 5704933395)) (node (lf 17114783975) (lf 127555698163744) (lf 17114783975) (lf 17114783975))) (node (node (lf 84023517438318590189256710) (lf 100065759117336) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12416639129) (lf 128655343566906) (lf 12416639129) (lf 12416639129)) (node (lf 1117012018962530456) (lf 7453376393276635529224) (lf 1117012018962530456) (lf 1117012018962530456)) (node (lf 3162383) (lf 122060286967844) (lf 3162383) (lf 3162383))) (node (node (lf 10805813389) (lf 9150593952646429409308) (lf 10805813389) (lf 10805813389)) (node (lf 6778560579) (lf 136354743648356) (lf 6778560579) (lf 6778560579)) (node (lf 123709622460577) (lf 7453340366678639755276) (lf 123709622460577) (lf 123709622460577)) (node (lf 3162443) (lf 999900284157935664) (lf 3162443) (lf 3162443))) (node (node (lf 56628540137507) (lf 9371981911925203976236) (lf 56628540137507) (lf 56628540137507)) (node (lf 1053962173398212802) (lf 1026938370301657174) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1630361895557480490) (lf 8191246163922941165590) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3473785) (lf 972886383914434622) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 106663500726406) (lf 126452897726475) (lf 7674755369545411149892) (lf 106663500726406)) (node (lf 12416589961) (lf 119858847760436) (lf 12416589961) (lf 12416589961)) (node (lf 5436465227) (lf 9371981940512506298464) (lf 5436465227) (lf 5436465227)) (node (lf 110621361578709332567638062) (lf 828755800259641370) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 5436088337) (lf 16643981323) (lf 5436088337) (lf 5436088337)) (node (lf 16040452267) (lf 128655075131446) (lf 16040452267) (lf 16040452267)) (node (lf 119311307530437) (lf 7231871349203642138632) (lf 119311307530437) (lf 119311307530437)) (node (lf 2089087) (lf 8191291205416773091360) (lf 2089087) (lf 2089087))) (node (node (lf 10268893321) (lf 8634031073187070640152) (lf 10268893321) (lf 10268893321)) (node (lf 434221) (lf 9372062984415078187066) (lf 434221) (lf 434221)) (node (lf 53332690034775) (lf 675616912335618060) (lf 53332690034775) (lf 53332690034775)) (node (lf 3178785) (lf 1044939578295173158) (lf 3178785) (lf 3178785))) (node (node (lf 12819095703) (lf 8043600165833586163756) (lf 12819095703) (lf 12819095703)) (node (lf 6912860231) (lf 9150548943038434689100) (lf 6912860231) (lf 6912860231)) (node (lf 195719848542276) (lf 7453205264187376533526) (lf 195719848542276) (lf 195719848542276)) (node (lf 3473755) (lf 999917876343980080) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1122313) (lf 10469212167) (lf 1044949476047454278) (lf 1122313)) (node (lf 96218878664867) (lf 7896161325630509187124) (lf 96218878664867) (lf 96218878664867)) (node (lf 16040714443) (lf 9371999958209550696550) (lf 16040714443) (lf 16040714443)) (node (lf 1657386792661942320) (lf 7674755346455666966554) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 5570224147) (lf 1117010364392734806) (lf 5570224147) (lf 5570224147)) (node (lf 3691405331) (lf 8486466144289054965814) (lf 3691405331) (lf 3691405331)) (node (lf 135804653084887) (lf 7674638242969750470664) (lf 135804653084887) (lf 135804653084887)) (node (lf 1148553160883421374) (lf 107764488110116) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 119309428072601) (lf 9371981900930087698456) (lf 119309428072601) (lf 119309428072601)) (node (lf 140200551866551) (lf 128657088397396) (lf 140200551866551) (lf 140200551866551)) (node (lf 123710025162959) (lf 891789696731217932) (lf 123710025162959) (lf 123710025162959)) (node (lf 3195179) (lf 127557845696550) (lf 3195179) (lf 3195179))) (node (node (lf 123705863938201) (lf 123156845821996) (lf 123705863938201) (lf 123705863938201)) (node (lf 4765294601) (lf 963886876006727764) (lf 4765294601) (lf 4765294601)) (node (lf 131407277777123) (lf 828759098526138390) (lf 131407277777123) (lf 131407277777123)) (node (lf 3506533) (lf 909835988728627270) (lf 3506533) (lf 3506533)))) (node (node (node (lf 95118293082253) (lf 954863185621057590) (lf 1071975472529522768) (lf 95118293082253)) (node (lf 26941055131685) (lf 8265123228703135580212) (lf 26941055131685) (lf 26941055131685)) (node (lf 101553901350691461298487312) (lf 7305586267904576503816) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 8121147479) (lf 1044926383752790048) (lf 8121147479) (lf 8121147479))) (node (node (lf 14295670937) (lf 1144040758250029158) (lf 14295670937) (lf 14295670937)) (node (lf 11437512784544503480342) (lf 9150639002936354357302) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 136903762043093) (lf 7674701293364533772296) (lf 136903762043093) (lf 136903762043093)) (node (lf 3178761) (lf 909835981346619428) (lf 3178761) (lf 3178761))) (node (node (lf 981871590655615122) (lf 117658213859356) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 13356277955) (lf 14630649946) (lf 13356277955) (lf 13356277955)) (node (lf 53332689952801) (lf 7453277316283856453644) (lf 53332689952801) (lf 53332689952801)) (node (lf 3244351) (lf 7674755355251759988778) (lf 3244351) (lf 3244351))) (node (node (lf 124256223805603) (lf 9150548925446248644652) (lf 124256223805603) (lf 124256223805603)) (node (lf 129206509478091) (lf 1117009263874408532) (lf 129206509478091) (lf 129206509478091)) (node (lf 9076870068535266164902) (lf 972881983183503382) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3482023) (lf 130856380727406) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1302663) (lf 14630469643) (lf 1302663) (lf 1302663)) (node (lf 1433647) (lf 9371981916323250487348) (lf 1433647) (lf 1433647)) (node (lf 14430150867) (lf 7305631303900850290696) (lf 14430150867) (lf 14430150867)) (node (lf 16577781943) (lf 1044939577892519968) (lf 16577781943) (lf 16577781943))) (node (node (lf 100615582834835) (lf 112160387203096) (lf 100615582834835) (lf 100615582834835)) (node (lf 16711622837) (lf 7822338323837052616762) (lf 16711622837) (lf 16711622837)) (node (lf 52232909905995) (lf 1044943974328483848) (lf 52232909905995) (lf 52232909905995)) (node (lf 3293455) (lf 828755801064947750) (lf 3293455) (lf 3293455))) (node (node (lf 2214846487) (lf 1116978477548830748) (lf 2214846487) (lf 2214846487)) (node (lf 6778691653) (lf 136354877866086) (lf 6778691653) (lf 6778691653)) (node (lf 1859683) (lf 972885281047347212) (lf 1859683) (lf 1859683)) (node (lf 3440973) (lf 7453340386469849055280) (lf 3440973) (lf 3440973))) (node (node (lf 10847144912193109417990) (lf 1116987273641852972) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 42336231399437) (lf 1117010363386036310) (lf 42336231399437) (lf 42336231399437)) (node (lf 130857656139978) (lf 972888580253368342) (lf 130857656139978) (lf 130857656139978)) (node (lf 3219847) (lf 972888582937722942) (lf 3219847) (lf 3219847)))))) (node (node (node (node (node (lf 286731) (lf 3441023) (lf 8781587032269226901566) (lf 286731)) (node (lf 12282355879) (lf 7896026217641687826484) (lf 12282355879) (lf 12282355879)) (node (lf 114912724082885) (lf 1026940569324912730) (lf 114912724082885) (lf 114912724082885)) (node (lf 1957999) (lf 8191291199919214952470) (lf 1957999) (lf 1957999))) (node (node (lf 1695919) (lf 15301640203) (lf 1695919) (lf 1695919)) (node (lf 3154468903) (lf 102266795671606) (lf 3154468903) (lf 3154468903)) (node (lf 14430134467) (lf 1044923083607244808) (lf 14430134467) (lf 14430134467)) (node (lf 25233924214) (lf 7453376406470775062560) (lf 25233924214) (lf 25233924214))) (node (node (lf 6715326495144419672198) (lf 125354526933016) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 3959775259) (lf 8265096210403906191418) (lf 3959775259) (lf 3959775259)) (node (lf 1558297154224275482) (lf 1044946173351772168) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3277079) (lf 882806693175001126) (lf 3277079) (lf 3277079))) (node (node (lf 6375596059) (lf 8043591158634331406380) (lf 6375596059) (lf 6375596059)) (node (lf 125907840311491) (lf 16643981424) (lf 125907840311491) (lf 125907840311491)) (node (lf 15504023779) (lf 972888579582279692) (lf 15504023779) (lf 15504023779)) (node (lf 3391829) (lf 7453367408067613327408) (lf 3391829) (lf 3391829)))) (node (node (node (lf 4630618117) (lf 819738704125280280) (lf 1044949475913236548) (lf 4630618117)) (node (lf 127555698294950) (lf 12080513076) (lf 127555698294950) (lf 127555698294950)) (node (lf 6375989323) (lf 9372063005305799114848) (lf 6375989323) (lf 6375989323)) (node (lf 140203773485263) (lf 891813891624452122) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 14026940557) (lf 1026932874287022156) (lf 14026940557) (lf 14026940557)) (node (lf 62125695672337) (lf 8486421108292781178934) (lf 62125695672337) (lf 62125695672337)) (node (lf 1761367) (lf 8191102041038283653128) (lf 1761367) (lf 1761367)) (node (lf 1720444884026638398) (lf 101166210138148) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 101715094462601) (lf 963853890657894424) (lf 101715094462601) (lf 101715094462601)) (node (lf 34638576148527) (lf 125358016593996) (lf 34638576148527) (lf 34638576148527)) (node (lf 69825498701903) (lf 972859992279531532) (lf 69825498701903) (lf 69825498701903)) (node (lf 3195173) (lf 972885282792177702) (lf 3195173) (lf 3195173))) (node (node (lf 53328528793625) (lf 9150404810258172526636) (lf 53328528793625) (lf 53328528793625)) (node (lf 56630687948871) (lf 9150611993433217990732) (lf 56630687948871) (lf 56630687948871)) (node (lf 15571132642) (lf 909809593067274262) (lf 15571132642) (lf 15571132642)) (node (lf 3342687) (lf 891817192172601406) (lf 3342687) (lf 3342687)))) (node (node (node (lf 83572548509830) (lf 11543085067) (lf 1044957172628963398) (lf 83572548509830)) (node (lf 129205167038635) (lf 8634031088580233429044) (lf 129205167038635) (lf 129205167038635)) (node (lf 5436465229) (lf 9372063010803357253738) (lf 5436465229) (lf 5436465229)) (node (lf 974899) (lf 1044949473094664218) (lf 974899) (lf 974899))) (node (node (lf 10403111059) (lf 119855828041818) (lf 10403111059) (lf 10403111059)) (node (lf 1507509) (lf 9150566945342316298294) (lf 1507509) (lf 1507509)) (node (lf 122609976631495) (lf 882806691161735176) (lf 122609976631495) (lf 122609976631495)) (node (lf 3162371) (lf 122058139484196) (lf 3162371) (lf 3162371))) (node (node (lf 85232590957989897477251082) (lf 9150359765465805717532) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1144019321196298414) (lf 123159664394326) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 140202699612367) (lf 7453232280287582666764) (lf 140202699612367) (lf 140202699612367)) (node (lf 3211569) (lf 7453277332776530870314) (lf 3211569) (lf 3211569))) (node (node (lf 1008894837821505680) (lf 136350985551916) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 180325276237832) (lf 8634058127770183745620) (lf 180325276237832) (lf 180325276237832)) (node (lf 128108608413863) (lf 882806692101259286) (lf 128108608413863) (lf 128108608413863)) (node (lf 3359083) (lf 1071965575314260038) (lf 3359083) (lf 3359083)))) (node (node (node (lf 112160656195725) (lf 12482723851) (lf 130857454731374) (lf 112160656195725)) (node (lf 3020251149) (lf 9371927873127721943092) (lf 3020251149) (lf 3020251149)) (node (lf 114912791199888) (lf 1044917586049024008) (lf 114912791199888) (lf 114912791199888)) (node (lf 7986798679) (lf 855785095008075808) (lf 7986798679) (lf 7986798679))) (node (node (lf 116560313417874) (lf 85772107743256) (lf 116560313417874) (lf 116560313417874)) (node (lf 855785096552431766) (lf 112162668904506) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 136904298930389) (lf 7305793433487435923464) (lf 136904298930389) (lf 136904298930389)) (node (lf 3326217) (lf 118760812396580) (lf 3326217) (lf 3326217))) (node (node (lf 18143888236557) (lf 128653330300956) (lf 18143888236557) (lf 18143888236557)) (node (lf 14161600707) (lf 128657893703776) (lf 14161600707) (lf 14161600707)) (node (lf 123710025179345) (lf 891813890684928012) (lf 123710025179345) (lf 123710025179345)) (node (lf 3162439) (lf 999917875941326890) (lf 3162439) (lf 3162439))) (node (node (lf 55528894275589) (lf 8634058105779951190060) (lf 55528894275589) (lf 55528894275589)) (node (lf 129206509461699) (lf 981902374027870294) (lf 129206509461699) (lf 129206509461699)) (node (lf 16712016101) (lf 972885281718435862) (lf 16712016101) (lf 16712016101)) (node (lf 3473779) (lf 7453367415764194721854) (lf 3473779) (lf 3473779))))) (node (node (node (node (lf 77978150488493595035746308) (lf 85770966892555) (lf 1044957172092092478) (lf 77978150488493595035746308)) (node (lf 8486322024707295297670) (lf 102266661453876) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 114362968260804) (lf 1053962167089184858) (lf 114362968260804) (lf 114362968260804)) (node (lf 62129856929839) (lf 1044957169407737878) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 2214731789) (lf 15704580202) (lf 2214731789) (lf 2214731789)) (node (lf 7449600047) (lf 112162400469046) (lf 7449600047) (lf 7449600047)) (node (lf 8043744303020015894674) (lf 909801896485879816) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16712130745) (lf 1044943975939096608) (lf 16712130745) (lf 16712130745))) (node (node (lf 7896026205551422750854) (lf 136349643374616) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12752216234) (lf 9150548933142830039098) (lf 12752216234) (lf 12752216234)) (node (lf 122610245001371) (lf 1044949471886704648) (lf 122610245001371) (lf 122610245001371)) (node (lf 3490073) (lf 118759605190694) (lf 3490073) (lf 3490073))) (node (node (lf 10805829787) (lf 8633886968994110799916) (lf 10805829787) (lf 10805829787)) (node (lf 125358017388738) (lf 8265096220299510841420) (lf 125358017388738) (lf 125358017388738)) (node (lf 15772475619) (lf 972891878117212172) (lf 15772475619) (lf 15772475619)) (node (lf 3539285) (lf 7453376415266868084784) (lf 3539285) (lf 3539285)))) (node (node (node (lf 188423) (lf 963853892201398296) (lf 1044957172494745668) (lf 188423)) (node (lf 127555698294920) (lf 8043699249423435006004) (lf 127555698294920) (lf 127555698294920)) (node (lf 7449862223) (lf 9371981942711529554020) (lf 7449862223) (lf 7449862223)) (node (lf 1076488969238724782) (lf 127555698114586) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 11879587985) (lf 1035944471588290644) (lf 11879587985) (lf 11879587985)) (node (lf 1369155862660497424) (lf 8412670160794827784246) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 12618104422856248672278) (lf 7453250292487068925960) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 17114718431) (lf 891806189405683748) (lf 17114718431) (lf 17114718431))) (node (node (lf 12416458905) (lf 9150566928849641881624) (lf 12416458905) (lf 12416458905)) (node (lf 69823216672799) (lf 136353133035596) (lf 69823216672799) (lf 69823216672799)) (node (lf 69825364451359) (lf 7453178237092054122508) (lf 69825364451359) (lf 69825364451359)) (node (lf 3162407) (lf 7674755353052736733222) (lf 3162407) (lf 3162407))) (node (node (lf 10625473221738958618640) (lf 8633913990591875072044) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 127008023109831) (lf 1117004865827897420) (lf 127008023109831) (lf 127008023109831)) (node (lf 1892455) (lf 7453232285785140805654) (lf 1892455) (lf 1892455)) (node (lf 3473761) (lf 891820490707484740) (lf 3473761) (lf 3473761)))) (node (node (node (lf 614411) (lf 12080021515) (lf 1044949476315889738) (lf 614411)) (node (lf 129205167022243) (lf 8043744285419708792884) (lf 129205167022243) (lf 129205167022243)) (node (lf 6510223437) (lf 7453115184498247565320) (lf 6510223437) (lf 6510223437)) (node (lf 2023651) (lf 936836688792289312) (lf 2023651) (lf 2023651))) (node (node (lf 12147957907) (lf 1026943869403299936) (lf 12147957907) (lf 12147957907)) (node (lf 34638307581975) (lf 8486529194683838267446) (lf 34638307581975) (lf 34638307581975)) (node (lf 9076798002144061571270) (lf 118759604944904) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3318163) (lf 118760006991908) (lf 3318163) (lf 3318163))) (node (node (lf 102814874558611) (lf 8486322014807327686684) (lf 102814874558611) (lf 102814874558611)) (node (lf 9371806279240076607646) (lf 14362214486) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 9371954918371161194702) (lf 7305676342096147333132) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 3391797) (lf 118759605223466) (lf 3391797) (lf 3391797))) (node (node (lf 2617548835) (lf 8486421102795223040044) (lf 2617548835) (lf 2617548835)) (node (lf 58829979639883) (lf 1026937270790029396) (lf 58829979639883) (lf 58829979639883)) (node (lf 135805726941383) (lf 118759605059606) (lf 135805726941383) (lf 135805726941383)) (node (lf 3506539) (lf 127556906319946) (lf 3506539) (lf 3506539)))) (node (node (node (lf 385041) (lf 14227767303) (lf 385041) (lf 385041)) (node (lf 3020201997) (lf 9371954894725486215220) (lf 3020201997) (lf 3020201997)) (node (lf 1728595) (lf 7453178234893030866952) (lf 1728595) (lf 1728595)) (node (lf 16712130791) (lf 936849888300892192) (lf 16712130791) (lf 16712130791))) (node (node (lf 30238650343447) (lf 9150359763266782461976) (lf 30238650343447) (lf 30238650343447)) (node (lf 1107989974220062870) (lf 123157785346106) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1117015867454570708) (lf 8191237149027105013768) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3260685) (lf 118761215098916) (lf 3260685) (lf 3260685))) (node (node (lf 10805813403) (lf 9150503880653881835548) (lf 10805813403) (lf 10805813403)) (node (lf 8338874188302428700867) (lf 126459138850916) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123710025113761) (lf 999900281742016524) (lf 123710025113761) (lf 123710025113761)) (node (lf 3408201) (lf 909828291610361904) (lf 3408201) (lf 3408201))) (node (node (lf 10773348927598900822020) (lf 8634085127377715462188) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1053955576194228418) (lf 1008923971792142422) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 1630363545429098570) (lf 7453376400973216923670) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3408249) (lf 8781532989073698357310) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 1335443) (lf 117656804573195) (lf 972886384317087812) (lf 1335443)) (node (lf 12416508041) (lf 112162266251316) (lf 12416508041) (lf 12416508041)) (node (lf 112713499443340) (lf 8634112177562782056544) (lf 112713499443340) (lf 112713499443340)) (node (lf 69826438324327) (lf 909811792090529818) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 3288473609) (lf 917515) (lf 3288473609) (lf 3288473609)) (node (lf 16040468655) (lf 123157516910646) (lf 16040468655) (lf 16040468655)) (node (lf 186922681647172) (lf 1071931485487136776) (lf 186922681647172) (lf 186922681647172)) (node (lf 16711884985) (lf 1044946174962384928) (lf 16711884985) (lf 16711884985))) (node (node (lf 153933305790472) (lf 918817894384107544) (lf 153933305790472) (lf 153933305790472)) (node (lf 483381) (lf 9150639005135377612858) (lf 483381) (lf 483381)) (node (lf 122060489179290) (lf 1071975467697684488) (lf 122060489179290) (lf 122060489179290)) (node (lf 3244315) (lf 7231979452087373643814) (lf 3244315) (lf 3244315))) (node (node (lf 10671579287) (lf 100067101294636) (lf 10671579287) (lf 10671579287)) (node (lf 1630279) (lf 9150539935839179931724) (lf 1630279) (lf 1630279)) (node (lf 15772442787) (lf 828747003898052630) (lf 15772442787) (lf 15772442787)) (node (lf 3359067) (lf 972888581998198832) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1237127) (lf 83571944325144) (lf 8781560015069509140550) (lf 1237127)) (node (lf 90068884478223274941366282) (lf 918833287546896436) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16040730831) (lf 1117018059967430756) (lf 16040730831) (lf 16040730831)) (node (lf 62129856716849) (lf 7674728324857902694426) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1204243) (lf 1035945571099918422) (lf 1204243) (lf 1204243)) (node (lf 3691421747) (lf 9371900852629469298742) (lf 3691421747) (lf 3691421747)) (node (lf 119311441748167) (lf 7231916385199915925512) (lf 119311441748167) (lf 119311441748167)) (node (lf 140204310388927) (lf 891809487940616228) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 14564139161) (lf 9371954879332323426328) (lf 14564139161) (lf 14564139161)) (node (lf 96114251522628260181950494) (lf 123159530176596) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 123710025195727) (lf 972865489837752332) (lf 123710025195727) (lf 123710025195727)) (node (lf 3309863) (lf 972891879862042662) (lf 3309863) (lf 3309863))) (node (node (lf 88521357631641) (lf 116559775957036) (lf 88521357631641) (lf 88521357631641)) (node (lf 1035945575865442438) (lf 8265105231896812109908) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 13208400242012121219142) (lf 6494019608349008805910) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3391845) (lf 999906881764573252) (lf 3391845) (lf 3391845)))) (node (node (node (lf 81000834017446539126980612) (lf 12214255623) (lf 8781650089261079969866) (lf 81000834017446539126980612)) (node (lf 1053944578930204834) (lf 963869283820683316) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 6510223377) (lf 828744803935240200) (lf 6510223377) (lf 6510223377)) (node (lf 2023543) (lf 7453232291282698944544) (lf 2023543) (lf 2023543))) (node (node (lf 14295670931) (lf 1144037459715145824) (lf 14295670931) (lf 14295670931)) (node (lf 11437512784544503578662) (lf 8634112154473037873206) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 9076798002144061472918) (lf 7231979435594699227144) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3514795) (lf 936856480001851428) (lf 3514795) (lf 3514795))) (node (node (lf 120409073901723) (lf 9150422815860589019164) (lf 120409073901723) (lf 120409073901723)) (node (lf 5033746499) (lf 125358956118106) (lf 5033746499) (lf 5033746499)) (node (lf 9371954918370892693662) (lf 828759097855049740) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 3522871) (lf 1044939578563608618) (lf 3522871) (lf 3522871))) (node (node (lf 11476983971) (lf 8043744281021662281772) (lf 11476983971) (lf 11476983971)) (node (lf 99740291233317385855918090) (lf 9371981933915436531796) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 9076870068535266394278) (lf 7231979443291280621590) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3408241) (lf 1071971072872398928) (lf 3408241) (lf 3408241)))) (node (node (node (lf 1302673) (lf 14362001419) (lf 1302673) (lf 1302673)) (node (lf 96768634470540) (lf 9371972909123995729972) (lf 96768634470540) (lf 96768634470540)) (node (lf 6107619411) (lf 6125039683181291503624) (lf 6107619411) (lf 6107619411)) (node (lf 17114783959) (lf 1071957877122252832) (lf 17114783959) (lf 17114783959))) (node (node (lf 84023517546404981246148614) (lf 9150404799263056248856) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 16711622839) (lf 12483166266) (lf 16711622839) (lf 16711622839)) (node (lf 1117015867454570648) (lf 7674737322161552801800) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 3211535) (lf 15571025956) (lf 3211535) (lf 3211535))) (node (node (lf 87971467575436) (lf 8634103132980131954716) (lf 87971467575436) (lf 87971467575436)) (node (lf 55531042021443) (lf 139653278580836) (lf 55531042021443) (lf 55531042021443)) (node (lf 15101272225) (lf 972881982512414732) (lf 15101272225) (lf 15101272225)) (node (lf 3195211) (lf 127555698294832) (lf 3195211) (lf 3195211))) (node (node (lf 56628540203047) (lf 1053936878321745964) (lf 56628540203047) (lf 56628540203047)) (node (lf 1679437) (lf 1035945569556414550) (lf 1679437) (lf 1679437)) (node (lf 131407411962027) (lf 1044943975268007958) (lf 131407411962027) (lf 131407411962027)) (node (lf 3506553) (lf 1044943977952362558) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 872488965) (lf 128651921014795) (lf 972888583340376132) (lf 872488965)) (node (lf 15637881009) (lf 123157382692916) (lf 15637881009) (lf 15637881009)) (node (lf 5436465223) (lf 1053965465624068192) (lf 5436465223) (lf 5436465223)) (node (lf 110621361574202983892762670) (lf 7453250302382673575962) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 5436219409) (lf 17046683655) (lf 5436219409) (lf 5436219409)) (node (lf 12819226791) (lf 12214730806) (lf 12819226791) (lf 12819226791)) (node (lf 14564368595) (lf 7305658325498614562824) (lf 14564368595) (lf 14564368595)) (node (lf 69826438225983) (lf 1044949473497317408) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 12416393367) (lf 954846691403137048) (lf 12416393367) (lf 12416393367)) (node (lf 434205) (lf 116561923440716) (lf 434205) (lf 434205)) (node (lf 53332690034767) (lf 6272568601973985820684) (lf 53332690034767) (lf 53332690034767)) (node (lf 3211553) (lf 8781505954281794551846) (lf 3211553) (lf 3211553))) (node (node (lf 14966579351) (lf 8264961094718503436332) (lf 14966579351) (lf 14966579351)) (node (lf 6912925767) (lf 981896876469731404) (lf 6912925767) (lf 6912925767)) (node (lf 195719848542244) (lf 7674566193072293806102) (lf 195719848542244) (lf 195719848542244)) (node (lf 3490139) (lf 127557845778480) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1677795333) (lf 10469212171) (lf 8781587036667273412678) (lf 1677795333)) (node (lf 102816082665643) (lf 8043735278220454035508) (lf 102816082665643) (lf 102816082665643)) (node (lf 14966972615) (lf 1117019159479058534) (lf 14966972615) (lf 14966972615)) (node (lf 1657386792661942320) (lf 972888580521803802) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 3422773267) (lf 1144031962157006934) (lf 3422773267) (lf 3422773267)) (node (lf 92484965266054652776169490) (lf 8634040096878999814198) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 122610110881943) (lf 972874285662470152) (lf 122610110881943) (lf 122610110881943)) (node (lf 2089209) (lf 108863999754276) (lf 2089209) (lf 2089209))) (node (node (lf 7969822190145161576584) (lf 9150638986443679940632) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 140200551866543) (lf 14227996756) (lf 140200551866543) (lf 140200551866543)) (node (lf 123710025162911) (lf 909804095509135372) (lf 123710025162911) (lf 123710025162911)) (node (lf 3244331) (lf 1044957170481479718) (lf 3244331) (lf 3244331))) (node (node (lf 123705863938193) (lf 125355869110316) (lf 123705863938193) (lf 123705863938193)) (node (lf 5436399625) (lf 9150548947436481200212) (lf 5436399625) (lf 5436399625)) (node (lf 128108608643271) (lf 7453277321781414592534) (lf 128108608643271) (lf 128108608643271)) (node (lf 3359079) (lf 936857586492899398) (lf 3359079) (lf 3359079)))) (node (node (node (lf 112710479126669) (lf 963870384875814966) (lf 1044957173300052048) (lf 112710479126669)) (node (lf 3288703019) (lf 8412697181293080428596) (lf 3288703019) (lf 3288703019)) (node (lf 123709085573325) (lf 7453160220494521352200) (lf 123709085573325) (lf 123709085573325)) (node (lf 8121147447) (lf 7453250305681208459296) (lf 8121147447) (lf 8121147447))) (node (node (lf 14295670941) (lf 128651921064042) (lf 14295670941) (lf 14295670941)) (node (lf 105015777091751) (lf 9371999931821271629878) (lf 105015777091751) (lf 105015777091751)) (node (lf 119311441764505) (lf 972881982243979272) (lf 119311441764505) (lf 119311441764505)) (node (lf 3211529) (lf 936857579513495588) (lf 3211529) (lf 3211529))) (node (node (lf 981886983952629915) (lf 119857237147676) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 13624713411) (lf 136354072559706) (lf 13624713411) (lf 13624713411)) (node (lf 193520556818512) (lf 7674638245168773726220) (lf 193520556818512) (lf 193520556818512)) (node (lf 3277119) (lf 972888581595545642) (lf 3277119) (lf 3277119))) (node (node (lf 55528357404707) (lf 9371909854331165917228) (lf 55528357404707) (lf 55528357404707)) (node (lf 120410282221763) (lf 1144030862041284692) (lf 120410282221763) (lf 120410282221763)) (node (lf 9076870067985174806694) (lf 1044939577221431318) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3506545) (lf 127558248497246) (lf 3506545) (lf 3506545)))) (node (node (node (lf 1433735) (lf 15033171975) (lf 1433735) (lf 1433735)) (node (lf 3288719403) (lf 1053941276368257076) (lf 3288719403) (lf 3288719403)) (node (lf 14698586323) (lf 7453205256490795139080) (lf 14698586323) (lf 14698586323)) (node (lf 16577650871) (lf 7305793446681575456800) (lf 16577650871) (lf 16577650871))) (node (node (lf 118208171548823) (lf 116558433779736) (lf 118208171548823) (lf 118208171548823)) (node (lf 136901614280857) (lf 7896125300132025040954) (lf 136901614280857) (lf 136901614280857)) (node (lf 52232909905947) (lf 8781541966586139164680) (lf 52232909905947) (lf 52232909905947)) (node (lf 3326223) (lf 7453250308979743342630) (lf 3326223) (lf 3326223))) (node (node (lf 4228128799) (lf 9372062967922403770396) (lf 4228128799) (lf 4228128799)) (node (lf 6778560517) (lf 139653412798566) (lf 6778560517) (lf 6778560517)) (node (lf 6913040483) (lf 1044942875085275148) (lf 6913040483) (lf 6913040483)) (node (lf 3457357) (lf 972881984928333872) (lf 3457357) (lf 3457357))) (node (node (lf 88859811120685952352403462) (lf 1144008871808729132) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 44535388872717) (lf 1144031961552912470) (lf 44535388872717) (lf 44535388872717)) (node (lf 130857656139946) (lf 8191264178321450680342) (lf 130857656139946) (lf 130857656139946)) (node (lf 3416479) (lf 8191264200311683235902) (lf 3416479) (lf 3416479)))))))
set_option maxRecDepth 524288 in
private def p40666 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1fac3ae52299e16489e1678dcaa44b1fec389522380920244135802500a5480e0cd9202a44300641c8521f8186007290ec191011146568ca823aa4370a7431a512b80e618dc8955219887e177a90bc26b012244ba90ac111008d484e01881faa4230c644aa520f806a011a906c09f084201ca37dc6fb00e5482e0938046a41304e4023520782ca050a8e4c0312391481605984330111480e0599201886a02228ffd17100ad47f60e781f8a3f70b3c89951f982ca07028fbc2f505d147d62db87c18fc61f023a5c74b00e547ce14391328eef1ff43bb51f1852202228adc07322b603d28f6c185009647b28f7c2cf228547b605c82cf230d47ae11d800b028547a600f8056a3cf462c39f51e5a2e2014a37fc6ff00e5478e251812109f14786016811301e9477e03b91d0a3bb097415451db8dea01ca895d12b055d476689a81faa397472c03947e38ffe1f8c32651d786562bb28eac4a30719473e01691cea3a70c2419851d1881a019a8e7c0210085473608980950502450a8b4c02d2251450e01691690f4a1cdc0fc800b0006450a8b4c02d0dca1c248b4474b8e9607f28e5c6fb0ebf1f443af51c98172060c0268309059e050c8dd91c7a2ba1c5a8a5c00f00e6452c36451c58f4a1d0a8e1c08708d5470601b819f097e04228cdc0c123351db63b1876ca2e345c403951bf8dee01ca0d7c721035d46f68c586eca37702e407951b988ee147428351b7852a0d2a11ac04d046946d618b8af4a3671f443a046f38f061d8c37951b180a646be3a187a50de146b632c85210ead1b463688782a35711cc88f46d78dae1e328d4c8050f331ffc3cc47f18fe61fc2866c6fd00e51e1e3ff87868e771cec86682a8a34f07548bdd17b2265469633185230d49468e05191589003200c400911493bb27ac29589dca34310dc044519f814201928cec07700c9466e01b819d05c2041a8ccc139015207028cbc237232b01cc8a5873ca3271fec39d51918226010a8c7c0730e9644ca8c6c7eb0e651c86390918b8fd61b828c4c55b0365461e017807322b603ea8c2c0b10aea07228c1c35f0831460639e916305551bae3fe86eaa25b44b4155517fa1061ed28bec04d006207548b5917b846e45e639891778ffa1cf23a5c74b0e6545d6018916aa2e705ec0b3807300aa45c637a87fb0dd145be048826b055545b630589f28da301cc36886fe8df31be403947698fd61da28b5c1d503f545a6021800101e5459e02982a922cb1bac8b1c7fd0e8d45862188088a2bf456c039515d8fd61c128adc7050e971fac37c46cf8d9e1d2a8acc17500c91c063fd8700a2af00bc0108095022644a6021807322521b728aac7d10e31433e86782a8a27f44fc3975153830603ca8a8c29f05d9453e3fd872ea29b1ff438a47678ff61d9a8a5c7fd0ded452604d81af00e644a438e51478182041a8a2c7070fa21cd28a1c0f300864506380913f8ff61b7289ec09b225d44ee3678736a273434c26c5137900a1f263ff87c8a26b1cdc03986cf0df944ce0ea81f8a263031c0b1512f855244b6039912b8e8a44a63fd86f48fb7202431d86d58daa1f6a893c0a1008d4496222840ea10f134c26a843f0aa50d2632c9086868f0d2404183468eaf115486f46d98db21d5a891c1d90ca9448622a855ea23f125488ec78d0d121b5e36b87f68db71b6c40045618356158288dc10105d9446602f8418a22f196c34251158cb21a923a7c7ff0e9d1b6e36d87ed0d11444e333839f095944460d0834b010e155a887c4550785443632c8688a2171e2424a51098cca1a923a8c8030ea1441e2af87870ffe1eaa882c64b05b1440e23b8506a07f18441cf903ea2030e7c82250ff81e20b623f2c7e50c991e263f98788a1fb03c408a470f8dae1c3a87dc7850f2f200c3cb46d38da61d5416c50f9895a43de3c2879190061e4287ac65521e7005c00c8598a1e3017c0df8176a1df076c14e8252a1db19ac875c0f1095d43a614c8252a1cf0e2c20750e587c6103a871c6a10c72438640088030fa9437e34290dd8abe11b63f887f30f59118e231807b08d9436e2388492a1b300641c650d79afa09ac7c550d58536094a858c43f2161427e1b2909ea16312ec85850d388720d941fa50d181820382867c72f219b1fec3a250cb887e067c2668550a19301ec04281c2a18f00ec1d9867b0761431601a80a9025a011a861c7d10e0d43062df85c50ca942fe040801c89a319ec268803b08720eca85ec03b08720ec285dc43b07e942e633686710a9d04ee01a80b1027542de05481910246070285ac0c5091d42ce327865309a542c60ca8550a15f19bc34d4c27984e19dc5f850ad815200d409dc13b008d1e8609884f883971fec3d041c5839601dc0e250ab8ade42a621a846aa14f020c0e350a5815e0ad2851c66d0cea17a2850c2970c65427e21c83ec89af135c32884d0a13b10d423580770aa9426e219855380760d741d9454f8aa602142a75099886611aa84bc035015a011a84ac4330761424e0eb8250a1230f342f9508f8d0e167c846c7ef0f6f1ffc3db508b879a142a844c6590bbe181c843c6870d4642163f6908390062002840c65d0d1141fe065815ca0fb197c344507b92d20c6c57b50798642271283bc4810906007283ac1d70532083a839c51d20e311dc282506f889e41aa836c45108aa2e8a835c39f0785) (q (ReplayFast.packedGroup 6 0x3df47188f531bb60a0402581d5218a39e404d87051aea09840b382370e861e943788053004a3b32382ce31218a1bd673c80b90306012c38e80a1013600d490a81d5050200c401a823722fa1cfc39e85af0fd61ff438286f701ea01cc25383a708361bd21b9c3731c463c0c7a38dbf0dfb012c0c2830905160754167823b0e7a1ff43ad91d286e70a0c09d83730e0e387c6dd8d510096061405c82cf1d6202440188035039e09ac01281f90e6e1cbc3d287fb0dfa1b3437887090e8a01cc007805701f60aac1a883a10896129c7ad90951eb91c1e3838dcb04463802383c2cf03aa013401882830e0e34bc130917a8e0f0b3c0ea804d00620a0c184874a86e70a0c77f8e1b1b5e351c0268185061202e413082390e861e9438d814302ce431472b413b806a028409d83731c3e36ec90a82cf055a1c1c3e8873505063f9e01891fd1d610dce14183731b320b3c0ea804d006244cc39987eb0e7e1c6611b871384ba385a1b9c1d5009a00c4141830904761cfc39e87eb0ffa1ccc3a38373013647ec05080351b9648246ce437380620a0c89982cf23ba369a156c18500620b3c8dd413b9c360ab404f809b1e5e395c09d8f30855b0ab408882d1806a449a156cdaf017200bc0c28eff06120134050828306e6059403291cb04b61cfc39e87430fd61ff43d287050dee1d1c3ad871b237603d4039814905a211dc29485050f3e1ecc40582ad0666185435043739b5e02e40c28309009a0a0c0a187190fa21d0411d81fb83a23aa20e1c37303f63c647be8e311ea6336c0e18dda8dc302e40c1804b0dba1fec38983070285070e0c1809703aa012c1408031038639e4089871d22fa08dc2d7873f0e7a1fac3fe86e10dee1d1c02180730556008c1ce8fe68e3b097476646f5876e3fc20dad20d0aba1bd43fd871d0369070e0c181d500960a0401880a3216204447fe817522b2070c12d8fff046e1cf43fe86f7241a3fec2ba81c4a163025c0ea804b050242c411b873f0fd61b848e78ecca163096c8d14717809648fa0fdc37303f63c0c77f8ca11c3636bc0268309030a02e438b8149028642c40b48e56a3131a742a750b182ca13ec04b802d009a0a0c05191cb0e7e1cf43f587fd0e0a1bdc3ad918900e63ccc20d8195216203d42538559245b1a7419951898e7a1ff437b8097005a0a0c8c481112459472e02682392323096c03251898e7e1cf43f587fd0e0a1bdc91a80f48e2f025c0168309009a0a0c38b87190fd61f443708741047608e4001825b2346464472b50b18222070c79843998732461c07d852d0e1248bc19b43998a5614a48e5833683f70dcc018828b073248a41678d991b7e317c6dd804b030a025c18481d504761cfc39e87430fd61ff43d286e10e521ccc37b871f0e8e1d6c38d81fb00e616bc20d90b109f648cc6ff92471b3a0abc19982a90c2a1a7412d8e030c6601e404180650aaa05948c4524781460654922c175248704bc0e05233812e01cc2968332a34f15d423550b1812e012c0a48147016e00040b28043022203841608da704ba07a21ccc28b00620e646378e231c3e366402681d5031247348998e130e661fac39f91a304b608da1ccc28b0062012c858818505163d1c6dd8caf239a025c72f914302223d7c0ba85770389070e0ca856b03850dce1b983992452469c7818eff1942386c6a38283009a0c2404b8185003e098411c873d0e861ff43d286f70de2014c0b281671cae04bc921922d805a0a0c9068f2f038a15d479851a7859e48cc6cc439986e6469c1b9922d009606141cc8f031dfe32846d78d4705060c2401680970172007c13082390e7e1cf43a187eb0ffa1e94382875b0de246ec07d833700a60444089852b02ca395c921cf311e6649062b581c487330614025803105160e6465d8f471b7e357418481d50172023400f823b0e7e1cf43f587fd0d961c1439986f7001e03ec0ff807307470d441d184a70b5e106c8f6cf8f077300ec1dc4399851600c4025839921630c240ea874b84761cfc3f5873322650e661458185009613ec6dd8caf239a025c72f914302223d7c1cc81950ad61d2c0e490b10aa202c47ad84a71eba107c8f64399812e0e6291bc26b03d10e661cc8f608ec302c4235439981720a2c018818500960e6419a875d0ec21fac3d287050dfa03ec91ac52900e50e66145852d0a5647b21b9cf191efa38c47a98cdb1bb635d401882810096075404b81830172007c130823722fa1cfc39e87430b5e1fac3fe87a50d961bdc3a386f1001e01cc155805706e60e647f3c44d1fce3fc484d8ffaa45b48dc91691a79c36388c6978e1f00620a2c0248261234d48b691b804b030a48d40c2804b051648b47a38dbf0612075405c923f829248ee8d9823a8e9700c420d843f08861d2c7ad85b31ec948e614585550a9e106c25391eca45b0a2c0c2804b247248fc04b922d247602e48e691431cbe04440ca8f5f0ad607140e4816500f6051491e87150d3a1ff43ad8334a47f32bc1848313150d48f62aa8557090a146291dc28b0062012c6dd8d25061244cc1309179047148e628b8a94a46f48dc70d82cf1b3148de0258185246648d67818eff1b5e351c1418309017209840a48239236746cc38c523380960a2c1678dbf18be36ec69280970612075413092318e7608ea917c7a50ec148b61458031030a474c899922b8e66) (ReplayFast.packedGroup 6 0x1d0c3989177047608dc18487128deb19fc174413b83f6011c16490bd03f6011c164813b0e6e45640ea82810e861cc48bb823b046e0c2438e413b83f6431409d8ddb1ea61bd471850bd9efa388c7a390ab85120c240ea8f1984761cfc8c681f883f7386c78c81851dfe0a24184804705920cc43ad917703f608ea84ac19120f305d41b941b5813e06d21ccc18d073108e613f823890070a248bd47ff8092459a3fec049242d1fee02491fe8fe700c48ec47eb811e45ca3f4c17d22ad134626884d28e5f0a2439747e785060aba3f2c03b24091f860be91e08fbb05f48e647d3809247a23e8c28722f9010e01680428287012c0a141f9806207e202bc04900ad016e024805a846f013411b4145809605120a4c04b0291014e024805287ab013c1ea43a980660ea20a3c04b028d07fe01881fe83fb00c40fe40fb805e03ea07ac02f01e903de01780f681f300bc07c40f3805e03ca1e9c04f07a50f5e02783d680ab012402a4059809201623e6c453080108ee026823a8f8f41e44b447c38fe61f923dcc7f30f851e4e3f987928eab1fcc3aa470d8fe61c323d9c7f30f711dee3ff877a8d971fac36547298fd61ca23bac7fb23b51b1e3fd86c68ecb1fec3ba47118eca1c423d8c7b30f611e7e3d9879e8f2b1ecc3ca478d8f661e323c0c7b30f011dce3d987728f8b1f743e647bf8fba1f123bfc7dd0efd1dc63ee87708f771f743dd46cd90061b323d3c8030f8d1e9640187be8ec71d8c3d347838ec61e0a15fc7a5057d1e8e3d287d28e5b1e9439643238fa20c8a3acc7d10f451c8e3e887228d931ff436447278ffa1c9a326c7e90c991d363f3864c8d9b1f8432643238eb20c8a15fc74d057d003e366800e8d971b2c00746c98d92003a363c6c7001d1c6604a802d0e3141d6184818505120cc23a1c03123e51cf605c802f22a51cee0c991988e6700ec84a4715816242aa107c039041d0ece01d83b2820f00dc083410d806e0432087c037021d042e01b810a821300dc08443b580760ed21dbc03b076d0ec601d83b08def047c8cd444786ca42f20e1c03920e901ce15191a0808f070c0238f191efa46ec73c8e3102f63d4c0258073023e3ea211cc73b046d01ce060809b006e041c085819f1ffe1c740ea8281006208dc39e87fd0dee01cc2158ffd09863fc2023c1c3008e1c5411c8e2319763c0c7a38d5d0516075404680c11ede111c8998e60888f00dc0c88125020d08e614191bb0472386c6978e1f1c26012413081d5236108e6141804b0472111c6578d511cbe025c00f816722ce09ac7584719835e010a223c031030a012c14180370612075438c80c10476041c085873d0e8601dc042819f0ffa1e9437b86f122c6025c03984470e66474a223c0970096474c130816723d20fdc22384671d21474e6c4842b1b0e130c6c05163850631fc8b18c4e8e6709848bd423980960a0c77f8ca11cae351c184809702ce007c13082388e2b011c0e187151c4632ec7818f4700960614184802d0516075411d873d0ffa1bdc7b787331cc20254039811f018200dc083810b033e3e642158f8f09863e5a399c0370322049408380b723a51c5602381c30e2a387c77f8caf0096061401887332397047c7a5516b8b2a0072399c0c1006e041c085807705061ccc7af4f33881a119a798c1251e951cce04b84c3097e3d6c7b0842b225e096c03483bf077a3d742068f588e2b011c0e191dd0e2a1c66090811f1f951c5601b8715006207543998c6f1c260304083810b033e39040bf8097009a0a0c79887fd0e7a1c62798c6f700e610ac71d84c31c7d3ca613a919c8e670754018804d050600dc0c2830904761cfc39e87430fd61ff43d287330dee1d1c3ad871b0182041c085819f1e52025c039916b0b5e0214041818505060ccc154869d0c36096c8ce863302ca415c29681469e53067c0608185050631fc682809b241a01cc1998d01085614b467a8147098613240b280e323be129238ac04d050600dc6508e1b012e061418480c1020e042c03b819f1e663ca43fe87150e7a08ec8e5800b240d3ca601686f700e610ac79484c31e6147760e191bb823646ea8e9c0a323f21cba8ddc191228f00dc8a3437381460702023c1c3008e388c7818f47051607541b98d5d01821c1c730808f2267059c8bd90b184ca3ae2383c0370322048c0834373a1623dba023c1c30e0e0dcc7a58127006e03040838077008d1cde8588f4a86e70a0c02681d506e644cc39b8d2f1c2609848d8c2370e7a1ff43a391268e6f075414187371ad239b48b1c09104c2059c8bd473783aa1cdc0938283009a0c2411d873d0ffa1d1c39f87eb0e52449c699809122c645ee026830904761d0c3d286f10e5e000402951278506449a8b1c1651a66030407082c11c9a00940f45133a26645668588e28a2670754026803105060614184823b0e7a1d0c3fe87a50dee1c7c38d91330e5e051c05b90b1050600dc736811d013606cc0838073033e147c7e6513381420594032825b21621cf43fe8747050639b4893c09b055142c6050803724151d2e11b87430f4a1bc48fc80528e6f098412e8d3e8e5f01340c283092476050a383ceff1c360dcc72b809b06120a0c3834709809a1c8c38f87d10ffa1d0438a91ea8e0f013475481d104ba48c2382d1630e7908e68d8823886e700dc09180a9008d070e0e183731e32))) (q (ReplayFast.packedGroup 6 0x472e023800f0276384a8d7c1fb1c3545ee09982d09d330a8c3194613801e07ec023861300f201dc05080a71a02026c0bd81d5006209fc0268e990557433489d91c505553a660ea827f0842108c6828d090d760d3c16487430e6245dc74c509582ca039a1a7c315069d184e02381fb001e45ec04d817b03aa00c413f804d212a46bc68086f718be02e4647841b03aa00c413f804d04ba1f4411b91590b5e1cfc3098d09054618cc35d8d05085633d484d8ce9076600a41a886caa35f0754018827f009a328484ad0cd238a3a6611b825d191d328620d8421083e108c6828cf51a12068401d8ca09b0f159c25d855107620d9c28c4d8582f61cfc3a0917722ba455439191bf028a06c420d84fb0a3e156c682834703421aec2a88d09094e10b407a8cf5099a317a30ec4230c6e43343d1861c8a53108468486bb1a0905ae16482e11b5e317a007c1fb03aa09fc00780970a5236146998261003e08dc8e286f102d53616294800f012e07ec13f80470326425403c80b11b0a04448a986dd0086007c0978d689b0b025c0ea827f1b0a3f246b48261046e45648e286f108a21f4a6c2c193012e09fc37b91530dd23614130801f02d705ac0294d8583260754018804d1b0a34940c180b91b0e46bc182834b068a0b243a1913b219a10842118e991b1146be026823b0e8245dc8aa91bf028610840b292411b11454e0ea914f23260aae0fc823b05920aaa84ac529001e025c0fd81d504fe011c84a8111025e35a4130801f22a542560c9809703aa09fc3a590951ad2064c0ea8031009a1bdc0e48d250ab6060c6c385750ad636146c48421219a1bec89d91c50eb207e411d82c901e20c14299869d068d42560ea81930e9641e68b18d3e9d331aec6c6474b812e09fc0268261003e1d2a294c00f012e07ec0ea827f008e41e4736852900f201dc0538e911d320b243a1873122ee476274cc6f71b3a060c84a81d5006209fc026823722b245dc31b91bf235e0d3272bd13b1cad14a683c8047009a09fc0fd81d5001e025c8e5811100621bdc6ce818301723a4c74c81a11d2a473416487430e621cd489d914d22ee430c866823701f6096c294806502ca05128e6d1cd23b63a4434b857323a6037c27c51db812e0754018827f009a108486691c523b308dc84ac25d1c993a6637b8d9d0172060c04b81d5006209fc026909505921d0c3988735227645348bb90c3219a08dc07d841b04b6129c0328165028a13ec2948e950ab21aec2a88e990ace108c74850958dee367404b91cd02ca097c84a51d38d2e0c0a84ac0b903060754018827f009a1f4411b91590e8245dc8aa91bf02864254182807f0689473613a8064a39741e400791631c9946ce0a191b3047546c67488423235f108474c86bb1d2941e683c8046a33711042a95079a0f204bc8ccc1311f95458e04b827f04ba455a83cc19320f123b60ba81c0801f07ec13f8047001e23b48cc8d3304c202448b15199a33202446278d690446362a8ccc19303aa00c413f804d2332313c13087d1046e456439f9177231a07e416491bb18be060c8df86130ffe34228ccc111230302a490748ed801e044447682d118fd3a1e20f8e86a2fb04448b348ed808e064c007811120f1003e007809111da34cc8628c4ea2f704cc90751738af2071a8b3c5790391003e0fd827f11da003c699826122c7458c72643a7833a451a007c1d5006209fc02690c5189e09843e882370b5e1cfc8e2915d231a07e416491bb18be060c05c80f5219a129c1d3841b19ea0ee41a8835d001e009c674516382d644ca476c1fb008e458c63f916704ea39340ea827f04ba08dc476873f231a18040fc86b105920c541a35167826639b28b1c193014605d40e0812d025e332a8acc27f230208da84ac41b0c2602241518e989e670a8c358834a9d531aec151834c9caf10ac8664daf8e86451439e4ca1854602223cac7950c990aae182834483f707ec72b809b008e425465082ab1a8e09840b3801f00a61bb4785918b0086044c37b8dae85573c2c37b8daf055609747544f2f814e10340344f2386ba0e42155c02d013605ec13f804d02d245640018023046e3c8c8bb8747237e0aac20d844d1e5e029c799515982f6044c38c515783a200848a9c23723ce010a84ac1fb1cae026c13f90951a8e09840b38ea9226700940e890bd80a646bc11b509585a204cc7854239809a09740e8823883f707ec6a38ea90122098413f802503a208dc39f91c50e521bc40f4831f00a53f9e1b183610ca93df602191410e7907ee0fd8f0a8fff0a8c358834c83f7011c09dc193025e41e2023c04703f604ec7118f471efa0754144830905923c62389c7b10abd0dce048802504d61ffa09dc04703f61c4c09d83731aa13cc637a810886e70dcc7948eb08e3b1c747af4f298122453c3a282810a4f09ac154437385020b247f341b3894e0eda09dc1fb008e0b2485e813b03f6011c16487131c3e3d4c657804b030a0dcc72f87dd1b76472c16487dd1b7603047a98097050200c47af91c11ec23f9c39a913b229e1c8c3af90cd0e8a0cd421091270a4e3d7412d81b3014e1cde0b2806486e7025c14083731e620a0404b909506e51c762b585751ec210847ae43739ea606141648dbb228604440ba8f2906e51c4e0fd8281008e0b240ea87130e861cc48bb871d046d1c4e0ea82810592) (q (ReplayFast.packedGroup 6 0x45548df8147083613ec28f8d05033e432c0448cf5052e10b468448ed9516003c72b91c91bc608746e541398e962a2c09c8cdb189e472462f8191023623b209cc74b15160a1c0ea81391aea0c2439791c9047602dc692873f0e0e386e8c684cc827304e40ba8e1a82732a2c0ba81388e97003c545828703aa0134018874b1c4636fc7218cdb061208ec39f874122ee45743af91bf055a106c62f80370112067c682842f1a1248b409d4e57843a3ea2721c21d04423f3a711c74b02ca2a2c14381d5009a00c470d8cdb0612061411d873f22ee45748df82ad0836317c01b921c9c372a2c14381d5009a00c400780351c3635d4184818504761cfc8bb915d237e0ab420d921d1a49386e14381d5233e096c11b873f22ba42dc10e8fa9055a372a47dc1850306376a3a5ca8b050e075400782970e96336c184823b0e7e0c4c300915d11f60ab462f811f19951d2e14381d50e9635d4184823b0e7e45741568d251bc70474907474b82ca1d2a6dfc18502f639e209cc28703aa00c409c808322e504e604181c1001e0a5c02681391bc61d2c66d8dbf1a111d2e158919e82733fec6808309216e04e4173922906261d2a6f1c04d1aea36346dfc309030a108c8ca4d85811a357600f80429a7f15bc0e34cbb86120a2491291931976002c11d4cbb861206140a14a8b801e3c2c10f8f348e9b0c541a5474b8c022a2a39dc0ab241d04ee31986310b1e180a007c13b001e3dba390c0c1021d1b8636a874c80e7067401b80728c27042400c83b0899b0b243a1444b8dd61c7a007c13b001e3d2a11ccfe7072107ee22181fa836710fc26683b680b3162430140478b1e176a007c13b1c52184c08881b303aa0a040238261046e47143788091009a00c409d800f02f6059c866823900b2332c84b8fc908964562309c13b1c5206cc0ea8281008e098411b91c50de21d043918091009a00c409d800f02f6059c0d890cd047201642ad841b07ee11246658fc9015a1192023c13b1c5204ec6b4800f02f6026c02681b3050200c409d80470c26332c370811102263f2c6e5819d0182041c08491c10592130c7e6871d8e86395c7de47198e4206c2370d1631d811b2e1ae84bb0c3b10fc1d84613814204ec1d1d20f026a3f2a0fdc6bb1d3104ee023813b03f63c0c7a383a31aba3c0c1438e231cc2059c0478eb9074b099489943a39e8e0754711804b050e35748628cbb011a007c37b812f1b7e060c05c8f970746059485882388747064c0ea8287006207140e085750ad601ec7ca8f9908421be43f986cb0b5e0e6c1a883b31f1d08e600f808d217907ee09d804703660a041d1809b03f6387c69781d504c208dc39f918b0dee366411c8c6f003e044c02142398446390a0fdc1fb0472354430981130749184e00f816702f61c6211cc28103aa08e400f861284731bdc692811320f107ee11c81fb195d08e630e800103aa05ec140823902ce0c1c8d9461d8502075430982399a7e026c11c46138136059c13090bc874706cc140813b008e0e8c70f8d2f1c2607541308091032608dc39f91c523161bc43098c6f003e010c3e99159022211443a580b11c79184e39d8e1702ca44ca1d1c1b30276011c0078d511cbe07ec65783a30222064c7af91851eba0f041df8f591eb60d74251841507190e8e0fd8caf01220a041d183a58dee36ea1d1c01f00861b740c9804b0062060c7be877505920e8c7ae80b1025e1c740e443a3884610847b28ea91ec107ee1118f628367386c0fd8efe8277011c8bd81b31e06388c7a38cbb0276398430e83a51f2a187404a817b00961b84309804b01720e8a370c0a7050e075401880231f0e1034034825b046e1f448bb85af237e426c1ce8f8e87470a1c0ea803100861b74380914f0eea1b1c07a83a322e918760898612874b02540bd83a50c271bdc6df43a58172012c1d280211d710e9614381d50062010c36e8701229e1dd436380f522ea106c20f8351094e16bc8f641b3a2f6011c0d98eff1c3e32bc140804b012e1bdc6dd8183017204ec72f8eb1022600c40e791cf00421fa436e86df0d92106c380914f06a203d490984a7074a16bc1dc8f5a836b1cfc6c2915d05921cf20d9c1b5235e45ec02391cb0c2631bc37b8d99022605f412f81b28c2706d48e591af008e184c37b861d022637f470086990dc209746d346e183aa09fc11b87d10e7e16bc39485e90b36369c01081ec8c3b1bdc0bd80a722c606cc12d806500d205942068da722c6026c76a80230dc2010a0d9c09b014e0754018827f009a08dc3e8873f22ee16bc8c5915d237e010c20d800100460e74233840d1bc6404c0d987e0836b3b9c051917b008e47348ec8ee7014647348d780470c2605ec04581d500621bdc8e991631dca1bdc0bd808b00ee01e4018827f009a06d46d38ee90fba0b241a7869d0d7618747764ee5a2c63b928eec01b071d476e8a986dca39b003c7094ee7a39a3b9c09b8e3e9dcf47343098111026e458c77351cda2f6011c8e591cd23b331bc37b8d990226458c70b51cda39646bc023861302f6026c0ea8031239a1bdc8ec91d3822637ec6d3827f009a09748e951d983aa00c48b1817b013609fc0268ee51b4e476412d806502ca1b840da80431dd2008c1df8ed51dba3b9c25184bb0d3213d28ecc27f009a474e11b915922ee11348df51cd8dee380408991631dd5) (ReplayFast.packedGroup 6 0x4440e081c902ca05d42ba856f1942372c8dd82c91f5207fc6b482970e12200a144c2870222186c0c88d251ffa15d40e2816502ea0a22692c21f0dfa380230dc0af22f907fe14381d500620c240c2812504761cfc3a0918d22aa1d7c0ff8147066e14b430d9056994302e470f4737801e01bc54580af0222328414a81930e6d3286088828703aa00c40268ca102f206440ca8d251ff63ffc21090cd238a08dc12d91a31aea09947664d25850e07540188309024a08ec39f918d1a6635ea650c0af050e07040b2817505120a1c0ea83090e5e08ec05c873f231a328469283a51b4d390e6fd84231c050b9605c82e49c3f1cbc7fe4dbb852a0aaa6bdcdfb084237fa699c2cf0e851d2e007874b1cad32be16790748e97003c3a5806e98df0444907474b82221cea224c0b9059e0b961cc8716855b087463742899af635d20b5c2e502730da41b38654824b01341448309232901be5458125011601bc0b58e1f027232bc04a8099011a397c7ae8d5102ea45cc75881930322073c7a98dbb059e0ab48a281f88273003c09c816b824a01bc0458a8b03aa05ac04a8099011a11247098e3d1a5e468c0ba825b0af208dc8b981c50e7e064c0c8812f231a1d2c7184449824a05ac046809500de022c545800f1c8634cc74b8d751ad2064c37b812f1a4a07040b284489d2f0754184823b0e7e45748c682ad19423492721c12502d60254045800f1c86378c0c981751d8246640e04e43824a05ac04c8095151601bc0078e431bc7378c7364e4383aa468c0ba825b046e1cfc8ae918d0e860b248dd8e431d2e48a47d44e97825e15e40e24e439ff60ab46fd4de3843e3a5a674c46300c60ad2647cfe7071906d621983b282d7003c133812501162a2c0078de302d6323c627808f18fe332c37b81b518bd323e10e8eb9052a022c0c9812d0e6f0724360874c865311f4252416b9c86332c04586f718be3b0463f809d1a0202e414a8c8f03aa01b4037808b02d60ca48d98305068a02140d08d051c4645748c680f522ea129c25485af076e33d2194c1650e6e019c12d840d046e33a439f80290e520ca2760c19324893ae66b4808f1cd9388e037808b0e7e388a743c7c30f361412730ce6d013a3f226f1ca8b024a003c6f18e579996087c6834de3843a3ea40ea806f061208ec39f918d01161d0c6f192269c9b11cc28248fb8a3a06c2194c16500ca096c18f81e8824b04947a5812502d2003a0d7c1cf239e44fc0fc4169843e3d8a09cc21d1e950496545800f027204940b481af1a5e007c14381d500861b748c98328835f05a40528e17052a0a1c384915682d305a40d78ec102f20a5414391db239d05a60d78179052a0a1c8a986dd239e05a20d7c1af11f53606210877491f7075414388fb060f0c1c11d41af835e1b7414381d5232608dc12d80a51abb0a5415a41afa39e3b040b4c21f1dd5049609c8a8b001e05a471881251b0235740d786dc9abb35746974d81827205a40078a8b024a34bc14381d511f60ca611b82651c2d04967188125035e1b7472641af850e07548a791930e860ca411d4125824a384c6c081af1c9b473c70b4d81814a0a1c0b28e172322455a092ce29014a38c414391ef1b3205d40924d7b874a3b321d1c11f01c104960c881248743067c0834125824a07020b4c13915160e841d181851b7e05a46ba801f00861b748a78ca18e860b248dd4169830a36fc1438169234523ee143804d00621cfc8bb918b231a46fc02191750836008c00f839d0b5e35ec2a98d8087472a2c1d181388a530a5c15a43a387463b34143826322ad0e8e14381d5009a00c4184823b0e7e45dc8c5918d237e473c02191750836008c1ce85af1daa154c76e43a1850e07541d08ddb061208ec39f918b239e369a1d0c28711f6450c16780b91d9a0a1c8a182cf03aa01340188021239e1b74380914f0eea1b1c07a917508360d4425383a10b5e0ee47f8416984b6455c76641399516003c09c826702d201dc05580a5015e02cc6278c7f1a02059c650817b052a0a1c0ea804d006202e48d98305068a0d2c164873d21861bec211852882d30e8c0b48ca198be1bdc66541b5832611240b2924282d302e40c18295050e07540268031194231fc0b491b3060a06d4711c709046d05a6650816918fd32860c18295032611240b282ab032632848b98d009b5f1c940f44cbb9d0e3a42476c5890b491c2612d82b4874708741d1470782f6060c6ce42ab850e07540268031055511260c98295050e07540c180b923660c141a282c91b5d04e6545828703aa0134018800f027202ac05280af016631bc66d8c7f189e36fc680830902ce1c248d9823b197606c400091770dd246fc22480548273003c09c826798de087471441399516075400781390e0e23b47118cdb04ce200a711c287074a087476048ed850e07540b2816718fe39e4184823b0e7e457439482ad1b3a030408e80e11c9a0b04012826503d11c1e14381d51c461c1c66d8309239208ec62f873f1c3646ea383c287074a3b3414381d506121cbc11d80b70e7e463447684cd0e0d388e14381d502ca388c66d830904761cfc8ae82ad18be064408d81c09c47395c14381d5061208ec39f918d216e23b610e874ba4521d0a09cca8b050e07540268031001e1d2c09c8dbf11da336c63f830923921c2411d8c5f03621d048bb80370ab6)))) (q (q (ReplayFast.packedGroup 6 0x144c6e585fc9bdf1dec3d54de38cfe13626edc67f05d535ee6bd8d9c9b97181c28d86a09b7f194c2d28361071936ee1c585aa9b4f091c18a4d9d8c1617ca6ccc5890bf9361e1f185129af71e9c3bc4d5f8f0e148c69fc7ab0abd34ce33f810109be134a692c1530a2934262c6801c9a0b14842844ce988e6442c3cd4cdb85360d2a65dc7ef0d1132d622a8564995f16342c5801c994311142af4c7f88fe144a637c04f009a17ca62fc1bf03720222627c2470bfd2a2e2c485a69007091c18747c18efe1e723b5c04f009a1c723a9c7f10f951d2e22984028e831ae4188473fa3721cde3cd872f8fe21a2238ec5810be91c5e239850a8e0f19dc35e400780621dac3b4913b0df2001c9094429809e10a43ba46fd86ba0ec22b7c7c10b7113fe1f8918307e913360588d3e8897026404680971abd0c1e1838cb5051e330a224c195016248021ccc58f0bf90c2e9178330860f0a141418ce485cb3e4c1de8f8a855b1504155c4850a25099e0cb80c702b508ee03d80791d3207fe2c786308353014c22581b082d7065c08f810682d3062416780f282bf121429a8512824b030c0c7816f02b501b60ad815f0196144a007c00f00da05a47a5406f810e119a036c06f024a0104036414783220722036c00f04ce05ac0928a8b00de003c0a3806d199604940458c6f00dd01b6036808b050e0754088821d18fe023c0d481ad189e07fc62f86f70182336c184823b0e821d7c83a833305921a740838083010a067c682869f027634220ffc21d0dfa340c66d829503fe15cc67441ff8ae625820a3c16b024a003c7308147043a0274680416b83fe05aa144c193039107fe545828703aa003c15681ff23761bdc10e82c90732336a0ffc12500da022c545828703aa01bc088800f218a317c05c81ff052a064c0e0816523660c147118e1b068907fe05c81d519b607fc397819523f107fe14381d519b6341418482cf04761c5c39f874122ba1d7c07d852b066d05ae8628cca828f087463f412595160a1c0ea8031009a01bc088800f0e9607fc0928e13022638a471f8d9901821bdc8e08e311c8205fc1448e3d028e05ac71d842b219a471411b825b010602cc15a416b8986042c0b58732828f03048e08e41050e00c40268109098638ec21590cd2276051a144ce290226366437b8e3102fe044471f80c12382390414381d500620134210855d219a1bec89d91c50eb208ec3a182c90656042c2538532828f03042668106824b07fc3a58a8b050e00c4026806f0222003c0a3812505120c1c06086f7033a041c0848fcd1cda3f2c16484c303021c72144c111061610d40d082950e0e378c0898dfd055613fc35d8e03085a361c6f74125801e01bc545874b03fe0a240928fa9043e4002092c111028e11240d180c11b7e0a1c0ea803106120494855823b05921cfc3a0810b231a1d7c17284c30ade1cdc217842b206d1cde81a842d20ad15be916856e8c27018c0bb456f810a42842d79212889336fc1438031009a044422480c1020e0424164918f21563ff47ff84c308563fc2224cdbf03aa00c430981250892044c6ff842f0856380c6f782970fc91126184828703aa00c40268d9d08923a52144c1ff1b7e003c0378a8b0e96051c05984350512067c309856f022637f42b3846a8c37165c8b5456f83aa0a1c184823b0e821d7c39f915d1b3a02e416780fb0e2e3a4c19b84a709f6159c8c4428982220a2406091c105cb3f2c10f9052851336fc30982e5051113fe2b3843524790a260ea8287061208ec3a0875f1b3a02e416787171d260cdc27d85670d3a48e20a3c14705120674183cde305cb044c6e5821f1c010a260a3828703aa00c402682e505121bdc7e68e6d1f92060421090cd238a0c1a144c2950e0e0a240898d7b05550a2614a828905550b960a3811105ca0c2e06086f723823f2a172c147050e07543838dbb052a0b940898e430d761d32172c41b0e0e0a546ce91b1197602e474984bb0696156418282e4828f0a1c0ea8031009a04446df81470ade03ac060819f0c363fec73c8fff084215747fe90cd0df644ec8e2875904760c2c3a19175059219a416c810b0ea6129c26185311fe213fc2d887e28c3707540188111024a42ac164810b0c36130c39b8421085640ca39bd04d083e40d230dd04b084241422b7c147010a36fc14381d50062184c0d18309024a08ec39f918d0c36044c6fe8dfb083e37bc25d82870ade45d2384c5c90b9e195230dc1d5050e0c2411d87410ebe32bc6ce41478222051c060810702120b248558ffb1ffa130c1df8ff087330c2478c41479b7e0a1c0ea8031009a184c1848125028e35ec05c8113059e1c5c1cc8e94828f184c6df81468c2739e40898dda828f0a1c0ea803102220c24092823b08361d048aa875f20ea0ccc167869d1bf6107c6fe8def0976156427d8149028e146405b816508fe038a2b7c5af076d0e96261861285cb13ec38b42899d22108474a41ff95160a1c0378111001e07fc1728e3d051202bc04291a71c7d0b96143811105ca38c40c9828885cb0a1c0888289032a390421082e503223662172c287006201340c482cf231d0a2605781c102ca05d469783a51c2d07fe00780af00de044439b81ff0326459a0ffc00f00de2a2c39b828903fe05e40c881951f520a1c0ea8031009a0c249148fcd05ca372a0ffc0af03aa) (q (ReplayFast.packedGroup 6 0x20dc413808100ea00ec929800909f2128c235924ea4a7209c27784a3007620dc928d1ff249f3efc926c3bd1f65002641b801509be492c1de91ff1fa63ecc7ea84bd096a0e442d18654800f001c00483a8a49700ec8ff8fbea493144c0ae5247825e0722922c07d248701d40e452418cb21a8291fc3e30bf93b06167828b1d8148ee0318418a47311fc2a852338bd2087c2d78cb7191648360e791fa9e0704dc7814ce180fe01f4164834d19c104f609e81c89e07128c27c43d386ae0f4a431c039006a329401b8c630cf21ad433a86b91e06218c66f4c4b8cee41a2409c0350092013c4098c4b0816332a823d22d199120de22a8894904f4834349920d104e20dc82384dd00fa01d408881c9002248cc07282fd246b00d4669504780fa209c04090470d7e155a919c03b006e0efc6fb81131d1d20de4139047241a020403e86bf0aae139441b52318afe1672076c0ef01da452a916c3bf07823eba431c2cf10c5411e01d8035208e0efc68c522981e2382a906c827241a00ec01a92279a260efc8205217807600dc1df8df302263a2a41bc83308aa20da905d1cf0dba07dc3ba505d8ce241a2781c03b006a345c2d98cf890bb01f401d80371c0a40e416785b320063aa482e4827904e3c0c42e86bf010201f401d80370aae482c2aa4e519b56324c0898e50a0d300ec01b847d09a93c0e040807d0ce241a2413c85d00723cec01b8e0b243a485c03f807d00ea489c0e48ea102260bdc41382cf1e064022913c301242d487601a8d12a42f21749068fd8a42b020403a846b20b14836040807d007600dc35f85570aaa19c4905c48509a941a633685569e7f044c739485d90ba1a5c088808100fa01d40e4846b10bd338601b803518ca0b3c67048b79e7e411c2d9906890bb1a4c415830109ca13ac35f920b242a22dc42e8862916f1afc90a807d010213942ab920d111219a41cf88b6a42b020403f803b007219bc0ffc5db03fe177245bc07d0102155c01c88bf116a22dc2af87a921061a842d98f3ea41b00ec7e1480b8d4a1c4e389880aa41700e401b867305d9482601c8037067a0bba430c03b006e00d46e48cc9022639aa42fc037006a373466681131cdd2176430885f24022172903d16b1a7d481633387952225480623891130abe1e443d451ff810247f603a846aa0a311c482840078502001a8fdc2810fe547e632981dca3e7130c0948108a3db073c8f5c28d242547a685f83b29cb311041d94e559caa0efc72c51e78c46163c2ea463580f601e435d8634a3c3102c8efc35f07d9476e1a8835307da102c67551d9830602e407d51d3805e062c86651cd814605c403251cb890e47261b68654a38b01d48d9c35f003946c608d8108a35f143c84f51a9852609c40eb8252a34f05cc71e519f8d3a1aec1998cdc855b0f6c15651998f8a1e728cac10905dd46463f787b70b39463e23e867f0ca946261be91838b0216728bec4850a26387c26c517b86f616728bbc1931dd945ce29091730c9219142f791370d4145ce2908e7922b145ae1be8dfca2cf0f8c20b4e019c0216928b1c3dd0829457e20c915b8ae6129270dc60b0b02386c2f751598a4214128abc6090b0617ba8a9c06304ed44fe152863aa267326478383bd1e11442e77e8f0b0bda3c523ecc7b30fb143fe22983cd1f9143de2288638a197420c35150bd8c9a42de3c68492a1630dc42d44eb586560d226acc26504ba356269dcd3b04c23ad2855c5810b3d423632f91aaa10f0f342f75079879a141283ac4730929415e33590fea0a319ac07884af21ee125281ac3cd0be940ce23f8518a02716f432a4fff8daa18e236cc65f1ffd1b4e369880685b31b6416c4fff85b21fe634486d98db21fe27fdc78d1fe31fdc83e4fcd8a42141a7e5c10108fa421c2524fa983b619527ccc65503b60c52363c031039e1b1a7cbce3f07e93e56145818d0df13e3e0e781e89d2741442ae8e9282b70664186815a9f0f19843514f6f815e064c0444f659f6a0f047e84f6388820eda400c8010fd93d8684686868997121c26583690ca90b7601b82dc9ebf121469248a786f20df44534f5d8d820d327adc63b1eb31b543fa4f538fde3d2e3c384949e8f1e243e54647a352141a16ec03b09ad0b5616a864705b93cd600f83fb00a93c6628083d29e071afc1a64143830602e40a14effa37a014a776c29b01113bae017915a9dd31644773c67d0ca91c1613f82a90e0a08d2772c27f03a2097411b42af8c6e0aba76ec197018e043a76ac4bb1d9b10fc1db4e1f8872387a760c17d22be03e275cc199061a0a6c1a24eb18be23a5e1928231061d39e63cf880b0f3a1f1430585ef0c861a82721c4db07190bfe338866d0cae390c73c8afb05fe0c7c4aa8aeb15ee036c3088ae91d2e1b0c5774e979cbe148c3c28e95a1061a8217fc2ff141e39e617f8317063619cc338866d140a25245158a1b0656036c50c8e570d86287a736c57f0b3d397e23884949caf11c472b4e438cde390c72f82ff85fe0b1a730c7b11015397e18b8a229caf469424a8789100d390e3378af29c8319648d54e3f890a145271ec0c302b538ee30586a29c630a6c1a64e298a6e0fba711c47f0949387e1b283b29c37167470bc7b30f95384e05380689c07102c700c35f071937fe1f1815e9bfb1e1c3db859d0c92124a6fdc7870925372e32c858907c6) (ReplayFast.packedGroup 6 0x1fbc3c38335077e0ef41bf925109be0d621bfc0371e0604dc41991ff1bca044c93243359082209c255808100ea00d42b18009104e235403888d10956196c34287f70e1e210440d837f1e0604dc419811702320cd41dd839b104e00d4406802923fe16d468645dd813616c22dac03523fe203a19ac17d104e2354468865b0d0a1fb484187f50ee20e7440d80350056340467783c90b660274679821f196e0a0437d875f066a1a8446b4335850205f434e86bb19ae0b3c19a437f8012209c46a807111a212ac32d86850fde1e1c420803523fe33341dd8cc709460d6624d88aa80e312ac4208009104e235440d808100ea00ec01c8037006a00ac00a83590b6a01c41b88f03094634046688c5709de1e8427c8391094e19ec63c81110b4611ac46985df199a1164303841f1d8233141a486bb11ad01c6004884109560d640408075006a01c466383bb0e1901c60048841095616d41ac882711aa206c01b8035026e20cc0388d0118b647fc675841f11a6116434587f70e1e04640be85e3246501c62558827026e13dc01d80370cf613e424f84d9001220cc42085b506b2235434587f70e1e04642f188d511a61a2c3fa86d5010201d423583530776206c01a88cf06fe19040388c908b6b0d64413808100ea00d42b1c56319e20eec2358d0e8ac700d47818cd286b3020403a83bf06b249642358fd486b300542b184a306b1158e1de83bf010201d401d803708d6493c6f281371066044c93344ab9082002441388d5010201f401d8039242e12ac1df8ea90b6a23442ee9069116a197434287ef0fea1edc36a8563242a155c33a85df0c0e18e446945b5807216d48ff8f36895712ac42ec0351a2912ae90b88410012209c46a808100fa00e401b80351a26318c652885d094216d44689069116a155c25588630d0a1fbc3db85630ca916d641388d5073e16d42d988b50d0a312c3f68e9511ad485e420808100ea00d490b925719da0eec92d52578012209c46a88ab24970dc41ad52178012209c46a8841077a22ac1adc35b0d153aa61de83bf24b921060408075007600d47548841242e33e480b83c124ad485e413803b006a13e409b8cc9245a492a420d2171d5200244208833010201f403a803b006e11ac93183c11bc2044c0e48e7ea4c701f403a803b006e37c408981c91d11485e90b8ea90012209c01d8035199204dc4199239007600d467e8039193e00dc62e8cc911aa206c040807508d6234c2f48cf708b211342d7821f0d16323465c87f7039e47ec387817d023148e601d803511aa332467e808100ea11ac4698cf70d161fd43df821f0bc616ac65c88d10afa18dc32d85b6a42f3aa4040807d00764104252847d24713aa6004881b00fa00ec01b803524c649a4251919f208633e47e090411be60264770821f1f260a049358e8b242e05f43ee87e923de0b242118ff51d524112935c07d00ea491a934c827010201fc01d8015072249a47e090412086178c10f88d31f2618dc82286af0c6549a600a8391103600ec01c8037006a00ac78184ef0f4233244308f091b92129c735809902fa3f1475f91cf0dba178c38088d311a203e4226920aa4c7209c8ff92629083036c06e8841063e214a931c03b1f7e3c0c81c519f807600e4796435b8fde1e1c24d43598bc60e42169c5b3051a1be43b483a9001a0d6c1ac918705a60b3441bc6850d9a1fb22b1c3710afa168c2ce88ce8013156c0048837010201d401d80350ac611ac67b45638ac6002441b880d810201d401a846b19211c362358ccc8ac700244138837101a158c3d6870d02321fc401a92630d1620e409b919ea4c7002441b808100ea00d492dc46b1a15467e0988c78a1bb161c2d34d01807200d46528c991e063272638c6530c9e1352406c08100ea0024235880c98a31dcc3fb485d810201f401a84a508fa11fc2a88d12901b20dc01a8d0b006a20dc6868ccd104e3c0c09b8ceb06a600a4687880d101f01c410f8cbc80e300dc01a8c6102fa00e465181cf013601c42d8480d806a0124025880d18a231c40d58173101d16c6140802b237e43348fd86c9227616d42d880bb017a07e436680ed0fda1a1441c4071807200d46518281006e31840be808100fa00ac0088071085a0e742128d112426340439887350d921d7c05c8c710a1e15540b18305233d002641b8827007200dc004925b10ba3c0c09b926321ba0ef4933809523fe3c946f281cf0226473c40686dd043e453c7c482810fd20e7490947eb80961faa933c8271e06020403a846b24cb04f474050dd826e020403a803b21ba11ac09e8e88a1bb209c0408075007600dc2358df10226437441c5263906e498c1de808100ea00ec2358edea4c7217441380091e0620dc040807508d63b5a42ec83721ba2172930c28b23dd497e10f8f9a90bb496c0048837104e020403a8039242a11ac79b8eef0042073c10f8f9b012e0a0492f8839008606bc17a86dd10ba453c909525f806e381403e80750222044c0e48e9aa4bb47fc811525b801220dc92c85dca0d319ec83445dd810201d42ee5259904e020403a8f0324b20ef42359026a4b300ec040807508d640f292bc46b20711776235905a8bb3177432785d8827b01f403a813ca1bb43743455251904e00ec27c84a324a149566e381131cd1494e6e781131ce1002641b808100ea00242358fd08013))) (q (ReplayFast.packedGroup 6 0x367c72a8e631c9e062c38645b1807200dc015818103621dd40898db1050237020fac1370946217c34b84f480030a0404b802b00021be4088803f0ed216c41d4800b03ea461a368c6d108b9218e16082c9060520360e781f886b700ec002837105ba002428d8037002a128c09b838d101a1a5c36084f506b6057c71f8dff0a22136432b867b1142218c345889a90c71fbc3fa87870f7e222443186490b06125c45848638b6e217430b88de86b7001416e84a3026e002428d803b0d2e13d440686c106e200dc1ad88c71192232c45486590d0e1fbc3fa87870f7e125c237864909b219ec461885d8c2216da1adc00505ba128c34b880d0d820dc442e88b306b62392430c6d70d15217e01d80370ca6193c26c485d85ba001434b889b05ba128c32c91ab10e120ee41688391076126c409c6592239203634b8f02800b0b740408075000a158e2b9846a800b0b74251803505ba002401c80370056158c215880d199a3734786818b09523f543a38ec310be39bc010809500861b743b3870101f21f84002800d24160ea2406c0090ac610ac00a838d07ee00d416e8039006e00441df92351932315c4098747031612a463c809d0aba203434986c110ba0b1c072485d805604442718ec1117a217445f480d806a1d1c63c803718ae12a40c58015071a0fdc409842b006a00dc62b8039193200ac34984f911aa04441698ec119aa0d2466286b111ad158e16e800900763efc7e287471cd615742b14747826215dc34984f88ac700d401d8cc910c2158c73546158dae124a16ec0090a360b7401c8037006a1854431880d10ca22ac2158cbf1a16318c652809f050212a440b91d3192644ec0e781f905920b3c66f88a700fa01d49238746915700ec01a8cf890cb2034432803b233e146c01b90391f2637cc04c84210502062c7708021115649ac745855d10361fa2455c07d00ea00ec015857b025e07040b281751b06012413591e490cb203428d82dd007200dc2158071077e3cdc7028f9b031612a404b88a51dde205c088803f039e47ec1cd86950b61218e30a8009010201d401b802b10ca47fc45583bd115a218c6e18de7012e15e46d584671b4200841fb840d03021c346934863801222ac254851b10c522b628d82dd007200dc6d984a910e922ae01d80391e5a00ec01b8df30c2a00ec7c9886523fe00ec45581130af23a2a455c28110ca025c004818b23fe450c8f782c900763fd4453c07f00fa3d72452c42b0056062c25488170003025c14087751dd61b74000804290cb002428d803b006e00d467c8c630952218e16e887490bb0b4c1a44615801200d430a8ccf101a020403a803b08d63f04406851b05ba00dc01a8dcf095215e409f9253105d203601d880d1f820efc7e846158c2a020403f8075006e087c2358467056a15e41fb825b10ca2174418840d1d46383477b88631b25219601d904290c702540898021239e46f402b4831877a40aa3a3c51b05ba00dc01a8c831a16318c2ae84a911691856152821f10ba20c4038c3bf20b5002603880090c2a1d1a420c28722e9204633f8fca8c2b00ec30a88111f8220c601d9043043e3e4a408c3bf102215b482d925f1fa120467ec9063043e3e7230ac08100ea00e401b802b012e18541df83bd102220c481490591c1615e42338ef51d420fdc206802102fa1c346c848318d8201fc03e80370ae215b474d8e050fba0b24167834d2005204679d856d1e6d18568cf861500763b8230ac8310d861b0401d86151022073c14080970fba203c3f48823104a44348429108906300ec01b8df28c2b1b0c3608614902341042b88e8a8c2b225444d88a1221a196430a90850d411d1e0048071007600d43a38cf9101a00d490e8d0b083e324c01c8035194a073c68a803718c601fc03e802b0d821b0c2b8821f190632fc0be809d0502203c66f834d059207e48c686f91046209441086370691203e140817d00560b3c0fc881122692006400910c901b00d4667474780e200242b6921c8e6b1c9c3a3470d8502073c13587fb00ae0e74376918d24250dfe01287fa81f7225401a88651142223c119860b196500260388573001201c401c8037006a00ac1bf870d1a1a334468c8ca718ca0eec20f81370d3233bc25184f5192a129c3608577039e3384642817d013a087c660828103f21cd48c690c30df2001407d470d8ad201c22dac3250ad7054c18844e7914e22941bd88ac86ff0024038803b006a15a467d43358cf24822004c071001200ec01c8037066a0f041de837f09b613a4273857320763cac6f8856b1d120254089817d107220bc32e86850fda420c3c884ad08ee20c429c883b24c21a921bfc3bd07820dc42b9803b006e0044927903b1be204dc2b580e31d12059404a811302fa0dfc76f433580e200242b483348ac700541c8859b012a00ec01c803700220efc6e48f0902fa3afc01081cf239e1b7c37187270e4607bc0d882c1212912ae04a80371bca3b5c0be837e86b339fc1df8e80866b00ec1ac85770ae60cd21acc359007600dc0088095095640647e18df5094604dc0be80e302ca0dfc77144ab86b20efc2b98095006e00448128fd31c0e128c09b817d01c63bc40b2837f8e32473a1acc03b006e15dc2b98569066a044c6fa83bf1c0d0cd674e83bf1d1901c6004882711aa2104255807111a20e7c32d88b50d0a) (q (ReplayFast.packedGroup 6 0xf1610f85a686b7143c0ae43078092013c6a342dd8d160b4e239861481f7123c32a4053831612a407a402b84d6073c140802b0dda1ca48c68f8f10c607e2015c26b00a5002680d83c12079001e0be8095060d00163428c51078900060408075000e11ac0008005007600d40048cc9198e0eec6664009800a0004225800705ba002428d803b007200dc01a802b026e1a6407d84f909ee1bbc24f84ab09b219ec33b84e705a633fc6738c9f19ee10bc146809d0aba206c46888d724721844467837b0da10b4e002800108960b7409b86990012146c01d8037000e13dc27c849f09b219ec33b84e701f612ac25386ef007200d4215835b05a60eec2ae8c9d19e616cc46842d3807200d40158ca31a2216cc468883511b620740d682d289cf020403f8632895700ec01a845998f632041dd8c7c889700ec01a8cfd19e20eec68740fb85ba04dc03e9243000f000400282dd007600d400380fb0aee31f207dc03501f615dc63d40fb8ae60eec01a85771901001e000800505ba00ec01a80071992331c1dd85731999001e07d8001000a0b74004803b006a001c67e844b0ae600d401d8c4d19ce33dc1ff841910d5112e01a803b006e317403f807d0ae633dc3608421013a087c6468cb9039e0a044078cd9114e0d2c16482f1060a07e4225873102ca45340b9814318d9001e00482dd000a00042b9835b0952001a1adc037006a316c008c3bb18c1001e004851b10ea217c002800105ba03ec2b984db0b561a5c2158181000e00442734007806a33c4675821f0bd202741ad8cb70b5e001a008c0090a36217c002800105ba03ec2b98011026e136c2d580e30d2e10ac0c0808100fe01d401a84190b62103c91d8173056a38fc1ad8ceb23b6324465e81cf005217721adc3bb013a48cc678413d9eb218e207dc001000a0b7401d8039006a327c64e83bb0ae6328a000c2dd007600e400080fb078204f4795857323fd04f616e813d0ae60d6a225c01101ce13a4070435b810247f409ec0fb0782000416e80090a3601fc03e803b006e3efc6f8903d026e062c34c821f1f220d6c27c84f7093e136433f8677027a0d347448ff307370b3c3ee435b8502025c01b803b1be201fc03e85771d12044c3ee86c123de0b241a68ff2860f044c38c804283eb09ac02b40fb8002001416e800900763ebc07d81f5060e15dc73f430780763ebc09b80371bc2044c41541f58076405409b80371bc249141ac855d022620ca07dd1ff000a000401d80371bc20b742ba8e7f022611147d7813720360f0c34c8771107200fe3fa868a8003001416e803b006e0ef41df80fb060e000492781f51b8d000618380fb008204441df83bd001210ac00282dd007200dc1ad8de51e4a409c0c584a90d3200fc40b821f00010d6e16e8573060f03ec08883bf077a001401b8307022647fc6f2430780fa01d48ff81c91d0103ee1df83bd0012001416e808100ea00ec1ad80fb249e11ac01c8f070952062c215802b0aea0e6c73484e309da025445d8817114a22f4169868b1eb218fa07dc2dd026e00141de83bf010201d400482dd08560d6c254839b08d6409c28d882f10be0c1c07d439b905e062c2ad84e109b620e4416868b0fde1e1c24b847508e603d429887630e150c1e42f803b007200dc33d84d90bb6127c34c830710c220e21adc08100ea00dc2b18de4860f04dc27a882d10be19ec24b846f0ca9000676b8f89039e00020fac1130aea39a207dc6990b5617a201fc3bf077a001401b8de500723c9425382dd0022156c26d80e302ca3b5c0e7803f1d02044c255403f80120efc1de8005006e37940c582dd1f661a6401c8f25085605bc0ba821f1c6e112c7c4804b000300041cd91fa800b0b7400a91d5000a0b7409b84a3002a0e44004851b03ea169c34c84f51e060d6c1b887470d8216c401f86ef107603ec22c83068ddf00dc01a81810316315222cc0fb05ba128c0028137002a0e44004851b03ea169c34c8f0309ea16c401f86c10ae61d1c1ad85e30dde020403f80350c661bfc2d9845911b91bfe688809d19111bbe01c80351946027463b4307843e1b04253855b00220394215808100fe00e401a802b060e1bfc3b185330bc618cc17888a708b21bbc2d9869f19351bbe01c8037006a32ac6348c971986322467281cf101d116646d8e41115d0c1e360801101ca0c1c17888a6860f087c040807f006a0c1c2f1863281f700241ad842b05ba128c0088005026e038c00a83910a3607d42d386991e0613d425386c1043e16c401f80fb0ab60dc4040807f007600dc01a802b118e22a4464868b0fde1fd43fb87870ee21c3c24b83c9022e11bc22c818b09b214c433d867f0eb218cc45383070df503ee28d808100fe004c7af8dff04b218c413a80fb108916c6360804d009e208c4108815104a1a2c32c91ab0fde20643e48dff1b3a207a01fc35b077e001400882dd094604dc07280150722002428d81f50b4e1a64781821f0d8215cc160859b08560dc401c8037005616c404a8181107600fc0898db11b8236a414081cf0df21ca40f745b180120d6c1fb82dd09460044002813701c6059400a83910a3607d42d386991e06156c3a384f5094e15cc10f85b1077e10ac01d8039006e367c72a8d351cc6062c205800106ae3a422d8c3bf085600ec01c80370056012400f808d00aa1ba437787230b62) (ReplayFast.packedGroup 6 0x129495dc35f071d4ae62c685a6a56f19ec32a52b586720c3a959c5810f6e45ea906c09b24194ac68419108a55f14843cd88071a0a4ab67489114a557185c93391371f0d4aa63398654a54f4a6c12952a5869a0c3a951cf6123054a86933913725294a7e1be90b7a31242dc3de529d88e22fa292fd25f24d30c7c934525fa4be252294dc58d0b5527be18e89eea5330c744fc529784620c5294ac6170cc21a82949c31d13d520de15b8836a5230e046fe52638416498a947c581221a1fbc3db87c90b3e098c38e528d863a271a945c31d13754a265159287863a2722478c9a913be03c4478528584621c7292bd2570f794a061cf92810d114a0e3d287eca5031fd43df85b6a4ff15fc32d908ea4fb0adc33486cc9a1334242d3527ba4a20f6c0a988ab0a2a194c18885ab0536102c12981772126004c8bb52798cfa0bb293bce1f099d49d62888654a4e7271c18e8a28a4e30c744df509380be424c0bb526f8cfe0404269526d9b4228aa935c20b23ed49a618e8944928f0c744a351c986d64722933c5830c2e17ba659c72903d122be45788b30e1622c40a98f5f02ee021c04285150622194407288bd1965499618e89b6a4c719f41745261863a270a92fc321130522be00b8019115d00de01b84d8a4bb082c2ef525b863e287a92cc0a700cd495e3c6849aa4a70db42cc5251891a056428a524f80a209ea923c38121b549161b2843907dd490e1af85aaa47311cc2388be4a46b11cc5ab5233880e10c4252848108fe0fd290fd1b51449487633b8654a42f10c423552158cf6177a905d077094a0d7c904c0d5003947fe1fa8431083131366268962a3fb02141a651fb8a3a1d5a8f7c4a506be487a8f5c7cb0f66460a8f2c0c301c11c36048870ca3b7021408351d38d061b127cac083010a3e528d8c29b03320d2a8cfc7991a7d464618b8af8a2eb0064072517388e645667a9868aa28b28648a1c31715d144ee18b8aeea26b0c5c5765101828205da162c2b7058941a600a9068a1f7121c00e48398b0220e42fa50ef8f4e1f52874c37d093142560db80889dbf160476f509383760392842c6430d0941a604083f4a0bb0db41fa5015867a405281fc0b102ed40ee33d84cea037160c32d8836a03319c426750158cf21af27fdc6750b0e177a7e9c78d0f793f3e8cc850a9f9719d42ef4f9d83b6169a7cac25900360fd272aca3f1caa291a7c7c65b1072455a778cef114513dbe7318c7b98f6201a7b2c61106913d761758197018e057277fc5e30b493bc618f896a9bff37fc5134eeb887a18c272ace5514993b8e3f7868a9dbf17d476bcf4709293b0e8e583f49d830dc424c4dc19b8228aa754c5e10b0e385a74ec5e70b593a566748d909d23050419283109d1b1f24740c7d70c7131e634c8c789cff115431c4e638cc218443504e55949223145204e4f88aa190271bc8d31449385e33785d49c172e043088b789bff0c7c4b44dc1863e25b26d8c60b0c2e30625dac5210a462ed26d4c67123953686305861714f5364623991589ab300746a3c4890ca934ee239871721f6124a69ac4890206378a688c37d1a1b37f43f74d018a42200267fc31f129933de7b28cce99e71e5c3d44cefa23a126a675c721027d339e2c0908e99c3004c03f825899873fec72f4cc181060722236c46d0d1532ce1a6812f05d92f5e3048bd699570e7c2db4ca78c1612aa64dd11d1cbd325e88686850cba296a64ac37d21b532461d885de991b178c2d34c898c160d2236dc6db234932166ce860b18fb1f1440486a298f71fc48864c778c223e1a630c18f0111315e18f896098ab1fbc88648d79c2e167a467c8d7119d31360d589069897286418f895a8533075c14c8258961f0c5c5874939950629fc53c8a5508aa40fa472c6092201237e159827a91bb1f148ab48db94f6185c54248d7863e235618b895491a70c7c4b348d1853a18c2467c9490636283a465c18f038d06a604781a890bb198442e48c99ab234ea157c09f055d231e0188f949023137c408481f8cba207a004c445001107d601281f4906320c482148c58c1645ca461c0211f1d22fe14a8f6e8fcf026c3f346ef83361bba1adc19b06b522f60c891b082d7031c0b544cd832a13323e9c08d0fa522ee26e905c917317dc87748b58532424a459c8a900d122c61f883ef00360dac6928256915f094c04383ee915b054c28b48ab82a60c52454c07900f6094c00d83ee914f110c452c29d01112286229855e90eb0c5c433486b863a211a432c04f117241cc46246d79cbe1b5c84048638d0a1fc43be483b82a6203a39bc73720e520e63a98688906b19047ac868a906710f414e85f90c5d20be33b84850a86133a416c5431c7d20ae18b88f2904b2ba418d895a90470c6c4ae48219f9e3f8c2f68f50903f11c4258481d863e0c844c8481b8cce19743318c42903324e448b8381123d00261df800880e3345403890428dff007c37f4817a28a03e240ac24504f1203e23f85148fbb066c71e47698caa3f9c3b1c593003912ae32c84aa8e8f0d7439947198b863962385c1d721d11bfe0468eff0085032e065851102c51bbe21d850f0aa918b62ca83e10bf918ae31580870c591b4612382748c2b1c9c39845dd809602e40c1914a8b63196c2bf91910d0d158e2d991ea89db1bb439481ec89cf11cc24944ab8db61a82225c4fb0aa1))))) (q (q (q (ReplayFast.packedGroup 6 0xcd4201885490a7214c98f4863897a0e2c82686c506e21c8443180db2636100c52b8a811472299452c906d261d218e52e8a51146229a45368a6b079a197422888630801413623f883b02a6146421d89f28f5f2a0c2908a60897b12f435f87ae94af295c51b8a6314fe0f3422792f4931346e428e919e906b0f342278cf28f5f037c25e87af08fe20ec2a192ce8f5f12f439093070f5e20d45148403944e281432f8a1d0d0a1fbc3fa8a250ef61b5450b8453079a1904201826d130520d652e8a3114d226245368a6b14120f3432f8451106a1a12542c5830c1217c2503c65f0cba281a3d7c4bd260e1ebc54280d501b619dc23e90e7082e017c23580850a9610cc9694a858f5e11f425e8721260e287c06a80db21a62a1428d8a29097a4c1c39089fd944e27f45024cf38abe33cc2844a858cee136489c810706820c4253dca650a3a29623d7d30d259d12f63d7847f1076054c252851913be10ec25e855694cf176c2ea82090c611ebe06f87ae93af293c53d8a670cde434c4eb4a67946e298c53f83cd20991ebe39086c51d524b1c73c8a4f0f5e118c2f392ed08aa417a527ca4f14ce147452d4a7b94ae28dc5318a7f150a29ec28e92a0a5db295c51b8a63150a14ac227905e949f148c2908a4ea58f4b1c8738417261a017c252846b0d26020497685a4906b1fbc3bd883504da100a09ec4510279217e2aa885e9cf329745288a3114d229bc53583cd1cf14b1603f8252a1731e645128a1721162872390c72121724b1423f883b02a6151c4f98518a58b1c8435f90b907121c84962847d0cee27a4000931ea58b4bc406d90b907161c8498d84f708c60b049628303170e2cbc2298fd0a64311f490e531f803a4c760a790d4a6374b940a792e52482052c084455180f6154298cce7b2006157480453178b1a077298ac33d0cf24b5e96b830ea1731c8485c930310754c4e54f8a9d22ae2a6a988c65f0cba2a4a87fc1c902ed42e687f87210d561acc85c92ff80024bb432a50ffa5e24c4c252931521fe137498850ff8e424c5498980db01aa4c1c97882c106064bfc33b846323b60c7493089bb136a43fc4e251dba1a60fc48ed84d8a59f4b3c2525315a626036c06a84a50e424c1c35f84f70cee27a486a9139829605cc0839139082d4c4e39086bf26254c4618e9261137626d44e2931113714c4e9468721260e11f498692c525e14bfe94692c5a626197c18e9261258a4bfc4dd5313952a2a3c5498a9f153a4c4622a930f879a4bd2986c6531b7547fe8ff8416a617105c984c0a708d54c1e19e867925ca0c3c0a5930704a64b747d45307867a0c3c9208087053a405485c8551097e129285cc47d21714c1632e865f15714c0e0a992998d660c42949c36f0039490619e867925920bba85cc30f0622066c2a88087254d22e680a833d0cf20c3c45c86549bdf13dc25247218e4211fc41d81530a3210ec4ef855713e6129425ec4bd13d243524fec65f0ead27ce1c589e786be0fba413c60b24811c8639092868f5f153c4138ea88e431c843d793051bde279a413c3890a9e11f428d90b9104e035400e89e98b1a19524f3c7210f5e4c142a7847d0a363aa425284bd13ce4bc44f989e9252527ce4f9831d13a627f4462c3cd118927ce32c831d26060f344f989ef8b0e19524f3c7af0a9e3aa44f789e725314c1684e90e68f5f1ebc94352f58a3a467c83949f793ee1a22389c6630e261a826f7c3711bde4bc24f4d2f5063a27a4305845326094bd697a8b9ea60b04f488653038eae27426f7d2611bde4a2a97dc5830c2e3ac47c34def8a420c744da83cd089e10046f7855e8f5f4a2c97887210a420c7493087af25f6231497fc3cd13691ebe87392ff088a1ebc36a89c52603182c31c52ff9942439a97ec5230e26490297dc9d1079a27442908463209b113c82652f9863a27a2977c52316894a861e692a0a4d719f493552ed8b1a162c90452d18b1a161c8f4520b8a56490280ccf5b22193aa623e84dd0949381e308863893db176c2eb89e588820ec2390c72108761bbc2aa89df83420c424ebc5870bc24bba390d261079620ec869906925e20c749769019258e0fc41f98085086210f400d836b06da3aa490592a909d61c844eb89ff13da277c47889d50a3a114c70349d793e6275c96889e493e7148446292a113e54bb618e89c9063a4bc441d926125da27ac97a89e8a5ef04f434452f58c1644343fa86d51cfd4bb61e588c513894b1e1c592c70b4a1a4c96e84a497ef4aac8d292ed17ed39e623b852b1cf21412979c52b0d414bc618e89bca5df3aa42ed843d054218c2976c60b0bde190c35152eb89ca4ba62f290aea5cf0504972c33d06214b8e11892e1867a0c3a648c66f02a63d7c45583df07b6145438588d10ca6324296fc5e70d354b7632985aaa5b719d43b452d9873e21728d6c79b0f2643b280cc47d203112b625689fb8f261e6a4fbc6590cbe2b7a28fc1ad0a3e0a1489749e7863a279c4fb91ad13f54b1e834858d06da43541fa80c3010a10c4963815ca5af1c2c8fb52d582de0572969c10709b1406626e9018a5a3148c95052cf81b613da966c67d0b261952965c0a500c929de53b92ab14e14b26385830ea58f00741af81730831435618a90d506214b1634487ef063a1e644de89bb20e626e2961c44f0abd4b0618e89c0a57f20744a552bd88fe) (q (ReplayFast.packedGroup 6 0xe401d833520d2225444d885913ae197c18786850d621fbc7fd87871112139c96e883586e24492136c07f0d7e20d4239840325da09b418890d50d661ab416393330b56006c37b878b06e23c0c53584d70ee2467c1cb910f170d09b635f9173170e115416393330b5605cc3c58f030daa190413682691a814cce2398ec10b5542c603f90b10d7e00da858d0b108062cdc858933316a94ca68468a96a1634ca420190b1167a01fc99a82c705e2423454e50b1a652100c03f90b1166a4cd616382f110f62a54976907d0fde1e1c24a8e5f08de4cc690e8b44a1634cc4994840326662c7c20183cd058e0bc44388a9125da41f47c787ef16761dec2f190b10f994cce8b99328a6632d742018b3f26520b1c17891ab0cbe2a7a994d3291b7e2daa994d3291b7e2d7a997c0c902154ca69948dbf17054ca699484031b7e2d02994cdbf13c22cba97bc9fb20e54bd61e59124a5bb196c30492f6a20f11bc24a4f9d88760fc26dfc2fd058d33ce24386549783182c80c407f80fe1b12397c5210cb21cbc3cd8807255a3f3242fc3cb0f5f0dc4207408182824c9a03fc5e71fe21ebc040838700fe287c3d78081070e01fc7f8840314321ebc040838700fe0dc47f88a1d1fe211cc24987850f2e28ac7e6814125e901fe7ce830f062a06640a782c71a120bcc009807e8f5f1ebc59287af16461ebc7f88a170f5e100c06c885f0a9e13c4598852120c51ebe20183f7265205043d78b3716aa0de469d83cd16cd1ebe1fb840310be4ca40a087af1b7e113c5e08989079a2eea42fc4032652217c88392dc978333cc4c48bb5178136fe20183f7265205046df87aea20f121c997407f803a275c03f92a49b7f0de488385211a760f345c247af88062cd41fb84031fe21ebc994814b029e03641bc844f1b7e118c997854f09e204245a28e05204641641c684a906ba40e2997c67110be19526afcd5f21b51ebe50f8a1d0f5e28627f8c2c11fe1441e1bc844f220e139a996c79b0f12139a876c4770a3a43b27f8cff1063a211485c532b88a618f2994d04d21aa006c96ec38d0b514a9e17b869a8103020497685a4a23b0be434d50b9a5da169a718c3151c620c42505c40314151e963d287d4983b182460e4ff18bce00da758c5e725e93956148830e8c871f5c3ea87c921061a8435386431d6100de2018835006e39527a5c4711e9539560a98a0a9a7f0dc48cf4a818c1619943504a65869a0c42518c43b07dd282e18a831105364a9a504c37921b527c63ab89c493d712144f649d38a363d7a4e6ce071eb2445a4e5c4450a36157a4cfc2050bb520d601b899f080620d44e589cd1472292c53289e1150127364cf8037080620d44e589d3143a285c2398379139a139c1e6878d1fe2282a3d7c47306f2113c4e684e7079a1e1c3d78d3e93a7267c2018a18939728c45048a6d1482395452e499f906a00dc96e899f063a272c4f589f913a6278623989e0939b0de422789cc93970c744f889cb133a3a5632f837919dd27c618e89b51caa11cc4d189e186f2113c1e689cd892610043bf878a933f0c744f889cd133e278472ac3790cbe44742734a3f86f2139a41ac0371d2a100c72a92e525c20504994851b106a287c50e847321721eac2af8455144d20d65168a3f148e20d45204e559d2a00dc72a8a1f143a4cac3cd8a2b144a285c1e68d90a6571e242738379142d39562018a2d147e291c1e68e54a653405414e92a6a64f11cc845532588a64c02953d2a704a64c8e00d838c9d2b00dc74a92e502824b7418e9261136a26ec1e683791a754c3e1bc8b22a60f161c7734e95806e4b74943831d25e249844da89bb079a3a527e6c4731f994bb62c6858b263d12f62a18f5e806f12f401b8a28897b4a3401bd2ed0d8a12f401b904d260e16aa97ad04d0b4d4b1e1c385aa806f1b1425e92c706e20e1c01b92ed261e4bd48cf8a28a61f4a34983c371233e4bd6237921ca5db100c50c92dd8806499201bc6770ca616342c3803713ae1acc18752c782a61b1425e808125364c7c2c592c5890e4872950d265143149ee86984cea45748ac19851fb8a42438a8cfc861092d217e0a7814b02a616342c590bf10be4c7a826c58d21a929f67af84850a8a195433f8e31062900de0a789e923d200dc98f44bd880612f40a9904d253212f4201904d02a6277c2ab83db0a320c54328843f0886194c38585df08de0c44192851b233e28a464b88010fda29f452d87912225467e9468801250d439e21a83db081d413693d88ac94f710ec2ab44bd880612f41b883870d8a000498f8a6b0cae1ab4188814102e6413450f919f082a1114873849b0f1a1e1c3fb87ab0d0a29ec2af519f86e20f2c50e8d3b1492292c8fd8a3ca09b499424d878d0fee4132873ca3f131228f2826c68525193e767ce89d69cf3416c751855d20c529ae00b848f13d129a600981dd0492022252bc52320a1275e962931e91770ec42ec4863802e039242ac0b1223112f636284bd010301d404044bd897a214e2c585aa897b214c35684bd061d214e96e88528e43196432f865b15b10206040906908d6103a25ed2a700fe092498f440381be12f420183890e4211f445d867110a727a498f472188061afc25e838b0806118c82687210a9e39e44eb8a4f08aa128c82c440381be12f4826838907161c84362886308fa19dc4f48853263e) (ReplayFast.packedGroup 6 0x77c13487871bfa1b543a882c70c820bec1bb845b12061254076910494d3190c5c184bd11af3e4c5af45dd8bba4a82131c8d70fae1edc3e490ab04c629da388d1eb14ed177639b803b0cee1774388489b8f321f242838a771113146c30386bc8e231c444db4837813e18dc142912c8e232a4432f907d0fea1b5459f871104d2393a39bc6431681177619e841185e242e21e7c65f106d00ee01d8c2508222224534803b079e0f4619e867925ae4c6a1e7c3cf063a26e432e889a879f260c4258a25144e281c50d8a1d08e2147439b8ce70d0a0f3c1e8826303ca077c13487ef0fea1fb43cc87c90daa1e442838a770c8212bc307845b0bb910464448a690076054c9728411063a26e44e189970cba11c42c088368823289450d84711102104450b4a698076190c939488980764a82208c1530a8e36c418a831121aa1c2c1a081db212629a201dc03b0822222436b8b46911300ec3c7c64316d5104659b803b81b2104401d864326361e3c0a0888915422a5401c8a929113222432f889a91132d7c4878b510a3a11cc3358d3a8f1f4c6c76e864309e6222418886570d72226c3c78aa091371a243f787871cbe12542398b448f1f2d7c4878b510a3a48a2208c0d908211c466738b3c882300ec98d84110e220c42208d31b00761044388c1411135104619f931b007600543218889062a1c2c5a088ff0e222a44208803d214608a2388c2b5014a02bc0bb4411a0fa1fdc387811701e22cca01dc64302a6036418a8311002a1044359803a882342dc237815325ca4354009831504620c441a085471dda017c0bb80b10e222a442088a9c8e23054c06c8177034a435400d90e7167a12543c787111d61439e0a98315046210440a983150462439a85bc1530622291435c8d24882342dc24a83710f1610443e283cb0e39439e873871d07960e4420850e78f961fc483e8b409a7703c469d464d8cd60adc3264d3b9a76141a865c7c108011d6686587d48a631bec3ac8530a1734b2417450b18cc611dc29586470d4936c600b931c984b4bc450f4c1d9b6230746124643a162190c97850b18c8636fc50f47c3856e19ac3e147738ee61ef276ecedd0216005c86a4939a5f2298a353ca77226e1a9a321c0150c862dcc00a86431272275a4c5d271131524e632180150d7e24e406f8b7716ae2ce47f8c52108aa3e667cc855e8c87190c6df8d3e9f331eac648c78720e9190e7cc8939192226ec4e185210c85324649c8f991fe232442908643063a28927f8c0df1f3224e47f885211ff642c246bc5810c76097c13488d714ed42c659e86438c16190c73f4ff196b62cd43058ff0a0d33b5c53b504d86021a6a7ccc6bf12722d845c2928901be3e4c5a14d3fa03e289a648c31d143931f640287c9252e29da491c5210a46248a5fbc52125dd2f3663e8a778b0217c2523c61722d924e635f8153127229dc0a98a4d0ca211fc2468315148e1c2c06c88af13be155c718807b05f201a417688bd02ed24e60a9893914ef19c42428a459f32435249cc1530d7e0054826847f09160e4449c89df21ce155a49cc1530d7e413423f848d1a7e03648498311064a0c54118846f002a145c1e58c9107b620cc235893914ee054c28b83cb0e3a1f2c3c4849524ca291253bca77179a12543c587850f8a420c5fb9286979b2f4c9558bcc9273111c93089389a7f1afc826848d08fe36fc07248af82a622bc28b4a4d82a6349428c89df14f5291e0a983151a7e00ec16389df05e638c2522ca4d148e4aac522504d82a6146469283db13be155a819c37d09cd407e18e89c49ff711549034ff188aa45ac7404f9b944a28745108a191f270df423990b69137226c59a4eb1969a2a7487e890a8a8f151c1ed85169a7f218c86a4d3b93f612ba60dc43d23920fd253ec71714d746642f74a0b82a640ca4ebd271144123969458a1c91bb498451248b3879a0e042738d3b0f1605043e29285062922a64da831d142d226e54888ff1666225623b88949113435418a80171111225628e91ad2371223e09c83b89113006c2478fa891030e0485b487b86f2408c80f83fb1af9100e228840084db199c01bc4712179005601b8ff10806286400a8153058e4354009826d21721a54362426d802a054c06c831121aa006c0098037080620b46df84f321721ac42f183b504d921c665f8f93077e3e6a136cb3d167e2ccc4728b3a806f00dc1368ff1143d09b600a8153058e435400990b90d2a1b1400a8153209a16ac1b882c721aa004c85c8695062200dc35985170a2a32341e5846f04da125c6108c23183623743c5407f80f6155a01dc517116222cc454808521fd00de00a815300763ac401b403b802a054c505801502a60c4416386f701b24354009803b209a42e42d586951e060c940a9890f00fe2e2c53e88599cae2d4203fd2e5105a1acc5508b51170e145c0788455080e381201dc01502a6413492585aa802b100c00a8b3d002a2d6c01d801500fe1afc5c1403b802a223c23992ed04d9005601d8403002a2cda01dc01500fe100c35f803b16811cfe1e59156807721c485c8b3f0d161fd422a86d50c7218242f18b3a802b01fc00a887b25da1afc5af826d08de11c49984015802a220403f86bf25da11cc1368b6a802b005401d807e84db34fc2d5403b8d7e45cc4e340398cba1cfa00ac07f21621afc1368013002a))) (q (ReplayFast.packedGroup 6 0xce419d898e933f1b0c00a46478a56191c350814118f9264e1188a768c8f198c29584770c8e1a824c7c01502a64354878801301120f6c29b88ac8e5f0d040a583108b3f11cc23b8bbe8823118422f808887071b0400a40bfa332422a00ac0bf002a0e0a076d107148900ee0a984850b3d005605f801513ae037c01d80ed017e00542088b3916ee1cbc5ab4411807603b405f8015167210445bb403b802a02fc93880bf002a288406f803a81db02fc076498ba2f6275242cc60f227921367ce91da908b45ec51d45098bde466428448358c161154871478f890227b23b1c67b0caa1c6e2c887628db736c418783110e16052c8ca44758b26267a05fc475017e4bc223ac475017e309235cd2cd0039167e522867f130d11d606f80bf16ce02fc23a8c24895f0c4486a831505c63ea223ac2c7095e11d405f859e895f11d425784fd0cb202fc41c8bc28c8714ac1e8459f85e24ca459b44fd8cb2054c1888315064a08c436d44af8f1e02fc06f8c2488eb02fc3218a6d01be11d219ac67b0ed102fe19a9261017d0cd605f86b913160cd427e85210cb236c418e8845235626dc344847d0fde1fb43fb87f10f92420c3d892af25f6157c1e583cd1382111425789b489fb148418e89b908ee0f448864335906a4a243c7859f01b611f405f86b9131620d46d886430cee487419a8a450606052c18e8107132e0c742c08643002a197c1e786890fde1f244f8867708fa160427d851b09fa13642f7871d21a6181c11888210b7e17a22cfc0bf0d72262c41a871b0b020c742cf931525111c6e05f86b9131620d42c0831d0b3e4c6c944459f937211dc1e7899684c7182c131450788e60f463f787ed0f32420c9568506857f08c43e48a76817f20d451280bf057e11f435c898b106a36c41e8869d0cb21484426859f18f61a844d1926c8b3f2134290847d140a41f43f787ed0fee1fc43e490830f624abc97d855f07960f345118445142e12be33d8769081d0f4605f82bf0d72262c41a83d1066a4a221e8ca2b08fa13ec6d88677148a0f4428d89fc87a319dc23e80db140a197c951837106f644e450b42bf931620d43c78c5510b2286205fc6b9131620d42cf83d10592160427d8a4f2512196450d898f08ee059418290b1234a0504402880721aa1f8c3c981cd017e12bc15f871b0285167e35c898b106a167a4c7c3250622050401c459f940e286c28e8757144d00fe01f859e91730a0c04f912e8db71a243f787ed0f92420c38e91150796146c28b46b9906a268435c867f0db611f452281532516263a19ac3351171263e23e867f148a054c50e48b9a31e11f433f92e1248222e40ed84bf094a3f9c98f46db8d72268441a88e51b62054c2428f5f0622435428c85450a820ce4009801b07de424c04446b98d72263c945898b02a60c44192831d0cb21b6c4dc498f906a263c4c949a39dd24b3498f4993932620d450e883502a60c441928a1b1cae28624c3c153130e3d7a4d0c9a10d3a190c36249a18f1e268c35c89a125151ae63c788350d7223924d1c78f106a264c50e89a19076054c25e898693271e3c41a898f8d7228724c5c643106a4a343218a288d73054c35c49878a8a38c235cc31108fe20ec52686b9148920d606f84750f1e20d4208872f16b621e632c883990f21a12208c65902a60c4419286890fde1fb43c39083092a104488a4835967a20e423a878f0b02196459a8521136e1a1494787ef0fee0f2c1e687b70f622c7c2ce88350abd20e623a878f00762cf40a982c7062a08c432c883913be0bc4718483982a6145c1e588389093264c1e789a88f1f11d401d878f25122d0c39b884916c1226e83e88798fde21663db918890934234551478f80764a2401d8b430e6e054c18a823108ea00ec71889df1a4a145c23783cb092a1e2c3c687c50fee1c744fb44758c8649cc3218b6b08ea1cde17882c688eb190c01d8737154211d43c7831102822e2c5af8ce91f991e3e23a832517162d7c83a852125621e1223ac153062238c419289df1ebe21645c544118a3611bc6924383802a2d8a01dc3830076005459c84751316005420889a120fa1fbc3c3878f20ea278a3c7c4bd1cbe276a23ac383002a00ec59c8475063a288223ac01508222a6432f84750d8f46ac5ab45dd8272136223ac4bd08b7326c5a44411867a19e42084383807603b600a864316e900ee22d8383007603b423a830f04620c440a084bd0cee2d9c5aa847310f111d619e84bd26522d5222dc0ed166d0e0e3c780ed807612f42ee80ed0706116c23a8677109219dc4e189bb0d8e11cc44d4849930e263c23988491302226e97292e1028208c443cc89b1dc5212683e87ef06220c3c0a08231113511d619e84750d8f270c4dd89970b0211cc1e74475930e42344c043778c0e0dda22dc31d0bba00ec25e80ed002a3e6a1c1c03b14d217721bbc51b0e0d03b653480ed097a45cc4dd41df8d161fdc387811481db29a4076845b22e612f45ad82630c0e1c1c28d8ffa81db03b419e8325097a0ddc0ef89a286ef45cc1bb403f8f7600fa1bbc2c1133a212432f907d19ce1fb4951875106ee0e0c8ac864b08ea0b5c36381cf1b5d03b6076845b897a45cc5ae41e5862a08c483440ed867a12f4076833d153a077e32f8d110d0903b6192917304c6183c306887d10f22a5432f868519ce1fbc3fa87ed03ca) (q (ReplayFast.packedGroup 6 0x2c48d0519980f201ec3185195810602143184d11800234428b6c001003920c64188d14a2b3387c0da840ea2af040c89cc4d51dbe134a892c10305d903f607e82eca2370004066801ca22b162c1c485a4a21f084417751078c9e0baa882c20303b943fe2e88654a1fb06841a550f18c9e323a875c0012411424e76790931df1439e03c8cc0a1af05dc06180e4a173130409c4cf3803a053c188407d82c601f400e49cf8cfe33ca40dc81b139d290652084e714b942de0c98e309b234cb46c850a38a6a38fa19ac47d06693d0e1cf8c009d5b139c4dd4d478cf6351a6a6c1931a760722464c8c91e8635341358eaca12b058c0bb50938d3e3bd2834c4350aad40a6814869f205927ae32889eaa03f176442284469ff705444e848bb908a22ea7e6c291052e17fa7cec1970211041e0cb80c7020d278e5f489e317f53e6e1f9858b24853e4e14d82589f230dac1f64f8985da0ba4798c19d021126962c489a494f729ec28c4edf887e0eca5dbc3df081d0b9e79882e685a72edc1694cbd997a3e241de8f909dbb3eac758cfd90d3e3f72727c48d02a2393c740ca310a31393e289851507de054485f4e418b3e4a745e54e29829a145216cc65905b244326f2cafb04662e126f0cf7f1d9e09747aa4db185da032606486549b5f139c5af4d3b80f201dc1a54d118b4e162c2c68ce981a60072655c0850765131626284b90ca926964d285fe88cb10d42324bb595f20cac550492d976a24b264dcfd11f82325e1df8cce98b72bec18b8a2a98ab49b45124be38926139c2388be297f319fc6a34bc38a3612aa5dbcb3106f22d0a571c67f22352a0e031841494ff333c37f8d6c94d306f42bd42d397162dfc5a18b6105a6445a496cbb70a562f0a491c923125a14ac49249319262299628e892a94c31a0432a4a5595d20cac5484a45820a378a51bcaed0a562baa51ac0c50ca926a632c89a893ff01ec04281c893f706542ab49f5837642524f8c13102ed27560618176934b1624301843d1349266e227899a93a3123428a49cf8cb62fe24d2c5a704ea178c850498b940a0cac5074851848e22ac4c588509347113c51b499b86f2408a4c5c2471163018c13c48798d6e1952428c2470b12180c2ff843d24860fb2424c60b21c503b60768e3a908b19ec2eb46db9bca316c1df8de089fb19ac23b83cd0a5613f44fd8504895f13541d084ce857f2a7448580f1169900fe2c0917a80770ef408b401398aa27c401d8013057e00fc1c188dd203e036c34587ef0f6e460c1b884a50ca211f436d83251161078e32c865f15c500fe01d8c5500260afc1c189ff13e223742c0868b007e1fbc0f187b723060dc4252846f08fa0f3c424899d133626942958ca6857f27c446e8c5513e200543608a2b057e289a009c03b002a136c62a89f1093e004c36084af11ba21142c0868b007e1fbc3f681e30f6e1f24841898b25f629548bd89ce908b325c3f787ed0f6e1f2484188dd0b02211497d8879134645ec4284879a2f628d2257c0150076004c2bb86c10ae6276c27484db18aa1a0c4f8830314ca052c257868b0fde1edc3e488dd0b0200fc0f18a45061e08c453b917b13a2182c4ea44af992e1fbc3e488dd144e1a0c1818a2b0c16291443c401393e223742c0801318aa1a0c01d8c9b007e078c000801509d2136c98d849f134618ac2f484af1fc6291c4fa4a558002268a009cc550076005427484db19364c6c009849f13e2325c3f6908314d2000453f8a6114aa2a0c4d1852b1cc629e2534cc55007627c43418c9b002a13a426d931b093e00044d1862b0bd212bc9368fe2895f005424f8a69095d326e01d8015070631ec5348013002a15cc53245f5846217d263ec1530a3131564f8899f24e5276e00a847f02a6435400d8c54802700540a9883b0622435418a90f113b614dc0098eec98f706e40b78e3093ff054c41d89db1c6127d64ff860913e9315641d8e290a3117d61e585f494db01e403b834c94d3127c251817322bd299686a8e3102ee006c03b808509460fd42078068948b0d3403c8295053e28ee9078224940f0d741da49fd8b0217ba4fbd20f045927c606f803a93c70f345ce44fd8a5613f24c9c7210d09263e0788dce84c70a541a640ed9d2e29da01dc03b04c603b401d815307060c441928d3f11ba22c6644928881db00ec076826391620e0c131487993260c3a15fc60b0692443419287ef057e0c3a131c263171221e45c0426384c62e1446bcd112219098e13189c91c8226ea131c2631f262d82459c47308e22d12458cb3d070626dc59f8263168513f623b90ea81db00ec0a9838306220c54163829b01da22c41788a6481db054c1888315053600544c7853b1a4a194427e868b0fde1e1c07644fd967a0e0c27e8b42915f182465546f38a6a3d7a0f2c6f308b900ee0f2899f007522063db8e8080772e0c1c18b410076235a323d0d71db107961c18647133e2d040f28b5f165e22cc5c141e59706054c18a88b11c6208c486a801b06220c945a0801503ca22bc28d853707de14642378b8b11021a9a0f2c311058e0b8c522846f17160794440c60b11022eba458c015010a14ec45888ac8c8f0e0c4cf864693b7052c4ef464797062e2c4ed8b5f170e182c5a886630c8d276e5a0801502a60c4418a82310536263c29d8d25115a11bc1e58ede9353198c3328ac09343) (ReplayFast.packedGroup 6 0x1c6a8bfca8122fe460aa10c60b14ed507e05491769e33109c78c50fb818a43eaa0ec53d0af610cc26b46b99dd21ae2a0dccaf0b555066061815ca82f028c033541582720ed28f0c60304f210f48f054138a7638a2a08c01b04a2095c14e862ca81f04d484b540d995e16a2a05c24704f13ffe22986389ea30e042ce4e2f8b220eb42ea43099f5a3d441848e2e9d6711447ff4d638c8a12526aac01901c1350e7598d631a8609746aa54098ca20baaa03c451139950166898d170d3e337a67cd3cf078233e29bbc58f0b1217a23ecc57f0fb1432e1e690cb26ed500e05990a8a6cb4d94738540188fa4e029ffc6090c71190e23b8642a7fb0fac2fe53fb86e20f2c8ed42d986560ae407882d8a7f319d433786c4a7ef06842ab53f5848e180a9f9c2e30d5a0d329f8d167070a4fbe00e8597049e4fb61f1860280eb01d442a80b1236610529f5c40f27d3105c96bc0a700c94b560c780c325a93d2606192d69d7723d4488832b11f13ace7598f4904ca3aea759c26b04c23aca6c0c09d1b014f9e3158633087a180a034c40b00d145060799141239d14ce2ae8532a7cb101c23353e38b1216aa9f0c35d0e31468605991a083f30b3c0fc53df8a2a0fd29eec6b50ca94f6e1888258a1ff17342e986548b97172c87f51a1852e46829eccfa904b14f5e2c785f90bad4f5620e835507a94f4e0bf82830ee94f4621b86bb0ace155a8eccfe70039002e00581f88a1b10ec28649e7880e279a8e3d1d9238e050a809c5c120254f3e9e78ced077e408a9e7c3bb077a342a9e6d1550632283a9e5ca9906562bc29e4c4c1096e19529e3c99713560cac4e453c591e60c7c4734bb5976a2e2a56ad07d15a9369654b832b15dd34862bf85ba9a3b3474132825d1a41347668e82611b494f0e33f84d2a4ab11dc5355155863a0c5c4d550c3966a2c7c9bb8b32905720ac47c48fba4aa331a0a2c1832186455439180f511f605129e0c15706214efe18a8199061d3df60108f7ca77b0efc1dd8cf0a777006c1c853b988fa4ada9dbc4530ac94ed604f934e94d70f345358504a0a314748284e679cce044c6e252a78ce64a9a9d9c38f09494ec62518390a70b19d42c79384a75f387c0da8414a75b0b4413d53ab88ee0f343e187cb0bdd338613c827b19c247c29d4c65d25454e9e4b4896d18ee25929d2c271052a0c540cc80889c37106420a83710796386a9d1d39d2743090c187539f88fe0e142528573176d4e7600e815906214e6e12386d1273309e49cbc0a500cd4e562c68dbaa7270e2c91d91db246610c49c9905d1b754e4e1c5923b00c620ec0a9817713e206548c25391854617fa9c7c43d1d3146f68de87d2a457102c033512b8c0e313a498c409014e10c42334923924624c449b5091813e44aa0fec28b059e48ac0fe4fcf8cfa0bba284c509079a42443248fce8a130f34284538d8b1e17fa9c5cf131ba60b3c7d65241854a49029c4c4bb088d14361b5850d07e937f651a801c8fbb14643ee8512997737f465d538784860c529c2c6210ba94e0e04b91cea7030e2c252537d97f20072456c3e31159277e0cd89de990312147c84a79805a4df2509c097190126364c68a13046629e29bfc9c9138231dc4e24c818136027c640537d805e00cc62e537b8d323c0a1b9c28306e54de623e867f02021352699c47d1a6543e686d847121f14dde23b9078a6eb182c2f85275a4ea0c529b3c44326cd4dce2048e1293a3030c4e853718c22198487151a5853a469271ac17b030205fc71a4e21809a012c710536f8cf611d4994801ca6db2dfc579832b15354dae21983b68c97192c25840478c62011c31953699eb21902276c02504d613b40fa472d8e5a1bc29b3c2a30c614d9666781131b9d4d8e65f81131b850e76019839d0ee94d8600b80e0a6bf02e407a535d8c4a092c2ff535b9f5209429acc199061a01b29abc4fb02b94d560598466874703041d1535380ee021423349e78862279a0cfc19f02194d46026804b1a5544ae142912aa69f074412e8704a69b00641c7534b809a09fc12e912ea693059c0128054a68f02a40a34f9d84e207722f0c5870bc2169a063c0c71f394d1605481c8877310e41b283b8920324040d5895ca6872db448881ab12d94d061af8a30a67f10bc211855e991b161c646461f885e187a99ec02f00620b6a99dc2d104494ce61f185188a7314e428a411f823e4cde060810aa66b06740865331854a1902996c101027d4ca62c883ad0bb5204e23888130929033e067801c86db194c28a851906da28c298fc6111d694c76228837b0fb318e43ec859ca63741dc25248b98842063445c53158b12323297cc3eb0a254bc60c6832d24f54bbe24484d4a4f7027c210912ea4831f149204e8d9d1a17ba85dd0bb24f54bb62a182aa8da719943699108a5bb093411f8014a5af05cc0ae52cd8b8e154a958c25504a2076c2fe52af8812019a956c5890bfd1dbe3c3876ea53b3c3c1678faaa51f163c62747418ca2054c3a08d24a51b07dc2dc4f3f9ba23cfc6685285879617f2938c5f907dd49b61de90268a0f14842834f599eb21a1a925c1131a35490e32782ec999332642d98cc88ff30adc3fc82daa48329dc914c23104e94826033827aa40f127c32a42af850a0aba8edc063082d07d604881f4917b030445e402b811a00aa386c0330e1946b686c80e2a34b)))) (q (q (ReplayFast.packedGroup 6 0x424632d9090a4931b441a550918c123d6a826c06304f540f694e8dcea00311149b44fdf8bfe00527b8d4c51bb9355ea5f824f0629343e23f907e80130024687926d2079320661d9010963317f4301829d26b5002600493bd19f92c16227845516092976272867120992946306844d0c71293e80890010bda3d5a4d6c29904e920865278a5114b90d3e21190908127024c6b5809f1aad024e04880931ee10c2618b89ac841b10e46408446806b085c1ae821b006a083493794cb0386281c76f83b31c3e466c0438085041e005c0ec94252492181423e921d069e0c441848fdf1f5a3f8c410869f1631532e937835d043600d48f4820528e949be1ae920f00f6431c1d985cd040a37f28f4d0dd07210836106920f04060d7410591e9140e122476f813524dd08361ae803500f60ecc1d8820d0b9a273aa64d02b20860eec82d492d925a2d0a697c049009e34baa63c52b12e531c663889ce95871974561537d86562bda4e7c9cf26f9531680484a91fe9530e23b8b34a9831954a5fc48d0916007281bc41f0846107481b4e5d9d4a3a3c2d98e5ca97b1624a45d48b288952ee25090b4a973160c3048a6a9ac71e1c6b154b78d0e1fbc3e48f5b04ba17c29a7c65b0c12445c3a9927f1eb61fd49a786d5013e18e2a5ad3f5087a313aa40d481142d252e1bd8402850f0c6c18b894a846f07541438236a9671b0427b54b18b2e09142ff5271848e09da60fcc1d183d2e9621e9270902f0624167881703f12e4e5c9837d17492ae6564839f157129be03b808508d52946537852b14a1272e87289cb1b0d1d4e88b875315095236a4690b29b6b00bc0188db49bfb00d46fe54af890a134aa56c5e91fb552ae0c981c6a953111c2ef54a788fe123407154a59c620d1aa51c04d04fe1be2624c0b308d50abe7ee8ec51fa23f041578f0e987730ec62454a1848e4ab2a4fc38124ae3d428ffc06323fd1dbe86d876f078552762bf917aa93709142cb9104a93309140ee5497a852177a986d30d2701481623b851d24095256122859703b945be2298640a2cb07d48b2916ea92711f426f937928ea0d7425250e9803a165c8c74a4587662912430c86121d152462c385aaa91f10f41f6548d9dbe31c2a45c625073152260258501084e14c28a8c67f22a2376a3e8cf1d0fa23d5a268c48509a1521e0d589689197121446581c70a8a1452a42c5892907179c2d344d189a2144a133c4850a8620b433b826709a5520618f8958906f05ec41b547f85620acc0444cbb99762d9a268c4851c7e099c268547d8386083c15092aca8f745f425f82671c7d4f2e9e58b769587197c32c8ac2a8f316045d35477935219ac57250cb8a3a113c865547581a20072a26c66128994f460d093d083f30a2c0fc4d218cb634829a4c08f26914abe05392ae9c9f005c72749eb8ca627aa009c59b00250f4e21283d2a7ab0fe49ea54738166014aa0fc035283d4bae18092ea9c5f19ec7175471826a483a9e6c25b27994d760598528a1a3047486853478b264d72091c123268d4de626f9378a65319ec994481b8d06206a9a8c175282d44c60249350832f065c89851d1814e47428e5c67f239520de2118836a79f197494049eb891627aa4c3c4bd130d206e32c881aa5a3162c968535f888e1d1c20a48a58bfa180c22088a4a49311f406d92488edb060c9af46e78eda1b9c021515d80ee483a0b4c133212d002e8ae918d001605a2157c1cf0ac646343a493cf055e3dca9f2c35f08160e3a9e7c3bf199e08847ed504788624f92776c1991dd9405e32882ec99f34f3c67c90169f7f411c7df54158c9e5052a37c0d50e3532ee48581ab12cd15861c08cba88db11b42b05085a5861eac3d687b70fe242148bd45058abe4bd42824d0d9a1a1a2a417c543105e491e9228c7ea0df0a9422286408ee71dcc8374fd38afe491c7e98f50a8db1a5c34a9066a8d7148c405546987163a72a33c0f103bd51968b58ee2a8c73d2c3f74e6f9d3e1a64737504d8bce4132a30c20d03b9517e15c9056a8a3514464a4f5d8cf24b9419e8f5c9eb73d6c343545d888618c2a2dc5871b7551662b98f0ea2530eec89450e186e2126a31ec6a321c218f2a2bcd55071d32ce65986eca8ab18443308758a8a7388c4f38c7ea8a33f4c2ce51298afe16da67cccf9207139de14f81c3061d30ee61d8c3f0c2e311261dc60b0c2230ea624cc43189218246234e679cce33123b3ce771baa044c66a41f787be0e1c20b4053886e11aa006c08d003e010c36e87010ece0124016818b0856014c2549129001a03e40fb83a8a89f19ec26a544d8b06185c2dc544b8a8a38a2a24c6210731511e2c7859304b1220630588812305511630185fd28870a7431947598eb218e28cbc6110fb1368e2518db69a3f01348cb4d1d9b46347468f54418b0e4adaa1fc0af039150f626a80c1095d50ee12781dca873128ca1bd0d901c917be7298dad0226326214fc29f041d0bce17982c6817f0f3405f85ee93630c5c4d8543585721f8aa19c543286312146c3542fa7da194c99c542d897e031a4f6c01b13d92e561be837b17294a4e2519292a857044c629536782fa06c235dc6bb26cd067e25f819ea42348444a249bd864226f26dbd1750721368e0288d1d1b4609ac6db4c8b803e00940138c8aa85304e41d85427802e038aa12c017003634241c8542381a6) (q (ReplayFast.packedGroup 6 0xc225ded2c1144514e66778b3e83c7078c34487ef0f0e2ef48d5849517ce11bc0a985392a29555610295b0a8bb555457852d384124654a2e92d28d932d2472f8b388b0b41d45f244798ea203c482b82db039e0a2c90987310d92161423c86ccab6f19d4a6055b58e36550aad9d0d3081d56c612181dcab5f53a483b4bf5979e1b5c5fa55ad8356159297ec60b25f930be3058c2eab57288c18f8964ab53030409f4a678ca2194c53354e9848653a2ad3c4370c6156960cc87fe97d741d472f8beaab470c44187814b25ba022268fc5ed1a3d055e0ab89df0a2d56860ab8518935b26b41144155861e0c4411f81550111567e4ef8e3097db2fb40788932a187430c59e4abd8cb62af2acec0d5195d41e623990789513030c86a4995aa9e25924a7c94f06362a224c0c99506320c5c4c04de59bca2722acdd44b090a3fec969552b8bb24914a955599a2aa004c4eb55978032121c257559581b243eca1e55938342067426b552b8a261944a955591950e0c644cb53cd802a45568aa93cd1305563e4b68321139156364db831915d12af632e865f1579078e36081e2ab170b4411455898d121fbc3a782c5153154f626f847d2a79561ea9a83ad287929a64e2831915ed298e28d844514d1280e2738a62932b280c18e8994aaa7554c4df55858e364adaac1c71b0bad56061c490eaaaff07042bd557d80f60ad2abdd2ad00b2189c1f65579946a038aabbc22f05be08a28bec54322f955d62449156aae71f249ba5571818a0392ab7c58b0b1a54b2ab6c1a10aa955ae4dd832112bd455e33f9156aad309ec92f5567893a19522d2c3870b4955962d683871a11558e26f9400aac3162ca46555f80f602140e3555da1e628d2aadca232ab30c5c57949c193820c64579555786362bcaaaac31b12c5554e18c8af0aaa3037c908554f86422702aa6c47d09b1552e407843b0fb9512e242944aa5634ac430047dd88fe1f72aa4d4cf05d9551e83b8654aa8b01dc03d855480ff01dc03f554388fe195214dc29b288d48469088321063626aaaa0c33906760222a9fc0c7062154eea9d953d894a0e14a3a553b890251d20cdc55703361462a9cc6530b224ecaa9bc4db2a6b0e3c194553392c60c844df5531862e2baa0b0c0c302c154be57b8317144d54b606b916caa57194c2eb5525aa4a258aa94c311018e0bbaa93d4d700295486a908af0aa4b0c7c510552396e238ec5bb5521862e2882a8fc0c105d936c66d88f88aa3b148c25552b7a1f64adaa8dc4870ec554663f690830fde1f24a108e979d2e38eaa8bc0c301c54fae1f093eaa76b4ed431c551582a615aca689513834238c2a88c4db0651543e29a94ae8da703c429586d2aa1b182c920550b83460222311c6230c4a0222a84c39507220d7c20a40078042001a8f3c62323ce10e41cc54a9a9520e62a83cfa904ad54160cd8310aa071d7c19955018bd23a8aa7fc47d0ec5099e2a1826680df01e403754fd80f20a84a7dd20f045153e603382729837195460d849d081d429e03c90a6a9ef19d431086bca9eb3f147ea83bb1f71070603d8085038153ce2a58088a9e3186c3024d6b9ad63ece7d983fb07f235927d9cfb107fe35a26b5cd6b1f920ff47d952bda57a282aa77c1a729db06b4897506fa0de48ea9b1cfe7071d39969b18e64a9d74af463f54e9840a47e2655ccab228d539e31786bca92f08ac39d82269aaf194ca4b40018002355a453c001114d31860008c6098e3000463854c180025302a5fc001297d273e00089cea9270004a4950e9800243a2a3fc00128fd51d60009474914b0004452546f800251ba776c0011dd94a4e0009292a8370004a0d54258002509287dc00121f51c6e000871a8ec700043b154238002508a35cc0010d7145860009160a3b300048ec53a580024e929d1c00127454e76000939c995f00046574d598002356298dc00126354dbe000936ea34b00048d240cf8002033a679c00119e527d600089f4866b000419a51b3800246ca208c00108214b6e00092da9a13000468451ef800247ba3b4c0010ed145de0009176a3e300048f848bf800222fa62fc00118bd11260008448a407000490140898002022283bc00120ed437e1fc90dea70b460c1b89384a9cb054c97254e38b2a4b12a70d2e5018e0baaa3dc61b189d4cd69df941884cf19dca3d826685c30b8499a406d80da145aa6fc231054a454a7a8c6491ea1490636a92410c754e1691d91db209a02cc90b502fa5223b8a810d385213e512271cd02f2042140471c53ef870a4fbaa6ec5fb06294fc600093f0a9b73f3405282b4a9b30bec16341fb83f60c3499c523d888648f20fdc3e327da18042c781faa5f3361c456865325f14d6600081531aae349297cc3e327da4d6428b4e018bc6380200ec001297e4be400e53ef80020e3c99c815927dd535e32a861b8002186aa6ac05d24e138fe71f810722f95036000940ca9a7090c03194d306c20dac20b54d38002031400e54d1800222ac6928243297d45061c284a4812f025c8a04ce9800233a28d0c00124e2091c30093bf234104f609e8684a99f030408440c981920422792c3bd1e4922be2c188aea99b3f0478785b31fb9532e1fc83ff1b155316238943481df03bc0c686d8a8a3148c7ec53bd98c60b3c66f4e89877a3a229adc37d253b15fca28526f89f60fb2936c6c109f1) (ReplayFast.packedGroup 6 0xc6c4a6482391ce0c6c47c472b8d0a1fdc38787ed0fde03c4a338117035600b4a2f89548647258418d8aee84df208c57541d3860a1cdc646825b02da0b0434587ef0fda1edc3c387990f9209bc0b280df28464c4436489c30646460c85585810e560dc401481e903a2074c38e86cd079611bc8ed8c7d0caa22cc8618675125904662b283c1023109be34587ef0f0e1cdc646816d04de1b244f68e5f12b62cdc54888ff0356519a4f6d16b1665270e59e8e5f169909be646816d01ae56bc38d86550cea27b41378b6312c62d2448389c316ed27b65b38967170a242c5a689c38a4611b2137c0d70e3656bc32a86570d064a8c1b88dee82db05b41378959a422116c4ac867d04160bc417482ed01a63cc24acd21126221a143f7878712b2554c2f185870b520dc406f89c306322ba486d8aea938726dc86d89b892b34c4434287ef2b2248442c080df12b20c645748f4b15d525664db89b9298a26aa22dc9c306322bd2137c8f102da09bc646895900264c4422d8b3892b332344ac426f81be09bca2d895982da0cd4a9987c711e24c4434295190d82563a137c8f102da09bc48e801326221a143f78787191a1b2248ed42712372a240714915936e0c844ad48f18cfa082c17882e905da0ceca67426f81be05b419a84fd122a54cc2f185870b52035c25184a10ed201ac3e393371b26383477b92db0cae04f4137860b11e124560b683352622204e1bd92a289fb256419089b4866b270c190896682db1b040b6429b95ce0c6c4ac41e395ea0c6c4b3416d82da078c39b8c8d09fa0cd4163904d043e0a6a2f9cb4319ce2a4219acac30d0a1fb484183350be626145fa45f38d0a1fbc3db916b0b0b00fc58f433595861a143f687510fde1e1c19a858522d628245f9458597b6247455844fd81be05b219acbad122a2e6c58182d9155105b639b8ac303c63234a2e84fd02da20e4412416d991a078ca2e816d20f61cdc27e8ac30d0a1fd492086070fde1f249518371058e551c19a821f04ea08c438e83cb081e117c2b984a50ca2355a27ec90b170a2bd45a682d9153905b639b8ac30d0a1fbc3db81e3191a05b483d8c8d28ba1cdc01f8b3119ce2a3a0b6cac30d0a1fbc3bd816d20f5078e36082c70e6e17cc64682c10d064ca40f1904d043e08444f641e3aa2a2b0c34387ef0f0e2eec0f184fd17d6204c2c244fd9722246c5e98bb9155e13f45e241e3aa2a2b0c34387ef0f0e2f1ca8c81e31cbe190c5e44bc795861a1c3f787870f6e2fac01f8b9897771fbc3c38c0517762fac409856117352eee5ed8bbb0c862f1a9cfc687273e53a45ca92a2a73f4e7c5c054e9aa322d0c8178b30a73f1a1c5b88b2b0ac2548a994c73715861a1c3f690830fde1e1c99480e313a2030ca748311064a38ec5bb8beb2a454ca65fa916b167d17ce64680d72b5e1c6caaa86552a5a295432b82c70d0e1fbc3e480df0e6e4ca446f8385273e483c252878f0ae6087c2078275079608c4a7485f30e3a2ddc3058b72a9d32e145a6864316b54ca634387ef0f6e4ca45c08b2d007e2dca994c6870fea1b543f7877b02da4ca459390f70c162dda994c6872a324a8c1bd8b3082db2dc44858b2b057e259c228837b080a05b40ef52a584120ac411249ed89ea3bdc79e81cf13d9237e03088de9d8713e4859453f8d8a274433d80e3256e006406180c11c62021429f8ec3216615cc9d8840ea41b15cc20c5001854a40024e8c0e30032030c4e895132745301661a8bf30c8630128a5d2b729d21d8a816d3bf25493e2e7fb8ce3077a3fb26d9c27b1b6609e26e1c8b1209a36ce158825898c737746d58dc31b66318c14181cf135a230a7b4d0231f1618dc8164cb38fba0fbc0428e3d2a9527b61fb825b02ca018c6c980251966016a420cfe707250a6e646825b058216bc341954705364ca41c888410d8213e479e8ef7205627b40e7802903d21c948a791ed0d62419a420cc8d2a8e0a6c99483910e6e1a0c12d82c10b5e0d1c42089ec9dd74434a8687f493db3cf48058ef72056073c145802903d226b630a92129083551c6469329072227b4a1384f91082096403c82b128e226b24f6d04d23b6508c1588eeb203d2106458942701c643ec061920d214615ccad985d885371cdc341825b058216bc27a8ef71e7a073c8a5902b005207a499b87251c1a453c42081f9242647b47b4900b04fa419c14d834704b21adc4f6514b8d0613d439b8c8d06e2452c33a8238a2972b0c08f914a8f1f136c2b9840f088e002219ac0d72a8e0cd433a871b29fe27b452a4335aa8e1a0c06b83350e3653fcadc84a50ca21e3aadcc49f09ee483480f8573081d551e14c950b842209d2906d199241e15cc3848008866b035c39b8c8d06e20e148b6820509460cd40858ac322970d1c7068f3d20160b3c9e592a31539295633a954686eb1abc358950a85ab19547f384a107190af604d90ab23061dac014920d06ea0b5c16a82bb057a00bc8a5447b94aa2d0a23cc47b005211e2aa3c71b2a8d56c606b94fea58b16449624b09890a1d8a48ecb091239517e15c9435276b11ec23c4ce78cbe1a143fa86d50fde1f2467385811912182c5e0937506564ed2584cb0917760caca2f5523967a54645a154c39fb6047c706464b81e2192c82b52c186822f9e19f80889423530c5994985a796548a184c309130a0c645084309863a))) (q (ReplayFast.packedGroup 6 0x286c51183cf144d1e3e4a8878f12ee010455e86850fea1efcaa781d3079e1f1a553d56f1b7525de3c7833500822af434287f50f7e25944ae83cf12d125664a687c692a31e3c19a494f96de00fc594478f8d061e3c1818041157a38dc6ff86850fea1efc480d5ab0fe7160c3a98609212208c42dc82a504e607cc99d478f8f1e096c0208abd0d0a1a0c16080d7021624743f981c509ee4c342318977197625541c4952d09420b1c10f8219044609d49048231048608f47d4807719664fcc480894f159625440d5890c929f1d4c4a749018fda1e443f787c912b22a144868b69035624044f6d0ed12bd25664ac8c6292ef3a6c738822319060f041df8e83140e3a2a3f9c91d0d821a044aa85a32a861fcc32a495581ae506a48ed115257254b23c7c041157a1a143fa87bf0f1e24744aa8977063e289248ec683008217a43c78303157a1a143fa87bf1c6e2474ad58b4f073e34840f99496923b1a143f787b723061fd436a87bf129a56aa3c7c0410d0617a455e86850fea1b543df87ef0f6e24744f6878f038a13dc7518cbb230600fc1b88aa711be2aa24f6cad3159e2b441e78aba8f1f1a0c2f48abd0d0a1fd436a87bf0fde1edc4f69183007e0dc455388df0f1e2aa690784a5106212041da4aa79556253455349ed95ae2b6c3608abf0afe4b6456f491d81ae042c02086830bd22af434287f50daa1efc3f787b7123a071427b8ea31c1a32ec4f68a89989a2d8a4f6d18312b225344c2cb69290e24324acc90912ca06ac5f6491d81ae042c02086830bd22af434287ef0f6e256448e8fdb1c1a26142c0918306e2129423784810fc60ed41668831042e3cf24c2c6830bd2035c08582bf1c19258e1da83670949256655e86850fea1efc5b8895596de2dcc1e78b48923b010434185e9157a1a143fa87bf0fde1edc48e9183007e0dc43c78b21165a0f3c594478f91be483c3c7494d8c1244a49ff491d81ae042c34185e9157a1a143f787b7169a2de415f839f0b6252746fb837116560edc21c936b081d23c69e6925e915f161cab048698676541242cc65d28ed11b6210846c8ff31284ab847f386c252ea3a7c0191c9d16962c585a48e57012c697470d893e4a4a36cd1e10bfd01d602f80748057007c0154145817205122fac0250e1914ce04d93d288f306046c0446d830214ca0fec18903f90f3e33388ae858b2cf47a58b4c83bf0c744cb4041991a077c014868b0fea1b541e785af08da4c440f3890716922a645b98a510081045e1e68b56808303c4443868b0fee1c3c3f687512b120b0ca3390570ff2045c0bf828b039e01043f941e7a6221fbc3e487b70fda16048c190ab007e1dac0f382c506e20b0c0f087e3151e23f45908869276911b6510868b0fde1f243db8581230600fc1b882c503c2285a162c01322a9078645885f523b5077e6468029144a1a2c3f687510d060c0c2d7931117020afc5b8890b153a224415b82db056e1b6414581f30d161fdc38787f50daa1fbc3a782c503be045c0f0817f007a01043f98225089a4cc21e7c02901d200a492f80290d0616bc6468e370d161fbc3db83cf2a4a460c236837109ee1cacad784a488db1a2c3fa8c8d08d90f3e34587ef0f6e1fb418f931112ba20f441f8963129a239c9d4858121560adc23c83ce88db289ca9286c12a1a37020f1ccd304560ef487f8fc480535364014416d9072191494f402982da00a490880df2b1a1cdcac8865f0d0a1fbc8b58c8d2aa500a60b680292b62078c009867b2846034c3458655256e1fbc2378787092a2ce42f194252819078e0b680292b6224720b6c46d0e6e32340b68b63191a2a6483e87f70f621fd436a865f16e22214443825b16e6115452887570c7219042b2818110b105b60f1816d08da3b8c3db916b167a00fc9c28b1e83c7037c0b6c16d1046078c646945d08da1cdc19188f920fa197c3f787f50fee1f243d8876b0be741ec2d4c6d504b611545288757248219042b281810c1e026c0d5883d225d11b6014816d2b621cdc646846d15322dcc32f907d0fda420c360898488db1cdc23687ef0d0a443432f853f8d822a8a236d16b167a2cfc36085f282db00a429f816d2b62323433d868b0fde1fdc3c3870f0b522d8c4b1890716721254237846d0ca916a6014853f02da1a2c3f787f70e1e1ec43db95b122d623c2236c68308da06ac2d448f1966e2cf44ad88ff230604660d581188b53146c08a80eb1d8514fea1180d3229505b639b8c8d0d0600a4ad8942702da14fc54c8b391d2a2c9a29fc68b0fde1e1c3418029191a1cdcad8942702da1b049cf86450cb2197c24a8ab682db1b0429f402980522564014816d11e200542d4931103a61a143f78f4b122916a60b68029002a23c40e989bd1386255407895330bc6161ca6184a30b51270e473832111d526f64a68321132d2556014816d002a0cd447893110d0a1fbc3db918306e224b40e987ed0f221a0c87694670356257c27b8e22925b26f44b041d393720c844ae40298e6e074c9888c8d02da16bc34287ef0f0e24b4364816d0b5e323439b81d3125a4c4434287ef0f921edc3f689551386460c855876b0b023d2c0148ae9152223fc437945e93874c4434287ef22d62cf24aac73726221a144f687ee925b037c395d3110d0a1fbc3e487b728ba078c8c190ab0ed61604014826f0646208c39588f9950e) (q (ReplayFast.packedGroup 6 0x27043a990911bca097c98f89aa8fe71b0400a865f14d256344e085830c123e3c3a9863b0796097c97689ab137611cca1a45b781be197c34287ed21061fd436a87bf0fde1f243c3868304b634442d485f303ce16dc06980df04f609d4118941b06e2380c273815f16ba1c165428b5883cf197c5a18b3f10de21cc59d8bc11912209c19781e724f64ffa2f9c6c50b53344406f86770d8213e42d485b7843e0b1a2d4c0d301be4134a0d9323071a0d74aca4235966e2cfc59d81e388aa4ffa08bc03b0cbe045c0f1823485972dfc9b68c88846b1a0c18186850fea1b543df8d3f22aa4a24182860b1782322431c82a5064a027c0ea8bbd0bc63f8c8cc92c913ed07562c187530b72075438242338c563f720f1c6c111e2045e34183030cbe1a143f690830fea1efc3f787c90f0e00ec0208c8d12ee0a9408b81e304660b2c5138b7b17120c5c11a929513a62bda165c7f317822dfa11ad1ab16b908ce32f81e3046612f46779075092a0dc4987864903c1045e3418303008200ec64689770566096c2cd82db0712483c08b862b0d8a136c7628fdb199e43ac7ee82150042073462a83171e1e07b414687252326453c11a92131e9e1824121952e822f19dc08b4233aa5e1fccaad41e3967e1fcc59d411788fa4bfa01dc03b022e00ec0f189bf16e656640148b6f0ea6097c848411984661d4a08bc1e32a6500ee08c865f0082078c48386850fde1fd43f687f70f0e1efc841870f0b5200a45b785830936045c5bb8617289a3e1c2db82cf0075045e08c865f03c61a143f78787008216a408b849b20ea2d5c01484910d060de459388df0d82232c54484f92a01045e0148b6f0cbe1a143f690830fea1efc08b8b770c2e51347c3832527960b2c2b592352035045e0148b6f16e63e3c55583cb164e4bb408b45a98cbe1a143f787c90f0e1244a92907519de54845ab849506e23d7c2428c7d0c9207848ba8a3085532dec5c492fb20f5078e44d81198232078c014865f16722cec34287ef0fea1edc3df86d52306253459f411983c6046401480df2a66197c34287ef0f6e1fd43df86d5230625644ca41198cbe1a143fa86d50f7e00a4160804102322dbc2d484db0d822ddc3158b730c220aa477c45a98cbe1a1406f87f70f622d8c544856508aa2dca08cc0410d0a1fbc3db918306e2544406f87c90ed61fdc3d887f502320c8c2f988228233010401486850fde1edc8c183712a22037c182811912124d3c48641198d0a1fbc3db91830fea1b543df811916d225345b241198d0a1fbc3db91830f921dac3fb87b10e1e1fd42d4811912d1078e0f1959924bd078e0f1865f0d0a1fbc3e487b7167228642c09183063e0dc44ad81e10b09253e01f9480910b19ec23e84db2b0d078e020894f278a11f412d865f0d0a1fbc3db8683060654948c183712a222adc33d88852902237c070920f002e030495292b703c616fc36284d9157f1534a794ab78fde1edc8c183710d060c0c55b8d550bd24564a7a8fc51577425c1de8cd2956f096c4429480929f197c34287ef0f6e2adc4a78907007e23f255bc65f0d0a1fbc3e4904d054a23ac5b98bc126d22ddc22a86c116c5253e020894f04b6197c3428885142e0c5c57380d528de452a442c7f70f621fd436a87ef0f6e00fc443888516e6294487b84510c16183c3208b770d822d8ca7793b6929f253c32f86850fde1edc3418303295a2adc26d8aab270a2dba55bd4ad16e6136c9c2494f8cbe1a143f787b7129e197c34287f50f7e1a0c1818ab70fe62cb255bc65f0d0a1fd43df87ef0f6e1a0c18187f3293a2dca162d30329a107cea318b3c808307cc34587ef00820b12557c21f20992aa60e78f3c91d71604951881f86e20782149c293041d16ee3049240859b017404441f3a622010434287ef0f0e07cc5488e5f152507ce020868326221a143f784f50f6e07cc01483031fb6178c1668aaf166646245a442cd91fe462448341f380821a0c98886850fde13d43fa86d50f7e1edc1668b33169646242c181f305822d3c9ff8609055216dc7628ef7077e088c64941f3a6221a0c1818a1b063a07cc4dc42cd80824c4434287ed0f221fd43df88eb11fe2424238858320360e7c2dd82cd103d23ae02093110d0a1fb43f787f70e1e1e443fa87bf0f0e03c439a8471103e00ec24b473596760f3c59f470584be1c12154c58303ce1d4c304909127fe0744a5b809f05521cd40f5478f91e60c74475445b802a116a325ca1b09630c7c4ae41e78b061864946404183ce010455e86850fea1efc258864b15260f3c54f464b83ce2a72258c1e700822a6a16dc5ab2536162c87541e783ce1e3c0208abd0962037c5de84b30d0a1fd43df82da896726e418e8a1a85b70f3c69f41e78d06010455e86850f1e12c406f83030fda1e443fa87bf12a20adc0f3901b08de07cc1e7839f08ee24345ae80f10966146c2898e291ff6111c0848dc883e72aa45a741e780822af434287f50f7e1e3c258868301be254415b83030fda1d4436a890916962dec07882db03e6079c5b7955927262ca42288641054a4cec13d44b1957a1a143f687910ea21a0c48582bf169a2de41cf864b096212cc237864908ee146c9408b5b0d3e144c7148ffb170a111c08494b31be52ac627b8aafa66e263a555c75329be4242554c6850fea1efc3f9497784ea09ec0e1933a92a3) (ReplayFast.packedGroup 6 0x1b543f78787096210140e994810eae116c6254757a9020aa4227803b0d06137c3ab8c8d2b563e6c23193ff20960f345ae475789be20bc36244b1807603642584735963e139c59144b18cbe1a143fb87b10fde1dec20281d3007616142584649862e2b9a2c2c7ef0f0e00ec066849b06e2506a2b2c4bd0d8912c606d8b371432036c18b8ae9163e033465785ab2586113c1b8838d0a3610042438d250b6d101629284050cbe1a143f787870f6e161441c8b2708b70de424d44058076036c32f8734857b01e49ed41d38a4a19240e98c8d0cbe1a1c3fa87bf12a212c418f8969079e25920e9c1d31692116c6618b3883a7116c2b286490cbe1a1c3f782bd080a3d2c0e944058cbe16048478b3f136e52dc3048404857b197c34387f508b60af436088390c1f2cfca868b428b5322cc508445b88b615962b286490cbe1a1c3f795250b021e1c32f85a88acb0af401d864924be197c34387ef0fea13a4a92858125460dc471184a50d8211bc2408dc1286a51d4a86870515ed0af615e8525a9b200ea22dc0dd00750af6324803b02220af432f86850fea1efc22d8c8d12a1116e32f86850fda1d4415b933d0d0a1fdc3d887f50daa0c7c62b895d107e116c4b442bd8c921f8c32f86850fee1ec43f687510fea1b543df87ef0f921edc4a48a1f1436213c4258a21144e0c6c22a8757079e29449b486390aca4bf4292809b0c1e1beca8182bc8fc7197c34287ed0ea20adc99e86850fee1ec43fa86d524be0c7c62b831d2a4a257441f8969248211543ab8a510c1e4da42b2852522791cd634287ef0f6e253ca9245a98b520adc18f87e3189611c44ae470584861b2699a83148b0b161459c464980761924364865f0d0e1fd436a87ef0f0e036472f8cef14362d3c1b88379063a2c840ea89b88d93036c32f86870fea1efc5998c8d0e69192601d80db0c92197c34387ef0f921e1c3db80d90d92397c2c0918307022c8440f84b28c9300ec32f86870fde1edc06d87c91672161447580132b1917ce06c803a8b53286472f8a1a8a0b1474282453988fe3a04407451f81b600ea22dca5108aa1d5c31c86410aca14943079148880b00a459d42a9a4b6258211ac60b21ed079eace8dba808348ec8d98a82807700ec0208a9c83ab41bc82640418076075402089bc83ab00ec0ea802915362a7c88b86090ea61fd411886d5227e09d20eac03b0082046667f8a04808300ec02081d5005208d40f386c113261fbc3f687870f92420c15481188597266483a899c8233265c54f8a9b02322a1a0f3c1d5046a00a401d825b0d82264c3fa87ed0daa420c42b885b153e079c55142a981be25345484235807608d4154803b03aa00a402086830be62a7c54d865b0ea60b2c11888b085972a4454c8561151d0aa606f81d4846b0054ac841d5807607540efc1df1409075612d803b140a23d442b885b153e1a2c3fa87ed0daa420c0ea853f03cf182c5e08c89104e22e431c41d5953e1a2c3fb87b10fea1b543f787c90f0e216c42b825b152e079c548849b092a07541b8864903c22a3a0f3c68b0fee1ec43fa86d50fde1edc54b8a9f10b6215c12d831703aa2a1c5479393270a2a6201dc03b03ce0cd401d865f0d0a1fbc0f38967063e28940148b810f0e0104341823505522cf48d58b5b093612141b885ab0c9e162c1bc8b2b01c64564061943d214613e2154c029170211f448e8aa712aa2cac2d1921d027a382c5c2423596f2259c34287f70f621fbc3db8b7124620dc411a8b3d23562d6c18d848515ea274407190f3243908d6a888b67197632d20f3c03b17022244446865f0d0a1fb484187f50daa1fbc3c38041094e079c46e802901be2de459e845b0ab61b045c28e0b18ee398c7039019065a0cbc04f842120ea14c20f3c03b1702197c020868303ce00a411a8b710b5234445c28e0b027a2cac55782c6846b00a45bc86850fde1edc918837101be2cf42b08b2b209a400491d41e780762e0432f86850fea1b543418303144a079c5b88c8d12ee0a949b4863b08aa382c5b386c11709079e01d865f0082079c59e91ab0ac22d6c595944b055a51fc82641e78076242c32f86850fde1edc020847d03ce544406a837124622de433d876883cf46d415b8b6704b62e04448888d0cbe1a143fb87b10fea1b5434186c5097a1d5c22a8b5b01de19042b2851f0c71075645084531ffe4edc0c08641267e0a14a764117aaba038a01dc03b0cbe1a143fa86d50f7e101401481170cbe48443e38995060a4ffc8488609013e075201dc2cb00761014020865f0d0a1fb484187f50daa1efc3f787c90f0e00a408b82350a72096c01487f3058e087c13a82312836030c85186c103ce0aa483a87048fe7096c01483710d82126c0f342358d0a1fd436a87ef0f0e1a0c11a45398b4e16b41b88cef0a7232bc59d882501864a5c3a94235846a13e487085ab0ca6193c457943d01824b42165c03b080a0104014811708fa255448e83890b4654b4163921d043e09d411882430cbe1a143f787c920f62a1416545b7963e0f3459a4405822e497c08b803b0d06323432f86850fea1efc18189011bfd097e2288404822f197c34287f50daa1fbc01d8041022e00a406f85b70fe6232c32f86850fda420c3f787c90f0e097c44d894d8de641d45ac92fb16c1097e5a189b7167e2cec5e0825f0ea5232e00a889b94d2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x331e09084ce998746ec3d084d6922f245c6c74cb9881a29bc84a49d393a60e4265bc4bb248d12be86984af003242ea426c84d00320fca659c4a3235932ae2d390dd1809328e80183c11fd5327e2df93c881c719ec07190fb2af203042df84d8993b131c2bd4c678a02341a49acc67126a0ef41e08ff298cf3fa466b83bf1fc92ade55b8c6698f3163c95b4c6f8cf6163c9e485da98db118c1ca8b9098c7387c72c8d9898bb477ca224c5587820efc7c24c4d8b1e4ee2602c6530c9e162c4578cab28792fd6042914697e7103c70f800897db3a1467881131bd52f4e1b090130c592f2606f8394978f349ca158d36978b00545ddc24f061d25de069942912ee2ee6043825503b92eb61be8d5e97370f84316841700be188a5c8d02b20b60f0468a4b1b81e234723f4c28d0fd12b3e8f6921305023e8214ec5930bb2077414e95a6956f38241e08dea94031204a96493599b20eec66e4917877e360a489c917126a114448949dd888e2b3a4a7c4471ec6366236dcab71931004636d894f002124be4ee8a00925324a4497852b128500460088c5c922f113c22a8916962f19441b74b0393a20e4256fce091bd60ffc6944adba7c646cc02c4ad787ce0222569c467086e4584a784ad188ce4d4c3f284370bb12b3e7b186049597281c42f499ba0da2ebc5ee899b18452ade78483bf1e192aae9f385fe85c30b84a9f4aa5853a094254eca6921424f9c2ca90be94d3186c2ff4a639d4634540898e0c94a3324c77783bf1dc128fe00d83b092bf257c3994a11811a025469849bf937e32924accca51e5a0efc79b495192a225624fbd02b1a2a20c41e0936b20b5274e1ae807093a3006407149bf9e4e0ef479649ab92ee176a4cecc3b0c56419a4ccc4331891264e2c1860923e925f633e954892f717144bbc139217e50a24afc5c5027125666518c9d0776327a4a8c95107820efc79049519e4a3caa1aaccb7077632e21a9c35506a631cc6818f191a250d5667a8cfb18da0d5478c494f87820ef46f8494d9a0e32c42f68d1a920310fc37e42359b3a43bc11a48cb9faa334c1e08fb8917324a44a188591167182c3ac481f9f7e207c9268ccc9137419c7cf863720b522362548fc690bf334c7ea83bf1f89215e2918fc28c1f183c7da483d86fa495c8c44839889e2eba417c97d06362c6a40fd22d0776331a2f9c5f312f508ce61d82328c1f333c1de8fc08be70c6c58b4585a4ae48c229fc4510a4914e62bf949e8a63321c63c8c828a4b0de428fc39f0edd12c6657918e866b4a0c34341d38f6e1f248c1885f13f905b623f853906be1462093d04d1162046614893d88077049c54e8525024e077c093811903a605b428f803b09c6044419a80cd195e018c0b2825b0b560e1c8b692b9209a087c1108a7e866b05b428f86c1191a049c28f803b03a6138c39086870fde1f242589313151e0f3454a41d3866a049c298416d80765364093851f066a05b454c811903be074c32c853e82db2a64345816d0fde4acc55245659b760344657451f8a4a147a298ca930dae2a4228fc1270232049c34587ef0f0e0cd43418a0515220c5c72f9075150e2a4c2b28a94866b049c01d851f01ba04620f9c4ef1e1d049e0f98127066a17cc0f9812711b907ce292812703e638da22dc15306d907ce093865f00762e040f980db167a116c06c8a250d0e1fbc3fa91b50f0e1b544c38b5b08e63b040ea445b824e116c0f9803b09c61b045c28b810cbe14c434387f50fda1b548418c8d16f2381c5318e628a63049c01d80db167a2cac5b883810cbe1a1c3f787b71ea237ea22dc127170200ec0f980db167a2d9c32f86850fea1b540888165111a22443fb87b1080a2cac7a9847316b61a0c40f440588a63ffc9db88a10c824cfc1428181229107ce0938b4d024e197c01d868501b607ca093c03b29b2049a0e9c68708b61fba0b5c37103a9049e093925f024e074c01d840511e2049e0e9816b0076183cab18585105e1b0432f86870fda420c3fa86d50fde1f243c384e31bfe312c6e0860b150238ec7ad8c6f0c72146c197832d013e111421085310fe6139c1b883bb081e434c67c8fc1024e135a298c55b094e13ec298883d063e212a417c65f18961a0c34387ef0f0e233c41790750fe520be24286c50cee150c97689e924a20f7c8b6481fa89612144c386c50cee20bc03c93d91161161632f868702d6183c0e9803b103e1614307482f80c60ab44c38ce0903f558c59f8aab0fc7323459d460f83a600ec307865f2a4a4a8c1b887e30e7f137c194460f83a600ec06d881f09c61b0432f86870fea183c41c8b730e7e2dda307c60f1671207e01d81d302d6197c34387ef0f92207c417898711d645cc5ab482f8cbe1a1c3f787c911d6548240fc6870fde1edc06d938516711fce50e831f12bd1f8e41c8c4a88b71f2447544058d82138c32f92891a7e1cfc343416b80765364202415f858e428c0af8535248a05ac26b440588b6101432f94810d0a1fd436a8dff046a1b046e0445b80760364202845b03a6197c01d868709c61b043f787870f9212c43ab873f16622d0c51f8b608eaf2cfc5968a3f16b91cfe3f690830fea1b543058a8114c618e2258c15f0a6a12142589245207512c6379815f2a5e1cfcaad445b880a1b0401d80db01ba197ca408dc11bfe3d6411a44058076536432f86850fea) (q (ReplayFast.packedGroup 6 0x13d407183471bca327c2b9893481c713d4a1383a7193e0f1c20480c32b3e038a204c67b0812194c26c89df0a6a0572204c67b0caa4854242919502b90f1e27a8353a84e31e2139c2cf1379057e78d8f7f1d9e0a040e792131e5235dc20493e5194501be1638219043e3d5417d82fd02be0f1c1a3845d110a0d4c01d8bb500de006c8ee8d1d0e660ec421f957e80df0f1c1a382c705fa0bec7aa8219043e057c22e835300762ed42f980d7110a16bc160897b1a3a12848d990130e62496412b827300de096212bc2570bd90d4ea9c88f706a511761a380d7134e00ec5da95b10e361bc4085801b140248cc39987dd1a3a0dc4206845d0af209ec6454a019402128432a85c51b05280671195b31a39269e2c786f111ef07741229210878f0b1c17e82fb1eaa087c10c815f01ae1c6c1e388f723ba50ec6ab48f781ae1c6ca7f85af05822804a96931b12f6404c1af85fd0e624d4c0ae856d28a51ce66f7873918021e0e0788ae48e73438c3058b828e633d4c4ac8a5110e201aca0b8067039e2b3c12d8a6d0e6246346c187270e92230c8938c8287a72f1c728826b1cc90f1e16382fd05f63d5410f821902be0f1c06b871b29fe16bc16086f1039a55540ee943b0492355c2508769202617141b883f7074e156c1e98f2f080e10442bc95a11916117649f89411276250c47b892922fd0f4e4ac8f5314a221c48d1919d27ca2b3c509815d0e621ce427d87770f06117481c83d32095117681b845d0c6e345c1df9044923724fc4a0860b12851bc650091412a590f1e06b871b007650ec1a9ca012a5a4c6c80982cb86be17f215dc28b1a81057e581815f068e37941e38d1c82bf2c0ca1385af05820c141d382bb06a62e9c16586f126a617d4718941902be3c9479381fd1bcd1bc65818cf9078f16fc2e2957885970e9c4e886d105964d4c92c85f51c6250641e38d1d0c8f3c9c3238de7059e269a1a9c2bb074e2c0c4e885af07ee1bc42228cbf1242246c12d85790ada09ec95780e32a2e1ccc7288e65137e073c14092130e621ddc39388c306a633b2490c93f128224ec4a18921110135067288bc71cca073c7949212997f2c0c37883a70da215b42bc8d7d1a82135c65f4d7da4a2007265fc9d1216a404c65f4d418b8632fe1cc89311386322e7288bc71cca09ac4e3492192760df449046f199f216fc7ab42bb80761b4415d891e8beb29b45eb8466878f1714a87873285cb4ef416783bd1be50b2e2c78cf90b86171432a820d0bf90aee01d86d10b1e2c0c7ab84450af24b5c1fb803b0da20e9c58191672a2e38c40bc82bb191635040108c5285770aec1cb89bf05960b941de8d7d0bea3b62165cc93197e17d462942bb8d161fb43a887f50ee21fbc3c383c7138639445e38e6503ea09ac37686f105961ca4367865f118607a472d82bb224e0b5a7abccf9081e4adc223499d807626727aac2c705fa1b12530ca4f14c1355e06b94ff263608142528e230ca2057404291951aad2ec61a38ca308f64f2c948837d1e423da45d8499b93362e9c8114e959d2a271a7a9ca5110e225640e78acf0e621c9c48b8025246d245e48b8c5292df0e044b74f5188f64f2c1be8f4ba6da2ed49e592310e423d8279bc107228e0e84407861b010a3172798cfcd0569347668e8fea9df318ac01d83471df13cb61a38de51c123e2ca07900a9e57041c0cf880e917322e449f4a6194c21f42792c4f51fd53c86547832b15cd3c6690b84169df32ed46404eefa5960ad40598418911f04e485f888e8997132c9e4857a9d8314d400e4b1b9542243c4e38b1b16a134c6a4b8d31241d3a5618c8af89d070d1c603cebb20150eb61d68c068917054c24583eb0a312f5e04391fc962f0c44ad1817302de02d20f8cb3d17ae182c59f41eb8b222c5c2ea400383d6000c0f84e099fee38248024e178bca385a740cd79200a0ffc7f64aa5803600641b18aa5008251cc8264e7580f201ec3194a9396a62a4c1958aea97af2f7c5eb8bda98a30f1c62886849cdb11448134e4f87d60dba677cbb508f61c846774e2f99ca3fbc1e090069c5b2f743058be09c174e6413a4c818bd232026f2d3cb176a519423d4ba79bca2e9c5e844d18a6a1342149c22f052608aa552c603154a17f25d3c37906fa2e9a6f2c37b06fa2e5a497c92f2b1e2d7c19094c6923f54cc27e902f1229206640c849b123d2c760d58b6a94c33d5c7c082611af105860b081a301ae298430d8de494c354b42ca8b1d14c138261dd8fec9be3545c7184def95c203c45fe45ed9ffa3d542f6900c9bd74f2c5da8825053740bc14d4de582c2427c0d188a49b1f0df458f4d83a006337c1df8ff49b0317a48054ad3a6a6119c043825115a5357e2f28e2e9a6301e41074d2f810e55f2651cca319bd34a690782d1015609ea692c38527d534860418077056905760ae8e30874f041c1d383109a3b337c1de8ff49a0f0fac3ee4b1d8c461762477c251155523a6474832111dd062e0c58e2c92ff25fc18d8b1c99f716543024cf58f6e39b2617c609185d29ee53d8514980f43ec9b7867b18f24b4c71748b9917225025e7cbcf20ea301a606cc0d20ea2f52678ccd31cea044c6e94ce7827213524e9c9d31721337627c94ac971f0dec1be8b8e99b3136ca88835d2a69171e11785c704492fd676f83b317ea134a663ccc709b133360048cb300e1) (ReplayFast.packedGroup 6 0x26a43ac8b86835f26fc24583a7088a163c2d7868b0fde1e1c124901306de18b41f393730bea4d4c2338559011606bc5f58b42835f347414594052052424c6a082e5035d092634587f50daa1fbc3c389bf0916163c2d7846f0ca2177c303819906920c941458311029605cc5cd8d410c7220620ccc68b0fea1b543f787870c722f7c4308bce82c30b1c17e806f01be163c17d827300de0b1c06f8f5505fa0bec10c8161033213d467c85c3088e0e620ccc3470b1e19ec32a846f033224d45da8209a796218423d41998b1e19ec32a85c3193e0ebc26385ff0af64adc1258c5e82c3034c2c7943b256e25ec27a8cf880df01bc12482e123a2082413c819901ae0934250816104ae1d8c3a3425785320a746d9416183320b8425084a3058e082406b824923a2093422282fd05f6058403783a72b621da438d87470cae555453c86f10bea4d4c188830f02ba08fca7595a70a361334901873111721ce46ef420985c20924037816103320934ad88747058e0bf44f384a30c0a0814104870b2b4e0f1c1a38bb504ae17ca1e3c7fd061d0b86124824d1eaa0664037951105c2456a1add47f04510b86328865309021ccc53384370ba909260cc806f04920b8406b84a3094201c41ae838f2b621c6ca9690ff26be3e7411442e1833209247aa82c705f6544499b80d7049a058403782fd1722002424f844706b60d1c5da87dd0e1243fcac182290cae0b841d5ca4f0be50b860048447046209c420b82e086b706647aa951100de002422382491722127c16382fb266e035c126816105fa1c2487f871b2b0608a4aaa8657056254b481683ab046209c4a3f84170aee568455b82e10812252c1928b5f062205041ad8b830c16492c752435b927e246c494850912310b8655b8409110a1e0c4f180f115410926126819900de0b8406b84a3094201c41ae82492b621c6ca9690ff17720ec2124c35d0ed254b487f871b218e0774124957d04510b860cc8f552a2201bc16382fd02c2002422382e1068e2ed45c8849f21fe08a4965840f078d0b860cc824d1eaa355c24f80d72a2201bc00484470e1243fc1148d21081e05742b4952a849b06640378f55058e0d6c2e691d1049a09e413d85730482091410880b30de22b42126c35b0b9a0664037824d0b1e035c2508c4d0b7e174432a424d858e0bec0cc8c4d05c20bf40b0835b0b9a474403780d709461ff4188830f049a093c378935311d20574a7584cd2406322a3feca6d0bea357437887d1840a08a22e6c35b033201bc62684a3094216fc038435b9eaa0664037951106b51726102943a878f3a0427e435384f608449eb419983320d1c16382fd1bca01bc7aa83530ae6402a1a9c3c704b60b1c17e82fb00de05840cc8353068e3794581829b0cf63e2c2d78b9104e612dc2e685c9045238bc15893d9105e25fc30587d0878f06649084353868e37941a9829a83330b1c17e82fb00de3d544e88b0303320d342b983a7284e15b485992b6869b13d4399883083330b1c17d94271606274417e816100de2e44004827309ea0ebc25b870921fe163c1148b9109ea0e9c0cc8311018645b20cccb91001212ec5368295117e0d340cc82b51f2e4e942098ba720622fb448d429b89ea402a0b0c03b0b1e0b1c17e806f1eaa0bec14d80d7189a042c1e384a3094219542df807123a21ff41a385d104f209ec2b68579048a0844059801d0de205822e8c5d10c0b209411445d18b1e081445a85d1236618123fec3c700de0b1c14d84a30076313425085bf00e24744a0587fd042220969ae85d88ffb00ec1e3806f0536128406b858f0caa08a410285d1236617f2398cd931d463e7c8218ef720ce05fc141842d0ff916fe223845d8e120e621e3c03b053631340378f5506b70d6c2b98831094a10cc328942886b731342c78b910012127c22387090bf90a6e01d858f058e0bec4e8806f16060bf47aa829b106209cc21990c72af10a6e2b98273972200249e484f4846b31bc27a40e3904a0a6ca2e406f80de0b1c10c8f5505fa0bec07184db09464cdc11a834704e600ec5da835b126a111447b8409129626a44598b8286b716fc2e2920684e7163c90385c5068e136c99b84a30ae625440088935059e23e211ac2c705f63d5403782fd043e086407184db266e127c25180d720261c6c90386570b8a0f1c01d873104e65554a96836f079611741928311061e0d6c118892f088a08d449d89a70d3e2e2a4d3cde918ca0ef46fa493b9bda37e41de8c68846b00ec204894b12761ce45c1869f046a51e4746494b9bde250249dc93f046a2462497c95100220b3c2048add15c208d4556445d80764cdc22e85f5061e08c444288f79bae31641de8dd888bb00ec99b8011126a2214536823129f109ce26d9337094601ac2b98951002215a4139803b266e24d422e880f1d722c6a22ec03b08b91cc62d782c7043e086403782fd05f63d5407184db0946127c80980d70e36481c32b85c5078e0c1499b873104ea15cc118840f079600ec4a8801103fa221620487831bde321456e80f117f51e0e49f891b179a24ea398c4db093e128c2b98305266e254400881fd126a29b4032915e878f0b1c06b82fd0da250eca96862d06de0f2c1f5815d13be4d4c1e3845d8f8e54cc27e892f06f61144812440998021e0c4a143c78d161fbc3bd87c72a66252c27e40e39606))) (q (ReplayFast.packedGroup 6 0x3d44704815d07650586069861b01be54240bb81650bd2054ca1d8ce90c5a0574a648e0909ea43ec32a865702c235fc76d83731f1905865d3816103330dec6c741618d8e2ce20aec4cb076d019601582c705fa00142f480df01a601941c89425072a0d8c1f0862d0c06511473a81c3086e08a4020852880cb00ac06980df058e0bf400285e91eaa0bec30d82730ae60194418402b858e0bf400285e905f600ac01d862b1df230ec0ae8d1b05a2087410b8d951f463bec7a083a7039e3ca4708920f03f229b4640415d800a0b1c17e802b05f600ec61d862b0bd20574818899d02bf128c581415d807630ec31583bd07822674824906126d601be85c81b480d7387c8cd85fc80cb387c219944480b7338c7f683c1200900ae16382fd000a17a47aa82fb00560b448628169241e01dc03d8a6d00b60dc458184a101ae128c30d857b0caa1a0429a815d1e96402a02dc5e900b6532403280d72a22186c340920680cb37c4796405b9c3e0ecc1db841319b22742015c2c705fa00142f48f5505f6016c10881c3005609d4032806b25ae39d45f993e50c0100ae0e185e904ee350c0158b0301ae128c037807102be47742fa8e77278e36020afc4070c36180a037ce1f23361802015c1c3005601bc66685f5061e4f1c7c5406f838601bca88941513b901be4e894270766021c107405b858e0bf400285e905f608a402d92cb04e20ac49cb902d155616542cb952d16064564796405b858e0bf400285e904523d5417d806f04f2091402d8b0301ae128c378952d0c3646cc1ae85fd288a10dc666405b84f20914a05825b0bd200ac02d85770ae600240af80d72a221a04447415f8bd2002476a834713a213d46f58e590766130c7688e7d1c5e3a0478e8d79200a403c20d8db5013a0604146837e80df17a40378b0301ae128c0af91dd071e0d74666816101662b4a0afcd250c364ebc79880b300e101be015805b00de15cc666406f80de01ec1d990b9076d01be70f8529056a021c1488cfb0765016e4188b9108664d52015d20d082e387c41840059eaa0b1c17d82fd0056088c10e8217000a016c01d82d102d2037c907919928461764422901f1e4613d4209889b175e21ec5ee405b85a243140b480df01a6483c0bb82350af6016c5e49425238a105202dd119299246bc1cc870906ce27ac263848e800b0b1c17e82fb1eaa00ac111821d042e0014168920f00f201dc03d8a6d233209ec2ec803b0b5e016c5da8e3d04aa01bc2238a6080df00ec5da8845214641741d5405b9c620c3ca8b82532b6228fa002c2d104f60b4401e8169241e01dc5369211228e163c2d78305287638c495b95172832030c4d5952d1a1e4fc432b83eb000a128c8058f3d03fa3832002d52d0b1e0dbc1cb800516ea13f41bd8adf1cda252a002c00518a2532c27e402b82be096c0158f5500de059416382fb0582037c0698391072a006c2c883f7209a018c02092b7043e0844158857902ee15cc208933702963a0c7288bc7004a016c3768729155207a20afc15f005601bc16382fb05fa037c0698391284a0eb427a8209007606641a38bb5201506660cc8209858e0bec17e806f01be034c0af802b284a0e441d684f506c23c8c1ca862d13a6172c302415f805601bc16382fb05fa087c06f80d307220e541b0835f2a362f4c80984f5007608241a39411176a17b46f089f8805700ac03780df1eaa0b1c17d82fd02be00ec1248257068e2ed4a118f8b053609cc21992b7040a0774468884484af092403782c71eaa00ac0af80df05f60bf4a8a94232aaa33a495b84f504e620c421990d30272476c2e9935306b5092603782c71eaa00ac0af803b04b6037c2d782fd0582087c10c904d04920d1c5da8ba719ae3b2c78b8f791186073c14089ac84930b1c7aa806f0056057c10f904d043200ec17e80d301be16bc17d83a718f65454a119555256e13d44bd8cf9088a17d49a983111e9234744df82bb1241057e06f82fb05fa163c0af82730ae620c41248ce902720d94126c5cf0bf909262c782052931057e2c780d301be0bec17e821f04f6413413a805d048a31e427a897b19f224c49a986230bf900ae037815f0076037c16382fb05fa034c0158199068e2ed47c5829b201612dc3b1419980de0b1c17e820882c302cc6ae8e55056900ae03782c702be00ec17e80df1eaa156c17d821f043205841048347176a508c2b981651a3a3b3c7bf8f1b19be17148608977099200ac6ee8d77000e05d473d416181a600ec1048347176a508c49a85c30b8a25dc0cc8139075e2c2464f817507ea104c0b04209807606be0098b748333171409c819909ea0ec421f857a8333430464f8c9c82c30d1c0b08bb5194505865d88ee282bf0b1c17e806f01be0bec0b0815f033213d41a6883106ce0d9422e41998b1e19ec32a848703320814674419984524d74422415f82c201bc06982c705fa037c7aa82fb043e08640d7834702be13d44af8d1d176a2a4c23d84710411057e1a3858f0cf62c2432a846f02be48543038199176a15cc68e4199888a163c10490890331057e2c7867b0caa0d1c2d785c3193e10cc26485ff256e092c62f83991f224dcc0af8ebb07a64f1a0d7c44501a6163c1d38c7b287633a495b897b09ea06bc5c582490c5a2e9c2fa8e130c8e3c92124c60704920c94188814b02e62e6c5d386468493) (q (ReplayFast.packedGroup 6 0x1ae47c882304de519c19181ab13d900ae34185e88053003439b803b000a4f8c545858900562a9ca6c82c7043e09ec826840b005255e2015c2c7001a1cdc01d858915164f8c002821f04f609d416a824506b6380c014c6a91b310036015800d262a00a2006c7370056001401d93e3151616241ac8387001a0b1c10c943b22da030c51a80698d5a0c42006c02b00764f8c1ac8387154e2a2c2c4806b06e200142cd86830582484416380d90d82087c10c822309f233a4069868b027a07343fa87f704961b54387800d094e4874237919f06ca017c797817502e601a46cc86070c4e1ac4357808909ae05e4075887114a2284c08a8ca51a1631cc6898cdf1a06320c018828b0aba522208ac02103de1ca439387490dbe4e0c08a829b0fce39fc59b4365a86601ac1b288330d5e10546618cb8801b00ac01d93e306b20e1c67480d315160b1c10c813d049603640029337001a017c0ba817300d236643138374801b00ac06c803b27c60d641c3933719d207340698a8b058e086409e80050d062a9c360868b09f2088c10f83f70b1201ac1b8859b06ca181c31388330d621abc35484150caa11143b0846f233e0d9c1b78eab1dea36ac6498ee11ca200321b7c7f50daa13b431f8b3e86cf34dc6b08c531a92349c1cd8d7686cb0fdc2fe8407122e21c42768a5086b300ac01d858915164f8c0028359058e536410f8219044650ec1ad90d9235a323c8d986c11b32118c31383618d6e2c5a1adc3892a590d66015803b27c6001490880df264643641ac40fb9fce03ea1accadb236609443148d98869f34ec174434da97e393a197c61b27fa45b2196c0ad04490cae777822e86374ffc97a8f8e85cb110ca2241d3888a074a015c02b058d0b5e23e80d70c364872015c2f105ae00ac01d42d7aaa20b5a170c2f10d82001216bc2f1007600acaa994652b190aee069861b0cea188403281391f9608642ea402b800a1b04163802b000a034c30d81fd01be036434587ef0fda1e1c3c882bb05ae33a4a7185a9092a2a4447f8b37166a43b459942d7a876093c1088219062a05cc6a142bb932e26ec84689b683fb1d040a980010ca900ae16380050f8e26f432f86870fee1ec417d89c3125a0aec06b82d703562514170826903fa00ac52a42e181ae186c9b48f5b08a6181c27e862d0bfe093ca9642d7996a1f1a15dd5330d0e1fdc3d88915123e343488f91ab06e211bc4e5956a853b36945b6429b9b064dec49a428d85fa001a0edc6c903b603be86a80ef283109264878b1d12d505a622c835907823a22077c08304a64efa002c2c705fa03bc01d8b87058e0bf40778169051a0d1c00282c705fa03bc01d8bb5049230ec3158ed30536037c2cd82c105c2096c68880d30006087c10c82230e4a41347c18f1f19ca453c140880d283619941c6875906ba0efc7fc429b851a0b1c17e80ef00760582146c2c7000a03bc01d82fd17062e2c1248b7d051a0bf406f8b4101a632bc55086650b560dc414d8e3b25f60c943e5856b0f1236ba14dc805100e1e1c3dc84e7079e2d7c4c38b50851b03bc01d82c705fa25ac19080ef00760b1c17e8b8304922df42c18b8b0c16227444c8aa1138e0a7415d8805046255ca124cc8d000903be16382fd049203bc5c3413d8b12077456d40ef84922e241638005262a1c845458249027a0d1c9f1858900d6087c1b882fb0d0e1fb43a890830fea1dc45bd8a9f15ee224c48688971d6a0cac88482b901de0b5c2d983c3069e3dea124c2c705fa09245c582c705fa04f41248005262a4f8c17d8371176a16244878b7d15422be43088c770572201440388090f0e1d5436a905721ee2d445978aa71682139c5af8273855a0f8ca224249800a4c5439086870fde1e1c09e824915f64f8c1b8829b01be126c5a14249858e0bf400293150e422a2c34387ed21061fbc3c3813d043e4f8c1b882fb0492037c06982732646413414689c118ee11ec83a849708de372c18c8aec851b4f1c9bf427386e246cc6cc860719de0d22124c58900d6092406b8389071612842518f370caa1a0436284d709a214f462e424986e233bc63b9557274d04f616382fd027a2e1c09e80050b1209249f19315058e0bec39086870fde1e1c13991b322da0e241c3836113a231f43ab427386e2035c24d8b3e827b00149f185890492095c98a82c705fa0bec09e8b8b058e0bf417d8005262a4f8c12b8589049204f45be89c70c220b9413980df051a2d7c5a0838726662cbc759878a85cb0c844b5413d827a0b948b68389070e274424582d285cb034cac7413d8e421a1c3f7878706e20b941a483250622030c8b68389070e2744245813d0e690b9630386111b3246cc069899485c300ec74a42bba05a0ac413a429da5f631dc73187c9065e0cb43eb93ff24f618ea14dc31b12d90a360698ce90c360922139c1532b3e4d6212bc2470da20ac48164249a876093c11ac20120590826760868083fb1a1c3f7953319ea26520f4c5932aa905a601d8b8a82c32be418d896a82bb02cc798406599d200ae2c785c8800f25ac19089c6800b001416382fd00ca3be4015803b187618ac0b285e91eaa156c17d8c7b074e3bec7528e11000e346c168821d241e36547d18a6d06e63202032cf5500560b1c17e800505f6019410e821705a217a406f80d3218a05a4907950900f629b473a861b02c2) (ReplayFast.packedGroup 6 0x323406f81f8800736fc00140d9997a31541aa406988aa147a001c737000500a62088414800700141ac8003005219dc03480d90e5e03ac46f8063209a22c4163940b01a60ac4a3f824329a60d9455f85dd217d03ae0348029000a0d641c186c129c6034c6748bc5049e1ac45344069800a00a433b806906b2000c19194d911be0e9c075811701d619dc23e917d243a1c143648599047e04e455f954c81d750cc06ec2470d9100a6034800506b2000c00680dd05ae0364397810d035e413445882c701be1b0416280d3043e51fc118824309e645b41ec80410052476c84d83710536383407582be835f0d6416b8069001a03740d742d780d2001436094d9001a0b5a06ec35901ba001436080d901be001400680d30c3607f41ad40dd80d200141ac80dd06465364a8b8da681bb1b0400680dd05ad01a600283590006536455386c1058e13e403486771956301410f8219243a55e487d904d28760e0a034c359058e000c00286c100d20d846888aaf00290d861ac94d9000600143608aa7001a509c4e8835b2a2e4e74a5386b30a290d6e4878aa116a22dac5a0905116bd01a61ac82c700062a9ca6c800527c62a2c2c48387043250ec674951700d255e21acc36706c20d6400181610cee0d6c09e8dc3209a049c00d82c7043e1214688839123fd0d861b083678e6e00121b0c35902c2000c1fb82c1027a096c06c8063209a0b1c360821d043e08442798f3d1dee34546c988c3004a0234396805686b7058400186c1027a00ae01588b086b3037c0b0434da392105a16bc1c504920b5a17ecfc51f722aeca7a42d78bd213dc751429b929630fc5fe839f1bed0a362ca801483f30e5423184f91335000e00182c683df2efc1cf8bd483b723bc0438c5c8383080c10388ee823f0d348b640e3872a13bc231899a80b355ec1af805880070bc417e82fb000a047c33b81db03820e9c00180df0d82038c67490fb09f2339a071c243062a05cc13c400385e2070417d83a70536001408f86770006150c24294af03f2136490e8cb70272509c2cc400385e20bec14d8005023e19dc00180e306b2045a071c2fd001a0b8417d800303b6070417887051cee038c364823f05360e9c002811f0cee54b409c954d0a9618bc5be82491cb9070614d82f1000a047c33b82fb0382150c0f792ed04cf4914acd41ef8382047c1788267000907061b082fd001a0bc40018d1101be0702014c029186d076e0f7811f05e2076c4c3828c83b707bc08f82f1000a0bec14d838301df076c990942701dd0a6e00682f105fa0014001811f05ae2a2c14d41c196ea2a845be8b2f16822be45af83810afe19a415c84732179047e00682f105fa0bec001811f05c207021acd1ad0b59070627b81c1129638320fcc0030b4e247487885ac8383118c27b906d20b5038e36481c125aa0c4445f941f0451000e178800501c60bf406f80d3000619dc0fc85e8805300a461941f9991e506a075c711230618243de878d1819000e17e80030bd100a65e88c09185a41d47a38a8480070bc408f80e301a60bf417d802901be096c1118219000a0034160859b28361b0427a8a07191e118c4ac8a510d5a073c00140e385fa17a407180eb05e2001417d82fd235a16ac9368c0481d7035c178800508fa4874657835881c700a4111821f05f60bf407584f504f6496407140eb81ae0bc408f802904b6088c10c821f000a0bec17e800d058217a42cd827b12aa1b04657925919660d6c50382d5039a1ab452889590007360c001861503f100a601482f1000a0bf4006828d0d8203aa1b2d1470dee03041d08083010a539a075c0151d29038e4e891ad076a33e2014c21f05e2001417e80e304ea09ec122824106ca01749a8817301be034c674861b29c6047c07580290bd107e65c381f920da38121b2c0e3043e1b441b0c2fd02c300340b040e3851a037c071802906b30bf42f440e385fa07bc14682f1000a087c111821901a6186ca1d8ce90bd2034c30d93e306be1b040718d9908c60d82191c00d000d0a36006828c85372dd45be8b2f0a722d020f7c2fd027b003474a406b8bfe18042ca83ec8053323c9f1400d858e003439b803b000a00a431094b10b1e19d4035862d146a45b2035c00d0e6e00ec00280290c424e34035813d2041068e108827a827b1884a58858f2b6d01aea24858f0cea188410c94a91f96427c106854329ee3ae428a4029858e01ac014800d0e6e00ec00286c100c622c4a05802b848a33a431683e1154a476a014c02b0e6e00ec00286c105f600a409e867705ae068c10e81ee849745b487d80c109a507be34184f904722e444cc88308347003439b81a300d504f639b80050d820bec0158683005204f427981ef043a2c0c4fb41ef801a1cdc03582fb0056068e46f8275038653ea09ec2fb001a1cdc01d800500d61b0434180d70c3604f4108949909ee1bc209ec00d0e6e0bec13d82750386562a035c2c700d6003439b803b000a04f406994e30c3633a490e82452a1647e209ec6830e6e001403586c105f6037c2798029027a087410f8c6c827b003439b82fb00d609ec13a805d038600aca7d41158a9238a2015c0290055038e1f386270bf901ae006873700764e6c035802901c501ae0068737000a00ec36082fb1c160914a968d0705ae2af434487ed0f2201aa075c6a90d561ab42fe81a315ad)))) (q (q (ReplayFast.packedGroup 6 0x1cd21b6c6870fde1e1c13d82a51eb6126c0f8436782a60db418a85ab048652fc05242d380060e0c8aa42bb8576000433f82c505ce000c8aa82d30b5616b4329858d0b1645b408191570ad234d41d98087010a0d9c1a58275042a0bba169d32321b203940de810109c650742a98c7085770b9c37980010cfe1a0c647829b85a616ac2c5858d0afa1a2c3f787c90f0e0b9c162916d19e6053c1928315069208c40f8829b20ea0de415d8b9e87070b1400192890d161fb484187ef0f92237497d8bbc85af1a2c3f7878707050b1636093e305ce0b5c1d382c52b010e9e00082e705ae0dcc0ed43a18a6e0fa463f4373a7c616241b9958085af000c9f182d7286d0e0e24992a085af1b0417393e30b1200040de82d701b6000c1b8868b0fde1e1c3fa86d50ef616241c1952f072e09461288317142d0e5e87b84030c0e4a121c1c68b0fde1e1c4289289254234fc5de84e721b63d942da8b4485af19fc08084e32a1e0b5a0fec4df03f90dfe0018dc086eb080ca4c4373840650ea1b7c33d273a3d721adc0991ef90bee0018c4a85cf000400182fb1c6e233cad5868b0fde1fb43e4908305ce4b8411887531bfd0b9e71b8dc1119e4becad542bf8532096400b82e6846f11f41c48201a2ae12c20fec47d1a664de476f83890949029628c93410a2901b63058fe280b311f46aa915701c1000601d806d00020164001868327c616241c4823703fa2604052816121d507f69f183890b125604127820103fa55ea11bc6c100da00049f18389046e0b148754237800601b41ba8001800200ea104c2310ea5000602c806d00064f8c1b88001041208dc42882bf0d160d6c18b836e857f2acc16e8ac4846f016400181de8413000415f41db80064552000c58927c601640018001041254bc0ed86c102c2323486c87210d0e1fd436a91b31b32181c87b8a8e83b7082400093e30b12323411b932303b5082602c806d000621440ef40018b124f8c34180010d820b1464690d90411000603686c127c64c8c86c8c8d000216244778087236652f202cc05900750d9e12c93232535016602c806d27c616241b3837302c256021b9c05900da0d9c3418373014b11fc9f186c5022a0dfc05292ac86ff0914ac04367a7c60dc4036805910a20dcc32f800307061a1c1b2c7ef0f0e0d6c18b836f06cd0afe34193e306fe1b1202cc03b00da000c9f18365072e016415f838922aa0e6e12790ea857f4f8c1cb865f06e61a1c3f7878706e2000c6128d3f057e1cd21cbc3650b1201b400181fd22a90e0e1b293e306ff4c8c86c801c86cb0dcc8e9435b8fde1e1c520835b057e0d92104c20905a90dce01d837300da1b04001885106fe3234a97831715f62b9ca038af286ff000c5138c8d141e28ac98f8a2286e700ec360806d00060dcc1bad15527c60e2487582018b1250ec646820086e70dcc9f183710cbe1a143f7878700060dd418e8ead24c90dd650e84e725410dce036800322aa00060a986c106220004a0994a486df1fbc3c3836f057e2c042738afc86df2c442738b0686cf2c4c2738b0a86cb280c52442bf8fea1b543f7877b057d0d6e51684e7145d08062c481c328fa0804555406d8076323419182e10b120d6c1b283e3247e4fd4a228443010a01b21b2c03b0b124f8c1b282e086b700ec2c493e306460b841ad836585e20d8612386d886b748fc9f68245297e4f746c34359a37a36121aaca93073e4db2197c07b00cd0c8e01d82fb85c24e6c178c003119d094657e90db15fd08de9f1932321b208dc314825115b50ba60e78f290ac50afe3e68fff07960afa170c00324bd0b5ea0e8c5c858b09144d242bf8c0e366215dcf6526ea302a14dc68b0fde1e1c3e4849b03e217c41a48bda84cf2c8c9058b20846f4ab46cc8251010e477a0fcc05d207d06be8e491da82c3091436c415986f243e209ec13d0ca902960698275014a09e209ec1dd20ed045e03b8550821b1d0c8bc8236819f331c09c80ce81f7387c72c860081df163ca5440e387ba022206bcb2f17060f345af40d38c52189c044401d803a1abc19740658cee4bb42a18266800b19ac002402b8c120f34746400d9a2a1bfc6c9400787c64ce428b86530d5e48fa002c79521d9000e39b80050d7e0014a6c802b0006001c96280d3001a01940f48ce880cb000c015800529b2001c96280d3001a01941c140d3800a5364003882d000a5364003802b090a48742a18003020e056436094ff1d850036001802b000a536400392c5074e00340f4952d0d82034c761854d28324a62069c1e9258a19d46ac400d80561b2400192c529b219d4077858f049e3562003c003000a19d40158007284600340fe94c103d20e0a006c003000a19d400394230caa034c06f800d01f6123c8e480d7191a476c36080e281af035c1c1802a81af00ac00182bb058d001e0028007000619d406b86c1064600ac0868c8d001a509c4e880e311be545c9ce854717cd04361a093c081af000c06b95b4800f000c0028675001a001c4e890b50caa163c2c38b75170620f45a04007801a000c015800501ae29540f48006805736fc01540eba4f219f407582e8805700ac16340eb833a25f2015c003001a0bc4002867502c203ac64682e116ea037c5a0813d209a22c40158127043e08441188b8308de194c2eb85810c0e3b5c2f840eb85c2058400182fb001a) (q (ReplayFast.packedGroup 6 0x369c19c85f304020acca6a4605862e28a22fac7db1f0d17ce0a7861a8bdb1144a2a45dd800613cc07245d5820a0654a048de28193032487981088ba747241f9417182e209da2e8c6730ca636c208fc0d50c36047a1e9c47f1b0e4ce403f80c721520bac1e991108b9f0f848ed45cd820643a22e5c4771d0d17261bd877329390a6e23f829a8b8f0b6c87544f3818213ca143c287142a0c7c4ab45bf8b7e264418c8a148b7f0c744d843cf879e078a2dac44726be105a2d7c59529190f3e3d283ce8b432ecc1c08be08a1314245ca85a106fa0dec5c78b99171a16a622a852326e1142600185088a5339d429445a18b360dec5c94591a0da20e46114563867a200a0aad54102a915467a18c428a9b13ac974454b88fe29ea2a4c4eb254d151e6c383e305c9142661292891a7e2ef422a919689e7082c93c44e98cf20cf4a70448f9b42289222ed151069643f40428a44879341dca6b429984ea0a6411241a988260e141f0840e801b00ec20184f309d2003416d90eb02f30914458400d880613cc0318003091e00ec0068161037215e48b1850882c3018c86b400d89d2100c279806304b6123c2ad803b02ca04440de81770186186c0b0844508be1184360940b0ada1a2c22e87f502c61dc40bc81a902662abc00641a99ada39c40d486ff004e0f220b0d23b150601041f1816089d3100c27980630006123c2cd854709d215cc29e4547880613cc247803b0b36018c2b9854a8a13317ca3f824122a513ce2a484f305b600ec3418403091e14242a381db0d8243ac9a3824f2059152e20a841907c20e422a4c03b0d06123c284859b0a8e163c00183030ae614f416894db1b46171c40f454780060c0c2cd94ad0a8e136c00183030bd215cc29e82d115962fca2a3c0030606166c2f485730a7a0b445f98f2310bd14f66d184188a6b10542fe860300be229a28fc14f0629142620180db09e7000c27942e585ca17f2247c003091d13f61f0916c891f13f4201848f00761a0c2cd85090d8a147ca24862107c252c4875451f8b361a0c20184fd091e0c0c2f488b10386525a284c06306063374362944907ba0f8486b83910ec248ea247c4f30076100c34587f50daa30948aa8d3f08aa18e4303862d073643ac00b8a68800f001c24744fd8d0613f4362448f892e194c24744fd8806036c01d84030d06166c27984fd0c4252c4316911a89fb17a40068135295a0874826400d80c6096c08883f702ca003409b84ec89e71a2c3f7916b254113b666983591ae1001e0a9800689a30dc468641d38c1638ec45981d31009038e2c780e2899b021c1ee92b109970f7421b840e80a739d4029418b820e134a0c3c1870316365a0c3c183030e3742264c0ad2231126631685ff049e45b2071c62301c5125e1f18c7c81c717fc2fe92dd01c5123e1f1923f115a054c0ab923c88bb0f8c91f84590c46511222cc3e3029a145a209cbbb19e5100e001840288173fdc2d98f1c880700ec154840324be233c204c2472816018418793bf2582034c1ee8600880700ec4678dc124be37fc1f4834907d70c9440143e9a4be181c308928f2b550f9e2bf93ce87b3091c81643d388fe4fbc87243c788aa56b21e2c607251d07ee1f193f51006194c0fd43ad848e4a3c312902c87571e8c30f432386f61682154c003003a5494154800329010aa600182a90646192a1bbc52b24a90c8e467925f06f64ea49cd8e3685530eac154925f119e0c8c9cd8e37075a0cf4970823106ed0f0e105859886ef0dec84283770e210eb671b8dc10cb2204a1d5c8cf24be4e6c3608e371b82196495183710702544462543a7870212621c1c6790c42082c07743758b1e3b9a1b9c57f25b10db6a2b84a486cf165ca1d42cf803255d2005c2cf00150d962c9946085cf129c42c42db8902450216bd54318350b4e06a870c858b000c5134297852e53f20fdc1fb25f10afe331946a80170a2c005429ba9ca2932133d183246230f2128c58114d508061238c4f277e188c55540a58c2243da00ecc8d000300041738201003a0b6c1c4867921d6163416a401d85ce094400e8201014a000434182670b564a6c329858b053636cca0d82bf019a13e215fc46322ae0ed406682d119f10a6e2d5858b25360cf467942678402000433c8c8e84a30074052823d800623c200ec001040219e42c48251003a19541ba9076803b4f8c86c932305ce0804052801d27c608f41b8800306ca1a2a128c2e70402076c11ec00127c60dc42c48679000621441b9865508de0b5a100d1d3014b1b0400082e7058a094400182d305360b6c10080a518b6000ca97881b0d0e1fb484187f50daa000c90f860b21ee099a052c001058a094417380db05a60a6c16d83890e9e11fca0980a5195e45b41019317047a336c15f83c5057705cc13d4201871211f426d820085370b6c1c490eb04bf1634121910484a30a6c17382d305760b14001836704be09442d5929b282a36cc168881b0d0e1fd436a87ef0f0e1a0c27a875718b633e42228639139a182c5bc425f85ce0e0c128c2e700060b1415d82d305360d9c1b893231b66014440d86870fde1e1c3ab877b04be09421b3c74f28361d3c99191b3297e14640b98db285370b4c1b682c505ce0d9c341829a870716ac2c6858b22350db617382c50576206c34387ef0f0e0b4c1b383710eae1dec1b6805104be) (ReplayFast.packedGroup 6 0x2cc7808285015a32640538d45003e01240588e5301161d1c78786cb09863c442f7842f030245a20e4cc991e1a1b6c1e085531e0d06fe2c080631c36111430f415180c6459c0a8923f2962193c8ec41bb8c563f8a0dbc247115505460a8848d2671065e0038014829b175c2ed844111a104fe3988908822b000c77840299162045430980c3037641340f39565005232bc2d58387044245b4121813e8053413414881150c26030cab281e7032e06ec031816504b6054c0a693d9090a14441108029043e000c2f3816109de044453f4197822a184c32888b1209a0a440cb814d036e0f6ca3f41b79506480c28941979162045430980c30c9e16ac1c3916d04864134ab2822103ce06ec09fc163032e01dc0428f950006087c54187bd02c215cc09f4115822a16240dd8a35036e269435485fe836f04540dd81b7019a27fc3ed85f9022a06dc0dd80cd13fe1f6c06a904d27c62a2ca428c8d043e08542a984070f420aba0ddc1bb02f245b20ddc3870b9d06de08a80630d8215e44d291630482317a08ac115026206ec03181bf082a48ec1c380cd116206dc82691f1087210f40fb8d08837f04540e481bf0bce0af20dfc11509fe04b40df44ff825e04520dfc115037a07240dd811100c6059412d84ff037e413410a861515c61b6453f44ff822a0af60668d08837f00ec08a81b70222018c1fb825b1162413414887e5042a32345be91a5037e33541ac8d72837f33241ac81be83930e1c42941bf9ace16cc6a24115822a15e40318415022a072421c843d037e483c826857700e207de10f8215055d07260df81b909fe15c4a688ce0822b27fc3ed85a50d7e1f1c1fa81f7035e13e43ee92b91a1252fc0a88ffb022a1acca1f81c9057a454a3eec063209a0ac410f8215191a18bc9d782ae8f8f018c00d8019070e010442a86148b4b1b144ff87db0bce16943e347db950602c43de47c78fb627fc3e383f48fb7179c68447c79ff60654a1f904c8f7b11ac541437590a20dd23d1c61b0a8d1e6e33285211091173623e85cd27851e56331860b25e51e46203904723ba4d348e247839fc222346ea4773976a00349e542a18c560a840e18aaa8e27148c38947698946039224ec49d07211d8e30c83d48133025404c8d9e8eb313ec2a746278c4e4afa3abc4e50a110dd62c481fb048e313c9fa830f271e369c9df83ad20fe0dd21b0c58910a2091c9f1836127da4e6a3aac47d09ba19c43a9cea907122fd4a1e475180764b8c3a9470f8ac61c3a3a4c2f724c51d0e93595288e7312a4706454d8602153239bc64f221e441a39ac2811019026e04d85268e67135426b84852a891cc64b281ab16c9042e261810a84ab005412a472d99961ca6668850118d514d65c881b51061125e18f895282af0f8c24b88ad02ae194c2b685348e431604845879b0f6616720fbc06303ee4e54875470f83f61624a508247061e0a8c6d393bf07b241fc43c470d862e2a322e8c31f12e91426338869a893f170c7b140918122528a1f6c9ff1cea330431943d3848209e2195d0b706210bae8e483ec835f27fc3b04117822e42a20afc3b700f6483a08fc42f085a3f0a04bc09701d61c340af80970ba206bc074811f051b0b4407290c513a9047e08f870f035f19cc0d7951f01c1057e04b84f70ce613c40af81af81aa3e220afc15f09ee19cc04b90d105d9057e04b84f70d2608aa08fd4152551025e105870d023e1afc146820b0e1a057c95380970a11057e04b8463043608540af81af09e23f44489827b01ca05d40609364835f080c105870d012e057c06a916d035e1a4c98d41af8ce63f9a0afc21b08c6082c6aa83b5071e207a04bc20b0e1a080c04b92a7035e057c146c213275906be278870d0ce603546d181af22d9057e105870d012e4a9c278867302be127c1468a6f0416081c11788df28e6458430a827101c2180487a428d9aaa0ed442f409784161c3433982070406085482680e9012e29bca67907701c243d492482ea812f080c105821b042a413404b8d55076a207a04bc0e9038a1c3433987f901c243d41e98096823f082c386820306560a3495384f10e420b4439490c501aa368c24f8177241e01dc03d83b70e5a047c478472d8ce6549c0b1472988c635540af83b529e91c86105870d254e14262318da311950a36390832b04160a3428489d68e43082c35f870c8657082c3868721254e0cac16890970a790cae105870d254e081c1958da3045e0ad405991188e43082c10d828d09e20ee4387cdb70c1d1c3627b94ac8657081c953815f06550a361019077041617a41019155051a4aa21e4c59521d50a3692f828d21d5025e2a782c902be0f2405b80c101864d940c3892319a23dd476380971ba11c2e21b8632800300041c585ac8e13110c90c442b9e1210ac78847058bce152213bccdb236e09da37fd3e908c50d9612183648db31b1436c84ee8def115490046f18a423e6222ecc8d08ba32bc963916c8ddb19fc89246058c0a464450a46d98cf2168cab346c78a3a4802029c05320b51a161cf815887730ee49b58a07081d0c6e34287f50daa0c6a357c463207109961328f448d57162491f464b8abe398473146478c22438a22ec0190206122422e8dda8c7f184461a46299f9a2a72313c81d128d189691d8a8306e20f2c6c8461f91024fec74646159e32118a100c8030ac6))) (q (ReplayFast.packedGroup 6 0xc07040259e1e01447868025005e51c464c808d07823c1c78984a3039207d4791408d804a51c436d80518ae602ea017cf0f005e3c1c0468166805f02eca2c802f017a1b6a017c02f1a8a05d405d802506ba014464c94710af6483c76f80db191a3c8a028c02f1a8a05d472981731c3205ec05d855b01220594786809d03621c8c0f2402f817601440478f07017a00bc70c80c3011a1b6c1ae8f0f09460b1c1c6876909c64d7a046d459017500be0178051220100be05e808f1e0e059405d816f037238640178dad117a023436d84c31e1d00be017808d8aea3c3a017c0b903063264046802d0092024478680f90e0203ac07a841f083a129c0178f0881f33c3464c801f011a1ba479a80551e160fdc36d835f1e1e390c22340eb8306024438092250eea1cf40a1827d064e0b2418283451e0902f601294711e1d023e05e808d011e32648628e52817b02ec0128f0f01d636b4a38802706e205942ad8091004a32641e08f0d0aea394c05e936681d73c3c0138371017605942ad8091004a030409091c11e2251c464c83c11e1a15d47298181036202f638f86eb00aa44cc1fb843308cd02ee0128f0f28e23c3c05d8f07004a042c89990991e1902ee78780eb017613bc3498f128177051478480251e1e51c464c80bb077e118c78640bb9e1e129c0a28f0901d632640a48f0d1e261a4c8f18dad01761e8472940bb993202442068d45080e3c2c2128357011a0c1c1fb81cb075236140be86dd073a1c043b287e101f20f5405d80bd0cd2160c30c856e83973264046801f01221b9a0a4c145077e3c220a2c0eb1e460d741c683f7039638640a281c9002e02dc0608dad0292161c6a38a350cde07ca0a4c18306ba024470f83b507663b7c8cd8c631e16129c043841b1e221db42808703229a1ddc0a483d7060a096488541f5818a0d742d190c103ea28d20a2c145004a033490780eb1e4609fc2d1822a84ff3c8c1ae8a350b4e17140fac3b509823c3a0a2c0eb058e039478781650396386404880250d9651c409081311e2232646d68e53012a05140f2c6e3012a02448e78ea6839703ac79180c306ba0e340e48173191a4eba0e4c00301cd03ae78784a31e0e03ac0b3cf0d02170094a38810a81d73c3c012940f0946426489940919e1e024472980eb1e1a04440adc575035d03ae0ad8f0702ce021478784a301d60d7437e8391218e0ecc25b89ee81d703ac22286da82cf3c3c0b380911ca604442bb943e834b03043b441678222009451d415b81d6042e1e08c988123024464c80eb822200949074091834a044401e85ef1e1e030404884c3021604240758085076d026e00180e8812300f40d28f0f0bde0304088829080af469c0b98f492a820ab4033402f888e3c2a012cf0f1e2600940488f0d00f6015c9f0849f0b863c1c25384c30976072470f8dad1e2202ac05080a91e163ecc183802f1e023514729842d0dd21d940e5847927aa11b413f85eb0d3a486c77e4057804a01ec78a80571e0e154c64f86fc80af015c78880911e1a108c04583c1193202ac05080a91e023514729863707fe10b42ae81e480af02447868423004a022c03d80770d964e2425d8f071e160ec41e0804f07f2006464c90ad015602848f98e531e0235146d6842d050a00bc0be9170804b0244786808b0db63c2405580a1015200cc20f83bb1e0235147298f071e26012404d86e90dd6009478a8285237e11e40bd817d1e2238646d68129285900960558f0100660244786841f0152394c0508d450092026c37485331e0a1d948c9815b00ae3c440128f0b06ae0f542f586ba804b02ac78080a91ca602846a280490a663c141af81671dfa009475340578152394c0c0805682cf17e428690130c690096012919300920244786807b04fe3b943f584790bd63864788850f07e9056e0488f0d00f60fdc1fd8f0b06be2e941f78efd0bd63b94753409b885a0fdc1fd8f0b06be475202bc0911e1a107c019809b1e1604d40508d45009202ac780808b1d4e0094135815b0dd2015c91183f702ca32ca0adc35f0122022c3ba827f1dfa2e942fc88330b8216f42f182d70471026e0508d45009202a472980ab1e020244786841f0066022c03d807907f60d5c753802503ea09ac37487fb0eca14cc13f83d51e0a3bf42f588d10c5e1adc2f190131fce1272048c0a7015a351464c82bd1b0a026c78a80ad0162394c0538d4501663c0403d80790dba1b7c8c587650dd60e94787842f1e2202440ad8f071e26170c38c8e1f0c5e0d4478585eb07fa109c1ea415b8946426c1ae93e123d1024664c802d009244cc21584a30a6602447828efd1d4e07d491183f702ca059c86c815b1c3110be787856708c60fdc216c1f51d4d0e96787818102fe05f47888f051b5a12fc9e842bd815a02c478785ef00ee0444a6784c301820a4689984a30006039204dc0ad013644cc78780ad1932029c6a282bd0522361215ec0ad016201ec03b8111074a17ba148c08b0166029c6a286e50d9e3c0414285271d4d026e78782911e1210b40598f01050a02b464c80a71a8a007c02480b1011601dc04d82bd22d20444a6785ee857b02c4729818102f605f47888e191b5a0484a16409b8162394c04d818102fa3c4425f8dac81370a44784842d01663c0414280ad193200b40538d45009202c4729808b0eea1d1404d8ea68523) (q (ReplayFast.packedGroup 6 0x1c470f835d21362a0c1c7407189ae01c42b694028177128c05d816f02e6036c017810700ce5004ac08d2904f200749b2824316fa25044a189191d7617b205dc0db005e0c0a033c067021a036c06b94e30006035405d8115902a45b2033c10d01ae538c41680d522da05e4033410d85e2035c20480d71b4e043406b847d0be64872086d39b01af1afc032c02f007619dc017847d022a036c06b8065097a049a06bc11501ae0434360904d08c5043608a86c10cee11f406b8463280626640598063099e128c30a40d7822a036c3608677005e11f408685910cee213418180d71f91043606d802f08fa018c20a923b094612ba082d0830f4e1a8c53b8c468207100c77840f38036019e2cb824500cd01669c3916c80af17a417e403599a63f141de8fb8805f00bc08080350e7d00be07d80590cfe11f48c78103005e448c1e1402f820600bc6948035020a015c8c7805901f616641d7847d218245b406a80c32a5a5444079810d030e11f4252840f09764f7a086c9990451015e082802f0cfe0bbc8c781031a5200d4a8880fb01e60b2423e825b0b263ea41d98e1f1cb206d413c807b010a106c207935100ae17a455b8e21021a04645f68913204d04366588ca9129a043208cc3c11de63a7c79c87e920c10416017867f05de00d40824103a31e00bc01a8369020619fc1778105aa2203ccaa686b30d89040e017867f1a52463c1b48a792a9a472400d80352a2203cc02c82c9094e096c0018d5502ca476c081830510d204645058f4900ba05d4082831506221194453804b238e46a416f8dd51b3636f441b8dcc823309ec10a81d8820b0c4416f8c6b1c4e0ef47124103840e36cc02e8abf0d8900d633f847d094613549e1835d1dbe11f48c786b928de00d2017c0fb0cfe11f4081802f1fce0e3c8b68fa91162000c04c402f805e0744a88847d094a130c25f8d29020a04648ed81d988c6002208cc0590cfe046403185d28233040c07d80590cfe11f413c827b0232463c35c824324a50416082810301f6016433f847d2a8653445848513101e494c8d3827e83a3040c07d80f308fa1ae42f4418785523bc2017c103005d03ee07d8103096103ee8c788af09b603ec07980590cfe11f478185ad0432087c17786c504ea0d0c19e93d881f711f4a20918f09620b3c26d86ed03fa34a4079805901f6085425185ac81f7162c2c682992b3a0dbc36240f38cfe11f4079810105f20bb4891949281e70bdc33f8ea91fce463c23e80030132035435f916d1f52076437a827504f2490c14a80bb020a1d3204cc03501c1019e2ff948f0c05016633f805908fa535a02cd18f02060cd406a80352a22000c8c785970b2a026402c80670d6603ca033d18f0b2a313469a806701f501668c781030cfe376c39b82ef04320162098c73704f5019e8c785950b9a34d462683b301aa00d4a88859728ea43240da84dd0bf6019c20b9377055216441248e9e80cf035401a918f0b2a31340338d3507664564197406781aa00d48c78589189a019c05080a706523aa425d85e90011019e06a80352a22463c2fd80672152103a079c1a10b2a165c1a58cdb04ee34ec8db8087234e55b48b6942f01aa53e204ccda7048e51d405d827880b319fc26e84db04ea17dc02c84a309ba136c26f867f0d8a1af417e84bf05de085c103827b0012029c55f405989761af43624035806a000c07484a300b213cc04c821d05a255a204cc00301d20164081867f25de122400c8017049610fc10582ef03424304114947f24bd00d600b801928ea488401a82f517f2168c764403585ea02640818ddb0dda00648a880170cfe4bbc125843f259a00d40d095a9011202bc1174099802e0064a3a8111276204c409a90d917f2168c66983f70186040c05b82c9094e008404c8a1100861b7436f87010dd603dc6cd8d972692348a04ccbf90b46040c6ed80172aee166c06180b705924744965827104b60c541ad845d0d6607440c3802103da1c9439387010dbe03cc04c804286b70b247a68e1d195a0d6c6dc4439a276287a217d3a1002910b618e8a1e85cf26a41738c00885701e48e14427890a41fa212c58f0b86427c2fe43fd80e2281c5c843d78c12236a0f2c3d7269903be33e80ee800b22540f2850300090fee23e943c87f3307460b43d7802e54ec91043d5829e186c18795a50bfd0ea695382f70bce025a181c00306050e96001882a873b0af463b42ad855a0dd21b9d30d00390d461cf9038846f3aa411b875484fb1b0c13e43458326175219ac58f0b5d060e32d8182864f055c003431b802e5032183c65b06350b5e2c19086858f1b543bf87bb22f60dec2be8396857b15fc3088805100e20243db87b90daa48c442e83bb0c710ab6014870e83771afc0dd4291a4621edc3eb87b52106184463b91971cc64bc431d427f9f5209e213ec6bf05390966308901883eb3a3c74283bd190d07ce305871281a7034ca3d41e5a5ee43b20e5cdbb00390726001831f11e506fe30883730f4a18e20d8c39f17f50696aa0803a83372ed47d541838cc2199c600417b824206920b3c2db22d90526a9e8d54828b09d4121916c8287182c0df410b8c464a3a07cc4dd0a1103d6014801c81d726842b540bda1021fbc3c38c9480fb030c03e40bb818605cc07040918cb60cd42dc408f861a3e4a046c19b0a9d014627d83f4805f) (ReplayFast.packedGroup 6 0xaac5a082c79522197c0068b1f0d0e1fd4163803a85571afc0018b3f0d862cdc22a8c8d16722a445a1866505562cf459f8a19063a26dc18b8ae918964a3c0db860723f62cd2155ca910cca2cfc22a8581106a182c3cd8e8d0a36148c59a83cb05562cca1e1d28f1679065e8a28851189503be1c4885281d703bc92f819702ae03aa1d7cb7719122dc21d5c20b24d6031c7e740efa4be1a2c3f78787075615ac19294e504160c745138a2b19120d24512860701dd0d961b29076875726d44db8a0913710bae40f85730c1d0ab612394b527ea0ab493a82ea8737455401488ce86df15ac8aa4369a45e0cba020c04108090d6e020927a86970104463434380821bea19ac0410df10cbe02090cc865301048c34321808244b217acb0515dd08ee26284c304761762178c4f7005e13e215dce750c561c2c21b904729150a6622a89a2852b4df45c4429197ae4fda142c003254109fe3618b5484ef1afc5b04269885e33ca125d59d0395092625c932e848b09841358eae825702bc8f841078256041a11bcca919fa16cc68d42158d6a17f205dc66d000616fc3a08626811f19cc88e404f80820a42026cc910c4a1eac650404b87ba132c2fe404184d221ac05d88970082013c02682150fde1fb43e490830096228c6ce889104ee200c192834918ee023a025c2150fde1f243cc8237112e0104025804f000609242b192e129ca22443a8824310fa1dac4458717110e21cc83b9306846f09a443582c10082216c32f803b0096013c20186870fde1e6412481b710fa1c5c285887308ee01c443b42158d160102097c51d20e611dc333839f09590106134831f008220fa05dc83f063e09a2047c3c51115010644e86c30081012615b86d2808301044238003063a213a020c2770496085411b80410d7e023c0258049009a01dc042814b1a56091c1fa835f0231010610a824b046e1afc047804b009201340208d2b0c26091ca698e31009601249548d2d20ba04bc4ff4041842a01240268041061a352c34b8d5280834e840a78215049608dc35f808f008201e48d981188083053c10a824b046e010435f808f080e458426480bb24e247fc8e4868d0d1e08ba047c029009e012402691db082a354439583712342090c11f808f2b4e35d46c6909d1b121a7c47088d923d61daa11bc237042a013c0248d690d2a362a11bc24b042a09fc35f828507e636a4125888310da08dc1224285848e52d42f9913084ff0fc493882472262052ca3f424b842a09dc0a981b704fe1afc125427f82a61cac025804d009234ac121823f050a000c0a9872b02ee012c02680491a56090c11f874f052a45d4518827e852b27d41f290be850b054c0bb86bf00520f6c1ef89f519d2092c13f8195089202241c8911884ff3fec072424b821a05dc40781950a95092643a884e842b1afc0318215112e220c027804904921de412542159106225c031821504ef219c18b82698006213a10ac1b710da224410a88a284971d2c436424990fa1e5c025804f1a0a228a122c04b009e012447188cd11821d2c3e091b8846f225c02780490e9608543bc879710c9042e02e8063036e052c0a782470da2042c079861b0c5108560278049009a35ec3a541ed8b361a0c201803b001a06640f68245024e081c9678371269a47742d882150492113c34587ef0ef610041e5823701be556a124c683007609140cc8403001a049c10392cf06e216c45b281ed0d0600ec1228199001a049c10393050d0e1fbc3db917b0afa4fe432a424583da00ec001868b0fea0b1c69f41ed834e00340f689b4842b46cc12388031b4e569430041ed88061a0c0cc800d0b36049c01d8207259e07b48ee934d2366186c2fe8607164254741f38214846f00ec34194490d89085659886211651081e241847f090203cc8b641ed801a2c920ccc00d0076066458f8a910cbe1a243fa82c7167d066600681991a19076657581d1862e06b60018a1a8353000c8a241a7835a069c12d958f0352037c0d681a704b64a220d6c1ad06320c740018a0e835b07640d4825b002a06b400181d10b2a463c0068c4d04b60c7488687ef142e2ef43db949c83a306b412d8015034e06a406a839b0826186c8749391205906b600181a7035206b418e882110020c9418881a9063a287c0d381ad0282286c01c8a1c835b11fc52641a9834e096c001928911ae4a820d3c31d03b2074434587f70f621fd436a80030d3a0c8412d88f1109e212c2f581a9142e289c7ff8405114245bc9db8285267e069c0d68269219a49fc1d541a98006096c8aa868b0fee1ec43fa86d5001a19e419e92e125ca289c127814f03fa11140d481ed09a24a820fec6391112157a0f6c4fd081d0766001825b24bd0746001842c8337160c37081e2830f29cc5298a430a7e28ca0bcc35d071d049e017807101af000c0814071821a11f406d8067005e035c25280710606049c0bc80f5295a1dcc33d936282f30d1c1818faa824f0c0c093407188fa035c25280d500e2019c017805906ba0c44ac98e30824f0d1c0cd411980c6185491d40d789b6035c086cea901b600bc23e867109ba50f41ae80d522da3ea445893630bc208da038c0db005e11f408380d502e601c426e86711d5213541ae827f22d901c606a94ff00e2544406bc0670d8902ee059861480e3036c017810709460aec05d85e90e76))))) (q (q (q (ReplayFast.packedGroup 6 0x2cdc0f78bbe82b319b45c3411780d2035c3368679092e1d0438640bb8cda19d45be86790cee02ec55a8ac1155a14fc57040bb8cda02ec6118ba30cee2fc459b86750a7e2df205dc11701ae0adc034866d0cea2df40ac82ad01760afc3a0821503360c7c136896f12f10afe2388317057e2c52156c66d1681085632782ac83df0f3c5ec41598cea19b433b8159172e2f74229864f0b56281c27781ef0d5d056608b866d0cea2df40ac90db0f161dc42c8906a82b3193c097c3710b55045e06b80690cda19dc18f89730e822c3a034c66d0cee193c34e8e4100d2045c6138bbf17d22e741bc89e109262fec3c5877f0daa0e5c5fe411780d219b433a8b7d0cf2195c08b8ab5159a2b1c556851d0d09045e034866d0cea2df410a812f022e17245d041178cda19d45be812f0afe085408b80d6825f0854034866d0cee39040978bcb172e1474336867516fa444c3c987ad11422f72097c21500d219b433a8b7d025e2e842278524825f19b45ba866d01ae085428e82b700d219dc33a8b7d0cae04bc9028583175606c40ac412f842a19b433a8b7d0cee13bc4a7812e842b035c034866d0cee390433a8b7d0cae2cdc5d182150afe160c60a8c2109de253c231859106a1085615b83792179066e2bf8583186501a6034866d0cee035c33a8b7d0cf2195c10a8e4103362fc45668c21073e0adc4c9419b9c820b1c5608bfb056e066a163c455079e2f643638c10842b31146118ae117fa304c2c18117856e4812034c66d0cea2df433b8069022e13bc4a78bfd1826308c097c39f0c9e147409783cb042a410208bc0690cda19dc06b867516fa19e46118ae117fa30dc60982b7058d01a6336867701ae19d45be867900d22cdc5df8ab517960adc08b8bd1058f15fc9024117966e2efc5e5851d09de07bc4a784552082045c81c406980d219dc3368b50857315fc93e8785092901a615c866d0cea2df406b935b00d2305401485d080d319b433a8b7d26b60b1c604806927c50b1e336867516fa147437b42bf8afe0af6326878d1cbd035e33680031496289c15e80d724e50a1e3278651247e1ad46c340d78cda19d45be86770006296453a929d06e23f4c51c8679141a195c14382bf088a48ec06b42bf800619b433a8b7d0cee296432782bf0f16397a15fc6d50b7618e48958a24857b000c3368a27149619dc52c8a1f0cea2df432785ab00d30dc403442b98cda000c9394287942a0ae4238857f1fa650d485e8a39050e1f5c0b542ad90061adc62742a7a0a6418c2808e4a850b300c6488b3684b33f9c1a6423b9ee22d2c20590108413064c13141c78fda420c3f787c92b56370497d8e368353429caaf8c61038e0cac19d8310819f13bc2b284f68123024459d8c8d014b2cfc0678b1f014a01cc5a0868b0fea1b543f787c9050a024459d8b3905f6082459b8fff0c0e000c50c831715d206a49478b43167a4b84a7282310b6e1c72104c00314322cfc052807316821a2c3fa86d5059221bc18b91450d822d0c0d490190c720d242558283013e10840c682bc83530a140488b3b167e181c30583c2819f000c0678b3901221f8a067ca1900e62d0434587ef0f6e0a1418b8ae91896018c06783712306502c59e40cf967e01cc5a0868b0fea1b540ea828480e7024459d80a5167e179435f82f7254e082c3618b43166e11547ea874924f20c9415f8b330476130c03985d881230a1459f80910c222d0c0018a190c122cf416380a48123024405281a916820bcc8a24091850a02940d48b410ce6033c5a1809116722cfc1048f87100a20243e486d5054e2cf412c863a854f16241564259854a2cfc9148a8484130c94401830f167a08c42c185f10f921f5c12c82830411096631d8b3e841302941648305167e033c5a1832510062cf42c1830f046217c43e288091cc60634198922f0f921f5c43793ff013e108419741a9819e2d0c05282c9167e21bc34583490fea0c9436a81a9060a09644db8803061e082459e42599ede063412c8e0705060a9c21082bd86d20cc2067c6bf16822cfc34587f50daa18e459f86c108aa2cda048c0a505922cfc2bf800314320af45a0868b24fe0c743fa86d5019e024431d8639013e1cd414090ce819f033c5a1800314322cfc052831d136e182459e82c78ac6450a15ec0cf058d0aae308857f05921a2c0488f6f04b249fc1a487f50e6a1efc36a918d10ba381c20f809f0695033e59f86110afe21bc00182bd073a28647318325031a033c3618b410d16024412c831d0fea0a2c36a835b1c0d033e0018b370a42312c8a2856b166902960cb8b410d862cfc0cb8b4115220aac59d8669166e11540d480a51666033c28d8647058d029659f8b3708aa029459c819716820aac59d81bf058d033e17d8b3f166e11540cb8b4105562cec7af8b35019e0b1e35f8b42819f14849b840a5832e2d0454882ab167619a459f8375163e11441638b43014a515432387df08f6146c3d883c5166e16a42908b33166a19c47af848512b627a41e3831f11fe033c50c43c5832e1b0c5a04375850a065c5a08a9105562cec3348b3f058e2d0c1e283750d862cf459b83cf08aa191c599879b0a3629743388e3f16690f1659f82ab16762d0c3088197168211ec1a385e7290a18ac80842c7832e1afc5a0419780760a1400182c7032e2ce2163c2c7167d0aae59f8c8d1672) (q (ReplayFast.packedGroup 6 0x37142238fa7095254c450d40d793160c749e3947f04ea09ec12082cc817b01cc048837d03da029436080d708061a0c00683950ac22cc40798103017a2c82081c6c109c61bcc1a38f211fd503ce36083031f6a13d437983471e423e9206bc6590cbe2a8a052c07300a6029405d809120661e343fb910d20fa2a8a052c07303da100c34180df01b60c0c00680a502064cdc06b8da3094205e4079410389b63364a9b95970cf652b2079c683060652b4a2784b303be263c3c740d78806036c00686830606037c0f69511266e22a41bd8dc70966077c078878e814b01cc20180db001a1a0c18181ed00761b0410380d50c36036c03880f301be195434080a5094a15cc06b94f5088e093206bc4251a52207a052cda323663f6c80985fc80e701cc0018a99050e02945a4807113ad029654c80a5050e01cc06b80db120d035e253868302220c0c55840a58006275c0398a99050e1a0c01d807101b62d2436093370606241c5bb80f105b2374c57883ad0bd101ce0018683017600ec59c810313ae54840db807300a632443f74073a21a2b52029c0a500e62d740868b5508aa035c5ac80530d7e1a5c3498b610c223f540dd8fe30b120aec4764053814a01cc5ae80d716b204345aa84550d7e2d8430885a9168a19c496f86bf0d2a014ca36410d8d86029206bcc8d00e701cc0528b5d08aa09fa039cb5d16ae04345a280a50d7e2d8415680d701b601cc5d6827e81af06d45ac80a50d7e035c54a8b45120603c45b080a5266e17943618b550a9e2fdc707410d96ae02940868073037e02941be81b516b217947dc8697205506fe5ab80a5021a06d45ac92eb000636da086c0a5055a037c08688e4836b029435f8b61037e0acc8cb82bd1689035e0da8b45014a2d7406b8b590d862d542d48276836b02945ae80d716b21b0c5aa8455036a4a9c35f85e716c22d5c8cb82b3057b0dc47548072836b029417b8b5d0d862d5422a80d716b2000c27284dd120601cc1598b570bce3f540da909702b605ec67842b3814a09dc142c37d232d06d60018fd522ea06d417e40d7814a035c2f08b5681af2d74052827f014a166c001855b08aa0a145a282b300e6153406b42858ab6166c00180a505ee4bac06b85dc822f11c415e406b848e0c3c8168bd7054601aa07cc60b2639035e2f282f701f2025a052cb5f055a045c07a80d7022e2d7c052868b0fde1f243db82ad0006289452f8581230600fc1b881e1145d035e08b8b5f014a1a2c3f787c90f6e0ab414280d700e22d5c5ad8b45007e19744758b22850b2d745af8b610cb2029434587f1062e0a1215cc20b0cfa1d0a142cb5716b603b45764117a516045a052cb5d05722d7c15682bf058e44343f78117063a26ec179800d16460a1494883491eca2004052860716b201c49478317146d0a1654a869d16be0a148eb42f3855a045c18e89bb040244d2163c003143a0ab45b0831d1376034c89a42bf96ae0ae60018b5f055a03d447242b3975a09da156c0030fe50a1e1648402850b095c01d42158286004a0fec1a11dda52920f7ce2d17b106660cc86170c1230e20eacc29185e30aa0ccc63f18610136290804c832f09648ff416d8532287a076c60b0f96201c076415982da4b3a05dc0d7000637fc05d815901ae061e0018e37119e1d44ad540bb8d06035c05d4159991a035c001952501ae000ca328c4a8177000c08180bb24bd035e0cb81590076061c341806901ae16242d38c8d033106c602f885502ed06669bb85e90b560e1c20986b1146a12620cbc1590332061c0cb8003003a275a06bc1590332061c0cb80d6833709648b641978076034e0cb92710566034a0cbc05d01a7369c0a7814b01a5061e0ed80f502b206640b5c0032a4105660b581590ac6000c950815902d60cf42b194e50d821a2c3fb87b10fea1b54034800322e62d540cd893882d7000c0c3839b000645140c380030d161fd436a952122aa54bc0b58d0c830f000c00e8196825f000c097415982b203d40c3415980061b040c3815929ca0cf434587f70f621fd436a87ef0362075459f87870f6e40cc8c48c0e83ab01a48b5819b166d06c600186c1030e0564a72833d0d161fdc3d887f50daa1fbc034828516e6066e22a81fc82b30564a974197aa424514817812e830f1b0411e41598d161fd436a91452a4240bc686837103aa04be3248a16822f000c50e40d78006275a05dc563119d01a636080690cf2065c33c8069033219d433b80030176045c06b818714e1035e03486790332045c5b180690cf2066405d81170cae1a243f787990f0e19dc09780d709cd04be03486790332045c18f83170cee04bc5f28b0d0e8225c2097c6d700d1045e05d801d00d1035e5938b490a3a437c83940bb8cf201a401d8287033219dc32b80bb0d121fbc3fb87870f321ec406b923909260dc408b85051691045e33c806903322d5a06bc65700d21a243f787870cf200ec143867701ae0dc427390db168902ee034867900760a1c33b86570d121fbc3c38be306e202ec06bc64f0b5502ee0cc8b6280d319b433a86770c9e035c03480bb050e045c0ac819b03de04bc336867716a219b433a8b7d0b060adc32b864f006e0dc42d58b74825f2df46108bfb186606c422a812f0edd07be0cd811701ae19b433a8b7d0cee0ae42388b508337056403480bb050e19b433a8b7d0cee) (ReplayFast.packedGroup 6 0x4f8a01dc003144e2894886860b1782329c3fa8349050614bc29686d52602260c425809f00760c64030407d80ce000c51380bb00fa146c7b78ca7144a031c303800300ce03d42c4923f1b3238045de40c780ce02ec5e1807d8006289c063807d1449031e7fd80f50b124d64646801d014a1e8c13981c10d560f8c22c86510a2e3ccc17791f7018d01f688687ed2106196407a80031c760c941b74073800e05aa033c003000e2882032c003000e275a030c32f05920c2a01fd43100a500364138e3b178201949804007801a0aa401f8061000e194406e865320ee080c09e400780c208c406f807d00ce03743458061007e11fc0298007001a081c3f787c90fda11f423780fb0b0215fc5128317236a00ac0398643067a2e1207dd035144a0b0c015865d0d9901f634587ef0f6e0c8c033403f81ba001c00682a9007e080434587f50daa1fbc3bd87b70006019c1bd917b0afa0e5ca97407396f20ae457a403f80c2003415480d50d161fbc3db8067007e527435c8b7880cf01f400680610d06001c09380fb00e600ec34587ef0fea1fc43cc812f00ce0aa459892e529ca050402992410c0e405428d9103164104de22d9542825f003459580738b3601cc0038201001a0aa207dc00d165903762cd807280fb003409740678cb203b2032c283031a0d6a006c00d00c31a2c3f7916b0121003606e80070d161fbc032800d06e200d43db918300ce234a01ac1692099003600380dd00ce003401a818700c601f201ac007209a001c06e800d005e019c03282c10d161fbc3e4859b0d0609ec13a8061048641dc2529471006a0514a3a815505e2117c07d8e36806b35547748137077217a401a407d8d06061c030827102a2103c03e86c8830f105c20c8431246615cc62441699162090c2e38157247615cc059811882af0e148754151a5c24ad49df84110d8903ee003840f08320f2c030871d00fa08c436440dd80ca1a2c3f787c90f6e001c06e80fb0b02460c1b881e111a903ee03391b500c9037618f806480cf001c03380fb03f6037207dc0650582233c033c00700ca0b04031940b00ce54ba079c8cf03f6071a03ecbb727460f6c0d24065801a1a2c3f787b7000601f43e48a25000e16048c1837103c201946e08eeb0589019634587ef0f6e000c3e48a25000e16048c1837103c2233c00380bb0d06019400192e5067a289c1d5818680fb000c03e800d119e289c34587f50daa001c123856304ea0a9431d83e91b8101f6006800704020b14033c00700c60034a4d868b0fea1b541fb825b0b361a0c03e80bb00ce1b041c185c709ee17a409b8135022213b203ec00700c61a0c362904d07a60a9431d86410c0e11140a8862d22c6317c03e817681d7144c0294013901e014a003c0030b3601cc34587ef0f0e4554003925f002602ec94492a11a7e0aac5de80eb2066014a075c6f301d5001e00980bb2512497c9509155034e3094478868b205e141c02980071369004e001925f0b3601cc00988f102d2463c2cb83c88027166c001925f22aa004c07980530d8203ea079c15701e505a60f6800324be455425981690536014a0b4c003184a07b48aa80fb25ce00e207dd289221a497c2cd87ef0f6e03ec1b89231177a128406a86b900e503ee07d925f22aa07b461280150d1634042908643064a0f44259831108de19fc0a794d681f74554a888643096503be7af805281b33a4c82540cf97b22e5c0f782508023018c12c90ea80032dcc59f81ad0022033c06c821f00022e1a06cc01101f606b412f80ef019e51d439d83b509d20364178837304650366175838b03a1033e0d680fb01de0ed4a3487050bce1b0c17b8463292e084c42f401184be09ec0e580110bce0bdc1174011835a097c13d81cb01f603bc1da800320ee096ca3a81d100520e2c9c0806101c2030c06080cf0ae615dc0aa831114f20bac06c8011142605a420d82df02fa0c84140895083a300745c341cb81de51d416841ad86ca4c1a07ccfb71f621404712406b82660392015c1cb00d62d3412081ad00562d242c08b4f049a03e459041ad8d7e2d4a035c1ad049a074457581b701a60804035402b835a00ac0f1885103b1078e0d6836104dd00ae0e581d9049a2c845a7827f168e114c5a682410bc22d2c2c181e30c1200ac3eb80530f9217c411888aa84ff1b0c120424d849a06b64dc831d035909361268b490052072a126c24d16a6000c50d8317063a0c7c57589b912ba2d3c13b8143169909de031927104020ac41ec424d8d7e09065a8824d04822d22126c1cb0006286c18e80f51371090634181ad16a2072c1208b4d0d1616043f787b70f920c748c189b906e207841bd8b2084832d440e5831d13720294100953083972574001831f143506fe1a3823b15260a749b6851d116d06d652389ae832f005403186c50cf253940cb410d8ca6273a081c04b1dfe511206bc5b508664c2205ec31705e9029601d80a500a601cc00e93e306e216240e584030052000c16e92a0814b01cc2c481cb01764f8c1b88a8b003a100c0148003064e0294237848515861a1c3f78dfb0611029691f90130a8d01ce03981ed0806029436080bd001a03cc0018c5b00e6100c05281ed017a003406b80f3907615a495e40d78d0601cc20180a503da02f406d830308fe504c01d83a10d820d1c06b88011f56146c26d8f2b18fe))) (q (ReplayFast.packedGroup 6 0x33c00c8da70342146c192805d03a2012471880a50b021ae418a81c102a208c401c86a70f9606943d99230809300646d380a50342146c192805d019e0744093829b17ae10fc18a86b9046608c40a886a7036d0066192805d019e0744062801901f6049c06d81cb006a03540018155014a05141bd8073018e01241ce86b903810556123947b05461d320a2c0c501f6033c06a80190bd6074418a8e3104621ae40a8871081f71b1406780fb00c6184c0018579037a45d41c8841881f7033c0aa80cf00ba074418a8da7046202942c091eb007317c481a82ba80330c9402e86c5019e020c03b808503720cec0ce8613003249bc02c80cd01aa0c0c1c981e28033184c02e80cf0036006401c81272b0a18cc0aa83950bd251ec1418e3880731b14309805d019e074401c80df01b6119c90781cb060615ec024943906f623ea01ccda7019e0744052858100ba05140e383150462000c05d80fb0be22f343e5803b0f8600e207dc24501490316192805d019e194432983151b4e08c4121818300ee02148ca80fb018a41dc13f90fb00b2210408281390bbe07ac10c81e28307369c18a82310ca6194419280cf1c620aa415e84870272120408281830c0e49720c1c1d1014a05541188710820b02940e881c102a2060c0828bcd0f6a069413342bd818a016213fc36b04fd0aa6a698314835b09440d6805284cb01cc00e81a505510986123851f0c72181ca3d40cf991a033a122c1030c1601f2067c261019e214405280290382054406e858300fa0ddc122802b024e0242130c0cf02a6017616e86c504c209942b8817700ba022411f8314835b097412f8088819f1b04014885105be033c15e867925c2405411882c3038252440d68c8e8587181c05285830be2040c09787cf01ba0b5c3c083cd054a493c3a542bd90a2000c05280bb05be00a406e86c1191a07042c18103025e027c30489e1275605a604880710055033e0b482bd0586033a171c3cd02060634726879d025e1dfc3e642c38a36214405282c3020652e4163c47303190af6360885107121acc21790ea82d3214405282c302d2021c03d82c7019d05a642880a505860f3494d8029057a1b04171805d08d205a480e8379031a01c483b92ce85c70b0c4288029057a1b04171827b043e16b2171c4631ad50b7e0a9929905bb054c124c24900ce014c1b5805885af0b6416b87c90fae040c995812e858f146c55f82c705b3182408142c78b06495401542c380520372124c15304e503ee0a593bf22ee184a07ac24900a5012607a80fb00e6012407942bf84a203aa15ec43b05050aee063860b00e50ae668c8c6718e90ace74f8e8f077e321a158ca6d17ae11aa156c3bf1fa90aae23b837b0e410aa62398720853713ec2ac428789f61552141c4fb07e109fe27d83f282c713ec0b140538a2a014a139c51700a509c628c805284df0f8c02942658a6e014a130c53b00a5097e2a0805284bb1514029415382a6014a128c48500a508d60eb8203046909361f488ce849718442fa42458b060f3453e8e91255503be28d852101dd090674b937483db07b41208d4f04ba356a120c24504c908ce0a8862b0bd24122109c739208504f6001813c840f39ac34c8e8a83f704e41d941ef8a86014a0f6ceaf1a7a098475b41e382aa03e20d3c003034d04de001813683c304b49a241d9872a3ed20a4c01b02910566052837b2196014c23f815302b1075641d8052819f32340e040018002033a0e8c00116e9072e000890e838f00041734105800204120e0c00116f906de0008550834f000430241a5800216820ccc0010b7d06360008b4082d700043134169800216420aac001174d05460008c3a828b00042cf413d800249ca09bc0011de104be0008b6a820700045c340fb80022ab207ac001147103ce0008b9c81bb000459740c780022eba05dc001145102960008b82813f0004550407d80022e2a039c001176500ee0008c0080730004572401d80022f82006c00117b9001e18691b0800300e400684910006001ca92925f119e32340528361003a56ac0008e3707160c1a01cc00d0006001c01c803b13ae00d4a9040679ff6014a032c19903a9018623f805280af01c48aa4039801a092c01c80728077092c00640398072003405282010496019201cc03b001a00e40528003000e1a0ca90856b141604dc06d82e3248a4aec33e8056807700e4006800301ea276c8aa4039801a092c0298007001a0294345800313ae54840388b490c8600e40a092e516ed00e6006868b0fde001c001952113ae01c45a4864308ee1e6401c850b16c61b045d483cd1869003601d800d01ea0bec006803b0d161fbc3c3801d01ea323405d800320ea03cc029403b8076000c00395250cb201848d58053001a02ec0038073036e054c1888325075e2dca030c007167100ee05d800716ed0036032800322aa497c01d831d001a018404880bb221a1fb4841806708260c94646937e80cf1624245805300ce0b744da837107c2040a006c0610cb200ec001910d0fea1fb436a9083063a34fc93088430019018605d9287007700ec00180072a4a00ec00188cf00fa1a2c3f690830fde1f24646806100060d8451292fb144501f601d82e080cf0de416e406181760dfc01dc0bb0076019c00180f5251100ee001806701ea4a8403380f500fa014c01d82dd06e2) (q (ReplayFast.packedGroup 6 0x115407987130abe07cc51186070f5628941cc8799024d04be006802a824f0f2c838826e823700043618001023613ac180846302da3f4208dc001143e23cc0d581c508c605b47378e9a821b0bdc000406980d209ca085c37d0b0900e628d85210071041633086631695040e3ac807281ff179c00040fba84a0c6a01fc03f091d03e6290825081e7115432540e1800219c428d852109b2387c07540df8d7e000206ed161010503669858462801f0ae471c83c1001d035e7dd8fd707763f1a034c06901f1034e8548ecd103d03460a98270819f034c123940b02160c4a066c0011bfe34fc5b98e9d290600a487840bf817e299449b40bf8a5602fa064c93d0a4224ca063cb4b1592148c56c40c582de0712034c72d077a01a205fc521124902ee2f28000814b298c603409f8d86000609e8001034d02669df8d0f06290236a678f3e81130034030826f011a09bc041c06101d501f61e582be807f146c290803e80e3111c02e840e80d33f0c71385011f79016617c86c30222334c0388fc5077a01647dc846307ee10346b880691eee01f4764406988c60fdc62480b3010e01a203ecd7104d613b2038c2f90eae1524361805d1faa0f047dc8a070bc23c8a034c2b504b60d6202ec0d708c501661568cd280af0944a2040498fae1f543e490830481000600081368073054c02940359f4a0ef47d3402f998a00bc1e083bf010a3e942a98fa6805f451c733400f9c8e417c280904e801b003c09b800d01be015a006c00d001f00d433884dd005e003c1fd8ea902f21afc23e84dd05b612940178671001e0fec001803909a603048a380e1010601dc042807121d60ad49078553040a1794114403989ba0b6c361847d094a00bc338800f07f600d421f8edf0bca00e4875946f040a3ea445d8297027618c437793e504de05dc0ca8286807300bc007800323ca00e40d094a480730c44467400f8d86153401c825b0d7e034423e80db000619c426e802f0092052439f9139074603fc08d811d02ce14240e68fa911be09e413a912324564744a3f826308360c3c71e827100b206cc9f0805d001e01a47228e331c2a39242ae827c801f003c06c8c1d20a901a601685011d4241948048f671e7638d404a828b1a3d01763948d0280b3137464d404988c611f401a867109ba0c04754817909aa047464d403981b60b8201ac5e114ba19c426e802f08fa1d4a017c003006a3aa426e867f005e11f401c82f725d21afc40882cf0132012402c95070c563d3c7ee805d144a0f5c4c6405d863a0c5c0da89b280b3035433f802f08fa43a430d91cb16310126954861b002900e63618035805e0664017800d02d5007626384b519f1004600b801b0b2e004200cc1411312054a008d16d049e29a4301843d24dd0036000813c800f194ca6e82708003000400c92e502e6033c0e88001000e006433c92e502a64b8411880110d82003430390150a3600e40388243029e1cbc19e85eb003a472409c8fe72636295416980db019204c200ec01900020cf4970824319e50046000801925c2090c33c80070bd6033c03186c1032e004412c83908033006400e8035061a22c201ac01d006a012400e80630c26000400c86b306820cfc00385eb000602244fa80b122ea092402884148093007430980630032000435686c113fe033412c8058803b000400c86b300021b0400380cf003a0b740e880dd079a040c097809108e60e043e6877d0f120e9a00ec0cf03a2001c00180bb00e20754024812f0a3a00aa00cc30f0002006400e86770077018c121825919e5007600086c100c6090c67994d304b201a40ab92ce8033001c00080030176033c0e88019003a00ec02e807382a60c4202ec05d0d7a19d416c81c080bb074428d80498b02027c06e802b056e0f3433585ca807701c436087070a3607bc01cc0dd01220e04171401d861e08c406781d1000e16040008003017617c43e7879f00721c1c28d801d03dd00e606781d1000e160418782310be21f2c2f58001000602ec04f80dd00561f0c3608471025e0564048401d813e03749d5907902d1006606781d1000e160418782310c0e17c43e487d700021b0409781031ffe0372006c0010d82033c0e880070b0217c43e7879f0282054c09780dd23724c9c0b440078002034c05240018002052c0a78019000e029410087ff28f5001e0008019000e0c940a9814b0282033c0e8800d04c6454c081801d024e071c06e83cd00720aac01d40398c1638ec89b89fc803b1604024400d800200640038153067200e409388b100ba0034239801c80bb00e409380cf03a21604000815302820126132860b01ba0f3453e818c807300ac00c83250002054c0a090b100f9006600081530092049c00c8049061e1b14093800102a6052c0a080cf03a208c412380a50b02017401c87cf0f8a1e7c404908b01e601cc3ca80c680bb090c11f80630822055c20c40498002054c401830f014a08fc163801d819e07442c0800102a6052c0a086c5031a091405f8a7d01ba0f2c2088a8280030004188401988ee00aa000c6c5003200042b88612800300640678da703420c9402e80010ca2194c18a8e310462090c08690770536041410587088003006406781d11b4e02942c0851b064a0174024851f01aa08c401c87cb0f8a1e2440480010c8a11cc352801c800300041d380dc8093) (ReplayFast.packedGroup 6 0x35344fd90e718c2004c90780b19b0602c40578a92814b022406f80030292027c04b80a5015729b414440a582de0c42051c09f0ec1026604f809913fe1d8404c81c7036646041fe409982e602640d540a1888e3b34075409981be027c0da8099014206cc188830f031e070c0f0822a81430d1c5368bd722ee08241958171035102660b9864f036a027c06f809901420d1c5368bd722ee3f7ca5540a1836a06cc0ed830f0622070c0c782271a5e04aa04cc09902e6193c0da81b301be14a4150812d0459026604f89ff21ce4294001822f01520a24630831122a9023e00a82cb19e5022607f81730c9e072a028c34700a1017e047805e80ef262c515405f99f2532407d8223043601dc1b3834700be078c7da407799f25324111821b0c560aba035c62b07760194822405f9fea400c1dd8fea802f003c0088003002e0114072404b8022003c001801700d6004400780ad00f6006c0e383b1299203ec1c84011801e000c06f805f0022036c006800f015a028c04f8003039a006c03d83b103ea01dc00b810900c2129405080ab00f2155c53681d50106012c0a78089209a095404c835503da4f1a04ccf71263223244ec405184764db45498213116d012e07f8a8b13e5004600880ff2571004600891dd00f6003c056809f00ee0034225801b0762028403c8017082a014402582230266037c08481f5036a085c1b38633037d012e03d801b001e02b400891dd01421054028809f001a0ec402580df002e186c03d8077089601e40d381730c662aac0cb849903ae043c0df404b8022128406f801700f6006c00780ad23ba028420a80510c3601e404c824f0096404c5554099801e028c0018077002e058c050817700bf01149b0401180f6003c056809f001a006c1d880a100065324252822301be04ec20c816d017a02ac050827b00be00440e8809921a2075c80b404b802e186c12785fe801f003c02580a501be29b411a810d0449029602593a11776000c0e8925e811f03ec9dd400f816601ec00d800f0766023c03b947f01be14a40fb408f801e006c29a808f264600340fe83fc811f023c00b81f0811f003c00d853501be012c03d80772776477400683fd013e02cc05384070aae020c13d81b500bf01dc03c80171c6240b49ab824f04a9012e025805f014601dc052808f02990296007804b01be017c1fe8003003614d469d80a300ee005c08492b923ba11840e680a480bf006c025800f0a6a0034a12404b8096065c086820301be0d3a025c07b0036003c1d980ff00960e3c0fe8cf8809701dc05180ff009600340a68003013e4d8406f805f014603fc0258017000601ec00d800f0766039c06580b5043e326a065c0ff0f22032a073c05f01ce10520a6c10719d5039e03b800d20d2020c0b181f922a9032e03d80ca809701ec00d800f0766005c9dd8cf901ce027c025846281cf000c00b80e6801f02ec007411b82362522007c0170e36063432a80df031a06640f7809f002e1c6c03d80770362094414381dd03ae176cac1814d02b252542fc800e83bb005c38d820503b9003e37f800e836301ec00d81b083df01ec03b801b084e06c20ccc07b003606640d8c3b103e9066600d80a3031a005c38d8199013e01dc006825102c6000c0d880b3014e09ec00a80e5049e023c1ea41b180ee005c0b1809f0362093c00883d52232023c3fc41b183d200520ccc07b02ee029c02f82d519f20ec4263820d024b003c12840b1a44e4162057c51d0a562db2051c0df016202a400d807b033200341d88cf903ea0ff407f838f015e028c73a809f033e10544fd812504060892092c0a9015e01ec536812503860892092c01b002e29a4187805100c204940294199816202a4057807b003603ec9dd8cf9076602ec3e8404b840203ec02593bb019711ac53780df033e066406c81b103de448c11a80ca840303ec02593bb0036027c2358c49015a1f4429a40fb81fe03ea025c04b03fb027c231404b8862117c9dd804b23b608f20fac18d017611d20f8c0ff2ac9012e30d804a83df11ac624832c83d733e4252801d887e0074a1441e388f60df49e5405981220df41bc8b268003016400041d1933e0002047c08f000106ee0dd8000839b0ea400041cba90600020e3c509000107062a68000837b385c00041b99abe00020dbd485000106d6953800083674ba400041ab85fe00020d3d0af00010696272800083431384000419f8d2a00020cec68f000106663468000832f19cc00041958ce200020c6c66f0001060e34c800082e71a6c000416b8d2e00020b3c4eb000105661ae919b13ca00348f4410786020002033c0010276000c0ac800102ce000c083869d0276044407482f702d20d1c5368bd702a6039418a81fd00cd059e000813b05ee00040018167131604ec80186992009059e0018167022203a4431917519e505a6378809082cf0004001813b02b30c04479415582a60c4a0a8c41304d1041e001809f143d03d600082f70602041c0cf80f4829f01849d9414b924e2d2c9b8892a80cb01941be81f08293027c0e241458d26000209ec7691b46000434885a3146904ee0008fd10d263f5209bc11101d1030606080e5001a4574a6740dd810a01ec043843501b904c600081f50d32081c29883bd1cd104be0068a0712c5046e00086bf1b820004361811b143e04bc093c523144e)))) (q (q (ReplayFast.packedGroup 6 0x37c00182772b4e054c00c806d0382069451e804d14b501b60058003035e0584a378da3001a01c40de406b80c627c40d7861280d300d416240378006118c14c813a806b00cc0c680df013e002c00180351bfe54bc69f8a9f03d20adc01b803b88c62cb4227813a806f2e2454f866516e609dc0318b810b0200dc20c8a8306be4ec201bc06308560ac401d837d009a00dc0a9802b03f206b201ac03301be027c005800308aa04ec23180352a4a275ca908b7704ee2dc40f9802b001a0694032c1af02c100d604f80bb0066115409d846307ee037c158842b062e0c7418f8003006a25b44e48c5b00c609dcad38b8501be227c0058dd31f5a35c47f18189051e1834199875b0ebe1bac1a187d3011651c46694035813e02ec0198455027610ac18e831f01be000c01a8945119e0eb4ad3806d12cd00d604f80bb0066115409d846314de000c01a8045a2aa23c42c7815d01c602b41174035813e063405d84550276118c06f82b1062e050c0318035150e46d49c591e7040a1d8430980c3033500d62318063031a07a413b8035007702440ab81870076454a01ac04d00e500ce06f809f0006287c5b68c57062e2d8c6128b6915de00cc2318b2508a204ea019cb69028609dc5b3401b81f20382008c01116d9005e01a8cc480230fe43088c1e801f426c022400b8022037c007813b013e29bc005906903664dac00b8fc11fb2006c620839f17fd006e2918b4e802f0044007813b0366002c9b5809f1832006c5f740118022027c007813b08c6000c00581cd01be29bc834802b00660244a9d801708d603740578fd88067002c015800f027606cc9b5809f0112118c06f80031f820e7c02c400b813e02240d9800f0276118c06f8003001a002c0198059012100ce00581b316f5002e008809f001a003c09d8463011206cc00580df00060244034806516e6289c1be831d1ce23ed44e2909b006604040b0898480d30244044804f81be01a2008c00f027602240d980df00060044027800d013e0244231805900ca01a60858b7680cb0034048805f050a2d8a02fc1950c96146c290825124ee0afa02ccb7f16de0df44408bbd2ab656ac13b8b78809f003c09d81b301be00ac04f8a6f20d2013c5b2945116fd013e015839f001e04ec0d9936b1f8101162198e1f01b100ce0ca87332152135a00dc39f1f81004604f80df17122a7c0d98b7b001e04ec1588a6f16d20044006812f005641a41cf88568023003c09d846301be2e240d98b7b01122dcc2bf86650006289c15b800b01220c741be831f138a3eac85e896900660a52007c0890366037c001800f0022003404f801300362db450f8b3716d221fc5b18a9706fa0c74027401b81be11545c4801108aa113c06f81b3001e027c00d8013001a002c04480030cc22cb454f8b73144e024414a82b70afe0c741be831f217a27144b4803388e6054c309401b813e06cc0098011032a003c0d980df1f562f5c0fd80df0366003c5eb8e99299a0d1c11a829e80272dec22a8b648023002c0d98011140e39c404e800f088a022406f8fc10066107c64b8fdb0442086c7b98ec5055e00940e78e75241e04440f280131d32510c7d58f4f02fe4d2a009c0df010a110c5eb810f1fb23eac6e784a9102d00460078445001606cc06f8fb51ce20eec7e083b71d9a11045eb8fd90af63b742ae8b6c801f006c00881b3001e004c022808901be3ed41dd8fc1025e0edc70f8441282a021445280651fb9006e0da81b3001e004c10d80250062065c00880fd0442022416484450016037c5038e71013a006c20f8f731d8a0abc14087350c564634794861b066a35b40c093e505ca3f6200dc09d00620b247b68ebf05021cd48c68f291ace4f947de841d066a05f408e8dc88027006c64b8a071f810046007809f00060732007c1b3059e003400180e5036a002c996821b15c5002e04480990022003c005809f0026016402f81970471017eaaf807b0036046409d8715086210cc30a91cd00d1016604c800b013e004c008808908c60e5467b401b9f6a0f046674013832e086c09182ec8017003c0d980df00160dc400d862b0996004a00dc00b06e2003c04f955f01be2f5c00880890366006c218846323b60164231843123b617f431684cd0b2e33ca02cc065002a078c806401b8016003c06f8011011206cc09d80130f5e387c1ee806a80270044005808900b1002e7da800b032a004404482388017037c0078bd71f56021c0d9808900224eec1078025051600c4910809f13fe0444aaf841b010a281c0878fc11b9e40f41aa818900162ae4182875d066a040c19b84571d621c2c09d4011801e027c4ff80db2abd003e051800f036604ec096801a801f02640d98011001a065404f87610276004c167800f0436006e66783c1077e3ed42a98fc0801f0bb40918147001e07140448123028e333c03a83c103b1004e008809f0ec204ec87380df03660fb400684a70036083c8dd80128037006c1d9805e8027037c05581c502ca05bc01280df1f5638ac7ee8dcf207a0a2c0c280b90846471c194830508ae0a72008c1b301be000c1db80a30022027c1f690e713f6004c0c98191039a017c107903d1fb2533406340138112000c9a28db719f100460a4809f0006073405280df1a9a27ec05181b3076e02240098011015233e405884a101d6171c9a691b28027) (q (ReplayFast.packedGroup 6 0x34004801b266e027c0118447007a244c01f890103d500fe06f809f0036003404180bf20b100f601980250036298a01dc0370012003400d8017266e00cc012809f05b600ec30e8a631cf2241201dc00d006e00ec1b8809f00360b6c0048035191a005c99b8033004a037c01182b308ea171c8b6934300562a244c28a350cc6298c2be858f0b3a32ec3d981d301da3aea01dc09f003601c467c4037801200d4006801b002e4cdc019802501be027c01182b114de118c02e84750b8e00dc2528d1d1a1e38c45318eba806f027c231801b05b6037c0068a6f20d20094203916d0106030c1534035801a002400d8017266e00cc01280df013e0ff42228a6f08c641a416d8535080e298c04182a7017e05044828989029500ce012809f003600340088017035e43141fe4031805a18440048a9e805f002447a402d800600b43088a26805b0c7416082c90c2e184434e8b81138a095ca97400181ea0002013c217000100960cf8000804706740004021843a000200fc2110001004605d8010803b06340ff40118022006e0b5800080230004083801b013e0714008817501aa007408a801b031a323416d9363003d007604f81c5003605d406f89ff28de439c00886310045006e0088c8d0006009404f81c501be002405589ff003605d4062886322ea0e4c010801d065636ca011c001031a068c2eb401da99245d4431818d0b1e37f432a9429003a0492010c001000645d40c683ef06a609e200fc025031a04e4a64401b813e439c0e28003116245d404f818d01ca0544a238a34802f041c00040118002027c0088107035d0046001905b013e34fc22a8c248017114c5734009821a0002002c00119f2060c004400181be027c0028001041602ec1158001001604d46468005000600440068096802317740024001802200040138cd28003002c00081a5001a000c146800b00660002008c01100160004037800b02760f04016800b000204ec00884c3034a154c4ff8035002d004601e800b0002069400180110062007c011802108c6006c2068d38803700b400540118016000401783bd077e04ec008802d0036002c001817b006b00f400581a5000604f467840118002002c01783bf0276006c1de803d0006118c01b80430dba1c0401a803b002205ec0984011801600bc1de8011005b05147dc40118002002c01783bd077e04ec00d81a508c600dc02186df0dd61b743808035007612fc1fb800311e600b4008831f00a90046000800b08c6101c15f840d0eca10ac38583f7034a35bc6b480111ae6060406483570ec610a201dc00b034a000c6e9813d1b8d00de01e800b142202542068130806b002c0d2800d094e0014164800301ee02dc072403190be04f440f402f801605147e2401b8016069400283452309004620d811f08d6029c6b94001800a002c008801b028a000200dc01b0023002c017802b002213c4018845502764dac0ad846314de10ac38594cf20d21e0c01a81e72686184409f40359cd639cc2548d9a80632e240158031073e2dea018c02b0022148c00584f1005e00ec00583b907163f0c03f947101a5004601781b7005e004407f81ba805f00140018096800b002c0a28005001600c426181a1005e00d4537885e806b00140058031034a451a018c00b000a048499b8004805f0014005812900060302013c1450015001600280ff191a4ae41498d31000a03fc64692b90526006e09a800a8033000c69f4017920a11544864013a51200a46e040058016006c0d2802b013e001400b80190016006c0d28105005e009c0098bad16dd009e29185a9073e009c5b9402f96ca4d6c5b1402786fa43e200bc0170121006e04f80170032024400d8b6502162d8a00dc0170122027c0028027003200bc00d803500622dec5b9831d0afe2714a4f8045165900c634e800308aa03cc09d805908c500be0018a23144200dc51380f306fa00fc22a87d8804f027c00b84f10015005e00b800b02ce00340028019013e00ac484890d0b52241200bc00b02ce003400c809f0006005c4ff83b7004e368c862881e804f002c0b38025813e06ba00bc00b002e503c00680190016059c00b815f027600947e2800b0776128c7dc40258276003400c800b02ce005c0af82d1000a1a7410d8221004a024c013802f001a002c0b3815f05a200c47b58d651d7a0ba4a388e7501ad00c6251800a805f002c2518fae804f00c41dd8dc91cd6359c7b68ebf02fa0ffc013828104d6459422687fa802f000c0058167001a001434e80191b4623ec00b813b103e0f0476a83b71ec6334466a8bd70d3e00ba00bc00d001600649b5800302ce368c002869d013e29bc21582b10e1641a400b87670d3e0232022c00d013e002c001806300ca14f2002c019000a00ac02280df16fd0116006804f0121001600c800b0006001402280df16fe28ac5bb8911056e15fc0b3809106fa09b2022ca9b11ea2a640b3935b0121001600280df1545001600c809f01be000c07884a716fe2db45158b77056e15fc0028117012201841cf80a11b9100d60058033801a069404d40198066037c001803500d2115400c925f119e3704a9283ad1c6e22041be811b1431006605d809f006601a422a813b14de00d401b8003008a02ec06f809f006601a422a813b056200d4001801918b6262c7d64019801600dc09d806b0856) (ReplayFast.packedGroup 5 0x2008c005026d003e04f801f054a0024001800701be003403b8a1f001e06342c785d70c0e289c5158a050cca115431e400f8006001c51180070012000c06f800d054a01dc513824b1455003600080df00060034004880317ae0eb474c400d800a091c0888a690a3e03a2000c00500064a84000800313ae00140018001022236dc1be801b2055000600180050222002407d800701be0064515809f143e1154033816908c606bc2158127212e00ac02b800f14461c2c10782370062017c752811300023842003c09f001a001c008801300122a7c004831719fe2a1c00a801d064a01ca00ec0050122395c015825100721154890880b1ac61eaa00ac005012201343788453151d004e00382c10012077a008c00700122a5a003c007001b044404f80df17122db422a82c1250e3704005800501be37048ba800d002636dc91d400d800a024406f8b31071a0de4813400b800a01942314007800e1e143d480050122397c015809f063e044416082c920ea126c1be800b0022146c12f825d22420032008c2510045003621c8961184a51fc13a827b25ba0b32005c00505820332003c09f000a024416081110042295c0158195001649a469f9155002a00340a98007146a0392006c0051fe20242005c0050122008452b802b062e420c33282c90582044400e88cf2a5e0034026800b0de1003600282510036003428d825f04ba398c350947f15e6181c008889b02c2118a011c01b0019007600280910042295c015831f21060444160801d004603bc841866522121a841928607006600b40138b7a80672a047318b79004f06e40a840238f4e420c6ff89670c162a0428d852100fa499c4fe8965191a549200ec665058200746ff824d07d61a8a010c005062e420c33280910582037c5b48c57184a2bbc0108b67036e09dc5b18b250a722d9494786070d460c940674021862e2bbc1608c572106199471d8325184a1e9c3cb802104624dd4a10857d0b4e2d8a010c005012222c40aa831301022c9200ec005048e147c072400d832a062c0294005802e001400690970039003600b800505a20034012801b025e16d46468179241e012c98d401d800a008400b82d104f6009c006800900364cdc01280df013e008ca64920f00f201ec536807f009641dc023801d00a200d40198a8b04a60c3a01ac01b082a47bc18840338036009400b8005241e012c83b800901be29b401082d104f6000c04f838f06da0d8c0474005801a002400d8017266e00cc0128035191a00dc01d8a63007a001404f891300864aec01f4043807a001400680030012037c04f801b05221d646c180611d760db495d80d0807b))) (q (ReplayFast.packedGroup 3 0x240008907000a001c06f891104ee085448540058002001c0048165120e23f404f8905000a024441492910f561f5c020400b88a64c94130890a8013000448640078002239c0e48001813e001406f8007000600340058001026e0024001832500ee28945138a2b00e600140488a1f118a013450b400b800a044400480df001602ac00180010562003c0b080e8801f0014003800301be05b40338a2a8017001c001800102220044007801b0016400a007c005088a05b491d80291b6d0036002800701be000c0048001036e00341a38077001e027c0098019072a005200cc11127590056231805a8027000c008800f209a) (q (ReplayFast.packedGroup 1 0x23cc488890d000e0e9400486650b4e06dc18f857d1216239c024809f0052241400588fc8013000401740078002000c3c740058002000c3c78001074a) (ReplayFast.packedGroup 0 0x25002e001406f80010006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40666 : (runProg 6 (evenMask 217) (s40666,get4 s40666 0) p40666).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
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
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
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
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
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
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3943 := (m.poolC true [44] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3959 := (m.poolC true [52] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4465 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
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
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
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
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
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
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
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
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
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
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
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
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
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
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h32 h36 h44 h52 h64 h66 h69 h74 h82 h84 h89 h96 h100 h120 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u20 := (R u84 Z970 84)
  have u94 := (R u30 Z1500 30)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have good : Claims4 f s40666 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3880,(R Z7785 u52 52),(R u1 Z5 1)⟩,⟨(R u84 Z944 84),Z5312,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R (R Z1945 u46 46) u54 54),Z5816,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R (R Z2769 u118 118) u125 125),(R Z7281 u52 52),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4442 u32 32) u96 96),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1135 7),Z5413,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2117 121),Z6788,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3069,Z7463,Z3069,Z3069⟩⟩,⟨⟨Z529,(R (R Z4829 u32 32) u96 96),Z529,Z529⟩,⟨(R u84 Z1440 84),Z5534,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2310,Z6869,Z2310,Z2310⟩,⟨Z3422,(R Z7578 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R u7 Z714 7),Z5193,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1729,(R (R (R Z5647 u32 32) u96 96) u120 120),Z1729,Z1729⟩,⟨(R u57 Z2512 57),Z7016,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3677,(R Z7703 u52 52),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3963 u120 120),(R Z7806 u52 52),(R u1 Z38 1)⟩,⟨(R u84 Z1015 84),(R (R Z5346 u32 32) u96 96),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R u7 Z1986 7),Z5848,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2862,(R Z7341 u52 52),Z2862,Z2862⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4466 u32 32) u96 96),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1174 71),(R (R Z5441 u32 32) u96 96),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u74 Z2171 74),Z6812,(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7483 u44 44),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u74 Z576 74),Z4866,(R u74 Z576 74),(R u74 Z576 74)⟩,⟨(R u62 (R u30 Z1520 30) 62),(R (R Z5599 u32 32) u96 96),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨Z2404,Z6906,Z2404,Z2404⟩,⟨Z3471,Z7605,Z3471,Z3471⟩⟩,⟨⟨(R u71 Z751 71),Z5216,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1776,Z5730,Z1776,Z1776⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z7198 u44 44),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3750,(R Z7729 u44 44),Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z4094,(R Z7827 u44 44),(R u36 Z159 36)⟩,⟨Z1053,Z5375,Z1053,Z1053⟩,⟨(R u71 Z2022 71),(R Z5867 u120 120),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z7385,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u74 (R u65 Z415 65) 74),Z4619,(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,⟨Z1288,Z5479,Z1288,Z1288⟩,⟨Z2223,Z6836,Z2223,Z2223⟩,⟨(R u128 (R u126 Z3293 126) 128),(R (R Z7525 u28 28) u82 82),(R u128 (R u126 Z3293 126) 128),(R u128 (R u126 Z3293 126) 128)⟩⟩,⟨⟨Z599,(R Z4901 u120 120),Z599,Z599⟩,⟨Z1595,(R (R Z5615 u32 32) u96 96),Z1595,Z1595⟩,⟨Z2438,(R (R Z6955 u44 44) u82 82),Z2438,Z2438⟩,⟨Z3522,(R Z7632 u52 52),Z3522,Z3522⟩⟩,⟨⟨(R Z805 u96 96),(R (R Z5242 u32 32) u96 96),(R Z805 u96 96),(R Z805 u96 96)⟩,⟨(R u36 Z1831 36),Z5760,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨Z2644,Z7243,Z2644,Z2644⟩,⟨Z3786,(R (R Z7750 u28 28) u44 44),Z3786,Z3786⟩⟩⟩,⟨⟨⟨Z289,Z4342,(R Z7848 u52 52),Z289⟩,⟨Z1079,Z5393,Z1079,Z1079⟩,⟨Z2071,Z6759,Z2071,Z2071⟩,⟨(R u57 Z3029 57),Z7438,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u74 (R Z487 u66 66) 74),Z4719,(R u74 (R Z487 u66 66) 74),(R u74 (R Z487 u66 66) 74)⟩,⟨Z1373,(R Z5506 u120 120),Z1373,Z1373⟩,⟨Z2274,Z6853,Z2274,Z2274⟩,⟨Z3353,(R (R Z7548 u44 44) u82 82),Z3353,Z3353⟩⟩,⟨⟨(R Z650 u69 69),(R (R Z4984 u32 32) u96 96),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R u65 Z1694 65),(R (R Z5631 u32 32) u96 96),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R Z6988 u44 44),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3611,Z7675,Z3611,Z3611⟩⟩,⟨⟨Z873,Z5285,Z873,Z873⟩,⟨Z1903,Z5788,Z1903,Z1903⟩,⟨Z2694,Z7265,Z2694,Z2694⟩,⟨Z3833,(R Z7767 u28 28),Z3833,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3884,(R Z7791 u44 44),(R u1 Z14 1)⟩,⟨(R u84 Z950 84),Z5320,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1954,Z5826,Z1954,Z1954⟩,⟨Z2826,(R Z7285 u52 52),Z2826,Z2826⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R (R Z4450 u32 32) u96 96),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R u7 Z1143 7),Z5426,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2125 121),Z6792,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z7469,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z541,(R (R Z4833 u32 32) u96 96),Z541,Z541⟩,⟨Z1461,Z5547,Z1461,Z1461⟩,⟨(R (R Z2319 u46 46) u61 61),Z6873,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3428,(R Z7590 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R u7 Z722 7),Z5201,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1746,(R (R (R Z5651 u32 32) u96 96) u120 120),Z1746,Z1746⟩,⟨(R u121 Z2538 121),Z7024,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3710,Z7707,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z3997 u32 32) u96 96),(R Z7812 u44 44),(R u1 Z45 1)⟩,⟨(R u84 (R Z1019 u82 82) 84),(R (R Z5350 u32 32) u96 96),(R u84 (R Z1019 u82 82) 84),(R u84 (R Z1019 u82 82) 84)⟩,⟨(R u7 Z1993 7),Z5853,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2866,(R Z7356 u28 28),Z2866,Z2866⟩⟩,⟨⟨(R u71 Z365 71),Z4558,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R Z1203 u20 20) u32 32),Z5460,(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨Z2207,(R Z6816 u52 52),Z2207,Z2207⟩,⟨(R u128 Z3242 128),(R Z7495 u82 82),(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩,⟨⟨Z581,Z4874,Z581,Z581⟩,⟨Z1565,(R (R Z5603 u32 32) u96 96),Z1565,Z1565⟩,⟨Z2412,(R Z6915 u52 52),Z2412,Z2412⟩,⟨Z3491,Z7612,Z3491,Z3491⟩⟩,⟨⟨Z769,Z5221,Z769,Z769⟩,⟨Z1791,Z5742,Z1791,Z1791⟩,⟨(R (R Z2610 u82 82) u122 122),(R Z7210 u82 82),(R (R Z2610 u82 82) u122 122),(R (R Z2610 u82 82) u122 122)⟩,⟨Z3758,(R Z7735 u28 28),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4223,(R Z7832 u52 52),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1060,(R Z5379 u120 120),Z1060,Z1060⟩,⟨Z2032,(R Z5872 u120 120),Z2032,Z2032⟩,⟨(R u57 Z2945 57),(R Z7392 u44 44),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4642,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1341,Z5489,Z1341,Z1341⟩,⟨Z2230,(R Z6841 u28 28),Z2230,Z2230⟩,⟨Z3319,(R (R (R Z7529 u28 28) u52 52) u82 82),Z3319,Z3319⟩⟩,⟨⟨Z625,(R (R Z4939 u32 32) u96 96),Z625,Z625⟩,⟨(R Z1602 u96 96),(R (R Z5619 u32 32) u96 96),(R Z1602 u96 96),(R Z1602 u96 96)⟩,⟨Z2443,(R Z6967 u44 44),Z2443,Z2443⟩,⟨Z3547,(R Z7641 u52 52),Z3547,Z3547⟩⟩,⟨⟨(R Z809 u96 96),(R (R Z5246 u32 32) u96 96),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨(R (R (R u36 Z1844 36) u44 44) u52 52),(R Z5765 u120 120),(R (R (R u36 Z1844 36) u44 44) u52 52),(R (R (R u36 Z1844 36) u44 44) u52 52)⟩,⟨Z2651,(R Z7250 u28 28),Z2651,Z2651⟩,⟨Z3803,(R Z7754 u28 28),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),(R (R Z4425 u32 32) u96 96),(R Z7852 u52 52),(R (R Z296 u66 66) u69 69)⟩,⟨(R u30 Z1087 30),Z5399,(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R Z2080 u120 120),Z6763,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u57 Z3033 57),(R Z7445 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u74 (R Z492 u66 66) 74),Z4749,(R u74 (R Z492 u66 66) 74),(R u74 (R Z492 u66 66) 74)⟩,⟨(R Z1389 u89 89),(R (R Z5511 u32 32) u96 96),(R Z1389 u89 89),(R Z1389 u89 89)⟩,⟨Z2281,Z6857,Z2281,Z2281⟩,⟨Z3372,(R Z7554 u82 82),Z3372,Z3372⟩⟩,⟨⟨(R u30 Z655 30),(R (R (R Z4988 u32 32) u96 96) u120 120),(R u30 Z655 30),(R u30 Z655 30)⟩,⟨(R u65 Z1701 65),(R (R (R Z5635 u32 32) u96 96) u120 120),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u128 Z2486 128),(R Z6995 u28 28),(R u128 Z2486 128),(R u128 Z2486 128)⟩,⟨Z3645,(R (R Z7683 u44 44) u52 52),Z3645,Z3645⟩⟩,⟨⟨(R Z885 u20 20),(R Z5289 u120 120),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1911,Z5794,Z1911,Z1911⟩,⟨(R (R Z2713 u100 100) u120 120),Z7269,(R (R Z2713 u100 100) u120 120),(R (R Z2713 u100 100) u120 120)⟩,⟨Z3840,Z7771,Z3840,Z3840⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z3923 u32 32) u96 96),(R Z7796 u52 52),(R u65 Z25 65)⟩,⟨(R u84 Z1001 84),Z5330,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R Z1972 u110 110),Z5833,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z2830,(R Z7292 u52 52),Z2830,Z2830⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4455 u32 32) u96 96),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1158 71),(R (R Z5433 u32 32) u96 96),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2136,(R Z6801 u82 82),Z2136,Z2136⟩,⟨Z3105,Z7474,Z3105,Z3105⟩⟩,⟨⟨Z546,(R (R Z4837 u32 32) u96 96),Z546,Z546⟩,⟨(R (R (R Z1496 u89 89) u94 94) u125 125),Z5559,(R (R (R Z1496 u89 89) u94 94) u125 125),(R (R (R Z1496 u89 89) u94 94) u125 125)⟩,⟨Z2339,Z6877,Z2339,Z2339⟩,⟨Z3439,(R Z7594 u28 28),Z3439,Z3439⟩⟩,⟨⟨(R u71 Z736 71),Z5206,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R Z1762 u66 66) u100 100),Z5711,(R (R Z1762 u66 66) u100 100),(R (R Z1762 u66 66) u100 100)⟩,⟨(R u121 Z2547 121),(R Z7031 u44 44),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3716,Z7713,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4018,(R Z7817 u52 52),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1023,Z5366,Z1023,Z1023⟩,⟨(R u71 Z2007 71),(R Z5857 u120 120),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R Z2875 u120 120),Z7364,(R Z2875 u120 120),(R Z2875 u120 120)⟩⟩,⟨⟨(R u71 Z369 71),Z4574,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u84 Z1209 84),Z5469,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R Z2213 u44 44),(R Z6827 u52 52),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R u128 Z3246 128),(R Z7506 u82 82),(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩,⟨⟨(R u74 Z585 74),Z4882,(R u74 Z585 74),(R u74 Z585 74)⟩,⟨(R Z1574 u32 32),(R (R Z5607 u32 32) u96 96),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2423,(R Z6936 u28 28),Z2423,Z2423⟩,⟨Z3500,(R Z7619 u44 44),Z3500,Z3500⟩⟩,⟨⟨Z780,Z5233,Z780,Z780⟩,⟨(R Z1813 u100 100),(R Z5751 u120 120),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2629,Z7222,Z2629,Z2629⟩,⟨Z3762,(R Z7742 u28 28),Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z247,Z4270,(R Z7837 u44 44),Z247⟩,⟨(R Z1070 u69 69),Z5383,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R u36 Z2042 36),Z6726,(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R u121 Z2956 121),(R (R Z7407 u44 44) u82 82),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u74 Z470 74),Z4654,(R u74 Z470 74),(R u74 Z470 74)⟩,⟨Z1360,Z5495,Z1360,Z1360⟩,⟨Z2237,(R Z6845 u28 28),Z2237,Z2237⟩,⟨Z3328,(R (R Z7537 u52 52) u82 82),Z3328,Z3328⟩⟩,⟨⟨Z632,(R Z4963 u120 120),Z632,Z632⟩,⟨Z1659,(R (R Z5623 u32 32) u96 96),Z1659,Z1659⟩,⟨Z2449,Z6976,Z2449,Z2449⟩,⟨Z3572,(R (R Z7650 u28 28) u52 52),Z3572,Z3572⟩⟩,⟨⟨(R u1 Z817 1),(R Z5265 u120 120),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1888,Z5777,Z1888,Z1888⟩,⟨Z2657,(R Z7254 u28 28),Z2657,Z2657⟩,⟨Z3823,(R (R Z7759 u28 28) u44 44),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u7 Z310 7),(R (R Z4430 u32 32) u96 96),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1105,Z5403,Z1105,Z1105⟩,⟨(R u57 Z2086 57),Z6774,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z3047 121),(R (R Z7449 u28 28) u44 44),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z503,Z4783,Z503,Z503⟩,⟨(R u84 Z1422 84),(R (R Z5515 u32 32) u96 96),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R Z2290 u100 100),(R Z6861 u52 52),(R Z2290 u100 100),(R Z2290 u100 100)⟩,⟨Z3378,(R Z7558 u82 82),Z3378,Z3378⟩⟩,⟨⟨Z680,Z5023,Z680,Z680⟩,⟨Z1712,(R (R Z5639 u32 32) u96 96),Z1712,Z1712⟩,⟨(R u128 Z2490 128),(R (R Z6999 u28 28) u52 52),(R u128 Z2490 128),(R u128 Z2490 128)⟩,⟨Z3656,(R Z7692 u28 28),Z3656,Z3656⟩⟩,⟨⟨(R Z890 u20 20),Z5296,(R Z890 u20 20),(R Z890 u20 20)⟩,⟨(R Z1921 u69 69),Z5800,(R Z1921 u69 69),(R Z1921 u69 69)⟩,⟨(R (R Z2741 u54 54) u61 61),Z7273,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3860,Z7776,Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3943,Z7800,(R u65 Z32 65)⟩,⟨(R u84 Z1005 84),(R (R Z5342 u32 32) u96 96),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨(R (R Z1976 u110 110) u118 118),(R Z5844 u120 120),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨Z2838,(R Z7322 u28 28),Z2838,Z2838⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4461 u32 32) u96 96),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1167 71),(R (R Z5437 u32 32) u96 96),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R (R Z2161 u10 10) u46 46) u58 58),(R Z6808 u28 28),(R (R (R Z2161 u10 10) u46 46) u58 58),(R (R (R Z2161 u10 10) u46 46) u58 58)⟩,⟨Z3117,Z7478,Z3117,Z3117⟩⟩,⟨⟨(R (R (R Z572 u10 10) u28 28) u44 44),Z4857,(R (R (R Z572 u10 10) u28 28) u44 44),(R (R (R Z572 u10 10) u28 28) u44 44)⟩,⟨(R u62 (R u30 Z1509 30) 62),Z5583,(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z6881 u52 52),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3446,Z7599,Z3446,Z3446⟩⟩,⟨⟨(R u71 Z745 71),Z5212,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u36 Z1766 36),Z5716,(R u36 Z1766 36),(R u36 Z1766 36)⟩,⟨Z2556,Z7182,Z2556,Z2556⟩,⟨Z3735,Z7720,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4042,(R Z7823 u44 44),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1047,Z5371,Z1047,Z1047⟩,⟨(R u71 Z2016 71),(R Z5861 u120 120),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z7375 u52 52),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u1 Z398 1),Z4607,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u57 Z1248 57),Z5474,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2219,Z6832,Z2219,Z2219⟩,⟨Z3256,(R Z7516 u82 82),Z3256,Z3256⟩⟩,⟨⟨Z589,(R Z4891 u120 120),Z589,Z589⟩,⟨Z1590,(R (R Z5611 u32 32) u96 96),Z1590,Z1590⟩,⟨Z2430,(R (R Z6949 u28 28) u82 82),Z2430,Z2430⟩,⟨Z3506,(R Z7625 u52 52),Z3506,Z3506⟩⟩,⟨⟨Z788,(R (R Z5238 u32 32) u96 96),Z788,Z788⟩,⟨Z1817,Z5755,Z1817,Z1817⟩,⟨(R Z2635 u52 52),(R Z7228 u28 28),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3778,(R (R Z7746 u28 28) u52 52),Z3778,Z3778⟩⟩⟩,⟨⟨⟨Z271,(R (R Z4318 u32 32) u96 96),(R Z7843 u44 44),Z271⟩,⟨(R Z1075 u69 69),Z5388,(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨(R u36 Z2049 36),Z6755,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R u57 Z3019 57),Z7418,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u74 Z478 74),Z4691,(R u74 Z478 74),(R u74 Z478 74)⟩,⟨(R Z1364 u28 28),Z5502,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2241,Z6849,Z2241,Z2241⟩,⟨Z3339,(R (R Z7542 u44 44) u82 82),Z3339,Z3339⟩⟩,⟨⟨Z644,(R (R Z4980 u32 32) u96 96),Z644,Z644⟩,⟨(R u1 Z1674 1),(R (R Z5627 u32 32) u96 96),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2453,Z6983,Z2453,Z2453⟩,⟨Z3602,Z7661,Z3602,Z3602⟩⟩,⟨⟨(R u65 Z853 65),Z5278,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1898,Z5784,Z1898,Z1898⟩,⟨Z2662,Z7258,Z2662,Z2662⟩,⟨Z3828,(R (R Z7763 u28 28) u44 44),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u71 Z321 71),(R (R Z4437 u32 32) u96 96),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R (R Z1127 u82 82) u94 94) u118 118),Z5408,(R (R (R Z1127 u82 82) u94 94) u118 118),(R (R (R Z1127 u82 82) u94 94) u118 118)⟩,⟨(R u57 Z2097 57),(R Z6783 u28 28),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z3057 121),Z7455,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z518,(R (R Z4813 u32 32) u96 96),Z518,Z518⟩,⟨Z1430,(R (R Z5519 u32 32) u96 96),Z1430,Z1430⟩,⟨(R Z2294 u100 100),(R Z6865 u44 44),(R Z2294 u100 100),(R Z2294 u100 100)⟩,⟨Z3385,(R (R Z7563 u44 44) u82 82),Z3385,Z3385⟩⟩,⟨⟨Z705,Z5045,Z705,Z705⟩,⟨(R u36 Z1723 36),(R (R Z5643 u32 32) u96 96),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R u128 Z2500 128),(R Z7007 u52 52),(R u128 Z2500 128),(R u128 Z2500 128)⟩,⟨Z3671,Z7697,Z3671,Z3671⟩⟩,⟨⟨(R Z938 u20 20),Z5308,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1925,Z5810,Z1925,Z1925⟩,⟨Z2761,Z7277,Z2761,Z2761⟩,⟨Z3864,Z7781,Z3864,Z3864⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3881,(R Z7787 u44 44),(R u1 Z6 1)⟩,⟨(R u84 Z945 84),Z5313,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R (R Z1948 u46 46) u54 54),Z5817,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R (R Z2770 u118 118) u125 125),Z7282,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4443 u32 32) u96 96),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1137 7),Z5414,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2119 121),(R Z6789 u44 44),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3071,(R Z7464 u44 44),Z3071,Z3071⟩⟩,⟨⟨Z535,(R (R Z4830 u32 32) u96 96),Z535,Z535⟩,⟨(R Z1443 u96 96),Z5538,(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨Z2313,(R Z6870 u44 44),Z2313,Z2313⟩,⟨Z3424,Z7582,Z3424,Z3424⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z5195 u32 32) u96 96),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1732,(R (R Z5648 u32 32) u96 96),Z1732,Z1732⟩,⟨(R u57 Z2518 57),(R Z7018 u44 44),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3696,Z7704,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3967,(R Z7808 u44 44),(R u1 Z39 1)⟩,⟨(R u84 Z1016 84),(R (R Z5347 u32 32) u96 96),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u7 Z1987 7),(R Z5850 u120 120),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2863,Z7347,Z2863,Z2863⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4467 u32 32) u96 96),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1175 71),(R (R Z5442 u32 32) u96 96),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u74 Z2177 74),Z6813,(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨(R (R Z3233 u61 61) u64 64),(R (R Z7484 u44 44) u52 52),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z577,Z4868,Z577,Z577⟩,⟨(R (R u30 Z1521 30) u32 32),(R (R Z5600 u32 32) u96 96),(R (R u30 Z1521 30) u32 32),(R (R u30 Z1521 30) u32 32)⟩,⟨Z2407,(R Z6907 u28 28),Z2407,Z2407⟩,⟨Z3472,Z7606,Z3472,Z3472⟩⟩,⟨⟨Z754,Z5218,Z754,Z754⟩,⟨Z1777,Z5736,Z1777,Z1777⟩,⟨Z2589,(R Z7203 u82 82),Z2589,Z2589⟩,⟨Z3754,(R Z7732 u52 52),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4201 u32 32) u96 96),(R (R Z7828 u44 44) u52 52),(R Z162 u20 20)⟩,⟨Z1054,Z5376,Z1054,Z1054⟩,⟨(R u71 Z2023 71),Z5868,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z2939 57),(R Z7386 u52 52),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u74 (R u65 Z418 65) 74),Z4630,(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,⟨(R u30 Z1293 30),Z5480,(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨Z2224,Z6838,Z2224,Z2224⟩,⟨(R u128 (R u126 Z3302 126) 128),(R (R Z7526 u28 28) u82 82),(R u128 (R u126 Z3302 126) 128),(R u128 (R u126 Z3302 126) 128)⟩⟩,⟨⟨Z620,Z4903,Z620,Z620⟩,⟨Z1597,(R (R Z5616 u32 32) u96 96),Z1597,Z1597⟩,⟨Z2439,(R (R Z6957 u52 52) u82 82),Z2439,Z2439⟩,⟨Z3524,Z7634,Z3524,Z3524⟩⟩,⟨⟨Z806,(R (R Z5243 u32 32) u96 96),Z806,Z806⟩,⟨(R (R (R u36 Z1839 36) u44 44) u52 52),Z5761,(R (R (R u36 Z1839 36) u44 44) u52 52),(R (R (R u36 Z1839 36) u44 44) u52 52)⟩,⟨Z2645,(R Z7244 u44 44),Z2645,Z2645⟩,⟨Z3787,(R Z7751 u28 28),Z3787,Z3787⟩⟩⟩,⟨⟨⟨Z293,Z4350,(R (R Z7849 u44 44) u52 52),Z293⟩,⟨(R u30 Z1081 30),(R Z5394 u120 120),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R (R Z2077 u100 100) u120 120),(R Z6760 u44 44),(R (R Z2077 u100 100) u120 120),(R (R Z2077 u100 100) u120 120)⟩,⟨(R u57 Z3030 57),Z7439,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u74 (R Z488 u66 66) 74),(R Z4727 u120 120),(R u74 (R Z488 u66 66) 74),(R u74 (R Z488 u66 66) 74)⟩,⟨Z1374,(R Z5507 u120 120),Z1374,Z1374⟩,⟨Z2275,(R Z6854 u52 52),Z2275,Z2275⟩,⟨Z3355,(R Z7549 u82 82),Z3355,Z3355⟩⟩,⟨⟨(R Z651 u69 69),(R (R Z4985 u32 32) u96 96),(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R u65 Z1695 65),(R (R Z5632 u32 32) u96 96),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2479 u44 44) u64 64),(R Z6990 u52 52),(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3613,(R Z7676 u52 52),Z3613,Z3613⟩⟩,⟨⟨Z882,Z5286,Z882,Z882⟩,⟨Z1905,Z5789,Z1905,Z1905⟩,⟨(R u84 Z2696 84),Z7266,(R u84 Z2696 84),(R u84 Z2696 84)⟩,⟨Z3835,(R (R Z7768 u28 28) u52 52),Z3835,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3885,(R (R Z7792 u44 44) u52 52),(R u1 Z15 1)⟩,⟨(R u84 Z952 84),Z5323,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1957,Z5828,Z1957,Z1957⟩,⟨Z2827,(R Z7287 u44 44),Z2827,Z2827⟩⟩,⟨⟨Z334,(R (R Z4451 u32 32) u96 96),Z334,Z334⟩,⟨(R u7 Z1146 7),Z5427,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2126 121),(R Z6798 u82 82),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R Z7470 u44 44),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z543,(R (R Z4834 u32 32) u96 96),Z543,Z543⟩,⟨Z1464,(R Z5548 u120 120),Z1464,Z1464⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6874 u44 44),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3430,(R Z7591 u28 28),Z3430,Z3430⟩⟩,⟨⟨(R u7 Z723 7),Z5202,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1755,(R (R Z5652 u32 32) u96 96),Z1755,Z1755⟩,⟨(R u121 Z2541 121),(R Z7025 u52 52),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3712,(R Z7708 u44 44),Z3712,Z3712⟩⟩⟩,⟨⟨⟨Z88,(R (R Z3998 u32 32) u96 96),(R (R Z7813 u44 44) u52 52),Z88⟩,⟨(R u84 (R Z1020 u82 82) 84),(R (R Z5351 u32 32) u96 96),(R u84 (R Z1020 u82 82) 84),(R u84 (R Z1020 u82 82) 84)⟩,⟨(R u7 Z1995 7),(R Z5854 u120 120),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R Z2872 u120 120),(R (R Z7358 u28 28) u44 44),(R Z2872 u120 120),(R Z2872 u120 120)⟩⟩,⟨⟨(R u71 Z366 71),Z4562,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1205 u20 20),(R Z5461 u120 120),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2209,Z6817,Z2209,Z2209⟩,⟨(R u128 Z3243 128),(R (R Z7497 u44 44) u82 82),(R u128 Z3243 128),(R u128 Z3243 128)⟩⟩,⟨⟨Z582,Z4875,Z582,Z582⟩,⟨Z1566,(R (R Z5604 u32 32) u96 96),Z1566,Z1566⟩,⟨Z2413,Z6920,Z2413,Z2413⟩,⟨Z3493,Z7613,Z3493,Z3493⟩⟩,⟨⟨Z771,(R (R Z5222 u32 32) u96 96),Z771,Z771⟩,⟨Z1803,Z5748,Z1803,Z1803⟩,⟨(R (R (R Z2611 u82 82) u118 118) u122 122),(R (R Z7211 u44 44) u82 82),(R (R (R Z2611 u82 82) u118 118) u122 122),(R (R (R Z2611 u82 82) u118 118) u122 122)⟩,⟨Z3759,(R (R Z7737 u28 28) u44 44),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4261 u32 32) u96 96),(R Z7833 u44 44),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1062,Z5380,Z1062,Z1062⟩,⟨Z2033,(R Z6721 u28 28),Z2033,Z2033⟩,⟨(R u57 Z2947 57),(R (R Z7393 u44 44) u52 52),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4646,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1352,(R Z5491 u120 120),Z1352,Z1352⟩,⟨Z2232,(R Z6842 u28 28),Z2232,Z2232⟩,⟨Z3321,(R Z7531 u82 82),Z3321,Z3321⟩⟩,⟨⟨Z628,Z4950,Z628,Z628⟩,⟨(R Z1603 u96 96),(R (R Z5620 u32 32) u96 96),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2444,(R Z6972 u28 28),Z2444,Z2444⟩,⟨Z3550,(R Z7646 u28 28),Z3550,Z3550⟩⟩,⟨⟨(R Z810 u96 96),Z5260,(R Z810 u96 96),(R Z810 u96 96)⟩,⟨Z1871,Z5766,Z1871,Z1871⟩,⟨Z2652,(R Z7251 u28 28),Z2652,Z2652⟩,⟨Z3805,(R (R Z7755 u28 28) u44 44),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),(R (R Z4426 u32 32) u96 96),(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨Z1088,(R Z5400 u120 120),Z1088,Z1088⟩,⟨(R (R Z2081 u100 100) u120 120),(R Z6769 u28 28),(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,⟨(R u57 Z3034 57),(R Z7446 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z493,(R (R Z4771 u32 32) u96 96),Z493,Z493⟩,⟨(R Z1390 u89 89),(R (R Z5512 u32 32) u96 96),(R Z1390 u89 89),(R Z1390 u89 89)⟩,⟨Z2284,Z6858,Z2284,Z2284⟩,⟨Z3373,(R (R Z7555 u52 52) u82 82),Z3373,Z3373⟩⟩,⟨⟨(R u30 Z660 30),(R (R Z4989 u32 32) u96 96),(R u30 Z660 30),(R u30 Z660 30)⟩,⟨(R u65 Z1703 65),(R (R Z5636 u32 32) u96 96),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2487,(R Z6996 u28 28),Z2487,Z2487⟩,⟨Z3649,(R Z7689 u28 28),Z3649,Z3649⟩⟩,⟨⟨(R Z886 u20 20),Z5290,(R Z886 u20 20),(R Z886 u20 20)⟩,⟨Z1914,Z5795,Z1914,Z1914⟩,⟨Z2719,(R Z7270 u52 52),Z2719,Z2719⟩,⟨Z3854,(R Z7772 u44 44),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3931,Z7797,(R u65 Z26 65)⟩,⟨(R u84 Z1002 84),Z5335,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R Z1973 u118 118),(R Z5835 u120 120),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z2831,Z7301,Z2831,Z2831⟩⟩,⟨⟨(R u7 Z338 7),(R (R (R Z4457 u32 32) u96 96) u120 120),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1161 71),(R (R Z5434 u32 32) u96 96),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R Z6802 u44 44) u82 82),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨(R u128 Z3114 128),(R Z7475 u44 44),(R u128 Z3114 128),(R u128 Z3114 128)⟩⟩,⟨⟨Z551,Z4852,Z551,Z551⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5563 u120 120),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z6878 u44 44),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3441,(R (R Z7595 u28 28) u52 52),Z3441,Z3441⟩⟩,⟨⟨(R u71 Z739 71),Z5207,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1763 u66 66),Z5712,(R Z1763 u66 66),(R Z1763 u66 66)⟩,⟨(R u121 Z2548 121),(R (R Z7032 u44 44) u52 52),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3719,(R Z7714 u44 44),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4022,Z7818,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1032,Z5367,Z1032,Z1032⟩,⟨(R u71 Z2010 71),Z5858,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R Z2876 u120 120),(R Z7366 u44 44),(R Z2876 u120 120),(R Z2876 u120 120)⟩⟩,⟨⟨(R u71 Z370 71),Z4586,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u84 Z1220 84),(R Z5470 u120 120),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R Z2214 u44 44),Z6828,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u128 Z3247 128),(R (R Z7510 u52 52) u82 82),(R u128 Z3247 128),(R u128 Z3247 128)⟩⟩,⟨⟨(R u74 Z586 74),Z4884,(R u74 Z586 74),(R u74 Z586 74)⟩,⟨(R Z1577 u32 32),(R (R Z5608 u32 32) u96 96),(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨Z2426,Z6940,Z2426,Z2426⟩,⟨Z3501,Z7620,Z3501,Z3501⟩⟩,⟨⟨(R Z782 u32 32),Z5234,(R Z782 u32 32),(R Z782 u32 32)⟩,⟨(R Z1814 u100 100),Z5752,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2632,(R Z7223 u44 44),Z2632,Z2632⟩,⟨Z3763,(R Z7743 u28 28),Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z268,Z4286,(R (R Z7838 u44 44) u52 52),Z268⟩,⟨(R Z1072 u69 69),Z5384,(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨Z2044,(R Z6727 u44 44),Z2044,Z2044⟩,⟨(R u121 Z2961 121),(R Z7413 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u74 Z472 74),(R Z4662 u120 120),(R u74 Z472 74),(R u74 Z472 74)⟩,⟨Z1361,(R Z5496 u120 120),Z1361,Z1361⟩,⟨Z2238,(R (R Z6846 u28 28) u52 52),Z2238,Z2238⟩,⟨Z3333,(R Z7538 u82 82),Z3333,Z3333⟩⟩,⟨⟨Z635,Z4964,Z635,Z635⟩,⟨(R u1 Z1663 1),(R (R Z5624 u32 32) u96 96),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2450,(R Z6978 u44 44),Z2450,Z2450⟩,⟨Z3574,Z7654,Z3574,Z3574⟩⟩,⟨⟨(R u1 Z819 1),Z5266,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1893,Z5778,Z1893,Z1893⟩,⟨Z2659,(R (R Z7255 u28 28) u52 52),Z2659,Z2659⟩,⟨Z3824,(R Z7760 u28 28),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u7 Z317 7),(R (R Z4431 u32 32) u96 96),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1123 u82 82) u94 94),(R Z5405 u120 120),(R (R Z1123 u82 82) u94 94),(R (R Z1123 u82 82) u94 94)⟩,⟨(R u57 Z2089 57),(R Z6775 u44 44),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z3048 121),(R Z7450 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z514,(R (R Z4786 u32 32) u96 96),Z514,Z514⟩,⟨Z1424,(R (R Z5516 u32 32) u96 96),Z1424,Z1424⟩,⟨Z2291,Z6862,Z2291,Z2291⟩,⟨Z3380,(R (R Z7559 u52 52) u82 82),Z3380,Z3380⟩⟩,⟨⟨(R u74 Z683 74),Z5027,(R u74 Z683 74),(R u74 Z683 74)⟩,⟨(R u36 Z1713 36),(R (R (R Z5640 u32 32) u96 96) u120 120),(R u36 Z1713 36),(R u36 Z1713 36)⟩,⟨(R u128 Z2497 128),(R Z7000 u28 28),(R u128 Z2497 128),(R u128 Z2497 128)⟩,⟨Z3658,(R (R Z7693 u28 28) u44 44),Z3658,Z3658⟩⟩,⟨⟨Z917,(R Z5304 u120 120),Z917,Z917⟩,⟨(R Z1922 u69 69),Z5803,(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z7274 u44 44),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3861,Z7777,Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3947,(R Z7801 u52 52),(R u65 Z33 65)⟩,⟨(R u84 Z1006 84),(R (R Z5343 u32 32) u96 96),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z1977,Z5845,Z1977,Z1977⟩,⟨Z2842,Z7326,Z2842,Z2842⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4462 u32 32) u96 96),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1169 71),(R (R Z5438 u32 32) u96 96),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R (R (R Z2162 u10 10) u44 44) u46 46) u58 58),Z6809,(R (R (R (R Z2162 u10 10) u44 44) u46 46) u58 58),(R (R (R (R Z2162 u10 10) u44 44) u46 46) u58 58)⟩,⟨(R Z3121 u122 122),(R Z7479 u44 44),(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨(R u74 Z573 74),Z4862,(R u74 Z573 74),(R u74 Z573 74)⟩,⟨(R u62 (R u30 Z1510 30) 62),(R Z5584 u120 120),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨Z2401,(R Z6883 u52 52),Z2401,Z2401⟩,⟨Z3447,(R Z7601 u44 44),Z3447,Z3447⟩⟩,⟨⟨(R u71 Z746 71),Z5213,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u36 Z1768 36),Z5721,(R u36 Z1768 36),(R u36 Z1768 36)⟩,⟨Z2560,(R Z7192 u28 28),Z2560,Z2560⟩,⟨Z3737,(R Z7723 u44 44),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4046,Z7824,(R u71 (R u65 Z127 65) 71)⟩,⟨Z1049,Z5372,Z1049,Z1049⟩,⟨(R u71 Z2018 71),Z5864,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z7377,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u1 Z401 1),(R Z4610 u120 120),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u57 Z1250 57),Z5475,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2220,Z6833,Z2220,Z2220⟩,⟨Z3257,(R (R Z7520 u52 52) u82 82),Z3257,Z3257⟩⟩,⟨⟨Z590,Z4892,Z590,Z590⟩,⟨Z1591,(R (R Z5612 u32 32) u96 96),Z1591,Z1591⟩,⟨Z2431,(R Z6950 u82 82),Z2431,Z2431⟩,⟨Z3517,(R Z7627 u44 44),Z3517,Z3517⟩⟩,⟨⟨Z795,(R (R Z5239 u32 32) u96 96),Z795,Z795⟩,⟨(R u36 Z1819 36),Z5757,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R Z2637 u52 52),Z7232,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3780,(R Z7747 u28 28),Z3780,Z3780⟩⟩⟩,⟨⟨⟨Z272,(R (R Z4319 u32 32) u96 96),(R (R Z7844 u44 44) u52 52),Z272⟩,⟨Z1076,Z5389,Z1076,Z1076⟩,⟨Z2050,Z6756,Z2050,Z2050⟩,⟨(R u57 Z3020 57),(R Z7419 u44 44),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u74 Z479 74),Z4702,(R u74 Z479 74),(R u74 Z479 74)⟩,⟨(R Z1365 u28 28),(R Z5503 u120 120),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2269,Z6850,Z2269,Z2269⟩,⟨Z3341,(R (R Z7544 u52 52) u82 82),Z3341,Z3341⟩⟩,⟨⟨(R Z646 u69 69),(R (R Z4981 u32 32) u96 96),(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R u1 Z1675 1),(R (R Z5628 u32 32) u96 96),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2454,Z6985,Z2454,Z2454⟩,⟨Z3608,Z7667,Z3608,Z3608⟩⟩,⟨⟨(R u65 Z856 65),Z5279,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1899,Z5785,Z1899,Z1899⟩,⟨Z2663,Z7259,Z2663,Z2663⟩,⟨Z3829,(R (R (R Z7764 u28 28) u44 44) u52 52),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u71 Z322 71),(R (R Z4438 u32 32) u96 96),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R (R Z1128 u82 82) u94 94) u118 118),(R Z5409 u120 120),(R (R (R Z1128 u82 82) u94 94) u118 118),(R (R (R Z1128 u82 82) u94 94) u118 118)⟩,⟨(R u57 Z2099 57),Z6785,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z3058 121),(R Z7457 u44 44),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z519,Z4822,Z519,Z519⟩,⟨(R u84 Z1434 84),(R (R Z5520 u32 32) u96 96),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2295,Z6866,Z2295,Z2295⟩,⟨Z3386,(R (R Z7566 u52 52) u82 82),Z3386,Z3386⟩⟩,⟨⟨(R u7 Z707 7),Z5052,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u36 Z1724 36),(R (R (R Z5644 u32 32) u96 96) u120 120),(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨(R Z2502 u110 110),Z7010,(R Z2502 u110 110),(R Z2502 u110 110)⟩,⟨Z3672,Z7698,Z3672,Z3672⟩⟩,⟨⟨(R Z940 u20 20),Z5309,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1928,Z5812,Z1928,Z1928⟩,⟨Z2764,Z7278,Z2764,Z2764⟩,⟨Z3866,Z7782,Z3866,Z3866⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3882,(R Z7789 u52 52),(R u1 Z12 1)⟩,⟨(R u84 Z947 84),(R (R Z5314 u32 32) u96 96),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R (R Z1950 u46 46) u54 54),Z5824,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R Z2771 u125 125),(R Z7283 u44 44),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4445 u32 32) u96 96),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1139 7),(R Z5416 u120 120),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2121 121),Z6790,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R Z7466 u52 52),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z538,(R (R Z4831 u32 32) u96 96),Z538,Z538⟩,⟨Z1447,(R Z5539 u120 120),Z1447,Z1447⟩,⟨(R (R Z2316 u46 46) u61 61),Z6871,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3425,(R Z7588 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R u7 Z719 7),Z5198,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1743,(R (R Z5649 u32 32) u96 96),Z1743,Z1743⟩,⟨(R u57 Z2524 57),Z7022,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3707,Z7705,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3971,Z7809,(R u1 Z41 1)⟩,⟨(R u84 (R Z1017 u82 82) 84),(R (R Z5348 u32 32) u96 96),(R u84 (R Z1017 u82 82) 84),(R u84 (R Z1017 u82 82) 84)⟩,⟨(R u7 Z1990 7),(R Z5851 u120 120),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2864,(R Z7354 u28 28),Z2864,Z2864⟩⟩,⟨⟨(R u71 Z363 71),Z4514,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1182,Z5454,Z1182,Z1182⟩,⟨(R (R Z2183 u110 110) u122 122),(R Z6814 u44 44),(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7488 u52 52),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z578,Z4869,Z578,Z578⟩,⟨Z1553,(R (R Z5601 u32 32) u96 96),Z1553,Z1553⟩,⟨Z2408,Z6911,Z2408,Z2408⟩,⟨Z3488,Z7607,Z3488,Z3488⟩⟩,⟨⟨Z758,(R Z5219 u120 120),Z758,Z758⟩,⟨Z1779,Z5738,Z1779,Z1779⟩,⟨(R (R Z2607 u118 118) u122 122),(R Z7204 u82 82),(R (R Z2607 u118 118) u122 122),(R (R Z2607 u118 118) u122 122)⟩,⟨Z3756,(R Z7733 u28 28),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),(R (R Z4202 u32 32) u96 96),(R Z7829 u44 44),(R u84 Z184 84)⟩,⟨Z1056,Z5377,Z1056,Z1056⟩,⟨Z2030,(R Z5869 u120 120),Z2030,Z2030⟩,⟨(R u57 Z2940 57),(R Z7388 u44 44),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u74 (R u65 Z422 65) 74),Z4635,(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,⟨(R (R (R Z1312 u10 10) u28 28) u58 58),(R Z5485 u120 120),(R (R (R Z1312 u10 10) u28 28) u58 58),(R (R (R Z1312 u10 10) u28 28) u58 58)⟩,⟨Z2225,(R Z6839 u28 28),Z2225,Z2225⟩,⟨(R u128 (R (R Z3315 u96 96) u120 120) 128),(R (R (R Z7527 u28 28) u44 44) u82 82),(R u128 (R (R Z3315 u96 96) u120 120) 128),(R u128 (R (R Z3315 u96 96) u120 120) 128)⟩⟩,⟨⟨Z621,(R (R Z4924 u32 32) u96 96),Z621,Z621⟩,⟨(R Z1600 u96 96),(R (R Z5617 u32 32) u96 96),(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨Z2440,(R Z6961 u28 28),Z2440,Z2440⟩,⟨Z3545,Z7636,Z3545,Z3545⟩⟩,⟨⟨(R Z807 u96 96),(R (R (R Z5244 u32 32) u96 96) u120 120),(R Z807 u96 96),(R Z807 u96 96)⟩,⟨(R (R (R u36 Z1842 36) u44 44) u52 52),Z5762,(R (R (R u36 Z1842 36) u44 44) u52 52),(R (R (R u36 Z1842 36) u44 44) u52 52)⟩,⟨Z2647,(R Z7248 u28 28),Z2647,Z2647⟩,⟨Z3789,(R (R Z7752 u28 28) u52 52),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),(R (R Z4370 u32 32) u96 96),(R Z7850 u44 44),(R (R Z294 u66 66) u69 69)⟩,⟨Z1082,Z5395,Z1082,Z1082⟩,⟨(R Z2078 u100 100),Z6761,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R u57 Z3031 57),(R Z7440 u44 44),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u74 (R Z490 u66 66) 74),Z4730,(R u74 (R Z490 u66 66) 74),(R u74 (R Z490 u66 66) 74)⟩,⟨Z1377,Z5508,Z1377,Z1377⟩,⟨Z2278,Z6855,Z2278,Z2278⟩,⟨Z3357,(R Z7552 u82 82),Z3357,Z3357⟩⟩,⟨⟨Z652,(R (R Z4986 u32 32) u96 96),Z652,Z652⟩,⟨(R u65 Z1698 65),(R (R Z5633 u32 32) u96 96),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),(R Z6993 u28 28),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨Z3620,Z7677,Z3620,Z3620⟩⟩,⟨⟨Z883,Z5287,Z883,Z883⟩,⟨Z1908,Z5790,Z1908,Z1908⟩,⟨(R u84 Z2701 84),Z7267,(R u84 Z2701 84),(R u84 Z2701 84)⟩,⟨Z3837,Z7769,Z3837,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3895,(R Z7793 u44 44),(R u1 Z16 1)⟩,⟨Z958,Z5325,Z958,Z958⟩,⟨Z1963,Z5830,Z1963,Z1963⟩,⟨Z2828,(R (R Z7288 u44 44) u52 52),Z2828,Z2828⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4453 u32 32) u96 96),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1148 7),Z5429,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2128 121),(R Z6799 u82 82),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u128 Z3102 128),Z7471,(R u128 Z3102 128),(R u128 Z3102 128)⟩⟩,⟨⟨Z544,(R (R (R Z4835 u32 32) u96 96) u120 120),Z544,Z544⟩,⟨Z1487,Z5553,Z1487,Z1487⟩,⟨Z2332,Z6875,Z2332,Z2332⟩,⟨Z3434,(R Z7592 u28 28),Z3434,Z3434⟩⟩,⟨⟨(R u7 Z725 7),Z5203,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1760 u66 66) u100 100),Z5708,(R (R Z1760 u66 66) u100 100),(R (R Z1760 u66 66) u100 100)⟩,⟨(R u121 Z2542 121),Z7026,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3713,(R Z7710 u52 52),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4010,(R Z7814 u44 44),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z1021 84),Z5363,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u7 Z1996 7),Z5855,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R Z2873 u120 120),(R Z7359 u28 28),(R Z2873 u120 120),(R Z2873 u120 120)⟩⟩,⟨⟨(R u71 Z367 71),Z4566,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1206 u32 32),Z5462,(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R Z2210 u44 44),(R Z6819 u28 28),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u128 Z3244 128),(R Z7503 u82 82),(R u128 Z3244 128),(R u128 Z3244 128)⟩⟩,⟨⟨(R u74 Z583 74),Z4876,(R u74 Z583 74),(R u74 Z583 74)⟩,⟨Z1571,(R (R (R Z5605 u32 32) u96 96) u120 120),Z1571,Z1571⟩,⟨Z2415,(R Z6922 u28 28),Z2415,Z2415⟩,⟨Z3495,(R Z7614 u44 44),Z3495,Z3495⟩⟩,⟨⟨Z776,Z5225,Z776,Z776⟩,⟨Z1805,Z5749,Z1805,Z1805⟩,⟨(R (R (R Z2612 u82 82) u118 118) u122 122),(R Z7217 u28 28),(R (R (R Z2612 u82 82) u118 118) u122 122),(R (R (R Z2612 u82 82) u118 118) u122 122)⟩,⟨Z3760,(R (R Z7739 u28 28) u52 52),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4262 u32 32) u96 96),Z7834,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1064,Z5381,Z1064,Z1064⟩,⟨(R u36 Z2036 36),Z6724,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7405 u82 82),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u74 Z467 74),Z4647,(R u74 Z467 74),(R u74 Z467 74)⟩,⟨Z1355,Z5492,Z1355,Z1355⟩,⟨Z2233,(R Z6843 u28 28),Z2233,Z2233⟩,⟨Z3325,(R Z7533 u82 82),Z3325,Z3325⟩⟩,⟨⟨Z629,(R (R Z4953 u32 32) u96 96),Z629,Z629⟩,⟨(R Z1604 u96 96),(R (R Z5621 u32 32) u96 96),(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨Z2446,Z6973,Z2446,Z2446⟩,⟨Z3560,(R Z7647 u28 28),Z3560,Z3560⟩⟩,⟨⟨Z811,Z5261,Z811,Z811⟩,⟨Z1879,Z5774,Z1879,Z1879⟩,⟨Z2655,(R Z7252 u28 28),Z2655,Z2655⟩,⟨Z3806,(R Z7756 u28 28),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u7 Z304 7),(R (R Z4427 u32 32) u96 96),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u30 Z1090 30),Z5401,(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨(R (R Z2082 u100 100) u120 120),Z6772,(R (R Z2082 u100 100) u120 120),(R (R Z2082 u100 100) u120 120)⟩,⟨(R u121 Z3045 121),(R Z7447 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z496,Z4780,Z496,Z496⟩,⟨(R Z1391 u89 89),(R (R Z5513 u32 32) u96 96),(R Z1391 u89 89),(R Z1391 u89 89)⟩,⟨Z2287,(R Z6859 u44 44),Z2287,Z2287⟩,⟨Z3375,(R Z7556 u82 82),Z3375,Z3375⟩⟩,⟨⟨(R u30 Z666 30),(R (R Z4990 u32 32) u96 96),(R u30 Z666 30),(R u30 Z666 30)⟩,⟨(R u65 Z1704 65),(R (R Z5637 u32 32) u96 96),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u128 Z2488 128),(R (R Z6997 u28 28) u44 44),(R u128 Z2488 128),(R u128 Z2488 128)⟩,⟨Z3651,(R Z7690 u28 28),Z3651,Z3651⟩⟩,⟨⟨(R Z887 u20 20),Z5291,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R Z1919 u69 69),Z5797,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨Z2735,Z7271,Z2735,Z2735⟩,⟨Z3858,(R Z7774 u52 52),Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3935,Z7798,(R u65 Z27 65)⟩,⟨(R u84 Z1003 84),Z5338,(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R (R Z1974 u110 110) u118 118),Z5841,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨Z2833,(R Z7303 u44 44),Z2833,Z2833⟩⟩,⟨⟨(R u7 Z339 7),(R (R (R Z4458 u32 32) u96 96) u120 120),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1163 71),(R (R Z5435 u32 32) u96 96),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R (R (R Z2159 u10 10) u44 44) u46 46) u58 58),(R Z6803 u82 82),(R (R (R (R Z2159 u10 10) u44 44) u46 46) u58 58),(R (R (R (R Z2159 u10 10) u44 44) u46 46) u58 58)⟩,⟨(R u128 Z3115 128),Z7476,(R u128 Z3115 128),(R u128 Z3115 128)⟩⟩,⟨⟨(R (R (R Z569 u10 10) u28 28) u44 44),Z4855,(R (R (R Z569 u10 10) u28 28) u44 44),(R (R (R Z569 u10 10) u28 28) u44 44)⟩,⟨(R (R (R Z1498 u89 89) u94 94) u125 125),Z5575,(R (R (R Z1498 u89 89) u94 94) u125 125),(R (R (R Z1498 u89 89) u94 94) u125 125)⟩,⟨(R (R Z2344 u110 110) u125 125),(R (R Z6879 u44 44) u52 52),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3443,(R Z7596 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R u71 Z740 71),Z5208,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R Z1764 u66 66) u100 100),(R Z5714 u120 120),(R (R Z1764 u66 66) u100 100),(R (R Z1764 u66 66) u100 100)⟩,⟨(R u121 Z2550 121),(R Z7036 u52 52),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3722,Z7718,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4030,Z7820,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1044,Z5368,Z1044,Z1044⟩,⟨(R u71 Z2012 71),Z5859,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2877,Z7367,Z2877,Z2877⟩⟩,⟨⟨Z386,Z4594,Z386,Z386⟩,⟨(R (R Z1232 u96 96) u120 120),Z5471,(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨Z2216,Z6830,Z2216,Z2216⟩,⟨Z3254,(R Z7513 u82 82),Z3254,Z3254⟩⟩,⟨⟨(R u74 Z587 74),(R Z4886 u120 120),(R u74 Z587 74),(R u74 Z587 74)⟩,⟨(R Z1578 u32 32),(R (R Z5609 u32 32) u96 96),(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨Z2428,Z6941,Z2428,Z2428⟩,⟨Z3503,(R Z7621 u52 52),Z3503,Z3503⟩⟩,⟨⟨(R Z783 u32 32),(R (R Z5236 u32 32) u96 96),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R Z1815 u100 100),Z5753,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2633,(R Z7225 u52 52),Z2633,Z2633⟩,⟨Z3775,(R (R Z7744 u28 28) u44 44),Z3775,Z3775⟩⟩⟩,⟨⟨⟨Z269,Z4306,(R Z7839 u44 44),Z269⟩,⟨(R Z1073 u69 69),Z5386,(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨(R u36 Z2047 36),Z6749,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125),Z7416,(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125),(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125)⟩⟩,⟨⟨(R u74 Z473 74),Z4666,(R u74 Z473 74),(R u74 Z473 74)⟩,⟨(R Z1362 u28 28),Z5498,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2239,(R Z6847 u28 28),Z2239,Z2239⟩,⟨Z3335,(R Z7540 u82 82),Z3335,Z3335⟩⟩,⟨⟨Z637,(R (R Z4966 u32 32) u96 96),Z637,Z637⟩,⟨(R u1 Z1666 1),(R (R Z5625 u32 32) u96 96),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2451,(R Z6980 u52 52),Z2451,Z2451⟩,⟨Z3575,(R Z7656 u44 44),Z3575,Z3575⟩⟩,⟨⟨(R u1 Z823 1),Z5267,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1894,Z5781,Z1894,Z1894⟩,⟨Z2660,(R Z7256 u28 28),Z2660,Z2660⟩,⟨Z3826,(R (R Z7761 u28 28) u52 52),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u71 Z319 71),(R (R Z4434 u32 32) u96 96),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R (R Z1124 u82 82) u94 94) u118 118),Z5406,(R (R (R Z1124 u82 82) u94 94) u118 118),(R (R (R Z1124 u82 82) u94 94) u118 118)⟩,⟨(R u57 Z2093 57),(R Z6777 u52 52),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z3055 121),(R (R Z7451 u28 28) u52 52),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z515,(R (R Z4800 u32 32) u96 96),Z515,Z515⟩,⟨(R u84 Z1428 84),(R (R Z5517 u32 32) u96 96),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R Z2292 u100 100),Z6863,(R Z2292 u100 100),(R Z2292 u100 100)⟩,⟨Z3382,(R (R Z7561 u44 44) u82 82),Z3382,Z3382⟩⟩,⟨⟨(R u74 Z689 74),Z5040,(R u74 Z689 74),(R u74 Z689 74)⟩,⟨(R u36 Z1715 36),(R (R Z5641 u32 32) u96 96),(R u36 Z1715 36),(R u36 Z1715 36)⟩,⟨Z2498,Z7003,Z2498,Z2498⟩,⟨Z3661,(R Z7694 u28 28),Z3661,Z3661⟩⟩,⟨⟨Z932,Z5306,Z932,Z932⟩,⟨(R Z1923 u69 69),(R Z5804 u120 120),(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨(R (R Z2744 u54 54) u61 61),Z7275,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3862,(R Z7778 u44 44),Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),Z3955,Z7803,(R (R (R u65 Z34 65) u66 66) u69 69)⟩,⟨(R u84 Z1013 84),(R (R Z5344 u32 32) u96 96),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u7 Z1981 7),Z5846,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2849,(R Z7333 u28 28),Z2849,Z2849⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4463 u32 32) u96 96),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1171 71),(R (R Z5439 u32 32) u96 96),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2164,Z6810,Z2164,Z2164⟩,⟨Z3211,Z7480,Z3211,Z3211⟩⟩,⟨⟨(R u74 Z574 74),Z4864,(R u74 Z574 74),(R u74 Z574 74)⟩,⟨(R u62 (R u30 Z1518 30) 62),Z5586,(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨Z2402,(R Z6903 u82 82),Z2402,Z2402⟩,⟨Z3469,(R Z7603 u52 52),Z3469,Z3469⟩⟩,⟨⟨(R u71 Z748 71),Z5214,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u36 Z1771 36),Z5723,(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z7196,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3738,(R Z7727 u44 44),Z3738,Z3738⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4069 u32 32) u96 96),(R Z7825 u52 52),Z141⟩,⟨Z1050,Z5373,Z1050,Z1050⟩,⟨(R u71 Z2019 71),Z5865,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R Z2902 u54 54) u64 64),Z7383,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u1 Z402 1),Z4614,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u57 Z1251 57),Z5476,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2221,Z6834,Z2221,Z2221⟩,⟨(R Z3263 u125 125),(R (R Z7523 u28 28) u82 82),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨Z591,Z4897,Z591,Z591⟩,⟨Z1592,(R (R Z5613 u32 32) u96 96),Z1592,Z1592⟩,⟨Z2432,(R Z6952 u82 82),Z2432,Z2432⟩,⟨Z3519,(R (R Z7628 u44 44) u52 52),Z3519,Z3519⟩⟩,⟨⟨Z797,(R (R Z5240 u32 32) u96 96),Z797,Z797⟩,⟨(R u36 Z1822 36),(R Z5758 u120 120),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2640,(R Z7238 u28 28),Z2640,Z2640⟩,⟨Z3782,(R Z7748 u28 28),Z3782,Z3782⟩⟩⟩,⟨⟨⟨Z287,Z4330,(R Z7845 u44 44),Z287⟩,⟨Z1077,Z5390,Z1077,Z1077⟩,⟨Z2054,Z6757,Z2054,Z2054⟩,⟨(R u57 Z3021 57),(R Z7421 u52 52),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u74 Z482 74),Z4706,(R u74 Z482 74),(R u74 Z482 74)⟩,⟨(R Z1366 u28 28),Z5504,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2271,Z6851,Z2271,Z2271⟩,⟨Z3351,(R Z7546 u82 82),Z3351,Z3351⟩⟩,⟨⟨(R Z647 u69 69),(R (R Z4982 u32 32) u96 96),(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R u65 Z1689 65),(R (R (R Z5629 u32 32) u96 96) u120 120),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2463,Z6986,Z2463,Z2463⟩,⟨Z3609,Z7673,Z3609,Z3609⟩⟩,⟨⟨(R (R Z859 u82 82) u89 89),Z5283,(R (R Z859 u82 82) u89 89),(R (R Z859 u82 82) u89 89)⟩,⟨Z1900,(R Z5786 u120 120),Z1900,Z1900⟩,⟨Z2664,(R Z7261 u44 44),Z2664,Z2664⟩,⟨Z3830,(R (R Z7765 u28 28) u44 44),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u71 Z327 71),(R (R Z4439 u32 32) u96 96),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1129,Z5411,Z1129,Z1129⟩,⟨(R u121 Z2112 121),Z6786,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z3059 121),(R Z7459 u52 52),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z522,(R (R Z4827 u32 32) u96 96),Z522,Z522⟩,⟨(R u84 Z1435 84),Z5532,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2306,(R Z6867 u52 52),Z2306,Z2306⟩,⟨Z3388,(R Z7568 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R u7 Z710 7),(R Z5054 u120 120),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u36 Z1726 36),(R (R Z5645 u32 32) u96 96),(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨Z2507,(R Z7012 u44 44),Z2507,Z2507⟩,⟨Z3674,Z7699,Z3674,Z3674⟩⟩,⟨⟨(R Z942 u20 20),(R Z5310 u120 120),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1931,(R Z5814 u120 120),Z1931,Z1931⟩,⟨(R (R Z2766 u118 118) u125 125),(R Z7279 u44 44),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,⟨Z3868,(R Z7783 u44 44),Z3868,Z3868⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3883,Z7790,(R u1 Z13 1)⟩,⟨(R u84 Z948 84),Z5318,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1951,(R Z5825 u120 120),Z1951,Z1951⟩,⟨Z2825,Z7284,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4447 u32 32) u96 96),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1141 7),(R (R Z5418 u32 32) u96 96),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2123 121),(R Z6791 u52 52),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z7468,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z540,(R (R Z4832 u32 32) u96 96),Z540,Z540⟩,⟨(R u30 Z1455 30),Z5544,(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6872 u52 52),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3427,(R Z7589 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R u7 Z720 7),Z5200,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1744,(R (R (R Z5650 u32 32) u96 96) u120 120),Z1744,Z1744⟩,⟨(R u121 Z2535 121),(R Z7023 u44 44),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3708,Z7706,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3990,(R Z7810 u52 52),(R u1 Z42 1)⟩,⟨(R u84 (R Z1018 u82 82) 84),(R (R (R Z5349 u32 32) u96 96) u120 120),(R u84 (R Z1018 u82 82) 84),(R u84 (R Z1018 u82 82) 84)⟩,⟨(R u7 Z1992 7),Z5852,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2865,(R Z7355 u28 28),Z2865,Z2865⟩⟩,⟨⟨(R u71 Z364 71),Z4530,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1198,Z5459,Z1198,Z1198⟩,⟨Z2189,Z6815,Z2189,Z2189⟩,⟨(R (R Z3235 u61 61) u64 64),(R (R Z7491 u28 28) u82 82),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z580,(R Z4873 u120 120),Z580,Z580⟩,⟨Z1564,(R (R Z5602 u32 32) u96 96),Z1564,Z1564⟩,⟨Z2409,(R Z6913 u44 44),Z2409,Z2409⟩,⟨Z3489,(R Z7608 u44 44),Z3489,Z3489⟩⟩,⟨⟨Z765,Z5220,Z765,Z765⟩,⟨Z1782,Z5741,Z1782,Z1782⟩,⟨(R (R (R Z2608 u82 82) u118 118) u122 122),(R Z7209 u82 82),(R (R (R Z2608 u82 82) u118 118) u122 122),(R (R (R Z2608 u82 82) u118 118) u122 122)⟩,⟨Z3757,(R Z7734 u28 28),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u100 100),(R (R Z4203 u32 32) u96 96),(R Z7830 u52 52),(R (R Z189 u66 66) u100 100)⟩,⟨Z1058,Z5378,Z1058,Z1058⟩,⟨(R u36 Z2031 36),Z5871,(R u36 Z2031 36),(R u36 Z2031 36)⟩,⟨(R u57 Z2941 57),(R Z7390 u52 52),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4638 u120 120),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R (R Z1336 u82 82) u89 89) u94 94) u122 122),Z5486,(R (R (R (R Z1336 u82 82) u89 89) u94 94) u122 122),(R (R (R (R Z1336 u82 82) u89 89) u94 94) u122 122)⟩,⟨Z2226,(R Z6840 u28 28),Z2226,Z2226⟩,⟨Z3317,(R (R Z7528 u28 28) u82 82),Z3317,Z3317⟩⟩,⟨⟨Z623,Z4935,Z623,Z623⟩,⟨(R Z1601 u96 96),(R (R Z5618 u32 32) u96 96),(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨Z2441,Z6965,Z2441,Z2441⟩,⟨Z3546,Z7637,Z3546,Z3546⟩⟩,⟨⟨(R Z808 u96 96),(R (R Z5245 u32 32) u96 96),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R (R (R u36 Z1843 36) u44 44) u52 52),Z5764,(R (R (R u36 Z1843 36) u44 44) u52 52),(R (R (R u36 Z1843 36) u44 44) u52 52)⟩,⟨Z2649,(R Z7249 u28 28),Z2649,Z2649⟩,⟨Z3801,(R Z7753 u28 28),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),(R (R Z4371 u32 32) u96 96),(R (R Z7851 u44 44) u52 52),(R (R Z295 u66 66) u69 69)⟩,⟨(R u30 Z1084 30),Z5396,(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨(R (R Z2079 u100 100) u120 120),(R Z6762 u52 52),(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,⟨(R u57 Z3032 57),(R Z7444 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u74 (R Z491 u66 66) 74),(R (R Z4738 u32 32) u96 96),(R u74 (R Z491 u66 66) 74),(R u74 (R Z491 u66 66) 74)⟩,⟨(R Z1388 u89 89),(R (R Z5510 u32 32) u96 96),(R Z1388 u89 89),(R Z1388 u89 89)⟩,⟨Z2280,Z6856,Z2280,Z2280⟩,⟨Z3359,(R (R Z7553 u44 44) u82 82),Z3359,Z3359⟩⟩,⟨⟨Z654,(R (R Z4987 u32 32) u96 96),Z654,Z654⟩,⟨(R u65 Z1700 65),(R (R Z5634 u32 32) u96 96),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2485,(R Z6994 u28 28),Z2485,Z2485⟩,⟨Z3642,(R Z7682 u44 44),Z3642,Z3642⟩⟩,⟨⟨Z884,Z5288,Z884,Z884⟩,⟨Z1909,(R Z5793 u120 120),Z1909,Z1909⟩,⟨(R u84 Z2707 84),(R Z7268 u44 44),(R u84 Z2707 84),(R u84 Z2707 84)⟩,⟨Z3839,Z7770,Z3839,Z3839⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3899,(R Z7794 u52 52),(R u1 Z18 1)⟩,⟨Z969,(R (R Z5327 u32 32) u96 96),Z969,Z969⟩,⟨(R (R Z1971 u110 110) u118 118),(R Z5832 u120 120),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨Z2829,(R Z7290 u52 52),Z2829,Z2829⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4454 u32 32) u96 96),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1149 7),(R (R Z5432 u32 32) u96 96),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2131,(R Z6800 u82 82),Z2131,Z2131⟩,⟨(R u128 Z3104 128),(R Z7472 u52 52),(R u128 Z3104 128),(R u128 Z3104 128)⟩⟩,⟨⟨Z545,(R (R Z4836 u32 32) u96 96),Z545,Z545⟩,⟨(R (R (R Z1495 u89 89) u94 94) u125 125),Z5557,(R (R (R Z1495 u89 89) u94 94) u125 125),(R (R (R Z1495 u89 89) u94 94) u125 125)⟩,⟨Z2336,(R Z6876 u52 52),Z2336,Z2336⟩,⟨Z3437,(R (R Z7593 u28 28) u44 44),Z3437,Z3437⟩⟩,⟨⟨(R u71 Z733 71),Z5204,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R Z1761 u66 66) u100 100),Z5710,(R (R Z1761 u66 66) u100 100),(R (R Z1761 u66 66) u100 100)⟩,⟨(R u121 Z2544 121),(R Z7027 u44 44),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3715,Z7712,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4014,(R Z7815 u52 52),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 (R Z1022 u82 82) 84),Z5365,(R u84 (R Z1022 u82 82) 84),(R u84 (R Z1022 u82 82) 84)⟩,⟨(R u7 Z1997 7),Z5856,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z2874 u120 120),(R (R Z7360 u28 28) u52 52),(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨(R u71 Z368 71),Z4570,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R Z1207 u20 20) u32 32),Z5467,(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,⟨(R Z2212 u44 44),Z6823,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u128 Z3245 128),(R Z7505 u82 82),(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩,⟨⟨(R u74 Z584 74),Z4881,(R u74 Z584 74),(R u74 Z584 74)⟩,⟨Z1572,(R (R Z5606 u32 32) u96 96),Z1572,Z1572⟩,⟨Z2417,Z6926,Z2417,Z2417⟩,⟨Z3498,Z7618,Z3498,Z3498⟩⟩,⟨⟨(R Z779 u32 32),Z5231,(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1808,(R Z5750 u120 120),Z1808,Z1808⟩,⟨Z2613,Z7221,Z2613,Z2613⟩,⟨Z3761,(R Z7741 u28 28),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4263 u32 32) u96 96),(R Z7835 u52 52),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1067,Z5382,Z1067,Z1067⟩,⟨(R u36 Z2041 36),Z6725,(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R u121 Z2955 121),(R Z7406 u82 82),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u74 Z469 74),Z4650,(R u74 Z469 74),(R u74 Z469 74)⟩,⟨Z1358,Z5494,Z1358,Z1358⟩,⟨Z2236,(R (R Z6844 u28 28) u44 44),Z2236,Z2236⟩,⟨Z3326,(R (R Z7535 u44 44) u82 82),Z3326,Z3326⟩⟩,⟨⟨Z631,Z4961,Z631,Z631⟩,⟨Z1605,(R (R (R Z5622 u32 32) u96 96) u120 120),Z1605,Z1605⟩,⟨Z2448,Z6975,Z2448,Z2448⟩,⟨Z3564,(R (R Z7648 u28 28) u44 44),Z3564,Z3564⟩⟩,⟨⟨(R u1 Z814 1),Z5263,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1885,(R Z5776 u120 120),Z1885,Z1885⟩,⟨Z2656,(R (R Z7253 u28 28) u44 44),Z2656,Z2656⟩,⟨Z3808,(R (R Z7757 u28 28) u52 52),Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u7 Z305 7),(R (R Z4429 u32 32) u96 96),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u30 Z1093 30),Z5402,(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨Z2083,Z6773,Z2083,Z2083⟩,⟨(R u121 Z3046 121),(R Z7448 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z499,Z4782,Z499,Z499⟩,⟨(R Z1393 u89 89),(R (R Z5514 u32 32) u96 96),(R Z1393 u89 89),(R Z1393 u89 89)⟩,⟨(R Z2289 u100 100),Z6860,(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨Z3376,(R (R Z7557 u44 44) u82 82),Z3376,Z3376⟩⟩,⟨⟨(R u74 Z679 74),Z5010,(R u74 Z679 74),(R u74 Z679 74)⟩,⟨Z1706,(R (R Z5638 u32 32) u96 96),Z1706,Z1706⟩,⟨Z2489,(R Z6998 u28 28),Z2489,Z2489⟩,⟨Z3653,(R Z7691 u28 28),Z3653,Z3653⟩⟩,⟨⟨(R Z888 u20 20),Z5294,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R Z1920 u69 69),(R Z5799 u120 120),(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨(R (R Z2740 u54 54) u61 61),Z7272,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3859,Z7775,Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3939,(R Z7799 u44 44),(R u65 Z31 65)⟩,⟨(R u84 Z1004 84),(R (R Z5341 u32 32) u96 96),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R (R Z1975 u110 110) u118 118),Z5843,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨Z2836,(R Z7314 u82 82),Z2836,Z2836⟩⟩,⟨⟨(R u7 Z340 7),(R (R (R Z4459 u32 32) u96 96) u120 120),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1165 71),(R (R Z5436 u32 32) u96 96),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R (R Z2160 u10 10) u44 44) u58 58),(R Z6805 u82 82),(R (R (R Z2160 u10 10) u44 44) u58 58),(R (R (R Z2160 u10 10) u44 44) u58 58)⟩,⟨(R u128 Z3116 128),(R Z7477 u52 52),(R u128 Z3116 128),(R u128 Z3116 128)⟩⟩,⟨⟨(R (R (R Z570 u10 10) u28 28) u44 44),(R Z4856 u120 120),(R (R (R Z570 u10 10) u28 28) u44 44),(R (R (R Z570 u10 10) u28 28) u44 44)⟩,⟨(R u62 (R u30 Z1507 30) 62),Z5582,(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z6880 u44 44),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3445,Z7597,Z3445,Z3445⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z5209 u32 32) u96 96),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1765,Z5715,Z1765,Z1765⟩,⟨(R u121 Z2551 121),(R Z7178 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3733,(R Z7719 u44 44),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4038 u120 120),Z7822,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1046,(R Z5370 u120 120),Z1046,Z1046⟩,⟨(R u71 Z2013 71),(R Z5860 u120 120),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2888,Z7372,Z2888,Z2888⟩⟩,⟨⟨Z387,Z4602,Z387,Z387⟩,⟨(R u57 Z1239 57),Z5472,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2217,Z6831,Z2217,Z2217⟩,⟨Z3255,(R Z7515 u82 82),Z3255,Z3255⟩⟩,⟨⟨(R u74 Z588 74),Z4888,(R u74 Z588 74),(R u74 Z588 74)⟩,⟨Z1579,(R (R Z5610 u32 32) u96 96),Z1579,Z1579⟩,⟨Z2429,(R Z6942 u44 44),Z2429,Z2429⟩,⟨Z3505,(R Z7623 u44 44),Z3505,Z3505⟩⟩,⟨⟨Z785,(R (R Z5237 u32 32) u96 96),Z785,Z785⟩,⟨(R Z1816 u100 100),Z5754,(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R Z2634 u52 52),Z7227,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3776,(R Z7745 u28 28),Z3776,Z3776⟩⟩⟩,⟨⟨⟨Z270,(R (R Z4317 u32 32) u96 96),Z7841,Z270⟩,⟨(R Z1074 u69 69),(R Z5387 u120 120),(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R u36 Z2048 36),(R Z6754 u28 28),(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨Z3018,Z7417,Z3018,Z3018⟩⟩,⟨⟨(R u74 Z476 74),Z4670,(R u74 Z476 74),(R u74 Z476 74)⟩,⟨(R Z1363 u28 28),Z5499,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2240,Z6848,Z2240,Z2240⟩,⟨Z3337,(R Z7541 u82 82),Z3337,Z3337⟩⟩,⟨⟨Z641,Z4977,Z641,Z641⟩,⟨(R u1 Z1672 1),(R (R Z5626 u32 32) u96 96),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2452,(R Z6982 u28 28),Z2452,Z2452⟩,⟨Z3579,(R Z7658 u52 52),Z3579,Z3579⟩⟩,⟨⟨(R u65 Z849 65),Z5277,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1895,Z5782,Z1895,Z1895⟩,⟨Z2661,Z7257,Z2661,Z2661⟩,⟨Z3827,(R Z7762 u28 28),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u71 Z320 71),(R (R Z4435 u32 32) u96 96),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1126 u94 94) u118 118),Z5407,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u57 Z2095 57),Z6780,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z3056 121),(R Z7452 u28 28),(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨Z517,Z4811,Z517,Z517⟩,⟨(R u84 Z1429 84),(R (R (R Z5518 u32 32) u96 96) u120 120),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R Z2293 u100 100),Z6864,(R Z2293 u100 100),(R Z2293 u100 100)⟩,⟨Z3384,(R (R (R Z7562 u44 44) u52 52) u82 82),Z3384,Z3384⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z5043,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1720,(R (R Z5642 u32 32) u96 96),Z1720,Z1720⟩,⟨(R u128 Z2499 128),(R Z7005 u44 44),(R u128 Z2499 128),(R u128 Z2499 128)⟩,⟨Z3663,(R (R Z7695 u28 28) u52 52),Z3663,Z3663⟩⟩,⟨⟨Z935,(R Z5307 u120 120),Z935,Z935⟩,⟨Z1924,(R Z5808 u120 120),Z1924,Z1924⟩,⟨Z2758,(R Z7276 u52 52),Z2758,Z2758⟩,⟨Z3863,(R Z7780 u52 52),Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3959,(R Z7804 u44 44),(R u1 Z36 1)⟩,⟨(R u84 Z1014 84),(R (R Z5345 u32 32) u96 96),(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨(R u7 Z1984 7),(R Z5847 u120 120),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2851,Z7337,Z2851,Z2851⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4465 u32 32) u96 96),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1172 71),(R (R (R Z5440 u32 32) u96 96) u120 120),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u74 Z2166 74),Z6811,(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨Z3231,(R Z7481 u52 52),Z3231,Z3231⟩⟩,⟨⟨(R u74 Z575 74),(R Z4865 u120 120),(R u74 Z575 74),(R u74 Z575 74)⟩,⟨(R u62 (R u30 Z1519 30) 62),(R (R Z5598 u32 32) u96 96),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨Z2403,Z6905,Z2403,Z2403⟩,⟨Z3470,Z7604,Z3470,Z3470⟩⟩,⟨⟨(R u71 Z749 71),Z5215,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u36 Z1773 36),(R Z5729 u120 120),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z7197,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3739,(R (R Z7728 u44 44) u52 52),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u36 Z156 36),(R (R Z4071 u32 32) u96 96),Z7826,(R u36 Z156 36)⟩,⟨Z1051,Z5374,Z1051,Z1051⟩,⟨(R u71 Z2021 71),(R Z5866 u120 120),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R Z2903 u52 52) u64 64),(R Z7384 u44 44),(R (R Z2903 u52 52) u64 64),(R (R Z2903 u52 52) u64 64)⟩⟩,⟨⟨(R u1 Z404 1),Z4618,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1256,Z5477,Z1256,Z1256⟩,⟨Z2222,(R Z6835 u44 44),Z2222,Z2222⟩,⟨(R u128 (R u126 Z3291 126) 128),(R (R Z7524 u28 28) u82 82),(R u128 (R u126 Z3291 126) 128),(R u128 (R u126 Z3291 126) 128)⟩⟩,⟨⟨Z597,Z4899,Z597,Z597⟩,⟨Z1594,(R (R (R Z5614 u32 32) u96 96) u120 120),Z1594,Z1594⟩,⟨Z2434,(R Z6953 u82 82),Z2434,Z2434⟩,⟨Z3521,(R Z7630 u52 52),Z3521,Z3521⟩⟩,⟨⟨Z799,(R (R Z5241 u32 32) u96 96),Z799,Z799⟩,⟨(R u36 Z1825 36),Z5759,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2642,Z7242,Z2642,Z2642⟩,⟨Z3784,(R Z7749 u28 28),Z3784,Z3784⟩⟩⟩,⟨⟨⟨Z288,Z4334,(R Z7846 u52 52),Z288⟩,⟨(R u30 Z1078 30),Z5391,(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨Z2058,Z6758,Z2058,Z2058⟩,⟨(R u57 Z3022 57),Z7428,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u74 Z485 74),(R Z4710 u120 120),(R u74 Z485 74),(R u74 Z485 74)⟩,⟨Z1372,Z5505,Z1372,Z1372⟩,⟨Z2272,(R Z6852 u44 44),Z2272,Z2272⟩,⟨Z3352,(R Z7547 u82 82),Z3352,Z3352⟩⟩,⟨⟨(R Z649 u69 69),(R (R Z4983 u32 32) u96 96),(R Z649 u69 69),(R Z649 u69 69)⟩,⟨(R u65 Z1692 65),(R (R Z5630 u32 32) u96 96),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z6987,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3610,(R Z7674 u44 44),Z3610,Z3610⟩⟩,⟨⟨Z871,Z5284,Z871,Z871⟩,⟨Z1902,(R Z5787 u120 120),Z1902,Z1902⟩,⟨Z2665,(R Z7263 u52 52),Z2665,Z2665⟩,⟨Z3831,(R (R Z7766 u28 28) u52 52),Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R u71 Z328 71),(R (R Z4441 u32 32) u96 96),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1132 7),(R Z5412 u120 120),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2115 121),Z6787,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z3060 121),Z7461,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z526,(R (R Z4828 u32 32) u96 96),Z526,Z526⟩,⟨Z1436,Z5533,Z1436,Z1436⟩,⟨Z2308,Z6868,Z2308,Z2308⟩,⟨Z3390,Z7572,Z3390,Z3390⟩⟩,⟨⟨(R u7 Z713 7),Z5056,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u36 Z1728 36),(R (R Z5646 u32 32) u96 96),(R u36 Z1728 36),(R u36 Z1728 36)⟩,⟨(R u57 Z2509 57),(R Z7014 u52 52),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3675,(R Z7701 u44 44),Z3675,Z3675⟩⟩,⟨⟨Z943,(R Z5311 u120 120),Z943,Z943⟩,⟨Z1937,(R Z5815 u120 120),Z1937,Z1937⟩,⟨(R (R Z2767 u118 118) u125 125),Z7280,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,⟨Z3875,Z7784,Z3875,Z3875⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40666 ok40666)
