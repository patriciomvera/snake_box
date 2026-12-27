import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1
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
private def s39093 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359067) (lf 7453160227091591118868) (lf 57349)) (node (lf 123708011454623) (lf 7527028272577902870556) (lf 123708011454623) (lf 123708011454623)) (node (lf 97322144410151951708749891) (lf 9150503894947532996662) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 15504007363) (lf 1130514566540247052) (lf 15504007363) (lf 15504007363))) (node (node (lf 352267) (lf 1035913685531148316) (lf 7231871359099246788634) (lf 352267)) (node (lf 1035927981061849222) (lf 1116978477548732444) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 58829979607107) (lf 126456320278586) (lf 58829979607107) (lf 58829979607107)) (node (lf 62129856929871) (lf 1130494776941264932) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 12013723795) (lf 864791188308672523) (lf 7453340383171314171946) (lf 12013723795)) (node (lf 12953395345) (lf 126455112319016) (lf 12953395345) (lf 12953395345)) (node (lf 131956429430928) (lf 9150548947436481200212) (lf 131956429430928) (lf 131956429430928)) (node (lf 16712106200) (lf 1130534361507938372) (lf 16712106200) (lf 16712106200))) (node (node (lf 85232590957989897410068490) (lf 116554944118795) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 8120705077) (lf 7822257255745224917044) (lf 8120705077) (lf 8120705077)) (node (lf 123709622509781) (lf 15704342628) (lf 123709622509781) (lf 123709622509781)) (node (lf 3522845) (lf 7674737322161552801800) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1204359) (lf 3506533) (lf 7674566191972782178324) (lf 1204359)) (node (lf 3422871587) (lf 7527082315773431414812) (lf 3422871587) (lf 3422871587)) (node (lf 5704884293) (lf 8634085132875273601078) (lf 5704884293) (lf 5704884293)) (node (lf 135805189808295) (lf 936830094608564244) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 112710479093893) (lf 1035920282600914984) (lf 7674755346455666966554) (lf 112710479093893)) (node (lf 92919873962120) (lf 7822230227550390878248) (lf 92919873962120) (lf 92919873962120)) (node (lf 1495239061920104460) (lf 116561118134336) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 958563) (lf 1103490771497566246) (lf 958563) (lf 958563))) (node (node (lf 12147925125) (lf 1080963975456096310) (lf 7674737351848366751806) (lf 12147925125)) (node (lf 12148170899) (lf 7084387488397454164012) (lf 12148170899) (lf 12148170899)) (node (lf 12544308436063486623812) (lf 128657088397396) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 3162371) (lf 1130525566220091472) (lf 3162371) (lf 3162371))) (node (node (lf 10478020865789331144716) (lf 128649974726663) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 94905178115550791936065562) (lf 9150503893848021368884) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 15101305045) (lf 138002266234954) (lf 15101305045) (lf 15101305045)) (node (lf 3195179) (lf 6272559594774731063308) (lf 3195179) (lf 3195179)))) (node (node (node (lf 2483134469) (lf 3252619) (lf 7453205264187376533526) (lf 2483134469)) (node (lf 55528894341157) (lf 7084387479601361141788) (lf 55528894341157) (lf 55528894341157)) (node (lf 98531217821735768159698950) (lf 136351656640566) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 991333) (lf 1130514567211335702) (lf 991333) (lf 991333))) (node (node (lf 81605370723245044590002182) (lf 1008900880973791243) (lf 8191102056431446442020) (lf 81605370723245044590002182)) (node (lf 1053936882281627786) (lf 8264979106917989695528) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 8117504253868195217548) (lf 9150620994035402981440) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2023603) (lf 1103490771766001706) (lf 2023603) (lf 2023603))) (node (node (lf 14429905047) (lf 1053944576446644282) (lf 8191291226307494019142) (lf 14429905047)) (node (lf 134152566636692) (lf 954857685714108460) (lf 134152566636692) (lf 134152566636692)) (node (lf 52232641470487) (lf 131955757547606) (lf 52232641470487) (lf 52232641470487)) (node (lf 3260681) (lf 7453160220494521352200) (lf 3260681) (lf 3260681))) (node (node (lf 2214846487) (lf 15033171979) (lf 2214846487) (lf 2214846487)) (node (lf 4094009373) (lf 9150593965840568942644) (lf 4094009373) (lf 4094009373)) (node (lf 123710025162911) (lf 1130511267736879112) (lf 123710025162911) (lf 123710025162911)) (node (lf 3522875) (lf 7231817308207136849932) (lf 3522875) (lf 3522875)))) (node (node (node (lf 319495) (lf 810733704162213916) (lf 7674755344256643710998) (lf 319495)) (node (lf 810742502202318980) (lf 8265060165114212745244) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 5973352517) (lf 963872581550260282) (lf 5973352517) (lf 5973352517)) (node (lf 130307900137643) (lf 1130517866014703642) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 14026940557) (lf 918833289358835764) (lf 7969759143044550311974) (lf 14026940557)) (node (lf 15906218149) (lf 116559507521576) (lf 15906218149) (lf 15906218149)) (node (lf 5436465229) (lf 13690945612) (lf 5436465229) (lf 5436465229)) (node (lf 8121147447) (lf 1130514569895690302) (lf 8121147447) (lf 8121147447))) (node (node (lf 118757994446996) (lf 12885426187) (lf 118757994446996) (lf 118757994446996)) (node (lf 105015642742935) (lf 11543543852) (lf 105015642742935) (lf 105015642742935)) (node (lf 8191327264458147414166) (lf 1080987063388242016) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3293461) (lf 8781397851398063046664) (lf 3293461) (lf 3293461))) (node (node (lf 12819095703) (lf 1080992562758418538) (lf 12819095703) (lf 12819095703)) (node (lf 864796144299327646) (lf 837769592289312822) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 123710025113761) (lf 666609718919331852) (lf 123710025113761) (lf 123710025113761)) (node (lf 3227975) (lf 7231979437793722482700) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 155659) (lf 3490139) (lf 7010456383720266088468) (lf 155659)) (node (lf 106113677893777) (lf 8855193845887406506012) (lf 106113677893777) (lf 106113677893777)) (node (lf 15235326147) (lf 954863183272247350) (lf 15235326147) (lf 15235326147)) (node (lf 6778560549) (lf 1130534357749841932) (lf 6778560549) (lf 6778560549))) (node (node (lf 1400971) (lf 1116978478823964700) (lf 8191102050933888303130) (lf 1400971)) (node (lf 2751782949) (lf 126454307012636) (lf 2751782949) (lf 2751782949)) (node (lf 99740291233317385788735498) (lf 131953878499386) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 132507192090855) (lf 1130511269615927332) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 46731190509573) (lf 954863185889493046) (lf 8781541985277836836906) (lf 46731190509573)) (node (lf 105564660367504) (lf 131952670539816) (lf 105564660367504) (lf 105564660367504)) (node (lf 5704933443) (lf 14227816532) (lf 5704933443) (lf 5704933443)) (node (lf 1007675) (lf 1103500669249847366) (lf 1007675) (lf 1007675))) (node (node (lf 711654513434574986) (lf 14228185172) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 1405189058061565992) (lf 9150422829054728552500) (lf 1405189058061565992) (lf 1405189058061565992)) (node (lf 15101272279) (lf 9150639029324633423974) (lf 15101272279) (lf 15101272279)) (node (lf 3277089) (lf 7674755336560062316552) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1335435) (lf 3457387) (lf 7453250299084138692628) (lf 1335435)) (node (lf 12013838499) (lf 8486313007608072929308) (lf 12013838499) (lf 12013838499)) (node (lf 117111747289283) (lf 1053942375477182518) (lf 117111747289283) (lf 117111747289283)) (node (lf 1108012517094375590) (lf 1130534358286712852) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 7526974222789667537028) (lf 1116985075893731368) (lf 7453223284083444187168) (lf 7526974222789667537028)) (node (lf 58827831877675) (lf 6863008542915004121128) (lf 58827831877675) (lf 58827831877675)) (node (lf 121510062301387) (lf 117660629778496) (lf 121510062301387) (lf 121510062301387)) (node (lf 811091) (lf 909818392448942118) (lf 811091) (lf 811091))) (node (node (lf 117108525670533) (lf 12214255627) (lf 7969903271426765963326) (lf 117108525670533)) (node (lf 12550824099) (lf 102266124582956) (lf 12550824099) (lf 12550824099)) (node (lf 121510599237843) (lf 117654455795798) (lf 121510599237843) (lf 121510599237843)) (node (lf 3227907) (lf 5460866824533992112136) (lf 3227907) (lf 3227907))) (node (node (lf 86322065875085) (lf 136348502523994) (lf 86322065875085) (lf 86322065875085)) (node (lf 1126004372998013082) (lf 8634031088580233429044) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 14832803997) (lf 1103463281693196296) (lf 14832803997) (lf 14832803997)) (node (lf 3375405) (lf 7453151215494289850380) (lf 3375405) (lf 3375405)))) (node (node (node (lf 10000343173) (lf 3375485) (lf 7305658333195195957270) (lf 10000343173)) (node (lf 95119098552483) (lf 8855274910680699322396) (lf 95119098552483) (lf 95119098552483)) (node (lf 126458200121478) (lf 8855301948771138011194) (lf 126458200121478) (lf 126458200121478)) (node (lf 8121098281) (lf 1130491477735243802) (lf 8121098281) (lf 8121098281))) (node (node (lf 1302663) (lf 1053936877918584843) (lf 7969849213937586257956) (lf 1302663)) (node (lf 1417261) (lf 7896071247040891846696) (lf 1417261) (lf 1417261)) (node (lf 8707854109071898083468) (lf 9150666030031676768320) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1859795) (lf 909820591472197674) (lf 1859795) (lf 1859795))) (node (node (lf 10805764245) (lf 1116994971498381370) (lf 10805764245) (lf 10805764245)) (node (lf 4228309015) (lf 9150548925446248644652) (lf 4228309015) (lf 4228309015)) (node (lf 103367511432038939215151174) (lf 131948912345178) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3244301) (lf 7453178234893030866952) (lf 3244301) (lf 3244301))) (node (node (lf 4228112411) (lf 131948912345099) (lf 4228112411) (lf 4228112411)) (node (lf 35738356244511) (lf 1116991671688265780) (lf 35738356244511) (lf 35738356244511)) (node (lf 123160269340830) (lf 1103492968507588616) (lf 123160269340830) (lf 123160269340830)) (node (lf 3277119) (lf 8781343810401557757964) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1368199) (lf 918820095219302428) (lf 6272613645666841002010) (lf 1368199)) (node (lf 88859811084653856798556166) (lf 112160655638556) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5973254153) (lf 102261293006906) (lf 5973254153) (lf 5973254153)) (node (lf 9224444023324234301610) (lf 1130493677161185312) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1319057) (lf 98965375369268) (lf 7453340380972290916390) (lf 1319057)) (node (lf 3154468903) (lf 1008898681950912552) (lf 3154468903) (lf 3154468903)) (node (lf 7583965261) (lf 1035940071327170636) (lf 7583965261) (lf 7583965261)) (node (lf 16712130791) (lf 1130534361105285182) (lf 16712130791) (lf 16712130791))) (node (node (lf 1269787) (lf 112159514902604) (lf 1269787) (lf 1269787)) (node (lf 1107989974220161190) (lf 9150666019036560490540) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 9076798001593970114710) (lf 9150621011627589025888) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3277079) (lf 7674611221371986198536) (lf 3277079) (lf 3277079))) (node (node (lf 1318945) (lf 15704612970) (lf 1318945) (lf 1318945)) (node (lf 105015844192414) (lf 102266795671606) (lf 105015844192414) (lf 105015844192414)) (node (lf 123709622460577) (lf 1130491476795719692) (lf 123709622460577) (lf 123709622460577)) (node (lf 3195211) (lf 7453367388276404027404) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 548899) (lf 3318163) (lf 7969687075554907602964) (lf 548899)) (node (lf 15100813457) (lf 6862963500321660567580) (lf 15100813457) (lf 15100813457)) (node (lf 14161633475) (lf 963870381855916086) (lf 14161633475) (lf 14161633475)) (node (lf 7449927719) (lf 1130491477332590612) (lf 7449927719) (lf 7449927719))) (node (node (lf 42334217707533) (lf 819747494782369803) (lf 7231979445490303877146) (lf 42334217707533)) (node (lf 2751766537) (lf 131951865233436) (lf 2751766537) (lf 2751766537)) (node (lf 1053954476615417994) (lf 9150503900445091135552) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16040935654) (lf 1103496268921569316) (lf 16040935654) (lf 16040935654))) (node (node (lf 10182981059645083369476) (lf 1008906381149601846) (lf 8781559999676346351658) (lf 10182981059645083369476)) (node (lf 1080969475229286544) (lf 8264952087519248678956) (lf 1080969475229286544) (lf 1080969475229286544)) (node (lf 14295916739) (lf 1035944469373681748) (lf 14295916739) (lf 14295916739)) (node (lf 958525) (lf 1130534361642156102) (lf 958525) (lf 958525))) (node (node (lf 1286173) (lf 117654455762955) (lf 1286173) (lf 1286173)) (node (lf 34638710399003) (lf 864790090541957172) (lf 34638710399003) (lf 34638710399003)) (node (lf 16711950553) (lf 136354877866086) (lf 16711950553) (lf 16711950553)) (node (lf 3227941) (lf 7969930263337716285448) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1597603) (lf 3309935) (lf 8191291198819703324692) (lf 1597603)) (node (lf 15235080355) (lf 6863008536317934354460) (lf 15235080355) (lf 15235080355)) (node (lf 112163408068740) (lf 8634112154473037873206) (lf 112163408068740) (lf 112163408068740)) (node (lf 8121016421) (lf 1130494776001740822) (lf 8121016421) (lf 8121016421))) (node (node (lf 139275) (lf 819749699509993516) (lf 7453340377673756033056) (lf 139275)) (node (lf 90068884478223274941366282) (lf 7896026211044618059816) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 121510062301381) (lf 1008911876358930496) (lf 121510062301381) (lf 121510062301381)) (node (lf 2023669) (lf 1130522264866586662) (lf 2023669) (lf 2023669))) (node (node (lf 1237015) (lf 954865381221548043) (lf 8781650082664010203198) (lf 1237015)) (node (lf 4094074901) (lf 8486367059599694495788) (lf 4094074901) (lf 4094074901)) (node (lf 9003002018649834406036) (lf 9150593984532266614870) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3293443) (lf 7453115184498247565320) (lf 3293443) (lf 3293443))) (node (node (lf 121506572181645) (lf 1138778) (lf 121506572181645) (lf 121506572181645)) (node (lf 4094124085) (lf 9150548929844295155764) (lf 4094124085) (lf 4094124085)) (node (lf 53332690034775) (lf 1130491476527284232) (lf 53332690034775) (lf 53332690034775)) (node (lf 3424565) (lf 8781316788803793485836) (lf 3424565) (lf 3424565)))) (node (node (node (lf 11074117765) (lf 3473789) (lf 7969759134248457289750) (lf 11074117765)) (node (lf 95119098552453) (lf 864776896402423836) (lf 95119098552453) (lf 95119098552453)) (node (lf 581701) (lf 8633995063081749282874) (lf 581701) (lf 581701)) (node (lf 61030076801099) (lf 1130496975293464602) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 2214731789) (lf 1116987274916986924) (lf 8191246171619522560036) (lf 2214731789)) (node (lf 1351112876580225060) (lf 9150449844055423057960) (lf 1351112876580225060) (lf 1351112876580225060)) (node (lf 7449747535) (lf 8855392030659290234956) (lf 7449747535) (lf 7449747535)) (node (lf 2007157) (lf 1130525563669954602) (lf 2007157) (lf 2007157))) (node (node (lf 14563942551) (lf 954868683447631936) (lf 14563942551) (lf 14563942551)) (node (lf 34638307680295) (lf 1080958476085837868) (lf 34638307680295) (lf 34638307680295)) (node (lf 122610110881943) (lf 1080990361923141722) (lf 122610110881943) (lf 122610110881943)) (node (lf 3211535) (lf 7453223270889304653832) (lf 3211535) (lf 3211535))) (node (node (lf 6375858207) (lf 1138788) (lf 6375858207) (lf 6375858207)) (node (lf 96111964126363120197550110) (lf 126455917625396) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 53332690018337) (lf 1130517864806744072) (lf 53332690018337) (lf 53332690018337)) (node (lf 3408193) (lf 7305631306099873546252) (lf 3408193) (lf 3408193)))) (node (node (node (lf 2751602697) (lf 963856091224653852) (lf 7453205266386399789082) (lf 2751602697)) (node (lf 100616656707747) (lf 1035913683048022044) (lf 100616656707747) (lf 100616656707747)) (node (lf 663561) (lf 1008908577824047162) (lf 663561) (lf 663561)) (node (lf 15906726093) (lf 1103489671583268896) (lf 15906726093) (lf 15906726093))) (node (node (lf 1543675923) (lf 1053941278180196404) (lf 7453376409769309945894) (lf 1543675923)) (node (lf 7449468967) (lf 8634085125178692206632) (lf 7449468967) (lf 7449468967)) (node (lf 132506252353741) (lf 9150621000632472748108) (lf 132506252353741) (lf 132506252353741)) (node (lf 16577781943) (lf 1130514570298343492) (lf 16577781943) (lf 16577781943))) (node (node (lf 50031738724379) (lf 1053954470104891403) (lf 50031738724379) (lf 50031738724379)) (node (lf 9076653868811560468630) (lf 7084369478396991160372) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 66526426882133) (lf 9150666047623862812768) (lf 66526426882133) (lf 66526426882133)) (node (lf 3195163) (lf 7674701293364533772296) (lf 3195163) (lf 3195163))) (node (node (lf 10625756950164884652048) (lf 16107266160) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 4362575905) (lf 8265006136212335362102) (lf 4362575905) (lf 4362575905)) (node (lf 1013431976446263456) (lf 1130496974353940492) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3490125) (lf 7453376395475658784780) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 1204357) (lf 3490145) (lf 7010483405318030360596) (lf 1204357)) (node (lf 1335331) (lf 8486276978811053899804) (lf 1335331) (lf 1335331)) (node (lf 5704818755) (lf 1035927976699183158) (lf 5704818755) (lf 5704818755)) (node (lf 131407143526599) (lf 1103489670777962516) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 81000834017446539126980612) (lf 92368305602600) (lf 8191210137324945391642) (lf 81000834017446539126980612)) (node (lf 11342766245) (lf 9150359772062875484200) (lf 11342766245) (lf 11342766245)) (node (lf 44535388921869) (lf 954868680830386240) (lf 44535388921869) (lf 44535388921869)) (node (lf 16175194349) (lf 1130496976098770982) (lf 16175194349) (lf 16175194349))) (node (node (lf 117110136283283) (lf 100064887078966) (lf 7674728344649111994430) (lf 117110136283283)) (node (lf 3959873587) (lf 7084369473998944649260) (lf 3959873587) (lf 3959873587)) (node (lf 963886882651390098) (lf 14227898452) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 2007277) (lf 1103503968053215306) (lf 2007277) (lf 2007277))) (node (node (lf 15944730714125) (lf 123154631229530) (lf 15944730714125) (lf 15944730714125)) (node (lf 32439015923739) (lf 8633941016587685855284) (lf 32439015923739) (lf 32439015923739)) (node (lf 50033349713947) (lf 136355548954736) (lf 50033349713947) (lf 50033349713947)) (node (lf 3227943) (lf 5682263784414951669772) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1409359877) (lf 3359091) (lf 7453178242589612261398) (lf 1409359877)) (node (lf 1351717) (lf 8486322014807327686684) (lf 1351717) (lf 1351717)) (node (lf 6912794691) (lf 9150639002936354357302) (lf 6912794691) (lf 6912794691)) (node (lf 843817) (lf 1103489670912180246) (lf 843817) (lf 843817))) (node (node (lf 253963) (lf 954857684640038923) (lf 8191237162221244547104) (lf 253963)) (node (lf 102815948431523) (lf 9150404808059149271080) (lf 102815948431523) (lf 102815948431523)) (node (lf 130306155323533) (lf 1035933474257403968) (lf 130306155323533) (lf 130306155323533)) (node (lf 2007219) (lf 855777395541000234) (lf 2007219) (lf 2007219))) (node (node (lf 84023517546408279781031942) (lf 102263641899066) (lf 8191291225207982391364) (lf 84023517546408279781031942)) (node (lf 99517816152213) (lf 918828888695078956) (lf 99517816152213) (lf 99517816152213)) (node (lf 1761367) (lf 126458199326806) (lf 1761367) (lf 1761367)) (node (lf 3383707) (lf 7453151213295266594824) (lf 3383707) (lf 3383707))) (node (node (lf 990878240020267148) (lf 1053965467436007520) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4362575917) (lf 1053941275965472820) (lf 4362575917) (lf 4362575917)) (node (lf 52232909938767) (lf 1103475376321282056) (lf 52232909938767) (lf 52232909938767)) (node (lf 3277113) (lf 5903651734897633214476) (lf 3277113) (lf 3277113)))) (node (node (node (lf 13221798021) (lf 100064886702087) (lf 7305793441184017317910) (lf 13221798021)) (node (lf 810742502202319010) (lf 8633941003393546321948) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 5436399625) (lf 8634031091878768312378) (lf 5436399625) (lf 5436399625)) (node (lf 13355992209000575549514) (lf 909811794976522266) (lf 13355992209000575549514) (lf 13355992209000575549514))) (node (node (lf 5436088337) (lf 819754091852234763) (lf 7969930278730879074340) (lf 5436088337)) (node (lf 11611234469) (lf 954855486019764264) (lf 11611234469) (lf 11611234469)) (node (lf 6375989319) (lf 9150548943038434689100) (lf 6375989319) (lf 6375989319)) (node (lf 958517) (lf 1130512370872401982) (lf 958517) (lf 958517))) (node (node (lf 14563844233) (lf 1053947873035026443) (lf 14563844233) (lf 14563844233)) (node (lf 65425170161687) (lf 123156845821996) (lf 65425170161687) (lf 65425170161687)) (node (lf 118211661586583) (lf 15704342618) (lf 118211661586583) (lf 118211661586583)) (node (lf 3178773) (lf 7453232278088559411208) (lf 3178773) (lf 3178773))) (node (node (lf 14966595743) (lf 1117019160754192486) (lf 14966595743) (lf 14966595743)) (node (lf 106115691405495) (lf 131953475846196) (lf 106115691405495) (lf 106115691405495)) (node (lf 1585320401457315872) (lf 1103512759717183496) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3547567) (lf 7305658327697637818380) (lf 3547567) (lf 3547567)))) (node (node (node (lf 756683911430455428) (lf 85770967482396) (lf 7453223280784909303834) (lf 756683911430455428)) (node (lf 819747502366670982) (lf 9150593952646429409308) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 50032947060803) (lf 1116994970223149114) (lf 50032947060803) (lf 50032947060803)) (node (lf 15906480301) (lf 1130514567882424352) (lf 15906480301) (lf 15906480301))) (node (node (lf 10134659219) (lf 12080021515) (lf 8191264187117543702566) (lf 10134659219)) (node (lf 16174653609) (lf 1080956277062664232) (lf 16174653609) (lf 16174653609)) (node (lf 131956429430988) (lf 136353133035596) (lf 131956429430988) (lf 131956429430988)) (node (lf 991351) (lf 972885279906660420) (lf 991351) (lf 991351))) (node (node (lf 85231410240267290920763402) (lf 963886877550231636) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 4362526761) (lf 8633895980591412068404) (lf 4362526761) (lf 4362526761)) (node (lf 6510288981) (lf 1080990361923141732) (lf 6510288981) (lf 6510288981)) (node (lf 3375389) (lf 7674728314962298044424) (lf 3375389) (lf 3375389))) (node (node (lf 106113677910173) (lf 6641584557038233780252) (lf 106113677910173) (lf 106113677910173)) (node (lf 1597507) (lf 9150449851752004452406) (lf 1597507) (lf 1597507)) (node (lf 7181475939) (lf 1130511268005314572) (lf 7181475939) (lf 7181475939)) (node (lf 3424597) (lf 7969930265536739541004) (lf 3424597) (lf 3424597)))))) (node (node (node (node (node (lf 90117) (lf 3391835) (lf 5903651739295679725588) (lf 90117)) (node (lf 10805813393) (lf 756690505345335324) (lf 10805813393) (lf 10805813393)) (node (lf 13356277955) (lf 112162400469046) (lf 13356277955) (lf 13356277955)) (node (lf 15504007331) (lf 1103496267310956556) (lf 15504007331) (lf 15504007331))) (node (node (lf 614411) (lf 1053928084040663068) (lf 7305658335394219212826) (lf 614411)) (node (lf 1384489) (lf 10469802012) (lf 1384489) (lf 1384489)) (node (lf 99739700883462732043010058) (lf 9150639005135377612858) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 62129856929839) (lf 1130496975964553252) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 12013756563) (lf 864791193341919286) (lf 7969849217236121141290) (lf 12013756563)) (node (lf 16174817449) (lf 9150638995239772962856) (lf 16174817449) (lf 16174817449)) (node (lf 1728595) (lf 117661971955796) (lf 1728595) (lf 1728595)) (node (lf 2056315) (lf 1130514570432561222) (lf 2056315) (lf 2056315))) (node (node (lf 102815008792731) (lf 1053958868151468043) (lf 102815008792731) (lf 102815008792731)) (node (lf 8120606761) (lf 837768492777685044) (lf 8120606761) (lf 8120606761)) (node (lf 136903762043093) (lf 1117024657037197412) (lf 136903762043093) (lf 136903762043093)) (node (lf 3178785) (lf 7969885227341442498568) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1335431) (lf 3539301) (lf 8191075026037589147668) (lf 1335431)) (node (lf 6644097059) (lf 7822230220953321111580) (lf 6644097059) (lf 6644097059)) (node (lf 6778626117) (lf 9150593966940080570422) (lf 6778626117) (lf 6778626117)) (node (lf 1108016365720846534) (lf 1130517865612050452) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 112711552835717) (lf 1053934681110429736) (lf 7969903251635556663322) (lf 112711552835717)) (node (lf 1400875) (lf 8633886966795087544360) (lf 1400875) (lf 1400875)) (node (lf 1495237412451287052) (lf 963875879414054976) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 958547) (lf 1130512369261789222) (lf 958547) (lf 958547))) (node (node (lf 14295408773) (lf 1116992772206690358) (lf 7969885257028256448574) (lf 14295408773)) (node (lf 12550856883) (lf 837764094731173932) (lf 12550856883) (lf 12550856883)) (node (lf 12544308436063486623764) (lf 9150666041026793046100) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 3187075) (lf 1130534362313244752) (lf 3187075) (lf 3187075))) (node (node (lf 10478020867438799912972) (lf 128649974726667) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 102816351084699) (lf 112162266251316) (lf 102816351084699) (lf 102816351084699)) (node (lf 15101305037) (lf 138004682154094) (lf 15101305037) (lf 15101305037)) (node (lf 3244331) (lf 7010429357724455305228) (lf 3244331) (lf 3244331)))) (node (node (node (lf 2483200005) (lf 3449251) (lf 7453223278585886048278) (lf 2483200005)) (node (lf 88253503491431971867082756) (lf 7527109337371195686940) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 127008023044291) (lf 864793389076840506) (lf 127008023044291) (lf 127008023044291)) (node (lf 8120999977) (lf 1130517865746268182) (lf 8120999977) (lf 8120999977))) (node (node (lf 1187979) (lf 94564711235595) (lf 7453250307880231714852) (lf 1187979)) (node (lf 1053944578930204810) (lf 837761896379007016) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 8707800064226900869260) (lf 126456722931776) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2056419) (lf 1130512369530224682) (lf 2056419) (lf 2056419))) (node (node (lf 100615985488019) (lf 1053944576715079738) (lf 100615985488019) (lf 100615985488019)) (node (lf 1499191) (lf 9150539918246993887276) (lf 1499191) (lf 1499191)) (node (lf 65427317907527) (lf 136353804124246) (lf 65427317907527) (lf 65427317907527)) (node (lf 3293449) (lf 5903651732698609958920) (lf 3293449) (lf 3293449))) (node (node (lf 4228128799) (lf 15033524320) (lf 4228128799) (lf 4228128799)) (node (lf 1564735) (lf 123157382692916) (lf 1564735) (lf 1564735)) (node (lf 15034212566) (lf 1103490769484300296) (lf 15034212566) (lf 15034212566)) (node (lf 3162431) (lf 7305604284502109274124) (lf 3162431) (lf 3162431)))) (node (node (node (lf 581639) (lf 819740903416971292) (lf 8191264178321450680342) (lf 581639)) (node (lf 1368103) (lf 8486421093999130017820) (lf 1368103) (lf 1368103)) (node (lf 663621) (lf 9150548933142830039098) (lf 663621) (lf 663621)) (node (lf 131407411765419) (lf 1130522264061280282) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 10805715081) (lf 954862082686615563) (lf 8781415882289246978086) (lf 10805715081)) (node (lf 15906218125) (lf 8265105207707556298792) (lf 15906218125) (lf 15906218125)) (node (lf 53331750412365) (lf 1008918473428697164) (lf 53331750412365) (lf 53331750412365)) (node (lf 7986798679) (lf 1130517868430622782) (lf 7986798679) (lf 7986798679))) (node (node (lf 118757323341960) (lf 12886040640) (lf 118757323341960) (lf 118757323341960)) (node (lf 135802505322663) (lf 9150620983040286703660) (lf 135802505322663) (lf 135802505322663)) (node (lf 9076798002144061571222) (lf 1117015860944076896) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3162391) (lf 7231889363602151653384) (lf 3162391) (lf 3162391))) (node (node (lf 14966579351) (lf 1117021359509012586) (lf 14966579351) (lf 14966579351)) (node (lf 105565935583414) (lf 837769592960401462) (lf 105565935583414) (lf 105565935583414)) (node (lf 123709890961617) (lf 1130484879725854732) (lf 123709890961617) (lf 123709890961617)) (node (lf 3260743) (lf 7453340366678639755276) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 286731) (lf 3539291) (lf 7231817312605183361044) (lf 286731)) (node (lf 123705863938193) (lf 9150341751067296202780) (lf 123705863938193) (lf 123705863938193)) (node (lf 13624729795) (lf 8486457137089800208438) (lf 13624729795) (lf 13624729795)) (node (lf 13134604253569890156580) (lf 1130485979774369812) (lf 13134604253569890156580) (lf 13134604253569890156580))) (node (node (lf 1663115) (lf 10470121500) (lf 7010528444612839030810) (lf 1663115)) (node (lf 2751782921) (lf 9150638988642703196188) (lf 2751782921) (lf 2751782921)) (node (lf 129206375243971) (lf 136351925076026) (lf 129206375243971) (lf 129206375243971)) (node (lf 131957436268774) (lf 1103490771363348516) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 46732801187861) (lf 963870384875814966) (lf 7674755355251759988778) (lf 46732801187861)) (node (lf 131952939434128) (lf 136350717116456) (lf 131952939434128) (lf 131952939434128)) (node (lf 6107619411) (lf 1008922871475208276) (lf 6107619411) (lf 6107619411)) (node (lf 2056427) (lf 1130522267014070342) (lf 2056427) (lf 2056427))) (node (node (lf 837756402579759242) (lf 14227767307) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 1405189058732671016) (lf 102266661453876) (lf 1405189058732671016) (lf 1405189058732671016)) (node (lf 16711885015) (lf 128658296356966) (lf 16711885015) (lf 16711885015)) (node (lf 3293473) (lf 7969903241739952013320) (lf 3293473) (lf 3293473)))) (node (node (node (lf 1597579) (lf 3506539) (lf 7231979442191768993812) (lf 1597579)) (node (lf 15235063971) (lf 8633886960198017777692) (lf 15235063971) (lf 15235063971)) (node (lf 117111747289221) (lf 1080963973644058678) (lf 117111747289221) (lf 117111747289221)) (node (lf 1108016365720617126) (lf 1130488178931875862) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 7527046280383705464964) (lf 11275395112) (lf 7453232291282698944544) (lf 7527046280383705464964)) (node (lf 32438747488291) (lf 7084369471799921393704) (lf 32438747488291) (lf 32438747488291)) (node (lf 114912724082829) (lf 105559827890240) (lf 114912724082829) (lf 114912724082829)) (node (lf 811059) (lf 1130514568285077542) (lf 811059) (lf 811059))) (node (node (lf 117110136348821) (lf 12214951990) (lf 8781560010671462629438) (lf 117110136348821)) (node (lf 12550824083) (lf 7527136367765052981292) (lf 12550824083) (lf 12550824083)) (node (lf 121510330785941) (lf 1053959967663145046) (lf 121510330785941) (lf 121510330785941)) (node (lf 3252619) (lf 5682227753418909384712) (lf 3252619) (lf 3252619))) (node (node (lf 88521223348365) (lf 136348770959450) (lf 88521223348365) (lf 88521223348365)) (node (lf 1126002723126591642) (lf 9150539922645040398388) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 14832738461) (lf 1130485978969063432) (lf 14832738461) (lf 14832738461)) (node (lf 3457325) (lf 7674512144379207122956) (lf 3457325) (lf 3457325)))) (node (node (node (lf 11074084997) (lf 3391869) (lf 7453232285785140805654) (lf 11074084997)) (node (lf 99517145063587) (lf 9150422815860589019164) (lf 99517145063587) (lf 99517145063587)) (node (lf 1035945575395639430) (lf 9150449853951027707962) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 925737) (lf 1130493676758532122) (lf 925737) (lf 925737))) (node (node (lf 86871083401350) (lf 1080958476085461003) (lf 8191210142822503530532) (lf 86871083401350)) (node (lf 33538124898341) (lf 8265006128515753967656) (lf 33538124898341) (lf 33538124898341)) (node (lf 5436465227) (lf 131954281152576) (lf 5436465227) (lf 5436465227)) (node (lf 1859763) (lf 1130514568553513002) (lf 1859763) (lf 1859763))) (node (node (lf 10134659209) (lf 12483354682) (lf 10134659209) (lf 10134659209)) (node (lf 3691307031) (lf 117659287601196) (lf 3691307031) (lf 3691307031)) (node (lf 103367511432038939215151126) (lf 136347495727194) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3260685) (lf 7969687068957837836296) (lf 3260685) (lf 3260685))) (node (node (lf 6375596059) (lf 136348502524004) (lf 6375596059) (lf 6375596059)) (node (lf 35738356211759) (lf 12080414772) (lf 35738356211759) (lf 35738356211759)) (node (lf 14967029918) (lf 909801899774525448) (lf 14967029918) (lf 14967029918)) (node (lf 3309887) (lf 6272613637970259607564) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1630343) (lf 954848891969896476) (lf 7010483408616565243930) (lf 1630343)) (node (lf 88859811120682653817520134) (lf 9150539909450900865052) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 565257) (lf 1053944574500356154) (lf 565257) (lf 565257)) (node (lf 9224435015574619766954) (lf 1130494776672829472) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 14027071633) (lf 1008905281906409524) (lf 7969849215037097885734) (lf 14027071633)) (node (lf 4228243499) (lf 1116985074618417192) (lf 4228243499) (lf 4228243499)) (node (lf 62128917192781) (lf 1080976068271964236) (lf 62128917192781) (lf 62128917192781)) (node (lf 16712130775) (lf 1103490773510832196) (lf 16712130775) (lf 16712130775))) (node (node (lf 32437673631771) (lf 1008918476045942860) (lf 32437673631771) (lf 32437673631771)) (node (lf 1107989974220161174) (lf 131952938975276) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1777753) (lf 126458870415456) (lf 1777753) (lf 1777753)) (node (lf 3293463) (lf 7231979435594699227144) (lf 3293463) (lf 3293463))) (node (node (lf 35736342732817) (lf 1117024658043895920) (lf 35736342732817) (lf 35736342732817)) (node (lf 1581121) (lf 7527136373262611120182) (lf 1581121) (lf 1581121)) (node (lf 1013431976714764496) (lf 1103472078054785036) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3260747) (lf 7674728317161321299980) (lf 3260747) (lf 3260747))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342687) (lf 8781343814799604269076) (lf 77978150488493595035746308)) (node (lf 15101075617) (lf 7084324429206577840156) (lf 15101075617) (lf 15101075617)) (node (lf 15235375299) (lf 963870382527004726) (lf 15235375299) (lf 15235375299)) (node (lf 7986798631) (lf 1130494775867523092) (lf 7986798631) (lf 7986798631))) (node (node (lf 42334217805837) (lf 819747500486737960) (lf 7305766421785276301338) (lf 42334217805837)) (node (lf 335909) (lf 136349911810076) (lf 335909) (lf 335909)) (node (lf 128656485138570) (lf 112163071557696) (lf 128656485138570) (lf 128656485138570)) (node (lf 1974385) (lf 1130517866685792292) (lf 1974385) (lf 1974385))) (node (node (lf 12147925139) (lf 1008906381418037302) (lf 7969930282029413957674) (lf 12147925139)) (node (lf 1466419) (lf 810742497637990444) (lf 1466419) (lf 1466419)) (node (lf 14295916691) (lf 1053958868151599188) (lf 14295916691) (lf 14295916691)) (node (lf 208915397509180) (lf 1103496271471706186) (lf 208915397509180) (lf 208915397509180))) (node (node (lf 18143888236565) (lf 1053959969609433174) (lf 18143888236565) (lf 18143888236565)) (node (lf 33539064422427) (lf 8265006135112823734324) (lf 33539064422427) (lf 33539064422427)) (node (lf 1117015867454570708) (lf 9150666053121420951658) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3309861) (lf 8191291192222633558024) (lf 3309861) (lf 3309861)))) (node (node (node (lf 7158066364012550996100) (lf 3408241) (lf 5903651740395191353366) (lf 7158066364012550996100)) (node (lf 12013887651) (lf 7084369465202851627036) (lf 12013887651) (lf 12013887651)) (node (lf 116561454579844) (lf 9150620988537844842550) (lf 116561454579844) (lf 116561454579844)) (node (lf 843877) (lf 1130496975025029142) (lf 843877) (lf 843877))) (node (node (lf 253969) (lf 837764098019508268) (lf 7969849211738563002400) (lf 253969)) (node (lf 90068884532267570048622602) (lf 8264961092519480180776) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 130306155323589) (lf 8634085138372831739968) (lf 130306155323589) (lf 130306155323589)) (node (lf 2056437) (lf 1130525563401519142) (lf 2056437) (lf 2056437))) (node (node (lf 10256632915856606773254) (lf 102263910252602) (lf 7674737355146901635140) (lf 10256632915856606773254)) (node (lf 3557072917) (lf 8633941012189639344172) (lf 3557072917) (lf 3557072917)) (node (lf 9002984002601856041108) (lf 123159664394326) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3318163) (lf 5682263782215928414216) (lf 3318163) (lf 3318163))) (node (node (lf 720662262378037388) (lf 123152013983755) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 4094124077) (lf 117659824472116) (lf 4094124077) (lf 4094124077)) (node (lf 53332690034767) (lf 1103472077786349576) (lf 53332690034767) (lf 53332690034767)) (node (lf 3473717) (lf 5682272791614206427148) (lf 3473717) (lf 3473717)))) (node (node (node (lf 13221601413) (lf 3506557) (lf 7305766419586253045782) (lf 13221601413)) (node (lf 99517145063557) (lf 8265006121918684200988) (lf 99517145063557) (lf 99517145063557)) (node (lf 4765294601) (lf 9150503897146556252218) (lf 4765294601) (lf 4765294601)) (node (lf 61030076801067) (lf 1130507970409906202) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 5435957261) (lf 11543830572) (lf 7674755351953225105444) (lf 5435957261)) (node (lf 1351112876580225036) (lf 105564391079976) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 5302214727) (lf 9150539935839179931724) (lf 5302214727) (lf 5302214727)) (node (lf 991349) (lf 1130534359763107882) (lf 991349) (lf 991349))) (node (node (lf 14563860617) (lf 105562445135936) (lf 14563860617) (lf 14563860617)) (node (lf 34638307680279) (lf 1116987273641672748) (lf 34638307680279) (lf 34638307680279)) (node (lf 135804250415303) (lf 1117019159478976602) (lf 135804250415303) (lf 135804250415303)) (node (lf 3244303) (lf 6272640657369000624136) (lf 3244303) (lf 3244303))) (node (node (lf 10805829787) (lf 1053968765970890854) (lf 10805829787) (lf 10805829787)) (node (lf 11732417495893935505438) (lf 9150639001836842729524) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 53332689952801) (lf 1103500665089097736) (lf 53332689952801) (lf 53332689952801)) (node (lf 3440961) (lf 7453205258689818394636) (lf 3440961) (lf 3440961)))) (node (node (node (lf 9740061023700435124228) (lf 963856087935844363) (lf 7969714100451206758426) (lf 9740061023700435124228)) (node (lf 127004935774371) (lf 1053928081825939484) (lf 127004935774371) (lf 127004935774371)) (node (lf 729097) (lf 9150593969139103825978) (lf 729097) (lf 729097)) (node (lf 15906726061) (lf 1130511269347491872) (lf 15906726061) (lf 15906726061))) (node (node (lf 1812111379) (lf 1080962875944468532) (lf 8191246172719034187814) (lf 1812111379)) (node (lf 7449600047) (lf 123156577386536) (lf 7449600047) (lf 7449600047)) (node (lf 123709085556881) (lf 9150639015030982262860) (lf 123709085556881) (lf 123709085556881)) (node (lf 16577650871) (lf 1103496271069052996) (lf 16577650871) (lf 16577650871))) (node (node (lf 32437673615379) (lf 1053954472319729740) (lf 32437673615379) (lf 32437673615379)) (node (lf 4362526773) (lf 7822239241346715402292) (lf 4362526773) (lf 4362526773)) (node (lf 6510288983) (lf 131956428636256) (lf 6510288983) (lf 6510288983)) (node (lf 3244315) (lf 7969849198544423469064) (lf 3244315) (lf 3244315))) (node (node (lf 87046201075363972919820304) (lf 16644104312) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 1441187619047702560) (lf 864791190724673590) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 1013430876934635680) (lf 855760903269236748) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3539277) (lf 7674737324360576057356) (lf 3539277) (lf 3539277))))) (node (node (node (node (lf 1335429) (lf 3514795) (lf 7231844334202947633172) (lf 1335429)) (node (lf 2617548835) (lf 9150359765465805717532) (lf 2617548835) (lf 2617548835)) (node (lf 6778560579) (lf 1053942375477100598) (lf 6778560579) (lf 6778560579)) (node (lf 127008828350631) (lf 1130512368053829652) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 81000834017453136196747268) (lf 1008898684836642856) (lf 7453367395972985421850) (lf 81000834017453136196747268)) (node (lf 92919941079177) (lf 94569274638376) (lf 92919941079177) (lf 92919941079177)) (node (lf 42336231399437) (lf 8486457142587358347328) (lf 42336231399437) (lf 42336231399437)) (node (lf 16175194321) (lf 1130507971215212582) (lf 16175194321) (lf 16175194321))) (node (node (lf 10537312389) (lf 1035927978913873974) (lf 7969876249829001691198) (lf 10537312389)) (node (lf 12282405043) (lf 8264961094718503436332) (lf 12282405043) (lf 12282405043)) (node (lf 1744981) (lf 9150621005030519259220) (lf 1744981) (lf 1744981)) (node (lf 2007261) (lf 1130525565817438282) (lf 2007261) (lf 2007261))) (node (node (lf 18143888187405) (lf 6711623691) (lf 18143888187405) (lf 18143888187405)) (node (lf 94905178124558541550665770) (lf 8855301945472603127860) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 12765696389844703002698) (lf 137999045009434) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3260711) (lf 5903624713299868942348) (lf 3260711) (lf 3260711)))) (node (node (node (lf 2483101701) (lf 3424627) (lf 8191048005539336503318) (lf 2483101701)) (node (lf 29140078370853) (lf 8633895967397272535068) (lf 29140078370853) (lf 29140078370853)) (node (lf 6912860231) (lf 128655075131446) (lf 6912860231) (lf 6912860231)) (node (lf 8121098341) (lf 1130511268676403222) (lf 8121098341) (lf 8121098341))) (node (node (lf 385035) (lf 94564040146951) (lf 7453376406470775062560) (lf 385035)) (node (lf 129205167038635) (lf 100066832859176) (lf 129205167038635) (lf 129205167038635)) (node (lf 121509793800333) (lf 1080969471202197568) (lf 121509793800333) (lf 121509793800333)) (node (lf 2056439) (lf 1130507971483648042) (lf 2056439) (lf 2056439))) (node (node (lf 12282159251) (lf 102261292744715) (lf 8191327254005001420868) (lf 12282159251)) (node (lf 134152566751396) (lf 8486421102795223040044) (lf 134152566751396) (lf 134152566751396)) (node (lf 52232775720983) (lf 9150639020528540401750) (lf 52232775720983) (lf 52232775720983)) (node (lf 3178761) (lf 6124994647185017716744) (lf 3178761) (lf 3178761))) (node (node (lf 990879889489035404) (lf 1080987065200279648) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 4362575901) (lf 1116991671688183860) (lf 4362575901) (lf 4362575901)) (node (lf 105784551419033653416149022) (lf 1130496974085505032) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3309881) (lf 6125012663782550487052) (lf 3309881) (lf 3309881)))) (node (node (node (lf 7231862348606289805445) (lf 102263909990407) (lf 7453367393773962166294) (lf 7231862348606289805445)) (node (lf 774711505958748292) (lf 8855301932278463594524) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 729159) (lf 9150539925943575281722) (lf 729159) (lf 729159)) (node (lf 13355992209000575352874) (lf 1103492969715548186) (lf 13355992209000575352874) (lf 13355992209000575352874))) (node (node (lf 9731940489) (lf 819754097556504628) (lf 8191291207615796346916) (lf 9731940489)) (node (lf 11611234445) (lf 954855486690852904) (lf 11611234445) (lf 11611234445)) (node (lf 7449731143) (lf 117661435084876) (lf 7449731143) (lf 7449731143)) (node (lf 2040053) (lf 909831586185822270) (lf 2040053) (lf 2040053))) (node (node (lf 14563942537) (lf 1053947875249963072) (lf 14563942537) (lf 14563942537)) (node (lf 105015642841255) (lf 1035922479141126188) (lf 105015642841255) (lf 105015642841255)) (node (lf 135804653068487) (lf 1117024657037197402) (lf 135804653068487) (lf 135804653068487)) (node (lf 3195157) (lf 7674593206973476683784) (lf 3195157) (lf 3195157))) (node (node (lf 10671579287) (lf 15436144742) (lf 10671579287) (lf 10671579287)) (node (lf 106115691405471) (lf 136351522422836) (lf 106115691405471) (lf 106115691405471)) (node (lf 1585320401054597152) (lf 1130534357481406472) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3457347) (lf 7453232280287582666764) (lf 3457347) (lf 3457347)))) (node (node (node (lf 1138699) (lf 85768618082315) (lf 8191093043734633545754) (lf 1138699)) (node (lf 1035920284480454790) (lf 123155772080156) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 58829040083011) (lf 12483067962) (lf 58829040083011) (lf 58829040083011)) (node (lf 1080994218401956012) (lf 1130517866417356832) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 10403094675) (lf 12080734260) (lf 8781559997477323096102) (lf 10403094675)) (node (lf 12953428113) (lf 1116985074618499112) (lf 12953428113) (lf 12953428113)) (node (lf 123159329734800) (lf 963886874530332756) (lf 123159329734800) (lf 123159329734800)) (node (lf 991321) (lf 1130522266879852612) (lf 991321) (lf 991321))) (node (node (lf 85232590831888008332066826) (lf 963886874261880843) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 8120705079) (lf 8855256909476329340980) (lf 8120705079) (lf 8120705079)) (node (lf 66526963769429) (lf 1117019159478976612) (lf 66526963769429) (lf 66526963769429)) (node (lf 3391773) (lf 7969876220142187741192) (lf 3391773) (lf 3391773))) (node (node (lf 123705863954589) (lf 6715371533333206204444) (lf 123705863954589) (lf 123705863954589)) (node (lf 4765294659) (lf 105565330604086) (lf 4765294659) (lf 4765294659)) (node (lf 7181492323) (lf 1103490769752735756) (lf 7181492323) (lf 7181492323)) (node (lf 3473749) (lf 5682272796012252938260) (lf 3473749) (lf 3473749)))))) (node (node (node (node (node (lf 155653) (lf 3440987) (lf 6125012668180596998164) (lf 155653)) (node (lf 12953329821) (lf 8264898035527627112476) (lf 12953329821) (lf 12953329821)) (node (lf 13624713411) (lf 7896161326730020814902) (lf 13624713411) (lf 13624713411)) (node (lf 15772442819) (lf 1130517865075179532) (lf 15772442819) (lf 15772442819))) (node (node (lf 1155211) (lf 1080949681804935196) (lf 7453232287984164061210) (lf 1155211)) (node (lf 2751782949) (lf 8634112140179386712092) (lf 2751782949) (lf 2751782949)) (node (lf 99740291179273090748661770) (lf 128655343566906) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 61030076833871) (lf 1130507971080994852) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 14161240211) (lf 918834388870463542) (lf 7453367404769078444074) (lf 14161240211)) (node (lf 16174620817) (lf 128654135607336) (lf 16174620817) (lf 16174620817)) (node (lf 5839167571) (lf 1053958868151517268) (lf 5839167571) (lf 5839167571)) (node (lf 1007723) (lf 1103496271203270726) (lf 1007723) (lf 1007723))) (node (node (lf 102814874558611) (lf 1117009264881107028) (lf 102814874558611) (lf 102814874558611)) (node (lf 8120705065) (lf 837768493448773684) (lf 8120705065) (lf 8120705065)) (node (lf 14564384981) (lf 16107044964) (lf 14564384981) (lf 14564384981)) (node (lf 3211553) (lf 8191246156226359771144) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1597575) (lf 3359083) (lf 7453223277486374420500) (lf 1597575)) (node (lf 11208532131) (lf 810733700873879580) (lf 11208532131) (lf 11208532131)) (node (lf 6778691653) (lf 123157516910646) (lf 6778691653) (lf 6778691653)) (node (lf 1108016365720846502) (lf 999880489391865876) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 112711552966797) (lf 1080956278874701864) (lf 8191264180520473935898) (lf 112711552966797)) (node (lf 32438747504683) (lf 9150395800859894513704) (lf 32438747504683) (lf 32438747504683)) (node (lf 1495239061920055308) (lf 963875880085143616) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 1007715) (lf 909818392046288934) (lf 1007715) (lf 1007715))) (node (node (lf 14295670933) (lf 1116992772475125814) (lf 8191246185913173721150) (lf 14295670933)) (node (lf 12282388643) (lf 837764095402262572) (lf 12282388643) (lf 12282388643)) (node (lf 12544308434414017740820) (lf 131955623329876) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3195139) (lf 1130534362850115672) (lf 3195139) (lf 3195139))) (node (node (lf 88521223397525) (lf 128652189450330) (lf 88521223397525) (lf 88521223397525)) (node (lf 1126004372998078634) (lf 7896161325630509187124) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 15101304989) (lf 1103458883646619656) (lf 15101304989) (lf 15101304989)) (node (lf 3260715) (lf 7231790286609372577804) (lf 3260715) (lf 3260715)))) (node (node (node (lf 4630814725) (lf 3187075) (lf 8191093041535610290198) (lf 4630814725)) (node (lf 88255274378863047984037892) (lf 837755299309240348) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 117661100425350) (lf 864793389747929146) (lf 117661100425350) (lf 117661100425350)) (node (lf 827433) (lf 1130525562327777302) (lf 827433) (lf 827433))) (node (node (lf 1302673) (lf 94567328940076) (lf 7231979450987862016036) (lf 1302673)) (node (lf 8633913990596238000266) (lf 9150422822457658785832) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 8707854109071898132620) (lf 9150639008433912496192) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2056403) (lf 909820591069544490) (lf 2056403) (lf 2056403))) (node (node (lf 118209782210711) (lf 1080966174479351866) (lf 118209782210711) (lf 118209782210711)) (node (lf 3691405351) (lf 116559775957036) (lf 3691405351) (lf 3691405351)) (node (lf 52232641372183) (lf 15033172058) (lf 52232641372183) (lf 52232641372183)) (node (lf 3178765) (lf 6125012661583527231496) (lf 3178765) (lf 3178765))) (node (node (lf 6375612447) (lf 128649974808587) (lf 6375612447) (lf 6375612447)) (node (lf 35738356244535) (lf 1053941275965554740) (lf 35738356244535) (lf 35738356244535)) (node (lf 123160269340830) (lf 1130512367248523272) (lf 123160269340830) (lf 123160269340830)) (node (lf 3211583) (lf 7453178237092054122508) (lf 3211583) (lf 3211583)))) (node (node (node (lf 1122439) (lf 837755301926486044) (lf 8781559988681230073878) (lf 1122439)) (node (lf 30239321546787) (lf 8633995046589074866204) (lf 30239321546787) (lf 30239321546787)) (node (lf 5436383241) (lf 117660227125306) (lf 5436383241) (lf 5436383241)) (node (lf 9224444023324234498250) (lf 1130525562596212762) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 1187977) (lf 954862086377865268) (lf 7231979452087373643814) (lf 1187977)) (node (lf 130303739076749) (lf 9150548923247225389096) (lf 130303739076749) (lf 130303739076749)) (node (lf 6510223439) (lf 9150593979034708475980) (lf 6510223439) (lf 6510223439)) (node (lf 7986798647) (lf 1130522266477199422) (lf 7986798647) (lf 7986798647))) (node (node (lf 118757994446984) (lf 954875280517398604) (lf 118757994446984) (lf 118757994446984)) (node (lf 135802505322647) (lf 9150638997438796218412) (lf 135802505322647) (lf 135802505322647)) (node (lf 9076770979996205891734) (lf 15033204832) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3211543) (lf 7305676339897124077576) (lf 3211543) (lf 3211543))) (node (node (lf 14966841503) (lf 1117021359777448042) (lf 14966841503) (lf 14966841503)) (node (lf 105565935583390) (lf 8486340043499488362550) (lf 105565935583390) (lf 105565935583390)) (node (lf 123709890961569) (lf 1130485979237498892) (lf 123709890961569) (lf 123709890961569)) (node (lf 3293511) (lf 7969849200743446724620) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 286739) (lf 3244383) (lf 7305604288900155785236) (lf 286739)) (node (lf 123708011454621) (lf 92369446043676) (lf 123708011454621) (lf 123708011454621)) (node (lf 14161600707) (lf 9150539923744552026166) (lf 14161600707) (lf 14161600707)) (node (lf 1892455) (lf 1130488178797658132) (lf 1892455) (lf 1892455))) (node (node (lf 1155085) (lf 774711497837576203) (lf 7453250302382673575962) (lf 1155085)) (node (lf 335911) (lf 128653330300956) (lf 335911) (lf 335911)) (node (lf 112163810721930) (lf 7896125303430559924288) (lf 112163810721930) (lf 112163810721930)) (node (lf 16108085482) (lf 1130512369127571492) (lf 16108085482) (lf 16108085482))) (node (node (lf 10182836931262867980292) (lf 963870385144250422) (lf 7969903260431649685546) (lf 10182836931262867980292)) (node (lf 131954281644176) (lf 7084360466799689891884) (lf 131954281644176) (lf 131954281644176)) (node (lf 6107586627) (lf 9150593983432754987092) (lf 6107586627) (lf 6107586627)) (node (lf 2056379) (lf 1130525565549002822) (lf 2056379) (lf 2056379))) (node (node (lf 837755303000948874) (lf 14228217940) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 1405189058732654632) (lf 7527136372163099492404) (lf 1405189058732654632) (lf 1405189058732654632)) (node (lf 15101272277) (lf 9150666050922397696102) (lf 15101272277) (lf 15101272277)) (node (lf 3178789) (lf 8191264170624869285896) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1335443) (lf 3539307) (lf 7453340371076686266388) (lf 1335443)) (node (lf 11476983971) (lf 9150395794262824747036) (lf 11476983971) (lf 11476983971)) (node (lf 116561924366530) (lf 1116992771199893558) (lf 116561924366530) (lf 116561924366530)) (node (lf 9076870067985174806694) (lf 1130491477466808342) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 7527046286980976582794) (lf 11274616843) (lf 7453250305681208459296) (lf 7527046286980976582794)) (node (lf 58827831894059) (lf 7527091329569755938856) (lf 58827831894059) (lf 58827831894059)) (node (lf 112713566560397) (lf 1116998268757950528) (lf 112713566560397) (lf 112713566560397)) (node (lf 679987) (lf 1103496269055787046) (lf 679987) (lf 679987))) (node (node (lf 117110136283269) (lf 864793392365174842) (lf 7969930293024530235454) (lf 117110136283269)) (node (lf 1482805) (lf 8265006130714777223212) (lf 1482805) (lf 1482805)) (node (lf 119311307415701) (lf 1117010363385856086) (lf 119311307415701) (lf 119311307415701)) (node (lf 3260675) (lf 5903588682303826657288) (lf 3260675) (lf 3260675))) (node (node (lf 121506840682645) (lf 1106010) (lf 121506840682645) (lf 121506840682645)) (node (lf 9224227823600260169882) (lf 116560312827956) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1008927826794610844) (lf 1130488177992351752) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3506477) (lf 7969660049559096819724) (lf 3506477) (lf 3506477)))) (node (node (node (lf 13221568645) (lf 3416479) (lf 7969741119849947774998) (lf 13221568645)) (node (lf 99517413499043) (lf 102265050841116) (lf 99517413499043) (lf 99517413499043)) (node (lf 5436399685) (lf 105565599039546) (lf 5436399685) (lf 5436399685)) (node (lf 991273) (lf 1130494776270176282) (lf 991273) (lf 991273))) (node (node (lf 1187857) (lf 1080958477897957420) (lf 7453367401470543560740) (lf 1187857)) (node (lf 24741897609229) (lf 864783494143279144) (lf 24741897609229) (lf 24741897609229)) (node (lf 5436465223) (lf 136352327729216) (lf 5436465223) (lf 5436465223)) (node (lf 1728691) (lf 1130517867088445482) (lf 1728691) (lf 1728691))) (node (node (lf 14563860629) (lf 12483387450) (lf 14563860629) (lf 14563860629)) (node (lf 7986405415) (lf 1035922479141044268) (lf 7986405415) (lf 7986405415)) (node (lf 119311441748167) (lf 819290) (lf 119311441748167) (lf 119311441748167)) (node (lf 3293453) (lf 7453205256490795139080) (lf 3293453) (lf 3293453))) (node (node (lf 4228112407) (lf 136348770959460) (lf 4228112407) (lf 4228112407)) (node (lf 34638576148527) (lf 8855473082258443518004) (lf 34638576148527) (lf 34638576148527)) (node (lf 1843297) (lf 1130514566271811592) (lf 1843297) (lf 1843297)) (node (lf 3350935) (lf 7010483400919983849484) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1122313) (lf 954848888546885643) (lf 7231844337501482516506) (lf 1122313)) (node (lf 88859811120685952419553286) (lf 116558702215196) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 729169) (lf 1116994970223067194) (lf 729169) (lf 729169)) (node (lf 9224444022773874507946) (lf 1130496975696117792) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 1712273) (lf 98962757812235) (lf 8191210143922015158310) (lf 1712273)) (node (lf 7449468971) (lf 11275026472) (lf 7449468971) (lf 7449468971)) (node (lf 7584096337) (lf 13691027532) (lf 7584096337) (lf 7584096337)) (node (lf 16712130743) (lf 1130512371275055172) (lf 16712130743) (lf 16712130743))) (node (node (lf 32437539397651) (lf 112156897542155) (lf 32437539397651) (lf 32437539397651)) (node (lf 1107986125593821334) (lf 136350985551916) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 53332287348821) (lf 9150639026026098540640) (lf 53332287348821) (lf 53332287348821)) (node (lf 3326231) (lf 7305766411889671651336) (lf 3326231) (lf 3326231))) (node (node (lf 53330676293661) (lf 1117024658312331376) (lf 53330676293661) (lf 53330676293661)) (node (lf 35738356260897) (lf 7822284278442500816950) (lf 35738356260897) (lf 35738356260897)) (node (lf 1013431976714764448) (lf 1130493675819008012) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3440973) (lf 8191237151226128269324) (lf 3440973) (lf 3440973))))) (node (node (node (node (lf 1106053) (lf 3375457) (lf 6051252713483388846100) (lf 1106053)) (node (lf 123708011454609) (lf 774704903854850076) (lf 123708011454609) (lf 123708011454609)) (node (lf 8338874188302428700867) (lf 117659958689846) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 6912794663) (lf 1130496974890811412) (lf 6912794663) (lf 6912794663))) (node (node (lf 80999653353768227677749252) (lf 837761898996252712) (lf 7453340374375221149722) (lf 80999653353768227677749252)) (node (lf 2751766537) (lf 8264916056523206393896) (lf 2751766537) (lf 2751766537)) (node (lf 1679437) (lf 7896161332227578953792) (lf 1679437) (lf 1679437)) (node (lf 7584211025) (lf 1130525563267301412) (lf 7584211025) (lf 7584211025))) (node (node (lf 14295408787) (lf 100064618643510) (lf 7305793463174249873470) (lf 14295408787)) (node (lf 3691421747) (lf 9150395803058917769260) (lf 3691421747) (lf 3691421747)) (node (lf 14430134467) (lf 1080980466318475348) (lf 14430134467) (lf 14430134467)) (node (lf 2056429) (lf 1130517869235929162) (lf 2056429) (lf 2056429))) (node (node (lf 18143888236557) (lf 14362402902) (lf 18143888236557) (lf 18143888236557)) (node (lf 34638576115739) (lf 864790091213045812) (lf 34638576115739) (lf 34638576115739)) (node (lf 52232909905947) (lf 131957099724906) (lf 52232909905947) (lf 52232909905947)) (node (lf 3162407) (lf 8781587002582412951560) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1089541) (lf 3457393) (lf 6051225692985136201750) (lf 1089541)) (node (lf 15235113123) (lf 7527091322972686172188) (lf 15235113123) (lf 15235113123)) (node (lf 116561924366468) (lf 126456051843126) (lf 116561924366468) (lf 116561924366468)) (node (lf 925799) (lf 855766400827375638) (lf 925799) (lf 925799))) (node (node (lf 385041) (lf 864785690750451723) (lf 7674728328156437577760) (lf 385041)) (node (lf 90068884532266470469812234) (lf 819747497869492264) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 114912724033677) (lf 9150593972437638709312) (lf 114912724033677) (lf 114912724033677)) (node (lf 2007267) (lf 1103512761730449446) (lf 2007267) (lf 2007267))) (node (node (lf 10256777031044682629126) (lf 1008908577555300359) (lf 7969885260326791331908) (lf 10256777031044682629126)) (node (lf 33538661720085) (lf 9150449846254446313516) (lf 33538661720085) (lf 33538661720085)) (node (lf 9003002017000365523092) (lf 14362116182) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3416479) (lf 5903624711100845686792) (lf 3416479) (lf 3416479))) (node (node (lf 990879889489084564) (lf 123154631262304) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 4094124061) (lf 1008905279020679220) (lf 4094124061) (lf 4094124061)) (node (lf 53332690001999) (lf 1130493675550572552) (lf 53332690001999) (lf 53332690001999)) (node (lf 3522869) (lf 6272568601973985820684) (lf 3522869) (lf 3522869)))) (node (node (node (lf 11074183301) (lf 3539325) (lf 7453340372176197894166) (lf 11074183301)) (node (lf 99517413499013) (lf 864776897073512476) (lf 99517413499013) (lf 99517413499013)) (node (lf 5973352519) (lf 112162668904506) (lf 5973352519) (lf 5973352519)) (node (lf 61030076604459) (lf 1130511268944838682) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 2214731785) (lf 11543085067) (lf 7969903257133114802212) (lf 2214731785)) (node (lf 11068316684945203691532) (lf 918826689000734760) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 6375989323) (lf 116561923440716) (lf 6375989323) (lf 6375989323)) (node (lf 958565) (lf 1103489673596534846) (lf 958565) (lf 958565))) (node (node (lf 10805747849) (lf 1008911878976176192) (lf 10805747849) (lf 10805747849)) (node (lf 34638307581975) (lf 11543461932) (lf 34638307581975) (lf 34638307581975)) (node (lf 119311441649815) (lf 15435874394) (lf 119311441649815) (lf 119311441649815)) (node (lf 3260687) (lf 7010510420318724866056) (lf 3260687) (lf 3260687))) (node (node (lf 10805829783) (lf 1080990363735162982) (lf 10805829783) (lf 10805829783)) (node (lf 11732417495893667069982) (lf 128654940913716) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 53332287299617) (lf 1130522262853320712) (lf 53332287299617) (lf 53332287299617)) (node (lf 3506497) (lf 7674566187574735667212) (lf 3506497) (lf 3506497)))) (node (node (node (lf 11342520453) (lf 85771235835932) (lf 8191075029336124031002) (lf 11342520453)) (node (lf 127005875314855) (lf 1116978477548650524) (lf 127005875314855) (lf 127005875314855)) (node (lf 1663051) (lf 123157785346106) (lf 1663051) (lf 1663051)) (node (lf 16175177933) (lf 1130512368859136032) (lf 16175177933) (lf 16175177933))) (node (node (lf 1812127763) (lf 1116991672963498036) (lf 7674755353052736733222) (lf 1812127763)) (node (lf 12953428137) (lf 1035920280117870632) (lf 12953428137) (lf 12953428137)) (node (lf 132505178579089) (lf 128656551526476) (lf 132505178579089) (lf 132505178579089)) (node (lf 1117028512710705334) (lf 1130517868833275972) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 50031738740763) (lf 1080976068271767563) (lf 50031738740763) (lf 50031738740763)) (node (lf 3691421737) (lf 819754094268170292) (lf 3691421737) (lf 3691421737)) (node (lf 66526963769431) (lf 136354475212896) (lf 66526963769431) (lf 66526963769431)) (node (lf 3277083) (lf 7305793433487435923464) (lf 3277083) (lf 3277083))) (node (node (lf 10625756967207516225552) (lf 16643981323) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 12953575585) (lf 8486367065097252634678) (lf 12953575585) (lf 12953575585)) (node (lf 1859683) (lf 1130507969470382092) (lf 1859683) (lf 1859683)) (node (lf 3178833) (lf 7674755338759085572108) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 1597573) (lf 3424613) (lf 7305631310497920057364) (lf 1597573)) (node (lf 2885984291) (lf 94568469331996) (lf 2885984291) (lf 2885984291)) (node (lf 46734412128323) (lf 1116992771199811638) (lf 46734412128323) (lf 46734412128323)) (node (lf 135805726941383) (lf 1103492969312894996) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 95118293082253) (lf 92365687947275) (lf 7453376403172240179226) (lf 95118293082253)) (node (lf 11342766217) (lf 6715425583125804515368) (lf 11342766217) (lf 11342766217)) (node (lf 44535388872717) (lf 8634031095177303195712) (lf 44535388872717) (lf 44535388872717)) (node (lf 16175177937) (lf 1103489671985922086) (lf 16175177937) (lf 16175177937))) (node (node (lf 12147990677) (lf 1035927979182309430) (lf 8191237178713918963774) (lf 12147990677)) (node (lf 12550840499) (lf 9150404810258172526636) (lf 12550840499) (lf 12550840499)) (node (lf 46734814781461) (lf 126458065109076) (lf 46734814781461) (lf 46734814781461)) (node (lf 1941725) (lf 1130534361910591562) (lf 1941725) (lf 1941725))) (node (node (lf 10478020867438799962132) (lf 9328951386) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 94905178124558541550665754) (lf 9150449850652492824628) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 12765696389844703002650) (lf 137999850315814) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3309863) (lf 6051198665889813790732) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4630585349) (lf 3473779) (lf 6272613643467817746454) (lf 4630585349)) (node (lf 55528357437477) (lf 9150404801462079504412) (lf 55528357437477) (lf 55528357437477)) (node (lf 6912925767) (lf 9150666024534118629430) (lf 6912925767) (lf 6912925767)) (node (lf 925797) (lf 1130512368188047382) (lf 925797) (lf 925797))) (node (node (lf 385055) (lf 94564040146955) (lf 7674755349754201849888) (lf 385055)) (node (lf 129205167022243) (lf 7084387486198430908456) (lf 129205167022243) (lf 129205167022243)) (node (lf 130305886822541) (lf 1116998268758032448) (lf 130305886822541) (lf 130305886822541)) (node (lf 2023651) (lf 1103489672254357546) (lf 2023651) (lf 2023651))) (node (node (lf 12282224791) (lf 102263910334522) (lf 8781560015069509140550) (lf 12282224791)) (node (lf 134152566751380) (lf 9150503889449974857772) (lf 134152566751380) (lf 134152566751380)) (node (lf 48934106488855) (lf 128657222615126) (lf 48934106488855) (lf 48934106488855)) (node (lf 3211529) (lf 6272568599774962565128) (lf 3211529) (lf 3211529))) (node (node (lf 1302559) (lf 1117015862219309152) (lf 1302559) (lf 1302559)) (node (lf 4094074925) (lf 12080332852) (lf 4094074925) (lf 4094074925)) (node (lf 12913153249393756454942) (lf 1130507969201946632) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3359035) (lf 6272586616372495335436) (lf 3359035) (lf 3359035)))) (node (node (node (lf 73735) (lf 756690508633669660) (lf 7453376400973216923670) (lf 73735)) (node (lf 810740302977712260) (lf 9150449837458353291292) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 5973270537) (lf 116560715481146) (lf 5973270537) (lf 5973270537)) (node (lf 13355992207350703931434) (lf 909811795379175450) (lf 13355992207350703931434) (lf 13355992207350703931434))) (node (node (lf 10805715085) (lf 864790088797028363) (lf 7305676356389798494246) (lf 10805715085)) (node (lf 15906218155) (lf 8634031081983163662376) (lf 15906218155) (lf 15906218155)) (node (lf 7449862223) (lf 1053954470105006156) (lf 7449862223) (lf 7449862223)) (node (lf 2007253) (lf 1103492972131467326) (lf 2007253) (lf 2007253))) (node (node (lf 87970997764232) (lf 1116998270033264704) (lf 87970997764232) (lf 87970997764232)) (node (lf 105015642841239) (lf 1080958476085919788) (lf 105015642841239) (lf 105015642841239)) (node (lf 122609976533143) (lf 16107044954) (lf 122609976533143) (lf 122609976533143)) (node (lf 3227925) (lf 7969741112153366380552) (lf 3227925) (lf 3227925))) (node (node (lf 12819095707) (lf 15436177510) (lf 12819095707) (lf 12819095707)) (node (lf 106115691372703) (lf 7084387493895012302902) (lf 106115691372703) (lf 106115691372703)) (node (lf 123710025179345) (lf 666609718516678668) (lf 123710025179345) (lf 123710025179345)) (node (lf 3162439) (lf 7231889365801174908940) (lf 3162439) (lf 3162439)))) (node (node (node (lf 106507) (lf 85771235917852) (lf 6272640667264605274138) (lf 106507)) (node (lf 8486322021408760414342) (lf 1035913683048103964) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 58829979623499) (lf 8634112156672061128762) (lf 58829979623499) (lf 58829979623499)) (node (lf 1957999) (lf 1130525562998865952) (lf 1957999) (lf 1957999))) (node (node (lf 14161191059) (lf 837769590141796359) (lf 7231979454286396899370) (lf 14161191059)) (node (lf 16174817453) (lf 11275108392) (lf 16174817453) (lf 16174817453)) (node (lf 131955422757008) (lf 8265105231896812109908) (lf 131955422757008) (lf 131955422757008)) (node (lf 16712122612) (lf 1103503967650562116) (lf 16712122612) (lf 16712122612))) (node (node (lf 85232590957989897477251082) (lf 116554273030155) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 8120623145) (lf 9150404814656219037748) (lf 8120623145) (lf 8120623145)) (node (lf 8120901717) (lf 15435874404) (lf 8120901717) (lf 8120901717)) (node (lf 3440925) (lf 8781532959386884407304) (lf 3440925) (lf 3440925))) (node (node (lf 12953329823) (lf 6862945485923151052828) (lf 12953329823) (lf 12953329823)) (node (lf 5033730115) (lf 918834385582129206) (lf 5033730115) (lf 5033730115)) (node (lf 6913024067) (lf 1130512367516958732) (lf 6913024067) (lf 6913024067)) (node (lf 3490133) (lf 6272568606372032331796) (lf 3490133) (lf 3490133)))))) (node (node (node (node (node (lf 286725) (lf 3473755) (lf 6272586620770541846548) (lf 286725)) (node (lf 15100813469) (lf 8633832917002489233436) (lf 15100813469) (lf 15100813469)) (node (lf 14161584323) (lf 8265096208204882935862) (lf 14161584323) (lf 14161584323)) (node (lf 15772442787) (lf 1130525561656688652) (lf 15772442787) (lf 15772442787))) (node (node (lf 1269899) (lf 1116978478555529244) (lf 7969741122048971030554) (lf 1269899)) (node (lf 22542605918217) (lf 9150620974244193681436) (lf 22542605918217) (lf 22542605918217)) (node (lf 99740291233317385855918090) (lf 9150666026733141884986) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 13503521126143398363182) (lf 1103489671851704356) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 1220629) (lf 954863185621057590) (lf 7453376411968333201450) (lf 1220629)) (node (lf 16174817425) (lf 9150666016837537234984) (lf 16174817425) (lf 16174817425)) (node (lf 6107603027) (lf 1117009263874228308) (lf 6107603027) (lf 6107603027)) (node (lf 1007707) (lf 1130517868967493702) (lf 1007707) (lf 1007707))) (node (node (lf 6862900449933387776138) (lf 1117009265149542484) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1405158271735988264) (lf 8633913994989921583156) (lf 1405158271735988264) (lf 1405158271735988264)) (node (lf 136904298930391) (lf 16643981412) (lf 136904298930391) (lf 136904298930391)) (node (lf 3244321) (lf 8781541966586139164680) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1204363) (lf 3441003) (lf 7453232284685629177876) (lf 1204363)) (node (lf 11476967587) (lf 810733701544968220) (lf 11476967587) (lf 11476967587)) (node (lf 55531042086981) (lf 1035927976699265078) (lf 55531042086981) (lf 55531042086981)) (node (lf 1071983720075411622) (lf 1130525562193559572) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 6346382602072256233604) (lf 1116985075625295912) (lf 8781623041275036631066) (lf 6346382602072256233604)) (node (lf 58827026571307) (lf 98967321215016) (lf 58827026571307) (lf 58827026571307)) (node (lf 114912724082885) (lf 9150548936441364922432) (lf 114912724082885) (lf 114912724082885)) (node (lf 1007699) (lf 1103492970520854566) (lf 1007699) (lf 1007699))) (node (node (lf 99516339626117) (lf 12214919222) (lf 7674755366246876266558) (lf 99516339626117)) (node (lf 12282388627) (lf 9150422824656682041388) (lf 12282388627) (lf 12282388627)) (node (lf 12544308436063486509076) (lf 136353669906516) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 3219847) (lf 1130534363252768862) (lf 3219847) (lf 3219847))) (node (node (lf 88521223397517) (lf 131950724382810) (lf 88521223397517) (lf 88521223397517)) (node (lf 1126004372998078618) (lf 954862083760619572) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 14832804045) (lf 1130480481410842632) (lf 14832804045) (lf 14832804045)) (node (lf 3309867) (lf 7305577262904345001996) (lf 3309867) (lf 3309867)))) (node (node (node (lf 9463472261) (lf 3219847) (lf 7010510428015306260502) (lf 9463472261)) (node (lf 88255274414891845003001860) (lf 8633913981795782049820) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 126457193447558) (lf 8633941019886220738618) (lf 126457193447558) (lf 126457193447558)) (node (lf 991345) (lf 1130534358420930582) (lf 991345) (lf 991345))) (node (node (lf 1302667) (lf 1035922481624170540) (lf 7453340379872779288612) (lf 1302667)) (node (lf 1053944578863022218) (lf 102265856147496) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 8707854107422429315212) (lf 128655746220096) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2056371) (lf 1103492970789290026) (lf 2056371) (lf 2056371))) (node (node (lf 7896026205551422750854) (lf 1116994971229945914) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4228309031) (lf 963864884297777196) (lf 4228309031) (lf 4228309031)) (node (lf 65427317907479) (lf 128649974808666) (lf 65427317907479) (lf 65427317907479)) (node (lf 3195149) (lf 6272586614173472079880) (lf 3195149) (lf 3195149))) (node (node (lf 2080595991) (lf 128652189450340) (lf 2080595991) (lf 2080595991)) (node (lf 35738356244527) (lf 1080962874132430900) (lf 35738356244527) (lf 35738356244527)) (node (lf 15034212510) (lf 909801899371872264) (lf 15034212510) (lf 15034212510)) (node (lf 3244351) (lf 7969687071156861091852) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1237127) (lf 864776899690758172) (lf 6125039693076896153626) (lf 1237127)) (node (lf 88858040197222780681601030) (lf 9150503880653881835548) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 729157) (lf 1008908577555562554) (lf 729157) (lf 729157)) (node (lf 9224444023324234498218) (lf 1130534358689366042) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 14026940553) (lf 963869282075574283) (lf 7305766428382346068006) (lf 14026940553)) (node (lf 1062944631225090188) (lf 117659019165736) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 6510223437) (lf 123158993305676) (lf 6510223437) (lf 6510223437)) (node (lf 7986667575) (lf 1130525565012131902) (lf 7986667575) (lf 7986667575))) (node (node (lf 118757994430600) (lf 963882476215304203) (lf 118757994430600) (lf 118757994430600)) (node (lf 855784546461073558) (lf 128654404042796) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 9076798002144061472918) (lf 8855473106447699329120) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3227927) (lf 7453250292487068925960) (lf 3227927) (lf 3227927))) (node (node (lf 8191210140627843104918) (lf 15704342539) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 105565935550622) (lf 8633913996089433210934) (lf 105565935550622) (lf 105565935550622)) (node (lf 123709890896033) (lf 1130488178260787212) (lf 123709890896033) (lf 123709890896033)) (node (lf 3162443) (lf 8191210129628363997196) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 548883) (lf 3277151) (lf 7453178241490100633620) (lf 548883)) (node (lf 12953329809) (lf 6641602571436743295004) (lf 12953329809) (lf 12953329809)) (node (lf 15235342531) (lf 116560447045686) (lf 15235342531) (lf 15235342531)) (node (lf 7449927751) (lf 720657312494387220) (lf 7449927751) (lf 7449927751))) (node (node (lf 24740152582149) (lf 810740301231980584) (lf 7969759136447480545306) (lf 24740152582149)) (node (lf 2751782921) (lf 9150666010240467468316) (lf 2751782921) (lf 2751782921)) (node (lf 128656552321162) (lf 918839883811356736) (lf 128656552321162) (lf 128656552321162)) (node (lf 16108085478) (lf 1130514568150859812) (lf 16108085478) (lf 16108085478))) (node (node (lf 10182981046450943836164) (lf 100064886997046) (lf 8191264189316566958122) (lf 10182981046450943836164)) (node (lf 131954281611408) (lf 7527082324569524437036) (lf 131954281611408) (lf 131954281611408)) (node (lf 14430150867) (lf 123159530176596) (lf 14430150867) (lf 14430150867)) (node (lf 1007677) (lf 1103512763877933126) (lf 1007677) (lf 1007677))) (node (node (lf 837756402512576650) (lf 1008923970718318603) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 1531963) (lf 7822284277342989189172) (lf 1531963) (lf 1531963)) (node (lf 16711885013) (lf 131956831289446) (lf 16711885013) (lf 16711885013)) (node (lf 3195173) (lf 8781559980984648679432) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1597587) (lf 3285391) (lf 8191210134026410508308) (lf 1597587)) (node (lf 12013854883) (lf 98966515908636) (lf 12013854883) (lf 12013854883)) (node (lf 954875284410613892) (lf 12214632502) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 7584145509) (lf 1130493676490096662) (lf 7584145509) (lf 7584145509))) (node (node (lf 7527046286980775231620) (lf 11275427880) (lf 7231979448788838760480) (lf 7527046286980775231620)) (node (lf 90067113590792198824411146) (lf 7822239234749645635624) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 121509793849485) (lf 12885639232) (lf 121509793849485) (lf 121509793849485)) (node (lf 111830139851395718072385586) (lf 1130517866820010022) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 7822230220957683957892) (lf 918836587893719098) (lf 8191327250706466537534) (lf 7822230220957683957892)) (node (lf 3557187605) (lf 864785693166534700) (lf 3557187605) (lf 3557187605)) (node (lf 9003002018649834406084) (lf 14362034262) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3285391) (lf 6124949611188743929864) (lf 3285391) (lf 3285391))) (node (node (lf 121506840682637) (lf 737291) (lf 121506840682637) (lf 121506840682637)) (node (lf 4362575931) (lf 963869282344288308) (lf 4362575931) (lf 4362575931)) (node (lf 1826911) (lf 1103469878763061256) (lf 1826911) (lf 1826911)) (node (lf 3522861) (lf 8191020978444014092300) (lf 3522861) (lf 3522861)))) (node (node (node (lf 10000375941) (lf 3441021) (lf 7453250300183650320406) (lf 10000375941)) (node (lf 99517413531813) (lf 7822284264148849655836) (lf 99517413531813) (lf 99517413531813)) (node (lf 5973270597) (lf 918836585276473402) (lf 5973270597) (lf 5973270597)) (node (lf 1925227) (lf 765696606900404250) (lf 1925227) (lf 1925227))) (node (node (lf 1140957193) (lf 1116987274648551468) (lf 7453376408669798318116) (lf 1140957193)) (node (lf 33538124898317) (lf 8633941009990616088616) (lf 33538124898317) (lf 33538124898317)) (node (lf 6376005711) (lf 8486457149184428113996) (lf 6376005711) (lf 6376005711)) (node (lf 9224480056518695862450) (lf 1130522265135022122) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10805764233) (lf 918839886428602432) (lf 10805764233) (lf 10805764233)) (node (lf 7986405399) (lf 1053936877918961708) (lf 7986405399) (lf 7986405399)) (node (lf 122610110881991) (lf 1053968763756265562) (lf 122610110881991) (lf 122610110881991)) (node (lf 3162383) (lf 6125057697579801018376) (lf 3162383) (lf 3162383))) (node (node (lf 6375596055) (lf 819211) (lf 6375596055) (lf 6375596055)) (node (lf 34638576148511) (lf 9150620987438333214772) (lf 34638576148511) (lf 34638576148511)) (node (lf 53332690018385) (lf 1103496267042521096) (lf 53332690018385) (lf 53332690018385)) (node (lf 3375425) (lf 7231844329804901122060) (lf 3375425) (lf 3375425)))) (node (node (node (lf 2751537157) (lf 954848892238331932) (lf 7305631313796454940698) (lf 2751537157)) (node (lf 88859811120685952352403462) (lf 117658213859356) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5973352457) (lf 12482986042) (lf 5973352457) (lf 5973352457)) (node (lf 16175177963) (lf 1130507970812559392) (lf 16175177963) (lf 16175177963))) (node (node (lf 1204243) (lf 1035926879670681652) (lf 7453367402570055188518) (lf 1204243)) (node (lf 4228243495) (lf 1008898682219397160) (lf 4228243495) (lf 4228243495)) (node (lf 101553901350691461298487312) (lf 8855473095452583051340) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 16577781975) (lf 1103492972534120516) (lf 16577781975) (lf 16577781975))) (node (node (lf 50029725442067) (lf 1035940073810214988) (lf 50029725442067) (lf 50029725442067)) (node (lf 1107989974220062870) (lf 6863008549512073887796) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 5973401685) (lf 128657893703776) (lf 5973401685) (lf 5973401685)) (node (lf 3162395) (lf 7453340364479616499720) (lf 3162395) (lf 3162395))) (node (node (lf 10625612834976808796176) (lf 16107233392) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 4362592289) (lf 7896071254737473241142) (lf 4362592289) (lf 4362592289)) (node (lf 1013431976714698912) (lf 1130494775330652172) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3457357) (lf 8781532961585907662860) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1138821) (lf 3408225) (lf 6272613642368306118676) (lf 1138821)) (node (lf 8265006124671624773776) (lf 774704904525938716) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 1613893) (lf 1008906378532306998) (lf 1613893) (lf 1613893)) (node (lf 61029808136231) (lf 1130507970007253012) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 81000833945388945089052676) (lf 864783491727163403) (lf 7969849208440028119066) (lf 81000833945388945089052676)) (node (lf 335881) (lf 774711501595705384) (lf 335881) (lf 335881)) (node (lf 44535388921925) (lf 8265096213702441074752) (lf 44535388921925) (lf 44535388921925)) (node (lf 202317723713616) (lf 1130534359360454692) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 99516339626131) (lf 100062269456395) (lf 7453367415764194721854) (lf 99516339626131)) (node (lf 3959857203) (lf 98967589650476) (lf 3959857203) (lf 3959857203)) (node (lf 14430134419) (lf 1117009263874310228) (lf 14430134419) (lf 14430134419)) (node (lf 2056413) (lf 1130522267282505802) (lf 2056413) (lf 2056413))) (node (node (lf 33537319477275) (lf 14362435670) (lf 33537319477275) (lf 33537319477275)) (node (lf 34638576050203) (lf 8486367063997741006900) (lf 34638576050203) (lf 34638576050203)) (node (lf 52232909840411) (lf 136355146301546) (lf 52232909840411) (lf 52232909840411)) (node (lf 3211559) (lf 5534689831825006821388) (lf 3211559) (lf 3211559)))) (node (node (node (lf 872488965) (lf 3482023) (lf 6125012669280108625942) (lf 872488965)) (node (lf 8338730055520019054755) (lf 819740900128636956) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1630279) (lf 8855491097756464660534) (lf 1630279) (lf 1630279)) (node (lf 991335) (lf 1130507970141470742) (lf 991335) (lf 991335))) (node (node (lf 647185) (lf 918828887084204043) (lf 7969876233336327274528) (lf 647185)) (node (lf 90068884532267569981440010) (lf 8633895973994342301736) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 121510062301325) (lf 123158187999296) (lf 121510062301325) (lf 121510062301325)) (node (lf 2007251) (lf 1130534359494672422) (lf 2007251) (lf 2007251))) (node (node (lf 10256777044239291965446) (lf 1008908580441292858) (lf 7969930296323065118788) (lf 10256777044239291965446)) (node (lf 93091568025196665124454420) (lf 105564659515436) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 9003002018649834291348) (lf 9150621006130030886998) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3482023) (lf 6124985639985762959368) (lf 3482023) (lf 3482023))) (node (node (lf 990879889489084556) (lf 1053965465221333003) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 4362575925) (lf 98962758123572) (lf 4362575925) (lf 4362575925)) (node (lf 53332690001951) (lf 1130494775062216712) (lf 53332690001951) (lf 53332690001951)) (node (lf 3178809) (lf 7453160222693544607756) (lf 3178809) (lf 3178809)))) (node (node (node (lf 13221666949) (lf 3383707) (lf 7969849206241004863510) (lf 13221666949)) (node (lf 6641602578041397330052) (lf 8486367050803601473564) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 663623) (lf 954865382295502906) (lf 663623) (lf 663623)) (node (lf 58830516477995) (lf 1130512368456482842) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 5435957257) (lf 11543863340) (lf 8191264186018032074788) (lf 5435957257)) (node (lf 1351112876580175884) (lf 9150503887250951602216) (lf 1351112876580175884) (lf 1351112876580175884)) (node (lf 7449731147) (lf 963882476483821644) (lf 7449731147) (lf 7449731147)) (node (lf 958549) (lf 1130511271360757822) (lf 958549) (lf 958549))) (node (node (lf 14563942549) (lf 1035933476740448320) (lf 14563942549) (lf 14563942549)) (node (lf 65425170161703) (lf 9150593961442522431532) (lf 65425170161703) (lf 65425170161703)) (node (lf 122609976631495) (lf 1117021358502264922) (lf 122609976631495) (lf 122609976631495)) (node (lf 3293455) (lf 7305658325498614562824) (lf 3293455) (lf 3293455))) (node (node (lf 12819112095) (lf 1117019160485757030) (lf 12819112095) (lf 12819112095)) (node (lf 11732412989545260630046) (lf 9150666023434607001652) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1585320401457315920) (lf 1130525561388253192) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3522881) (lf 7453223273088327909388) (lf 3522881) (lf 3522881)))) (node (node (node (lf 11342585993) (lf 1008892087766876188) (lf 8781370839695903424538) (lf 11342585993)) (node (lf 127005875298467) (lf 10469720092) (lf 127005875298467) (lf 127005875298467)) (node (lf 50033081294923) (lf 1053944574500438074) (lf 50033081294923) (lf 50033081294923)) (node (lf 16175177901) (lf 1103492970118201376) (lf 16175177901) (lf 16175177901))) (node (node (lf 5570256915) (lf 12080701492) (lf 7969903258232626429990) (lf 5570256915)) (node (lf 11611218065) (lf 1053934678895788072) (lf 11611218065) (lf 11611218065)) (node (lf 132506252353681) (lf 9150666036628746534988) (lf 132506252353681) (lf 132506252353681)) (node (lf 2039929) (lf 1103500669115629636) (lf 2039929) (lf 2039929))) (node (node (lf 50031738707987) (lf 1117004867103031372) (lf 50031738707987) (lf 50031738707987)) (node (lf 8120623157) (lf 8486322028001467220020) (lf 8120623157) (lf 8120623157)) (node (lf 8120901719) (lf 1053968763756265572) (lf 8120901719) (lf 8120901719)) (node (lf 3293467) (lf 7453367386077380771848) (lf 3293467) (lf 3293467))) (node (node (lf 10805829789) (lf 16644137080) (lf 10805829789) (lf 10805829789)) (node (lf 12953567392) (lf 8855301946572114755638) (lf 12953567392) (lf 12953567392)) (node (lf 6913040483) (lf 1103489670241091596) (lf 6913040483) (lf 6913040483)) (node (lf 3375445) (lf 7969903243938975268876) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 1138823) (lf 3457381) (lf 7453205263087864905748) (lf 1138823)) (node (lf 2886000675) (lf 7084360458003596869660) (lf 2886000675) (lf 2886000675)) (node (lf 55531042021443) (lf 12214550582) (lf 55531042021443) (lf 55531042021443)) (node (lf 131407143297191) (lf 1130514567077117972) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 112710479126669) (lf 92368305684520) (lf 7969885237237047148570) (lf 112710479126669)) (node (lf 11342749833) (lf 7084360464600666636328) (lf 11342749833) (lf 11342749833)) (node (lf 1495239061920104516) (lf 9150539929242110165056) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 132507124990160) (lf 1130511269750145062) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 14295474325) (lf 1053942377691824182) (lf 7453376422963449479230) (lf 14295474325)) (node (lf 12148170915) (lf 100067101294636) (lf 12148170915) (lf 12148170915)) (node (lf 48933972254741) (lf 9150639019429028773972) (lf 48933972254741) (lf 48933972254741)) (node (lf 137455329968348) (lf 1130522267685158992) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 10478020867438799962124) (lf 126453166162010) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 94905178124558541550600218) (lf 105565196386356) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 12765696388194831515674) (lf 138000118751274) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3162411) (lf 6124985642184786214924) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1409392645) (lf 3539315) (lf 7010483406417541988374) (lf 1409392645)) (node (lf 55528894308389) (lf 100066027552796) (lf 55528894308389) (lf 55528894308389)) (node (lf 56630151012419) (lf 131953610063926) (lf 56630151012419) (lf 56630151012419)) (node (lf 7584129065) (lf 1103492969447112726) (lf 7584129065) (lf 7584129065))) (node (node (lf 647215) (lf 94567328858156) (lf 7453232293481722200100) (lf 647215)) (node (lf 837764100167843978) (lf 837761895707918376) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 8707854109071898132676) (lf 12885721152) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2023635) (lf 1130511270018580522) (lf 2023635) (lf 2023635))) (node (node (lf 14429708439) (lf 1035930178205564986) (lf 7969930297422576746566) (lf 14429708439)) (node (lf 1098977826827436180) (lf 112161729380396) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 52232641470535) (lf 9150666042126304673878) (lf 52232641470535) (lf 52232641470535)) (node (lf 3227913) (lf 7010438362724686807048) (lf 3227913) (lf 3227913))) (node (node (lf 2214846491) (lf 15033491552) (lf 2214846491) (lf 2214846491)) (node (lf 4094074909) (lf 8634085131775761973300) (lf 4094074909) (lf 4094074909)) (node (lf 12913148743045081579550) (lf 1103489669972656136) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3506491) (lf 7010456379322219577356) (lf 3506491) (lf 3506491)))) (node (node (node (lf 188423) (lf 774704907143184412) (lf 8191246163922941165590) (lf 188423)) (node (lf 810742502000967812) (lf 105563585773596) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 581641) (lf 8265105217603160948794) (lf 581641) (lf 581641)) (node (lf 131407546245291) (lf 1130514567479771162) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 1187981) (lf 864790093830291508) (lf 7453250308979743342630) (lf 1187981)) (node (lf 11611185293) (lf 9150539916047970631720) (lf 11611185293) (lf 11611185293)) (node (lf 1712209) (lf 1117004865827717196) (lf 1712209) (lf 1712209)) (node (lf 2007221) (lf 909831586588475454) (lf 2007221) (lf 2007221))) (node (node (lf 972865490509791368) (lf 12886007872) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 100617327796375) (lf 1116987273641754668) (lf 100617327796375) (lf 100617327796375)) (node (lf 9076798002144061571270) (lf 16643981402) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3277077) (lf 8191102041038283653128) (lf 3277077) (lf 3277077))) (node (node (lf 14966579355) (lf 1080992560946429963) (lf 14966579355) (lf 14966579355)) (node (lf 105015911309471) (lf 7527109351664846848054) (lf 105015911309471) (lf 105015911309471)) (node (lf 123710025179297) (lf 1103463281961631756) (lf 123710025179297) (lf 123710025179297)) (node (lf 3211591) (lf 7453250294686092181516) (lf 3211591) (lf 3211591)))) (node (node (node (lf 221195) (lf 1035913685262712860) (lf 7010510430214329516058) (lf 221195)) (node (lf 1035927981128999046) (lf 1080949679992897564) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 58829979639883) (lf 9150620990736868098106) (lf 58829979639883) (lf 58829979639883)) (node (lf 62129856929895) (lf 1130534359092019232) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 10403111059) (lf 837769595577647158) (lf 7305766430581369323562) (lf 10403111059)) (node (lf 16174653585) (lf 9150620980841263448104) (lf 16174653585) (lf 16174653585)) (node (lf 1080987069898653840) (lf 8634040113371674230868) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 136905708437720) (lf 1130525565414785092) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 85232590957988797898440714) (lf 1008922874092453972) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 4362510377) (lf 100067638165556) (lf 4362510377) (lf 4362510377)) (node (lf 8120967257) (lf 1117021358502264932) (lf 8120967257) (lf 8120967257)) (node (lf 3490077) (lf 7453376393276635529224) (lf 3490077) (lf 3490077))) (node (node (lf 15100813471) (lf 7084306414808068325404) (lf 15100813471) (lf 15100813471)) (node (lf 5033746499) (lf 8486421108292781178934) (lf 5033746499) (lf 5033746499)) (node (lf 15772475619) (lf 909804098395127820) (lf 15772475619) (lf 15772475619)) (node (lf 3359063) (lf 7010438369321756573716) (lf 3359063) (lf 3359063)))))))
set_option maxRecDepth 524288 in
private def p39093 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x399c0ca92131da61c5417382251d6e0ba4030803101a247bc03e870b03ca07842498f271c8e3c748f280f50b2e47c290ac8470ee1484e704834f0fd639fc06891ef00fa0b24386870b05b20b1c74b802d006201045a88e67032a02543a287230ede484c1f281e503c2124c7938e471e3a03d42cb817aa4272d4474b834f0fd60b241f58e09008239fc06891ef00fa399c0ca80950e8e1c9c904c78503dd0bee1a7870d018a0bec1f2434f8fd60d3a901c70b232612b42558f111e02113479151f182f603048eac771108e1d423f5c1d723e10d3e1a791ff1da6020473f91ef23aa031406381e503c207747938e471cce47948f480f52406034406a80d91c12376c79180470156125425584b51e3a3c042cb83fd02f6120c3ba882f0fd5480e02f80810e1a1c2c8d180c1054a0a9c64251a381ea017c8d151d59cfe48248ea51f5a3ea1d5a8ead1ff1da6480c8ea83611d6e0ba410f8061068639fc8f7870d242603341f283eb03de03943c18ddb0e460a2c3ca8266a42747fc769834f10ca484690080ca90cb1c5c386870b010a021c0db888305522192907ca150f0548360a581b4a3ab480c1a18e7f23de480438686c70d76391c02f836d07ca0fac8ea81330ec61c8c3c1920903de033406880d51c12376c14e920b808e01e2904c191240e399c8f4819501be3822903c70d240b021c0c551e9a3d206540428e08a4071c341f452018d8e1aec033806906da47828fdc0f50182468e3a787510ea61c8c393872b0f061dc43b381f102f616c409a4b5183ba474a5a6c769153720bc3cd48d3826601cc45dc7630eb7211439d472f908e1d6a1a7c72f069e0a0c5b0870d0d8e1aec35983e911760cec19e805504b6089475b836d0516052c6ed48bb8506096458b823f1d2d1cbe469872e869f1c341a7872f15360f92397c8bf117647cc8ff8ed30e161b1435d80c503ca07840ee81d71e4e391c73380f50e5e3c748c991a2953747ec1a78a9b16c21c3436386bb07d20db413a8b4d060618bc5a851a39e2215a42a28b46869f0d3c4698c498e1a0f92469c70b0d8a1aec0f281e103ba3c9c7238e670b2e3c748c992011e210d3e46b88d315360c040658b610e162d9c2fc870d165247fc7698da30e0607940f081dd07ba3c9c7238e67163e165c2ca8399069e196462491a3104d48062b48545169547fe386870b01120b0a8fdc06715360c041fa91fb019547f606c8f22a3f739fc38b8085010e38240db8e67032a217a8fcc4ab091d475607780f523a947de02f8132a3eb099c399c7330f392c8e3ce80c10e661d5a130c70d1645096612c801b04c147ce8f78e7f037a47c638683f507c947be0de870d037e07047338e4723db021c59151eb843e099a591c0ff031d2856422874e8e5f399c73f91e923ca01fc38b870d0e16165c5a78b23055a28540bd81b7036a1dc43ba804f01561c9c39784950ea21fac24180c107fa036478084b51e4547a60c88193032a38a470491e7809e029a8f2c70b09b213548f1cf1123263c728f0c70d01920fa28efc70d018a0fa28eec06923b7089413c483580ca476239bc737106947660728078a3af01348b051d59cce474e38691d1810e063a8e7c6c70d760db28e6c6dd0b061bfa118c22f04621b3a04fc5ab013d472e2c791aca39301dc0b251c782820db28e2c2030375470e08e91bf8dbe46fa39cc7392383212438946e39096175a2a4c6e3087a15228dfc31b067946f60f283e4a3771bb48d651b98bb2212e40b87358e6a212c38951b7a30200ca3e7c7390f9d46d608e86db063a0cf28d9c203023e06d28c1c6dd0a1e16142d4811f0a611ec638991830f6146c636e831d024a0cf28d7c6eb0b1646b636d86fe907720ec357477d8efa1fe642187f8a3571b6c37486fca3531fdc400c8571001469e0748308a34b1abc40291a3908620ea3ffc8570ffd468638683a707520ca4160519f90861ec2104c3070195027e104809f036d467636b856f0a0a1482114c229044e0eaa8cdc3ab2333022411382c0a32f102c24651958a9e45da8c9c08b0816124a8c8c6df0675463e8c78f9108ae3e0a8c7c46d08b63e021d5c70d075546360f1918b8aba17123e1c8450f8546264178768a30f0c7419d51858e2620748c1c843109d4606114822b0d9d45fe0358444a2fb03f428c517b8b4613128bcc6bd0d92158a8bbc1d90b8913be26584eea2eb168c26451738cf21c7a380c6db0e0145c6385870d190945be03280e5053e01e28b6c0e90619159e089824d00651236045848c8ac3159c35f85608bcf179c38f516b8a0245a606285c6a2cf37342cb8dd6a2b7022c202915aa2cb01ac8b1c403088d458603280e700f1457e0ec85e10b8d45760328446a2b7129c24651598b561c7a8abc70708fa45562cd91538e2620048a8c8571091453e11682bea29b1c1c8a5c2d122931c4c3d5883710a11ade36286b70cf2451e2d1871ea2631b3435f827506d94496383847d0b3d2b2630f8ac898931c142fc86ae94b71afc35b85910dfd041608281889493296c1d783bb1491296e52d83b518912fc6288851300651a06340868301812fbe3848319078a0ebc1cd4acba262449430b90ec959308b41404ab38e0e16c4285859a95632b241bd8385156615d45584ac995920df45f7857517e12b2656485751595451665385731969450e27484ed19c9) (ReplayFast.packedGroup 6 0x9841a58e36a59f3b8426b8ee8a59b021c385870d05854b2e1a192c51d364b2c14c8e84a59709841a192c5010e0b24385870d2596474c0e982c31d760b346fa829d256a0572965c6c70d6608e419d8343258a1aec38580fb1c2e0ccc5cc837b25931bf45e952c786864b1404382c90e161c341a583f71d36074c14c91f105863a146fa82cd1d754b1638681dd07d14b0e1a192c105921c3472991ff07d239448fd81e1054a38ac1a58e5306861c341f481d71c92079473281e11c5606f41f1870b1c9a0c0c14c829d0d1a392c6d6800109ba1c9a1cfd2c1073d4ace13092b2a5834b04962870b18764b0c1e186c70d760a641b452c5a5824b0c14c83471c994b0e363870b1c9646445ea82411b014b061e1870b25820f1466380870e1a4afa960c26107864aca95fc3f703a608140c552bd83a647c2959c6c70d761c2c1b58c3a873f0ecc35986c70d761c0c385839d073e0c6418b82a518762f5419e833b25662d4495dc26106d54ace36386bb0e1a394c14f8dad25660f940f092b985320db2130c1db04c14ad6043870d25694ade043870d006e00e46fa8e17256b03ec0d4818ca56701741f583f51c9203541c387bb0f72204441787430f3601cc8f5803b1c9a0a6472552b1840a06ea8f9c0dd23e54abe1ce87398e721ef2956c7030e254aae72886551cbd459e8b38daca55303d494252a78c521a42952c33304854a8e22c8ecca50f136426a928694fb036c53e4b5181f62d428f3c0c5018e479a950d2a12546378c0c98de6a547066c0ca8e0ca543384472481991bd14a7e73c81c11c8149e693c8e2b037e38b294ec1bd1cda06fc0e08e5104c238ca94dc13301ea03c4706479f908a1e7a94cc70b1d96464c76152978e16123c93d8495252b00dc04b529380c247ac13686171d854a46060922b23d54a3e4208798a51b1e1c39fc8410e7d4926386870b00f601fc0408e4d1d320774924528ba4fe017c386870b026604d41a1853907c60fac0fa85cd0b863acc2a285b11d4635648c986551d554a2638584d709b64a1e75591931d454a1602f80c1245a04e293fc0ef01ea49fa941c2a917d14a0642b87bca4ff2d44726527d869630c293dc70b0116464c2478dfd09563c1a93cc1c1038e392293bc53b1a5549d63858c3aa4e71c3436386bb03ae0db41f452719d56185c781526f908e1d1a936c4591d5d4546357871322a220e2935cf07248a3c82934c5971ab1213e4278712a4cf01440535265a41a29f2931c8470f4148ae9158798a4c30184928525f837e0654060809724bb1d3c422874494fb021402380a694532864514824114f9483638b814f2419496e38b8047009206e292cc4d709b63c0a395c72b24af1d4c060525580c2018c751525384320b1a928c21f04d147e6042870b23f1493e9268266a44f489c3cd524d8f3603d4913524b87fe15142205249a3a6491e01682c6a48b15742e54261810e0982921c0cf0e4549068c98f0ca453017c914523f81de03d45a88e50a47b395c8c98e5ea47701cc0028132a47303d491452378ece04ca91ac08b019548ce91680c0a45348a4060523190821d9a917c06900f148b63b3922b90821d4a914c755244f46240995223a44639940e78e2aa447071c0e58e44a437195472051fb80fe020472851f3810a06ac8f351ef80be0ccc1c381330f6e3a264228762942b017c8fd472780be00ec06a872380e6030450a873a869f20bc3ba42fb9d1236d42298e8c8003473c0348001010a0d3c386870b05f61c8c1f183e905ea07940ee82791e4e399c01884931e3a165c576472385f6473c3f58e7f23de486c74b834306c2391c02f91f302661d8c391873b0e4e0a746ed803b01aa01ca393c34f0592000490d8e9705b63b4c10e91cf05f60d0c1b08e4700be1fac73f91ef23e604cc3b187230f1a489c3b287270e4a020404292231e464894914803b22c2376a914c70b00260fe42488f1d07fa10c47805227806a013c12183331c51489610e8081096a12ac7808f1d008a0ff400952238686473c1b08e4700be1fac73f91ef23e604cc3b3872b0ea60bec1a7800105b63b4c04087170e1a1c2c26f80d924460fac1f281e51e4e17bc8f285d301822bc41568ac0a447473c3f58e7f23de0d84723834300be47cc09987630e461e0c06c81f50b9a174c79381e50b8d48863068440a43b0fac0f751f381de03d45a88e6685f7486c8e780691d2e000417d82830522482c6ed51cfa4363a5c75b828523e63adc000808505f6473c908834f00020b6c76982e9010201840f281e11e4e391c8f280c10ea61cac3cc834b23d5473e1a780010fd639fc17d870d01aa03646ed8f2300ca011c90e81e1239e0f8c90fc2f500f1487638683e505ea458290dc00105be0d3a90cc3eb242f0d0c1f14795850609e41a181328eb71d6c3ca5213838e04ca8f8c1a7240d468e42287948003468c0638000a34738241a787eb1cfe034403e87170e2a484c76982e723e2000406481e503c207747938e471cce06dc0ca80f500be47948f7870b234603041748eb7053209e41a181330eca1c9c3b88179055a2a32000c34f0fd639fc70482c90e1a0fa41f2834307d600040c88195240e399a000c0d123de01f40f787830f0a1c8c39387630e8e02540008005007e00dc0998e291bb6052c72351f185f6008c0658e09069e1fac73f802d16a2)) (q (ReplayFast.packedGroup 6 0x3b6473a92cb1d854ca67748e7f1da64b2e1758726a507032402e828304f209fc112860d2496494c14a8e96a4a7187c14a8e8c88f7098c0b492f104c238c49848e331c76390432a847b1c8d38ee063870b2326124c71e840508a638ea340c3ef07a911ee38586910c3e117c71e4265837a031434383d50d260fac187426382d24bc40e981df03ba09840de80c700ba1b1c35d870d04c60dc413286811c5a38dc72280d505de4c9499492cb018237943a787510ea600dc422884710821d14392879924a60a1c71793071c66087c23d818d03224a0c04a5253818e1c2c38691eb04ce494c7195313818e1c2c38691eb04ce494c73648d380ba48ec408879d04ce003400388d28d0309940ef81bd018e0174385870d051e4cc417793130d0248ec408879d23d6099c99ad2531da148ee02e87430ed648ea989c28f26620bbc13281d3037a017406a80cf1bd24ad49878e111cda03c491391ea8d030a3c99882ef04ca06f402e870b0d0220bc3aa879b04ce09b40059312a66713748f24681851e4cc4177826504c2077436386bb04c60dc40b492f103a606f402e870b26664cb455d8929266a0be43468c3f1cfe19fc340922ba45609b299ac70d17d24b3458f82a91cd94cce132826103ba1b1c35d826306e2307a998c26504c2077436386bb04c60dc40e981df00ba4adc7378ee701aa01cc3a0882f265a307a997ce79232639d2996c7890ed206f4063805d0e1a04cc09b80ef0b6206340c881f0a62b01f498a83d4a65720bc3e453239cda4c1c7345321837a031c02e870d026607bc077932284cb09941479320a41f174c060920f03e9099613092cb1bca00dc0ef8e45264a077471b82ef03a638b406a81bd00ba4ca40608751108e1c943a788450f061cec3a2816925e20314063870d00e60a0c132847b031a06440f7809507d60b24184447b84c2074c71680c70e1600bc07780fb0926004c7058e4108f6066c04b52cb84c2077c722932503ba38dc17781d31c5a03540de805d265203043a788450f061cec95a8e0b007201cc14182871c5e4b2c9735329810201f47199327a61e3792992c70b09aa136472091931c794c860e981dd018e0174385870d06aa4adc73780d500e61cec39e8845108e1d3c3b18747264202ec1748ebb259a4c3c16382c91bea00b404a932383220632990c1dd03a639bc06a81df1dce06f402e870b2642385c07881350a8a3b648c98ee101061354060532183ba074c73780d503be3b9c0de80c700ba1c3495a80fb1bea063403e81910182135426784d9252e3b82965c19103a609840de8e2f1c5a4874965531f85d2087c040870b0eaa1e6c060826f0c1a1a1434891e51e4d4c7607a81c701020e5c1aa817925fe4c6e9188772a6331f3c623531790221e9a98ac70b0f8e1f2c42088110f321d5c13793138182183426e869123c94c469888e66a60f089c9835311872e3b4a3bbc1c900fe1dda987c0850e161c3416d82c28eef0f440bc87cb10221dda92ed25d01814c363a880c0a3ab0e5c06091d502f14af606a80cf1cd64af46f7530b81e603c472682611c614a6e386929b0266021c077818ca613022496d53078e161c3404482d905894a3694681ee90931b0c35d870b10914c161cb8178a607031418453018e7e1d2297fc0f502654bf61cb82aea5f7142c2d8859c8317021c38b870d0612031406f818b23a603ec0dd52f98e2a1c2c38682c705cd4b6e385870d25b52d4613086c70d7605745a8836aa5ef017406a81c103de04cc96ed2310f0d4afe41787a49c1b4b7470692bf05064bdc8ecc0650092476297bd2f11b594bd629c85c31cc94bce36386bb06d14bc614b92bea5df116472b52ed8f4e4bae408874ca5cb392c971c0df05be0c2296ec717020e4afc96492dd06fe0e0c97192e5036a0ccc725870b25ce4ba69508a8ca5cf021406f82df24cd4b9636386bb02a21fac1b552e3820e1c5c35986bb0e161b1429886ff1a3e33140858a8b25c308140da52dd820e1b1c359833d25b94b7e10985f2a5bb1c2c5ea52db845a0b1a398c7a70026204439852d98032011c0dd818ca5af0f0c1fb52d582aa0fda969c14907ed4b4634d868ca5971c5c06281d325960c22964d2c924e94b2e16f81ba9007213440152c9a57e1c2c964837d1b2d4b2638589e91ab24afc35986c70d761c341ba86ff17aa162c2c8833d1a7a170c6b78113023a16c40c68e64a58f48c43d152c38eae0302960ce5304c238da95fc70b073e2c12959c2c71d7530de1b587cf87d61f3c8b84c2980c21c2c38691eb04ce494c728439f873e30a436386bb0e161c345b382f905ea36541f183e503c24acc1b64c29a2e21b1c35d870b1852394c61b82f905ea1f3c6ca8369256709d4956cd8b0c5e36026cdc27506d130de3858b668f9f1c2c93a83c5198d1ef63e787bc98530984043870d257e1c2c61482f916cd30a63858cc70d8e1aec1b591710e1630a41e28c3a98531b1c35d836b0d661c2c71b8d9b0dfa30a461c863b186d366e35986c70d761c2c1a5837306f63a6c14c833b259121263468624873f45c435986c7073e1ef442b87a9256621245a8833d010e1c340ee818b16a20ecc38b87eb037602343858bd51b02090416b4849873e1ef442b88490766366c95652b3a5864b049598e52a5874b041a192c304c24b1471b92d1258e4b2a968c343258a) (q (ReplayFast.packedGroup 6 0xd0c1f183551ca603d40f4813103ce03540de80c900ba064495b81f10f0e21043b381350a72170c98f8ee30bba3b9429e846925c94c7e064845908ca4b9676c8ed7257b100c22252b78e2e07a413181b70e1a0d0c1f183550262079c06285cd0b864adc772854f1db2114c22c8ed71dc612d427d52b78b9a03142ea8ee308d213ec25a8ed6a50f1dcc3b88841108e1d9c3c2813524db07c429c85cd0b8548de1f5870d05f60d0c1f184ad86923a6a17dc3eb01aa098c0de805d05f612b472692ff0ec621143a2873b246e3a0491dc03b267548de06a805d246e01cc01b92e71bdd48de1318e4d00fe0fac06a80c505064b9c1848def0592263e01b898e895b035413181bd095a3bd677a8e4b260e39441749221851e234a77ac0d504c606f402e870b050e086c469923b05e22044733879d1de912b602e81bd25fe1da4417879b0ec6211439d80d50e1612b414788d300e60bc4003803b0d0a3bd61358c5f8c1a1a424c7c19501291f8e0b88a8c8d0b3b4c9838e96895b01740de92ff0ed220bc3d2879b0eaa01fc06a80c50e16087c17480c111a609bc141860d06121a4416482b1055e4c7c342839703ca3ba21e5c28f0fc50bee1f581e904c61c5c0db83cb095a01fc38b81e904c606dc02e81bd095a4bfc3b188450e761da4417879b0fc60a1c141876710821dcc07a819105f605ec2cb930f25c63a5474181e5263a3a123f1c0d5037a017438588d300e60ba4178800704d64c3c30686911da512b606a8263037a11ec46982e9261e394223dc26305060a1c97242fb8322035413181bd00ba1c2c17d882f0ed21e2497f813703e2397c29c85cd2326170c72b85451cc90bee0f480d50e820bec3cd87550e2e07a413181b701aa06f4063805d0e161c3401e847b2326123c8fc84ad014a3bb477a82c3099a3afc17480c088f700ec0038e8f08f60a0c971447b81aa06f402e870b11a609ac17782f10c1a3b8434891ce85f71c5c13181b700ba01b40398283050e0bec9718e8e85f7031c3859193091e12b497182fa87971c5c0f48263036e064406a8131037a01743858e4d00fe03d497f87690ece20bc42087550ee605e40bd83cb1d56464c8fc926d1d450f2e03f81bd0d8e1aec2cb8eb303ca0dc474d87cf078e11fc0604263818e1b1c35d870b0e1a09840ee81df03a6098c23d83cb0fc60dc495e8eb31cd64cdc9438e99259a0b1c164802d0062063424981911d56020c60f932d261e20bc6f7874b01291f8e23d81d303be0984063870b26124d1c4c792210fc5263e38b86bb0e161b14040807d010639b46f88ecb2532464c8fc85450ad217bc76685d3131d1f8e9a39309079611ec0e981df03ba09840de805d0fc63aec73680d5256e03043a98c5f1082001491b52b7a61239b438b86bb0e161b141798ed30d221a3434d861f0bde3b342b48ec30ba615146994c5f88f6074c9848e6d01aa4d1c1e581bd018a031c02e870d0e9e1d4c42288410e8a1cec3c1876700e604cc990828301de0fac0c6819106124d2c16480948fc74cc41e5847b03ba06f402e87e3000a4adc09982eb24651f8e9989347079611ec0ee81bd0192031c02e870b0e1a317c0c6802d005e03bc24981330ec61da4422882f0e761d543f1807301820a0c17582ed04f63b84774860d0c3e492c76c5331819e4cc262fd34708f605a497881d303be077413081bd00ba1c5c35d870b0e1a1b149a493312696030417582ed055a39bc77486910d1a1a6c30f85ef1dc615a476c85d30a8a317a9a5c3cb08f6074c0ee8261037a017436386bb0ea61d54420882f0ece04cc078934b265a0dac60f534b9bd24ad4708533182d24bc40e9870b01aa035c73d8de923f24cc473c5349832205a497881d303ba06f402e80cf26920b2415380c10e9e211439d807305060fdc0c55349819e4d1c1e5847b03ba06f4064805d012a1d243a38841108e1d9c3a88137018214e42a282eb05da3b64774861f08914d1e98483cb08f6074c0ef81dd037a01747738e7d1da2035404082eb268e03043a78753108a21043c1876707de4c829a3c1df018e1c2c9a193459e363bfe8c984931e1a10142298efe879711ec0ef81dd07960d2477353438e16134c26b8f0d1e4e4d0630f86908fbb195478d43cb84c6074c0ee81bd018e0174385870d0fba4af474d8e6b25064cdc9438e99259a0b1c164802d0062063424981911d56020c1e588470e8e025499fd30f1bdd0f2e3a8878501820f2c0f7528784c605a4978870b250e3aac32a8eb7267b1a34238869b1d5d4cde01b80391bde4ad4709528784c6031c385919309263a8c20284531d3d4a0e38592868fbb031c38587dd2443135426e84cf09b24794348861f1e063c1c24784a708d63bb23eec1d303ba017491087dd108a1cec941803b266e39bc06a933b852a01ca99cc2f31da54cde1a4847aa66319549688e7ea50711ec0ee928306923a12941c3430192089414c8278a4430d0c23d81dd00ba4a0c1a49220a653031c036870b1d1e464c249840505f5488606480c70e163b848c984931db200c41fc854524420a02941d30908f605a497881dd25061954965c3491d754a0e1a1847b03ba017494192cb2652183492593310c3e0d2476c533186923ba2994c0c90e160a0434882251d2d4b2e041930908f6074c0ee81bd0e164ca4348808326120174306924b0c3e) (ReplayFast.packedGroup 6 0x2ba673c83970caa165c6354a9587960bec13181bd018e0174385870d1c5638c4722807f152a4c946148e33058e00c41138e2f050e2ba472382f11c762c8c06793269c7703243068617088e38f2574c2fb04c638ac1e58e45018e1c2c3868c291c660b1c01884931c82165c71882271c5e0a1c1619325152a01fc0de805d0e2e1a44346860d1c762c8c1778e3724e61a6c17c8e2d1c8617bc2e98ae896472c8c1344c2985f60f2c72293251c622a541318e2b00fe06f402e870b05d230a472386910d1a183414782690f3a20443ab80c11c77035c34d8e4298530bec1e58e4504c638ac3858e3b1c822ab62cb8a9b8caa35621e5c2fb03c638c414782fb03c6079471b81d91c5a0fbc1e5447b899603021e5c2fb03c638c454a82631c5601fc0f28e3705de076471680d5037a0174385847b04d218343488e470c2e38f48c98e4109ae03043a78751108a211c3a287a1079638cc1cb8655056d2a56063870b0e1a086410f82c71c6511ee0f182fb04c638ac71881e51c6e0bbc0de879d10221e6442087c70e9a0f2c719839707a50f2e13181e31c5601fc0ec8e2d01aa031c385870d05864c3c164898f1bc90bee0de805d0d8e1aec09882fb079611ec54d83c305de0d541b8828b18524a2c0678a9503b24c4c6f48799261e210473687c7256d2a561e1813104c6079c1aa82ef018e0174385870d152a0e5c55682670432086c1638e831be24b9c0fc8bfa955b06f4556528b86aa0a2c17781bd11a54a0e38584d709b64cba93fc39717d130a61778263037a031c6148aad8f3221043e383d495370f2c14582631536394c1e581310d8e1aec556524d8caa3aea54dc13105f6493c92483cb04c61c2c9398e4905162a6c92682e905e239b473f91ff05fa1a32926c2631c920d2c9264ad5858e39b223dc2fb0262098c23d924f15aa394c9398e48a49f07640f28e6e95ab0f2c145813105f611ec92483eb07961b1c35d8a9b155b0dc41a59295037a017492780c70e2e1c54385870d05d20bc475d8ee9058e0b0c987868d006237d434d82f909263b8c2628ee109322ab254dc0f507960bec098805d0e2e1c54385870d24e60f8c1a18a9b1cf2165c92682e905e239b473f91ff261e1a346f4869b05f239ec262849915a9493602e81bd249a4c4a54dc1bd018e1c2c3869193092639d40188545058e04e4736876905d22a6c8f552499dce49cc73e447b87d60f2c17d813104c61b1c35d83c306aa0dc460f847b0b72492414783550e1a2fa403f82ef018e0174385870d072e05c476882c705864c3c10c82c91c0e099c0678037012a4bac3ce524980fe0d5417781bd018a01740ec92ff0ed220bc3cd87a526260a0c14393230612087c1cb8ef585920aba578c8410ece4bfa2dcce6503b2392223dc7cf06aa307c17783c307d604c413185af03ce2bc413181bd018e017438a870b1252492429d85450b6216e47318e57184a464c77a85e91cbe030423e8753180621048bd879908f630a2924c9290b5e04c413181bd00ba1c5c35d87150e161b1460a85630ad2464c72f84d508fa300c77a80c1250a1d4c00688410f32099c137847b0c1a45942634ef58e16464c13180c5019e035c6f38e61261e17a495585010d36399a578c3c30262098c2d781e7183e2a540b881f7147d2a563868be887970bec0988263018e1b1c35d870b0e1a1b147268e6b24e607641b88e9b1d660f2c25685971d56464c2498ea30ad200c42a282c71d320e5c63244ad8e1a307c1e28c6e87970bec735813124e63a6c1318e4d0e1a0f2c74c839703fa31321e5c2fb1cd60764759813124e63a6c36386bb06e2098c72680c70e161c34163803109263aac2cb8349183d0bee13181bd018e017438b870b0e1a07a406a82fb095a07941e58e4d24923acc9418ef506860f8c54a8eb715e20bd493f8e99058e4c3c98380311bde06dc7408493032a0a447558597140549fe92482ed01821d3c3a9884510821e0c3b3928a95e34a0c0de80c70e161c341618e9905da28540c88193032a384c8f38dee952b3acc0f480c70e2e1c2c386868d05fa1a6c18182c31d5e17bc14b8e990ba62a5456082a915e13bd617d84ad07960794759928324fe49241318e4d01aa06f402e870b25fe4bdc3b18769032a21144178def0f061d5498781f501823a642e982ed1d5e4b4475b43cb8696035413181bd1dea06f406a805d01ea4bfc97b87630ed20654422882f0e761e6c1e5922180ba0a1c01d8072879703540de83cb1bda4c1c1458df105d2234a256c2fb04c612b49108e5301ea4bdc0c8853ca44306f425692b301aa0bbc91052b3895a07a4098826303ce0bec0de805d1c9a3a6c97f92b30ece37bc42087c7261e3a6417592b7872e0f42256c34b09594ace1318e4d00fe0bec06a81bd018e0174385870d032a07bc91b8789072e20bc74c874b05860b2401b8094a46f03d403f928702f10bee38683eb05f60d0c1f1923706aa4adc29e5295818e1c2c3868219043e4aca29ec1e90262098c0f392951dc614f476b845308d23b64772854f0bba170a94ac45908de4c7c76c854f1dc914f61318e5301ea01fc0f4813103ce03540de80c500ba14f409a8763108a1d143c192bd03e2173427d8495096a4a546fa52bd818a031c0c981951c2e37d402784b5015114f606485390b861774772853d257a3b6295bc2630e1a)))) (q (q (ReplayFast.packedGroup 6 0xabc15b82c90d0e3c3479391930fb91a1e131806f261247ec0de805d01821d5c40888310eaa20bc3e4845f018a1c342cb91e307a60fac18686930d0e18cc63d53398e164cdc9998f0d268637e299bc70b0d1a150434d8f0d099e3c1a99ac19100de4c2422f932903c24cb4175839704c647ec0de805d0e1603043a88755108e20bc3d087c926624cd47868f271c4f39f48c98193032a3c6c7138e070caa479c16482b2a66b4cb417583970e16165c8f183d307de39d48c98ae8a3c71c2c8f1533188be01bc997c70b0d1a150434d84711e0d4cb63858ed91dce464c2cb8ee0a6534a642cb8ed0a64f03d471953259d760bb4774526d8a8649b494b521983de486497f532185221c9a91dc05d1bca4b9c91d8e2ea6270b24989531f818a031c38b87150e16029c056801d00a6124c25f531384c601bc98491fb055e0acc10e8e970caa4ca278fc1571e3d4bae14c836b23b54b9624a848ea57b39b40c98e14a5474c2495152b39c66379471791e71deb087477a529780ba04d2945c5d318e94a0e037930904c649ce9789259a556399a244c65509114906131806f261239440de805d03c638cc97f9237078a07ba91ec2eb267147962298ebe9e0314e474fc0f5026919469278ee703ae39f22a3c65519091506385934080230bac1cb800f0022060424082b686b3135c385928309ba3a7a1a9c35906a645421cac0f50b2e19440c085bf072a151c2a091509d3f136c0ec898e9bf3464c78d4a95a4b23c442698f1c8a873b9c0f18e3687971d3c0604295a3f23b82037c2950e164cf40374295852a1c2c03786910c1a2a540ea83cb04c601742a18e651cfa01fc06a828f1bf23956385868d0d221b0c35d869b0c523c848c984cb1e3537e60de80c10ea621043cc80c70e161c3459192512669150e14a870b00de1a443068a9503aa098c0de80c700ba1c3414785431c9203545568c29058e00c410c84931646020c72f4c29a3f6394410f8b22955b1c2c26a84d92479150e14782950e1601bc348860d0d1a2a540ea81bd00ba01fc2a18aad15aa2c8c26a84d9265d2b5606b869b1cf52ab6063870b0e1a086410f8ad48a8701fc14782950e1601bc348860d0d1a06f4063805d0d861aec38680d50c5210dc8c985430432001c10f82c72532135439145439646133c26a869b1e290bee1478b22852b1c2c037868d152a07540f083cb05f6098c06387170e1a0a5417782e9258239bc7738ebb05864c3c34d82f9036e37d42f78ee3051e150a14ac70b00de1a3454a81d503c20f2c13180c70e2e1c347268e6b1d363acc1758e9905864c3c983869b05f206dc6f78e810bde3abc14a8543832a174c502406f952a0784037835786ae0bc41798e9a86af3adc1778ee880df30a454a81d503c20f2c13181bd018e0174385870d00de3adc7338e7f1dd23c9c8f2807f01821d3c422873b06ae3b4c163822724423a5a1abc2631cce01fc0de805d23ca03043a888470f421dc406280c70e160e5c10f82af059247a40be85971e3a464c2498f11080a114c780406f98522a540f083cb04c61c2c0378eb31dce39941ab8ed1072e150c26b84db131f490478d454386ae3b4410f82631cca01fc0de80c700ba1c2c0608751108e1e8415b865526890d5e1318e6500fe06f406480c700ba1c2c38682c70062086411384931d2a3c6c14384d71646183430b84471e1901be26e8c2904c6031c385806f25e239341ab92ab2326124c72b84050a7f114c72a435784c606f406480c700ba1c2c38682c7261e4c1c01882191bce392c03e82871646183430b84471cad01be26e8c29152a07540de805d00fe03043a788450e7601bc1ab8e6b24424c8a1abc4dd185206f402e807f018201bc1ab8755105e203c3a788450e761d1454a81d504c6031c385870d0a7e150c55685971d960b0c98782c9131e3802556cc29152a07540de80c90d861aec2df8539155a3b0c6cec62508912ab61318717261e4c1c0db8a77032a48846f645438e2e3aac74c8597261e06dc6f7819514ed14fe26e8c29037a017403f80c100de0d5c3aa882f101e1d4442387e9152a078436186bb0e061c3421b862d155a367474d8eab0b2e0ffc2448c6f0b7e35542fd83950722150c29f9150955b13740de805d00fe03043a988410f321d3c4228745018e1c2c3868617155a0b1c161930f260e08641648269050e263c6f64aad9d96165c6aa4357818e1c2c3868475092600c420282c71d7e114c94c406f89ba30a40de805d00fe03043aa882f0f921d4c42087990e9e21143a28a9503aa078406386c30d761c2c1ab9193091e124c3168495155a101426f91f924e637e40378dfd032a4a5a6fcc07f1d3e37bc01e8195012d01be03f805d0c2e4944037845324be37e2939ce7508a639ca556c70b152a07840ea84dd037a017403f80c10eaa20bc3e4835723262ab473d84591ce92ab61e58a9503aa1c5c2f7870b018e078426e81bd00ba01fc0608755105e1f241ab91930e9e21143a2870d155a0e5c1e98c8118ea07b42e992970c2e3aba556cee307db116476c4357837a1c2c5748357155a3b821abc7030e161c341cb83d318de0f5c64283ed0b2e16543298eab1b420d461ab835122a12ba6385870d15d239ba71dc65518d530a654a81d503c20f2c131870b0e1a035406780d71c9239bc73e8e7f1bd239ec98791f91cda) (q (ReplayFast.packedGroup 6 0x1c2c6cf8ebb253238cc7688ed301ea06046ac83b5072914f671e8ec31db2121e07a839703010d660cb845f04c601bc98491fb037a0174385870d090e07940f18ef526620d646d191930a7a1a0c3b888470ea21f9c060468382f605f407a83971c6d14f6037845f03ca3bd4131930923f606f402e86571c1603021acd331090e07940cb845f0e161c3434183590a7a464c3f3d1e9259d14f67888e75152a13440ca927a86b30644341933100de117c24381e51dea078c0cb8263261247ec0de80c500ba1c2c0608751108e1dc43d087e906b21f9c8c98c7501ea06041cb853d1cdd31d671b8e41002212223f3ced9072e386a341d33100de117c24381e51dea078c984865718e9121e0cb845f04c601bc98491fb037a017438693311c2e3bd40f0800105da39b4719923f090e05ec3b987711082211c3b387852431121e03793091c2e4cc422f8ef500020bb473681e11c664a6499c819704c647ec0de80c5018e01743868191257a06546f892e7009e479c74180a900760a4424a80730e7621143b187e725fe121c1a1868307c60bf46ae4e17a66201bc22f9339032e098c98491fb037a017438580c10ea2211c3b887e91c2e0784000923b02f6003c07a8e3d1c66464c929523b84c601bc98491fb037a01740608751108e1fa40cb870b2482493c8c9923b001e03d4929c4891c8148ee385924f23264904131806f261247ec0de805d01821d4c42087670ea2211c3f48197247638b473c8489026a14e4929523b8e16464c0c8826300de4c248fd81bd00ba03043a988410ece1d4442387e90e9e211439d8197032a48ec94b853924a6122470092e726423a3a929c0c907f21112927c19108be098c037930923f606f473a8e3d032a37f497393211d1949060c8826300de4c248fd81bd1cda38cc0ca8df125ce4c847414e178eaa20bc4078751108e1fa43d0877123f606f4062870b03ce385c0be817b001e120c1cb8ed91dd2464c2448ee089071d54417880f0ea2211c3f492991cda3b4424184950b7a17342e984fb1d99385e0de80c5018e1c2c0c8835306b248f476c8e6f2326064c0ca8ee11c2e37d432a804f090e1254054523d8e1a47a61cb8c6e86b339fc77491e9072e0b240c0800d055d0d4e73692bd1da216f40f692d3195d065e22f826300de4c248fd81bd00ba1c2c0cb81d503ae07649968ef526524ce41cb80c10ea21d54423882f0ee21f24998835923261a1c713835301ea05e21a9c3970e06489478d8da10b2a45c41e983d70ca60eec1a95225872e1c2c38685469c4f39142cb8e408d0f3c9c2cb91e286b34c2499483971c7a0d241eb419788be01bc0de870b0d0e07940f181971dea389c90d8da3232615049678397246e48941ac52379c8e135c720522580ba48da6d1c1e303ca117c131806f261247ec0de805d1cea38f46d180f5250d486e9848ec30a82195a77acef505d60bb476c85411dd13bd69848ebb1d86150491e4e27832e1a1c0f181e508be098c037930923f606f402e870b01821d4442387710f42368c8c985411c16389c0bc800d01ea0adc90d8e469c4f1a1c0cb8e0b0ea621043b3874f108a1e0c0f285af037a05dc1cb926d1cdd382e3a988410ece1d3c422878303ca01bc9848ebb248239b26d1ce3d1d863b6407a9304832f1a1c0f181972662368c1acc3591cfd368e037930908be195c05f816f02e2064413191fb037a0314064805d032606546d184d109ae49ec7208e1f1c023c0c97391e71d1e0b2401d821d055e1e8c42087290ece004c94b83f90a7211126d1c195017e05bc0b8870b0e1a478c8f48e09099611fc23b82c905be3c8c62882b31d2e48943d187dd90821ca232bd29909ae3b4a0cbc68703c6079403793090fba065c242d23d2649065e34381e503c61f740b8819108be098c037930923f606f406280c700ba1c2c060874f0ea21d4c422884710821e0c3b887a10fd21d9c63a8e1b2326065c73f924f1cf2004432a84850566125404982c9015a37a20cbc16f02e206440f181e508be098c037930923f606f402e8703032e064c0ca8e0b252e4bfc29c850b0686170c2e681f50cae368c32986551dc236841a94da38f9e14f232bc3430e06368c77491e30f9e195c1a94e0b9c16379497392b29c37064473a8193032a386c6fe92e723ce3bd47464c7584c601bc98491fb037a0174060875310821d9c71992cb25fd1f760c8845f04c601bc98491fb037a1c2c34885411cea38f47618ed9032a0bac6fe92e724a61c9c746468788be098c037930923f606f402e870d26524ce434381e72662000417680c10e9e1d4c42288410f061d9c3ee8c751c8a486473e4c758fba01bc984845f2652098c34381e726620004176933923f606f4385859718ea464c73c8a151c8131d622f826300de4c248fd81bd1cea285471e47dd84c601bc98491fb08be4ce40de805d26521a1c0f3933100020bb40608751108e1e84385819102e21f747138f0c8fbb05c40c8826300de4c248fd845f267206f402e93290d0e079c998800105da03043a988410ece1d4442387a10e16165c3ee91931cf2064c0ca8e1f1c024b9c98991e68fbb165c0b78171037a1c5c3868e751c7a3c0c94b819524f616c426f85ef18e91a1e037845f26724c24994826323f606f402e870b03c24cb41cb82eb01824cd43a888470ee21e849988179001a) (ReplayFast.packedGroup 6 0xd4403486531dc20fa41a182aa8ca71c341cb894d019603a41e9cf150e2e1c342f7928b1cf10d46176806f0e1a3aac1a88ee107d20d0c70d43519d56087c1768da1039601fc3818397055e0adc1e983d70772194c1a84e6980ba1c2c386808925b60b1c75580230062086411382f11d1e0a1c591860d088e49c270dc05d051647aa6d1c3471d5505de38581771b46382e0458efe9b472ba40bb8f211b463b4470581c9037e28247734e0b8e161a4430681771e36132c06b807f00ba116478685411d660ba410f82fa9b471c2c346806f0e1a022416182c70046203617f80ca85570d8497f8e2682ef1c2c968817684c71c2c406417780de1c5c38a870b05561c2c346817704c6165c03787170e1a3b8478a83e50fd6367c2f78e79126f174c49b4d9fa4020822131c70b25a2098a406c08b092600944064ae98e164b42131c06f0e2e1c5438582630557022c2478493004a367a131c26305d60aac2cb81cb00fe01743858e271e2a035c26780c10ea621043cc86910c1a116478185411d560d5410f826e85571c2c96882aa901b1c2c0458e0b091d0aae033806f0e2e1c54385826305d6368c1554359880a037c26442ab8b2e072c03f805d0e163c5406b84cf01821d4c42087990d22183422c8f030a823aac147925084c7165c0e5807f055631d4131929885571c2c3868ecb01124b6c1638219044e2ba20bbc17502e205dc155880d1c8a01bc38683591dce0fa41f2834307d64bdc504c7eb1cf92036504806f0e161a34406808b091e124c27a8ad5804a032a504c7150e162034045848f0e2e124c20284c9004a39a2406c80d0b2e0aac0bb817100de1c347138ee107d20f941a183eb25ee1d1e3f58e78855705c40ba806f0e161c3403382ab06b23b9c1f483611d664b44145806f0e1a0fa41a183e500ba1c2c79080d70e8e282478d47479e4201fc26587471da20ba494847479e4211d40b487170e2a1c2c386808905864c3c3f582f51c0e13140db849914010d6603f870b0e1a0e5c768808925b631d41638eb31e36086411382ef1d2a0a1c1ac92d11e410d6602e870b01ae132c56a42ab8e164b443868067101a0aac996806f07ca165c0ba807f0e160d643a38a098116032c183868c8e8f3c542678e1a86b320342cb817114110aae406859702ee05c40ba807f00de0174385843709b20d6473984df1dae0a5477080cf006e022c2478493092a0fe404b87490e8e210442387290ea2004c15580c09daf1b0c35d870b0e1a0fa434883610c5139ce0b88597101a10dc1ac87150e1601fc0ba859709b2386c045848f0e2e124c20284c900ce39a60378d469c3701bc02e870d1dc23c5406b83e906860d8475582e91c2f087c14591f501810d66033806f0e1628241ac8ecb0116123c3468e0b89ea032a504c06700de1c5c38a870b1412368e045848f0926367e20284c91a8f037c0654a0982d201bc38b87150e161c347658ee11e2a022496d82c307ca3aac145930f05fa1fac17a81b7098a28242f78a0509d62802406c59702ea01fc385870d072e2034994808925b60b1c10c822718ea4b445744c758e1a02243858c37858e00c42494ae980ba1c2c78a8eab1d1e035c26782ef050e2b56348860d164520361cb82628a7b03740654263886e1c2c13184df06b20ff434643598d861aec385808925b64a9a131c5970e2e1c54385870d032e022c247849300621014264808d08b20b1c243419788b23c52037c70b04c6065c06780d700de379c73091f925a24a0a037c19701ae033c037870b0e1a0d640eb81d908be49ec29e8a9b101a2b547738f1b1e4e0e5c71d4ad58a7a1c34637880d00de065c06b845f153614f4067927b06b207640eb81d50d761c2c36283971c6e3ba4770865515aa158c93b8ee495ab0d640eb819701ae20341cb80cf1bea3b8c06285e909f612d42358ed6901b01bc22f930901923b0c4068445080611ac75f480d80de065c984835903b23b440ea8e3301ea14f405b81bd00ba14e42df880d10821d9c09a453d832e033c06b845f24f60d640ec81d703aa01bc98486bb0e1a1b1499693290a7a0e5c56a8f1b15d2158c78b853b18c92ba622f8359032e033c06b927b15aa380478a80c50bd213ec25a846b1de12b5622f835903b201bc0cb80d715361a1c984932903ae4cb41cb81d50d8e1aec385870d0caa07f461b8c4695371c2c34685410d363c1a398cf270a8a391a341ce0923f23c8a14acee71dc637d42cb82948a7b389c6f291f91c85121e7688df11d9a165c8fc8eca87fb1a6c7664359832e035c06780d500de4c2435986bb0e1639b46f48e7b23f239e41ac8e7f0caa0ff41e186510b2e1bf46ab86411a8d0ff60cb80d5019e37a406b8e7b23f239e403793091cda0d6473f86550e161c347378487072e0ff46358e7308f212d46284487832e03540678de901ae39ec8fc8e7900de4c2473683591cfe195405a826323f6032436386bb1cde2ba41cb8e7d03c638b407a839525d639a21cac05d0076087439882b686b3065c06a870b15aa1a320cbc06f04c61c2c22f81971cae464c2a09282832f117c131806f261247ec0de805d032e0d640ea81d703b23bd499c80c10ea21d54423882f0ee21e843f4880f0a7a15041ca817b0d064c9a1cac70b0a7a464c1ca848718ea03d40c083970fcf2a6c77044879c8e121c77443958e06))) (q (ReplayFast.packedGroup 6 0x1bc36386bb0e1a0bec788806b248a37b41b88e4706aa23fa17dc05d0e161a4430682fa802305bc0bb806f002248942e3819788ba116478b85dd1e2900460088f1d15d2065a008c16f05d601fc0e4805d01821d4c42087e10ea2211c3d0877102ee004422c865698eb177422e8f248caf01bc02e870b0b96171c29c844108ba18343488f230bba3c920b7c1770cae05ba61bd3010131195e045870b092600c438682c708ea30dc94c416f82ee01bc63a8e0b02de136c54a865700d602246f6416f9c160bcc0e4817700fe01bc02e80c10ea621043b3816f2612385c76192451d2e38ca70bd309186f01bc2e3845d08b230da0b7ce0b05e607240bb816f1c2d3ac6037805d1d4649147188e979e02172a131ceb10bba3aba0b7c08900fe0174060817700de1c2c3869307261e0b0c16382c9004608640b78ded04c63c0a6f6c7170b96171c065854f01da03a42f942638ea2211c392874f108a1d1403f805d1d1a37f401d826282df01fc02e80c10ea2211c392874f108a1d146f6803b1d2e3aac6f783ff02dd3a5e02e8617050e2c8a6f6c751108e1c943a788450e8a01fc02e8e8f1bda0ffc01b816f82de025270bc2f300fe072402e80c10ea621043f0806f1d963a6474b8ec3248a385c7194e9780de01741ff86170882386e29c85ca9c1705dc63a83c300de1b1c35d870b0e1a3b4c78e808925b63adc7058a95099611fc9228f2306e2391c8af87cf01ea0d5473f8be702e24bda705ced301124b6c75b83c306ae072403f806f1c163c449228e471c2f172c07a83550a724a12705c06f08ba11647928f230bba171a342c74f108a1cec769808925b63adc910868498eb31d4984854108be3b0a63ac06f07f931961aa88d2986f3b342ee8ece87fb172c29c85c7039201fc38b86c30d761c2c34686910d3618a403592450a9e17cc07480cb01123b2c74c83fd1c660bbc265847981ea0d549424295a5fe39120f9c2c904b505de0f981770e16382a0bbc17703e63c9c78d829501aa033c73e8e070fd63b9c987847895ab183c63e4a098c2e31f214ac17703e63c9c78d84d700fe05a4037805d0e1a0a5477384871da20bb45048eb307d20d0c1b092232472389a504c17703e63c9c2438ed105da1cae03f806f00ba1c343f583e91cfa0d0c0df8e16890f01fc037805d0e161c3404492db1d660b1c1f482f10432089c1a18e95050e099c3ce88110eae03040df8a08852b05dc0f98f27052a4c2423cd2251da10aae15b800d02f10a560bb81f31e4e135c03f81c900ba0bcc0608751108e1e8475982951da219541cb821f056d0a560f981771e4e135c03f81c900ba0bcc06080890ea2211c392874f108a1d140f9807f00ba1c2c386930f05860b1c70382c9043200dc131cda1012a11e40b7c16f002507ce0bb806f0556121c56a829502ee4ccc03f81cb090e0aac1318ad50ca60bb402e80c10ea621043b3806f0e1a16540f9872b1dc60fa41a1836112974bfc721472b80de165438591930e2e1c344a541f380de165403f81cb05da0174060874f108a1e0c386817103e63b8c1f2921d0e5507ce02e80c10e9e21143c1870b232607ca56ac3970e16464c03787150e1a165456a8c85186e19fc34f8c88986f1b0c35d870d1c352b5603785950e16464c78884591e450d463078ea284c70aac037826306a20a5606a80cf01ae0a54395c5950fd639ea1a8c177266601fc0e5848704c6194c176805d01821d4c42087990e160aac8c9806f0e2e1c342ca83510e56252e22c8ed90fd639d42f7928a8e5701fc0e582ed00ba03040b8872a86a30d44783472b8e9e21143c181f380de116476c81f30fd6174c73a468386860fa22cac08b0e1616521a8c2ed00de01743868eaf1dc6087c30b83e9068609ba0f9c70d1db20f943f583eb03e639d2131c1770556121c0e5807f072e0d44386870b190a1aec8c986c30c5a320433f8c891296022c03787170e2a123c24980cb04c60d621a8c351019e035c34143519d6e0bac999805d01821d5441787c906a116560768ad50925121e38582ab232601bc35d870d0d8a1654243930926523aec1f483e506860d841f587eb1c6615a473680f50a8a4bdc0b88c64890f121c63a82aa8ca7000477444878b2a1c2c155919302ee4ccc0e5807f00ba3b4c74c8ebb05e2121c395879905e201bc38683e906860a2c94945958556121c2ca930926524a8c8ad91e4890f022c037870b0e1a033406780d7090e0b1c01180ca8b2b05dc1e183570e160aac0459333039601fc02e870d01821d3c42287450b2a30dc3294da1806e0262329c177266601fc0e583c306ae0174060874f108a1d1435d870b0556464c361862d01161c349948e990c2e32040b88459090e00dc97280968b2b022c03f870b0e1a3b4c16182c7059200c411384911d2e1254901803b013238221a8c34707ad0aae32981770b2e3c742ca9333039601fc037805d0e1a368476582ed1ce63b841f483430e8e03043a887530eaa211c420882f0f421d9c3cc87c905560d423a3c0d50e8d39ce765870d072e25344a58e6981da032a70dc62319011c0e78e86c30d761c343814da182ee165c78e9333039601fc73480cf261e3802381c62d24e23202329c5971e2a035c0bb8f1d0b2a4ccc0e5807f00de01743868e691d960bb406087510ea61d544238841105e1e843b387990f92) (q (ReplayFast.packedGroup 6 0x1d54417880f032e4c24008870d18de16f41cb85d31cd948ee24c89689d1b16bc2434af181d216fa14ac05d0529195e03f805d15e20bb4060874f0ea6211442087830ece4bfc32b4af180ba3a347198af10f0d48de96e81f489130ffc24446578cae38b2915c70d18dd483e75d8ed90ca6464c3f3515b8392072c773448789be1c5c0f485d30bde351217dce6f05d639b20cbc06f0d8e1aec386819707d20db4243899f1dda2fa492282fa9ddb000499984db09ae49ac2ca8a95248a3c6a4cfc4df099a48ec93b4487832e01bc90080110e16121c4cf8eaf01da165457480cb1d56000404489a50caa3a624cfc487032e1c3403792010d761b1c1f4836d0fd60044361915b0002483c0df8eed1cf6172c2ae80ed1cea18b40658617133d483e0cb801122b6483c000515b8e1a01bc1f2870b2455121e0cb806f0fd6004438b84df247617bc243915b1cd5121e3f58eed0e1a01bc1f283c300221c2c243865324571a346cf830305162262395c05d0e55483e386806f07d20d0c03f805d05e203043a78753108a210439d87990e570a2c039800704cd121e178807f00ba03043a988410f3248ac037870d07ca0fac907872b090e3b42915c06f0e1a0fa41a187eb00ba0a2c13391eb04364c8a907c07f00ba0bc4907515b9d663c2e2e98d449dff48ac0604eed839606fc73e4eb185d247aa746ce6d0caf174c0fa419788e2065c77180ed002201bc3858ae90ca6195c76c806b2326385e7708df981961a163858089249a269232bc65324723a6a0cbc471002201bc36386bb0e1607240cb86850b8e4a0c2e6865718ea464c9228371246e12b46fc92891bfb0d5460f4df99e463b5c8af87631cfe21149284c7580de171c54a8f0722b6177477684691e15195e03785c7086e136c54a8f2322b6195a342c70b05f64ccc79384db09ae37e493642fb8e162fa434691930d363c8426a8f14832f0724238801100fe01bc02e82fb25060d5c060875310821f843b38685032e3ac417d8471039201fc02e806f00224a0c1ab80c10ea621043f087670d0a065c3a788450f061cec2e385cd0b9614e42d786c70d7611e470b915f18ea49141b88e2d095a07d263ace7503e248840c881951d1a4b9c6fe468580de171c7918c751dad0bee238801100de0bec75780ed135a16fe4d880ca85f7072403f805d08e20bec1ab80c10eaa20bc40780110e1a1a148f4806b00de16fc7908ed101da4a2a2dfc06b00fe072417d80110d861aec2df85391b391a16008806f0d861aec316926d1dfe1a1217dc06f0e162fa4346806b0d3620347578ecd05de087c17d468580221c348f48684a4731b0c35d843724714a2e04480caa50f022c24752838e161c345f4806b232637b41fe927b872e24ca93bc70b099e132c4c7526d8d861aec385870d1e2218b46aa8c6f1ab226b433f83971aba3b0c406c70b0e1a022440682c2a4a74cfc74c52398c5a3bfe30b8d5482ef37d49878eba802301bc0bb80112472033406a80cf01ae488c77f923f810a484291cd23f08e2117c0bb806f0b8e172c008806d0e1a098c91c83e906c2494c2ee8164a4a71c5c783854f0be548e622f923f08e22a6c03781770b8e05bc00892cf247149463c181f4a47f48fc0bb806f0b961b1c35d870d238e0fa291fd2510cfa117c008870b1db248fc8c992cea4a311c40bb806f0b8e172c00886530e2e1c2c5f482630a9e1a3434d85f2a49f17cc2a78ec31c7a0bb495452399dea48e2920c06f0d761c3436285411db20fa41b085890ac948fe1ab9238a477171c2e587170d8e1aec38687eb07d217cc2a8836ca473117c0bb806f0b9614e4008807f00ba3b649228e3701ea071c916c0c1245a04d2911cee322be39ba90ec1690e1a06fc93c8e6f06c20fa290cc5890be5098e8af87eb1dc5065e03785c704c60fe41ff819723cb1c2c77dc08b0925098e26d806f0b9614e42e3805d0882117430b82629d2f1c3462a401182ee01bc36386bb0e161c341e18011019a035406780d71df60e5c77f808508be3c0493d91e522be39e473a8e6b00d6491474b83711c5a39fc901c35523eb19545f351e5878616bc36386bb0e161c347838f1524d6385c757806b06e20d5474b8be70caa3c8a780c06901953bfe702915f1bd13bee705915f1cda4c3c6f44e0b9c0a4c3c7664c519da64c3c7044be98d861aec38592a68caf177422e84531df500460bb806f002211de2e3816f81161c2c2498405004a123c38a85950196037c8ba401182de0e5c0e4817700fe01bc02e80110b9614e432b84771e0601ac9228e4101ea04d43b388410ee605e45f485411e3a134478a915f1cf2065470080851bd92fa672083c30d8e1aec3868eab06e225061aa8be888ef05dc0b780110cae01bc2e383970e161c3426b84cb08ee11fc62889411286382c54d8f231dd313cc0654e0b8e161c344a1894100de0f0c36386bb1d2e2a547058eb7248a0d541b88be69d2f1b0c35d870b0d2237b4314465780de171c2698196802305bc17581c902ee01fc037805d01821d4c42087670022195c9128f03248a3a5c7204657802205bc175807f03920174060875310821d9c0bb8ed7265e195a76bc06f0b9614e402e8e9f1c15195e0bb816f05d601fc0e4805d01821d4c4208767072e3ac410f86569c2f49ac7214e0b9e2249147234479839201fc23c46578786) (ReplayFast.packedGroup 6 0x1840088dbb01ca3944033835923f639b400780c101a237c41a9c0850195003e76984d71d3201843a988410fc2003c92285cb1d8614e41ff894b0881003e3aa882f101e1d4442387711da6135c0088dbb01ca3a64768859706a605ec91c800f09050fb60088dbb029e2ba476680111b7603947288ecb1d76019c38b8e6d01b20ff406585ef1da2165c44c435986b20bac1748e9a86b3195c75d42ad86860a546d18597068e3aca077cee308ae3b62037c8490d1500462568359002201bc38683e906c203bc3f59278854f20bc3af401181de02f41ac801100de1b1c35d870d0fd60a9c1f4836d04c239240e28e65248a395c5f48e1b0fc903be256806f01de16543859193002211da153c70b23260d64008806f0d8e1aec38683e90b2a0db4130847681df0d6400892f100de1c341f6930907ca0fa41f5834306c20a9c2de874709a2021c903818f032203bc3f58ae918ea195400042a787da4c242df870d054e01bc1ac83e900da1fac5a842a78e1a0d6403783e500224bc43858e0b1ca20ab4153868d1b3e0bf445945bf8b7e12b603784ac8b7f0d641f6806f0e1a0fa41b093090022397c70591fb1c5601bc1ac870d07d20d0c1f283eb002201743f58ae91c92398426580c10e9e1d4c42288410f061d9c0fa81370b9a174c97a43ed86b21b1c35d83ed09a214fe130836d2589134606a835900221fac72443ed86b201bc36386bb0e1a0fb41f484d104c20db2268c0bb0022397c72682e905e239447339307261e47fc5748e4b1bce0b24730803b2442126461b43ed86b20044978806f00ba1b1c35d870d07d20d0c1b682611cbe393404184d10182267c23f83ed1dd913463a78753108a210439d87990e55124e02e80c100ba1d3c3a9884510821cec3b384d0891f263c7234477a5de39821acc01125e201bc385870d0b7e0d647298653010e063c01784770caa124c770447788ee0d662df806f0e2e1c54385853f261212b45788e0b09be022c247849306b23c0229fc01100de1c2c386853f1c2e022c8c984931cae00bc0c74e178a7e16fc1ab806f095a0044978806f00ba1c2c3868e571cce393472f8e0b00d6020c26b8089260e4c3c161880d1bda392c6f380cb02de086c14380cf05ee2c8c33f8b088fcb10dc54a801100ba399c7268e5f1c16185c1ff93070882392c3f2821b050e20443ce82688a7f0044037870b1c2e022c249802f080a474c29f4e178b7e01bc22c84ad0d761b0c21b862d002201bc7308e671c9a382c07686170112276c06544ad8e2e1c342564e0b802249ca63ace3325ee39b2578c01125e201bc7308e670b2a4aaa3f3c6bb0d8610dc316894b0fcd2a6e1b58278931f195471947958f2a39024a5ced30c2e3a623f3ce991c661e561aa8c348d0b1c5c38a8087010a022c6f384c52476397a32bc2ef1d3116fe574801100de1c5c38684711cc212b60439207031e008407d84ad019516f6008806f01aa033c06b8e7b1c0a47c473044d18f2a01ca256c0df238911de008806f0e161c347298ebb010e491c0c7416f839a074472282611cc901c676593071d1d0046008816f019e0354066806f0fd648fc6f44011895a00440b780cf01ae01c423b870b09a237d432991f90fcd157674d86530d861aec385862d1db2185c6a744d1802248f4256c06f002205bc06780d702ee12b403493090b7912b60b780cf24a601c4628806f0022033491c926d00d616fa23bc70d1dc647a4705407195d205bc06b80cf01aa004435986c70d761c347718e7b1c160e5c23b8071157e0a64749833b0dfa2e0c63683330df63c7c711407180e205ba23bcee30d8e1aec3868eaf06d20d1c5f04295895a32ba131c70b131d065e1cb835517c105be008806f032e01a4984826302de11dc90d8a9b2666134432984d70aba0a52268d333002201bc3868af1072e31d44998dec88ef05bc21b84d309b20a542ca8ae915290a5679084771e2905be26684d1099649dc8f185c70a8205bc7814263832e01bc14a8657039248743f5826322b5195e14a8197261201a4008807f02d201bc02e87170e161c3422f86570fd60f941f483eb06860d8454d800112960bb4060875310821d9c34280ed0b2a032c04289a5036e195443a8e79032a38024a5c06f1d9a39b471980ed01ea032c97b8085032a37c2342c05d1295195e22f8295032e4c24034801100de2a6c32b923d0b79195e771865301da165470b45bd9d9a157607685be87db1c3403783e50e161a346cf83030d090a560cb806f052a07240e3921d0fd6456c71b85cb0aba0fb214ac4df032e4c2403f806f0e2e1c342de83c30fd60fa41a1836108b2195c71d8001052a172c2e38539249d0a5603f805d1da20a5417692329c7701bc2a08f0d0b9649042e3465788b216f40cb806f0e1a0fa41b0834307ca0fac3f583c309be4c2400887170e1616bc32b85ef0ca615043468e751b3e22662e989988d0b0a5c44c45bd832e01a4008807f00de017438584591dea03043a988410ece16f49978e3b0ca63b9c76c91931bda1a147704e3ba61201a4008806f0e161c3457885cb0b8e3b5c0b78e3b072e31ac49986551bda3c0a71dc53900ba3b0c2ae8e9f1c652bc6385870d1e1a3b447939193072e38ec78d45bd80fe01740cb84591dea030498480110e162bc42de920e95e34cbc0cb45bd832e01a4008806f15e2))))) (q (q (q (ReplayFast.packedGroup 6 0x1c2c38684ad06e2151c0ec868504c60a8c983930f05860b1c0db82c904320ab41a88ea31c6239ac9298e8107fe03d40ca804101a2004c0cb809486a30d5471e8e2d1c5e379430b80d105122c8a156c2ad06a21844156c70d17ca30640b88a3884c71aec361862d0e161c3413182ad1d463a641cb865515a91a1635d86c30c5a1c5c3868eb71c8e3c441aa861517ca30649888171261e06dc51c45478d8e1aec2568371001e2fa40f38731090207f414a44ad8d76003c5f486c30c5a1b1c0ea81e306d20fdc14a85971d660d1c342444186e21e52156c3550a8e0e5c71942638e161c34131839723e905be0088dbb072e12b204cc04124bd003e008870b0e1a003c04482c7004602642688dac81331c34007870b01120b1c0118011013213446de409980fe1104386800f0e160224163802305860b24987930705461b1c35d8715039205bc21b8ded1cd2026415683710fba1a7c3af8eab1e3a3c5434a86111b1d1d7e38a869f0e2e13140ba875f0e8e12041aa8d5d0d2a3aba3a3c74724ea19fc61f475f9d6e0d543af47dd8d861aec312475f9e463144343849917f9026600880991b990ab600780890e1a1c2c163802302de37b498787170d8e1aec1b4814b029e06e41fb92a1055a28fa04cc0111bb6135c6db806101311d1e3858c19186211f45ff416f80fe07240b747318d761b0c31687311d6e3a8c75985970c1e3062398c6c50d7615a43428c19182218443988f108d0b165c7938611186905be2208a9524aa1c34007870b01120b1c01182c305924c3c9838e6902de134607280ca8883003c386870b01120b1c011880d0d19065e3ee874882eb1c5438b84c51c4e390c6f2849919c105be0088dcd013300446db8dd11b6a369c17780410932034c047d25d0131003e36186bb0e161c34007808f0b2a07240e3915b1dc23a6c75d86531c6e491432a862d1db2157430b817518f9023e0cb8e53039a05bc0478e2a832f07240e3915b1c6e023e9228be8801f0d648fd80110d8e1aec0078371032e165422084d1011e36f47708e9b0ca638dc072865506961a12395c0111b7a10dc035870b265a01e4024804724b64a84539468581ea01840088dbd086e01ac385870d17ce306c0b8932d1476172c92d853902721da4417879b23d6195e1418078811f1b1c35d83710e1a0e5c0478eab12823902047c6c70d760dc41ac8397095a039404783470b7916fe91e84818b2e389c1aa8eb2811f0e5c385870d11fa23fc5f08be708fe165c2478655090203d475b8f27043e172c29c847902721da43b3882f10821cb43d2877300260abc0bc8035011e0b240c880a71c11134622081970d8e1aec00783710d861c2c31684d11dc23a6c76c86531c6e185c32a927c89a31aec0cb86c30c5a11042ca86c7001e0dc4386839709a23aac7208f1d24e20d545f244d18882065c2ca86c70d76003c1b8839709a21aec361862d0a8e16f61a48e308a8f1c2c38683551c7a391c2478a0889a31aec361862d0e161c345f38be50caa3adc30a8f10895b0044385870d1b6e36ac9018dda8883065c2ca86c70d76003c1b88359002236ec75d8ecb1d3238cc769806501ca018407a835509ae098c21b83d30b9614e423c81390ed220bc3cd844122be39b40688df1008e01e48b7828308ef3a0c10d82668883172c2a785c7002236ec03287170d861aec38a8ecd0be6034c6f88441097e18948b14441808e0214072820701510f4e9948c1e84c71b0c35d8ec30c5a252c61a41978d8e1aec007837100221c5c38a8ae9032e38347298e5f1b5a39347158e6100ca03941aa80cb010a098c342419795d21b1c35d800f06e21c5c38a83d317d201ac21b81971bda171c2e580850a9e13142f981e90882488c2368ee488831c2c386839711fe24cc4a1892f08fa368a0cbcae90d8e1aec1b887170e2a065c07280cb010a13142208ee1265a3b8c91d8df488831c2c386839711fe24cc4a1892f1c4e11f41aa8eaa832f1b1c35d837100221c346db8dab1b7a459c0cb43d395d21b1c35d837100221c5c38a870b1b763aec7658e991c66019407283550196021448f890f04c7131423e8904801f003c23b8595095a053c00784770b2a11049228437095a039403382631dc24cb46fc865284c7491421b8595072e134491282631ce60f4a268c397248a10dc07280670e1a1a1c49980ca88831aec361862d095a1c2c386844109a23b82220c3970e060e5c35d86c30c5a1c2c38684410b9615442a3865518fa18441a845479e22116c7924441872e1c2c386854708823c9a2cad2591c19134674d8ed90ca6185c32a855d18fa05c49068a84895b004436186bb0e161c346db8dbd1b9a376c1cb865518d6459c922862d1412371223bc00f00ce004423b80e917d2032c922814f1b5a0044386916724f636f223bcae900ce004438b871508ee383472f8dad1cc239240728be90196491404286850bde3994262847d0ba625aa23bcae9001e0d648fd870b17d21a44922860d08ee3acc78d8e7d1e42018410f84cb09070a3406c8b2288ef2ba438b92450bde10dc03380110e1a11dc8b3932d0b2e03941cb8f151cf224dc065447795d21c5c92285ef00ce004491583971b7a3b8c73780e50ba626640654441872e165c91543fd9dc6036473743ed802236c406c8dd0801f00446dd814f1d960fb476984d71d32) (ReplayFast.packedGroup 6 0x165c91e8e6d07de32ba156d15b001e4c248fd86b30d761c3457482ad01ca15041a883ff05f60a741fb830905921bf42a1848101b239b473e83970b2e31b46218385157d150e3868e7b1e423b342cb839707de310a240c0c10ea2211c3d087710902115c78644818b2e1204256c4571d8512061cb92fd001a060217dc2eb05f63b447668597090d0ffe269933686a31c5c2f7870d00c63b0c7868f071cea0e5c2e98934855b00446dd839705590b0e3068c28855f19fc6aa41978e161c346218c470b2e05d632a8f2682df1d54060409981b64992007c0110d8e1aec385870d0d8a003c06380c5037a02647298e5f1b5a3934041806105de05bc2ca8e67260e4c3c16182c709ae392c6f382c9003601040ba808f01a216e472485af03aa056c1b88e2b1cc6158c1aa853b182905d60088dad092a1264730916105f213f20b7ce4d05de018472f8083037a031c385870d15d21a44730860d099605bc983930f058e392c6f3821905120ffa0b7ce5f15d23984265870b0d22183472680111b5a06f40b780d301b2379c1a88e4882df0bbc030828d1851026600780c700221b0c35d870b0e1a065c04c8dbd02de0abc0ba8eba87ff034c59142af813205bc329800f1d363b840cb86c70d861aec3858655055e0dc471b86250c2249f21e9cee31dc21c5c38a870b1bea13140db8499032a2992157c6531d3610dc36186bb0e16078c99686250c22353a0b7c099002236f400780c50192031c385870d0d1a05bc16182c705f2098e00d807882df02647708ae91dc6132c007870b0d22183474d929500c201fc0de835902de07641fe826282df0d6404c816f001e1c2c348860d15d23b8c74d8ee1002236f40f382af1bea0d460fb80470e161a3457480c50192151a157c4cb252a018403f81bd01a6098e1468b2282df02645748ee3001e065c21b813103aa078c2a18e6f265a3a3204cc197001e031c00886c70d861aec385870d013205bc6e68eab055e0dc4720835504c63b2c0bac2c700620f4a0b7c70d001e1c2c063816f058e00c435d8099032e03243618625088d05be007817503b21b1c35d82af06e202640cb80c90e2e1acc361870b0e1a1b140b78351008e45bc312915d22ca112419d83f7005e153c2978161025e06441ff83970902195498c44819d6e391c220c06126390ffe75f84671d9d0d4636386bb06e21c5c385870d036e0d441cb83ff0caa1f3c1fb8c4687ff1c3475b8e7f1c12391c1aa819514610d4674c8df11c6639b41aa8195147d05d636386bb055e0dc404c8197086e003c06386c30e161c340ba82c700620d441e9c62522b90d460088db71b56459c6fe417586a20e5c2df817486a33a64719835507a50abe04c8197001e032436186bb027e36720bac70b0e1a2f9c5f086550d0d02660cb800f037a031c36386bb0e162ba4348868d0c1a0264755806105de05d41b88e4101ea0d54038821f244e09ba038c70b0e1a3b2c03882c305120be455d42638e1a49fa0bacf150192118c2368ef11e2e100c2aa84448133003c385868d15d2031c38b86c70d761c54386809906e20abc983930f0586131417e82f9052a05d40ec81b704c616f41aa8e2d1bca38bc256819505120f144ff4263852a098c0b88a3e82eb165c38586910c1a2ba403f81bd1d2a05d470384811caa3acc790828900be0bbc0698efe855f1b1c35d809906e2003c38586910c1a1a34574819700fe06f406280c900220d641ff81d906a211041cb82af1c6236dc7578e6b00be03d402384cb01b203043a888470ee205e40c88547a63e0be403c42af868e087c030870b0d22183457480c90e2e1c54131826f097e1e64201805310821e8c15782c9263e11148c184328883076403f81bd018a03240088dbb1d9a39b474c8e33008e132c06c806106aa195c77f43518e2e1c5438684c5036e11041cb8263095a0d547578e6b06a237ba256c70d1c5a390c1a88de488833b347368e991be238cc24c819506aa28d21ffc6c70d7602641b88ae9032e10dc00780c900221c5c38a86c503ce0ffc220829522ce4ca4240839704c612fc201815b0ac61112220c70b0d1a2ba40fc82fd263d0ffe38b871502ea13141ff83970692098a1ffcecd1d3237c4994849906aa2ff204cc00f0e161a3457480c50192031c38681d503c60ffc983930f05860b1c17c801b00f201fc0088db71b4e375c6e88db107da36d403082ef09aa126404c43ff801e078c57481d5032e10dc03f835925e60ffc2568eb3043e1102256c1d50b2e0fdc14a444180c2078c0ea870b0d22183457481bd1caa39f42418f2087ff1c5c2f78ecd1cda4ca47858ed086a3065424c8a42855b1c5c2f780110e1a459c6eb8dd11b62174c63342638e161c345f38be108fa2f7a0cbc07f001e06f492a8be9152a0d5c0cb8ee11d36194c76c929507fe185c1318e3701ea0ab432a8ebb02ee4c1c742804100261c9442387510fbe030492580d10ca10ab61318e370d8e1aec1b88e9b17d2194c76c86170d8618b4385927c84c73a6c5f486531db2185c35d86c30c5a1c5c09881d50a8639bc2cb855d0caa3aec0bb930f032a06dc53841978d76003c5f486c30c5a1b1c0cb8eab1e3a49c42208be91e3a49c435d86c30c5a1c5c0ea87031aaa0e5c0b88ecb15124c3c0db4197801e2fa41ab86bb0d8618b454a925500fe06f406387170d8e)) (q (ReplayFast.packedGroup 6 0x98436386bb06e2021c38b86b30e161c34362808f261e0b1c01691d3031a077c0dd8ee725aa056477286ff0bda158c1a58ab10ba2308a047c0831cde05a496081c11d3609841f686c70d760dc496483591d7619543298ae91dc60ff426580c10ea621043b3879906960f4c0994071801e05a413086c70d760dc496480870e2e1c2c386808f01ca01c41ab84ad07ee065c966930f058e0be4016821923a606340de81df0376098c0ac85ed0a01098e1f687170e2a131424082631d5639e46d18e011e360fbc98a426387fe0a520cbc6b3001e098436386bb06e2023c25686fd0d8601c4312829f06760fdc1418357032e1214244816104c63aac73c8f1d1d1e387c1f783330c222e5a131c26107da05a496487170d661b142478263039a0d242a084f10a8606ec25a85350b2614e409b8769105e1e6c8f5847689131acc35d86fd0d86189403281692592098438b86c501f6474c0ef81590ac617b422484890aba195473c85471e2d157635986bb0dfa39fc792854787de1bec8a244858d861aec04786250d8e1acc14f833b0506039424285471d563c747478e1f066618445e8454781ca1214130816925921c5c2478263069215042a181bb014a0c322a1c1cd04c20fb4043870d031a4a6c017876922ba20bc244879b23d5121638a92b505ce0c320cbc357001e05a413086c70d760dc49648715090a0b9c95a8197253e39e47478e411b46387c1f780f123dd12b600782610d8e1aec1b8808f095a20d2277c06500f112b602480870e2e1c3496c44898fce3b0a131c295091e11f42448c02832f0fb4041848f032e073427786551c52098c07884ac89df073474c8e6d1da63b34741835501b218441448efe895b0fb4041848f032e03043a988410ece04cc244c3551d32195475b4071801e098436386bb06e2023c574807105060a7c03782f9259a12161fb800f02d2098436386bb06e24b243868359090a39e47658da307de1222242c29504c20fb40b492c90e2e1c54041847f08fa121425681cd0692300c26292b50a8247ac3ce881109dd15061a481cd1cd6384c740930b07de47ba277c7570ed6030409980f11c22036471144ad8e1a38c471683ef068e12265ee82a9163101be385806e890b1acc35d86fd07da3a64736929d1c663b34741835501b20fbc10d8b2317f218c45f9407195d2003c13086c70d760dc404781692592021c38b87150e161c3424282a3261e0b1c262802d031a06ec34692d5052a01c41ffc47d07fe0d2460140719d56368c0384485801e098436386bb06e2023c07280650e2a12241fb84850611122600782610d8e1aec1b8808f090f012c8b743ff9c6238b41f7834717d50fb602f80611c610f4e030870b001a317c137408f82d24b241308087002236dc6e68db11b560184177808303860d540778ddb09ae19546dd92cd260e4c3c1648db51b4e0344020808f08fa307a077c08300c20044385870d15d237441f684cb01821d4c420879901de09bc10c821f058e36ea077c70b18bd003e077800f261216542a08e5715d2115c73040ef801e03bc1e9801107fe36f2242d20b05cd0f4e007806901de121498481c9091212b414e83d30e2a121c173804701d201e2243c29d01d2121c18444ad802237349128dda891303bc007930900221acc36386bb0e1a36ec1e98e83029e38cc0aa805f01ea4b2c97f833b06d638543b18043066621145b78b750eb205c40864487853a03a403486c70d76053c1b581fd04f200a47804485801e03bc1a883ff853a03a403486c70d760ffc00d801704f20dac222c1d501950ffe14e80e9245d0f4e14e80690d8e1aec8ed814f06d50d462a080111b8a2ba422b8dd085f7052c2b242ad844a096a0cbc4cb09ae3c8a0c0c13f0ac903be007806900221b0c35d819701de06046de829d05f60604770800f26123aec07786530caa00446de80e5053a39bc034920b07a506060778197001e01a400886c30d7606046e6829d055a0bee1a8862304f6006c8b042ad830200446e6800f01de0ab2131d1fd1cfd0606007819701de060414e806905f60d44072829d04c50d4607287170e2a01e400b801d008e01346f68445098e170427d426380d21b0c35d862304c609ea17dc00f01de0604156c7150d3e039414e83f7061d060698480111bb648946dd40ef801e2ba42a080ef001e150457481811e2a115c7814181801e1c2c0cb868d0a822ba498491fb055a0a7407283f7061212141cb848703020bec2568e7a85f72ba4072829d00d2482c1ff4181872e0bac1648351039203043a888470ee21e8415992fd001a001c10e818108fa023c24482fb095b115c73a44899d260b7c70244878a821c3402f806310b638f40f18f0085f70e5c175835103921a4c17d80c10e9e1d4442288470fea1dc43d082b325fa00340c0817908fa07b42774485a61212b4766448187fe39ec0698de887ff03640688e0486a3134c2658f0685f70bac072829d039201a40608755105e1f2495b834304c609e2156c0111ba2115c6e24197801e4c248fd806900221c2c8ad81971b7a3b8475d8e6f1dce0a7407284d50b2e0ab432984850caa26843958ed909121fa44238751018203449058df4855b3b9c7378ae9090e3b8a0cbc00f26121c340cb8e791d960e5c1fb83ef1899065e0079309055a0fdc17d8e7d1da20e5c1f7819685f7) (q (ReplayFast.packedGroup 6 0x4a349c72900251a1e39280128d0b1c8400943ff81aa01741ff466d872e072417583d08cd70184758466981ea017c90946678b5246ca1f6c1bf07d9199638392fa8caf1bac8e645df8bbe4652329c0e70a0102be04280ae81570214055433f8dbe0cfa328c069159109e603482788923022c24846178e16199a140c069050109f6034827c84f701a413d427f80d209fa163c089058d0afe04482be8583022416045bf8112453a162c08905890e9e38683a68a631b7429845bd8e1619aa223c06b088d051e03381468153021405440a7810a029a056c085015914de36e85368a671b74299452f8dba14ba29ac6dd0a6916e638586688b2b1c2c336455d8e16199219ec6df06790d0636f83408a8f1b6c37e43ad8e1a0eb21d4c70d07510e9638683a4820b021c0824189810e06220c3c087030d0636043818c889301ac224400188ea0002038c08900e1150e37491ac8a831b7c8c3453f881645fa256c0111bad123e0088dd4891300446e8448580223732241c0111b8912060088dc088ff00446de447b89721c7a23bc5ab0369112e372915087ff4a3403943fd9e72066479843ed80fe03cc0c9817887a71814019439f8ce21c7a1b8c8370f550d660a581b286af0d5c0ca81931f510d5e7e98199203d0d460408397056e1e9c408874d02ee001404a4079868e01e20bbc08103920e5c0bb8178867707bc155c0810f121e1441788470f4a1dc415542c383920a5496e81ee855f05548134295839201841aa92fe84c717848bb42618062097a0cbc081010a0adc159821d0592499c85f418f8bd214020c5c06b089505de15b8175a57e1dd2077c8110f9501e6177806103924adc03c91ea8183071c04cc34b11a501e63cc88410f8d01be1a383492095000600786c70d7614fc00787eb0e2e01bc98781b70002098c7064001801e0264386870b07c601bc8ff82fd0d1a1f74000818f001e1c3404c83e90e160f8c03791ff05fa1a3400080c700e2006c17a87170fd64c3c0db930703ca0784008916708fa03043ee8e970e8e01e4726834b1c5501e60b8817480df1c2c0378d5900de3834007870d01320fa40f083ed03ca06f43f580110e2e1acc35d870b22ce389c2cb8eb31da20ba41a592ff17ce1da40b8882f14761e6c0da811d23d605645bc86ff070630e2037c00f0e1a02641f481e503c206f406383e323c2477c3f583c30e1603bc0bb8047031601bc2ca868d060601e20c5c00f01321c341f186c30d761c2c0cb800f0fd6026438683e9018e06f40f080ef02ee011c8f091df00f101be1f681bd01061c2c23f859724923acc768806f05d2087c57486911e4218342414177801e1c3404c83e903c20fb40f281bd0fd61c2c0bb8e4d1c92399472885951bce0ba4556869101a20a3416141778e2e003c3f581b701321c341f186c30d761c2c0bb818b032f0c0c34681968317026438b800f0fd606dc0bb870d07c61c2c0c58655239e1a3417e82608317062c7364261a4560aa45aa4177801e1c341f481e503c20f0c38b871508fa389c2cb92491d6601bc703834b15d206542628a3481df00446d58db7069603ba04cc00f0fd61c5c35986c70d761c2c386836d03c20f940bb809901124c1c98791ff00e206dc17a801b0296030495081530dfe2a3436386b30676098423e8a2114ce0e0c5004261944a280c1c18a7482eb165c23e8eb31d2a0a14500409982ee003c35d86c706da1fac04c817504c1098e3858d5922e21c2c3f142618e2e06dc385814b25d1026600786bb0d8e0db49008099001e078407280470e1a487c1f24175801e1aec363836d03c248043f587170d861c540db8175248a2fa431680010b2a195474c8e6d1be23b0c0ca8617110229c4734847d098a298a0bac717001e1fac0db81770d761b1c1b6871502ea392473285951bce2ba42628e610bde174c24c826314c105d638b800f0fd606dc0bb870d0d761b1c1b681e107ca09840ba82951cf905d638b81b702ea0a562cb887504c7052c95041758e163b4403781751c0d0986007817701ca1aec363836d03c248420cbc6250002063e1578d5c83173a646f88195051a280a0bbc70d001e1aec363836d03c20f943f580110e2e36b46d88db702ee4c1c98791ff1b6a06dc6d382f5050a06545064177801e1fac38686bb0d8e0db40f083e524020d0c0bb818b010a351a0c5c00f0fd600446d88dad0e2e1c5438581b71b4e06544418e691ba2131424c8a6482ef00446dd8dad1b6206fc38b870b01de19540428ddb036e369c0bac68d032a0bf4432885e826721143b740ef802236dc6dd82e90caa03bc6ed40c18e2e1c548b084c4804303c4099400f801e05a4010817505060e7c14e80c082eb0084034800f04c2021c36386bb0e1a05d40e9818f005a2a6a0bac021261201a4007826102d21b1c35d871507ee0dac0c592c923b609e417380c10036037c03c40c180424c240088dcd1b760d4432a8dda80df05d47684021801e01bc0e980e90041023e0178019086501c6385870d058d00863868087031e0084065406f801e09841f681690d8e1aec1b892c9002201c49608dbd1dc23a6c73781c10106023c141829f1d0a0d2c10d80c105464b340bb82f901a201bc1ab8653259e184459140c181063a6c1ac8ebb23d619543ce865310222ba43ab8ee307fa11ea047c0111b7a39bc74d81692582) (ReplayFast.packedGroup 6 0x11c072902700861f8c3e44af183ca39a23c2cea71d562f9c85f8085037e03940328b190f0a2bc45f4c21d01e6010c1998a850eb21d84099872b07da0a941214be7808e039414f92e716f30b7c18580ab0cea45623c2cb19010a06fc07280650f0a2bc6813814b02b2412c87b80f511662bc23c2c21d008e06fc0728ea91d4a03cc0218333150a05d43e487590ec21cbc1c982c91d1204cc3958785015605ec12381f1238220045598609026a43bc82584b502a643d42ea90f6963302140df80e500ca06440c98a7d25ce409c16490bf0296056410e904b21ee03d458c80bf16f22bc25f2c1e501952de607a81bf0a76174409a87650eda498c3a382b502e216ea58cc2b10f4648c409a853b15e32c640654a398d1e1a343f0c5ff0b791dde175839707de1ddc7ed819501a20cea3bbc3ef072e0bac0728a390fc2409c0a5904b00de03d43bb47e1808e0e5c07983ed0fc205dc3b990bf0432001c3ae829f15e128e61f7839705d606440c98197204e1e940a5932b00de19b219dc1bf06750abe86f9085055e075c5bc8fdb02b6053c0aa904b204e28e405a8a9517bd2f8638089e4952b00fc54a4a39833203d487b80e500ca28e485f829f0e021bec45480ca947300fc1668a3897bf121c85f4b7981ca2aa25bac29f25c52dbe3e482c914fa2d46055830d035e2c8e33a871e955301940eb8352855f437c84290e9072e2c8c7ed82af217e0a7c0a7836700de0ea455442af843a1f1c1574b23a10a43a40e490df072e053c0aa904b00de409c07a91f70fc21d9485f921525ce06440bc47e1843a0bac079804302ee1f843e44b1983ca43e2578c10d05be0cb412b4ae981f2051a56ac059085d2b260f0806701952afe10f82e900c2010c542875923461a1493083f90c1a111a558c1f1012e2ab693787849537012c2774a95859a1f22542c04314e70ccc0864a71880e10ca532c037032a0ffa531c46f029a4432530c7390735290e201917e8dfb100437e4a3b80fe018401a804f00a2014c03990292186441439e80f304360ccc39787210d0e044420f824694730ccc04a810d0eba1d2251ac5ff0c51288633785bc942b053c8274a098f460d2c3dc4a03829e40e2500c14b06ad268639d91a30f3e19ac15b8343071e0fa241ec83d0cd5267e918898f869619a23f2c2cd0fc9252e2d38530928717540f8494181c206c425b80a8926f0fac42d873a926b100c217492f806210c247ed18104b5234e36d871e9167174429d81f125ba04d244cc77f0d5d22062da85b3026a4c6c0bd47fd8f461e94947872504ce07bc1a187fc90cb052441d485b843e468c3cf885784ce0adc42ac343071e0f82429c47308e23fdc2f48ff482eb05e40ba82b690a3460412f484d8f721e8a424c14f1075211e0a48fa8908b12e4055482590322092421c4b710322072420c81920c120fe79883fd106e3ce23c0c7810e2520f63cd8729070d20ee40c8fb6907300fc0cc8094906f00fc04a4831829220647a0482f90324102414d15d20b9209671f8e410e3d207e8c2860a903b390471f847b20c1206e80088198696204e3358b4d0cd120460a79000901f3a24334480d812a001c158480981ea06fc3a487450e9648c4099872523ee05e40f78343071e1ff61f583e08feb20042d9859a8fe306fc0c9803907fd1fbe20184308fd3038425a80aa8a5b11bc22c90f721e214b43f3c40308651f3e10e803b0f9d1f96020821d012a4bb415847e3859211de53e847701551f86164819114f91f7e82583730cd11f7601b87d78fae1f6e1a183e688130b9438f44078812101c36742e580a20b9425e80aa8fb30b9438f47d780e622ec33447cf85621e8c39f80728f9b010c3e447cb896e1c7a3e4c21d06660ac412187890f451f1e0cc836e8f8303ac27d47bb8ebe1c0a3dcd28f0cd50dbe079817686cf0d9c360836e8f6b1bec1c543d18f4a4cac1e8449380d2124a132c4dd04c91ebe0e58a1486a30bac1a84261803a09823d5c06116451e9e0308efe872b02041ca472783821c9a2b3c1210acd05de17581768f43020497e447985de11e2010c1c100411e760358e688f33070494b479580fa3682039c05d00e5196e382865a8cbb1c1432e46598e0a19622cdc7070b35182e36a860a82f301fc0bc426780c2099a04dc07d01350ad604082b485630204158417b80fe05ea04ac07d012905f603f817c84d70184135426f80c209ba134c06104d109b6030826c8273017c09c413580be04d209bc05f026d025e03e8096866f1b6419b45278dae149a292c6d70a49148e36b8522856f020415b439b8e120e6a2cfc7070b3d1676383859c87431c241d0439d8e120e72290c6d70a410ace04082b282ff01fc0bf479387720b423c8c84310751e3e421881c8ef721343bd469390821a4a3c4c8410f211d76420875c879721141e54685908a1a123c0c7d90fad1dfe3ec87c08eeb1f643da47718fb21eba3b7c7d90f011da640d88188ecf206c404476390361ff23afc81b0fe11d5e40d877e880320dc2004755906e20a23a9c8370fdd1d4641b881e8d67215c359474f90ae20923a3c7cd10251cc640888308e5b20443dd472b90221e4a394c82f0f711c9641787888d0f211c3434721908e1e3a389c8550e251c0e42987128dff214438946af907e1aba37ec83d0d5d1ace41c86ae88031f6c20040138e5a)))) (q (q (ReplayFast.packedGroup 6 0xac43d1923109c242c40c9902d0bbf052c15744e1832229f4164804709de087c17482b10f464a3c14184db868e19aa25dc191017a0ba410f82b31ede3cc41cb8085056e1e8c91882951e82107e0338444856702f4174821f05663f8c1cb82b70f4648c414a83d1829e3eda159c2e9043e4b9c53e82c905621e8c918928f029e0abc14a806f20860a1433542af931e4152152cfe306ae0e5c15b87a324620a540a58fb683e707240df90b0832f064453e80a71e9a013c0c98f3882db0e5c0e4834707a20ada05ed08521be0abc7ac816d1fb6065c20f80bd215607cc15982a501da177a152c2ed21f606fc06780371d523a942f0873b0e7a1d04099926f0e4a02540f882c9059e0a94186817902fa470434d80f7100243d42e9859a8567421486f82af1eb205b47ed8197017a42ac0f981bf083e033c3f290bf0976031407690f5019e00dc159846508b2409c87790f101e60164201852d08621d1424a8096897742141578f5902da3f6c0cb841f019e02f485581bf006e017403f84bb0e761cf43a083cb24de1c9404b81f1092a173427184fb21e912ee0f981bf083e033c01b805d00fe01cc2f0828321f60c2416480950e8a1d2c1e5872509ba136c0f890f921e217340f2918d1012412a0f9c1bf083e00dc1f5829707fd02f684290df055e3d640b68fdb032e107c067803701d20fd40f984bb017a0bb487d85e10e761cf4099926f012a0a940bc80f50f1112ee86f82af02da3f6c0cb81f307ea03a48428f59083e033c01b87e5097642fc0d684e10e7a49bc04a82c906120a0c3cc47c38d3a1c7a3ccc1d7019e42143ee87898292412a270ceab1d4e01cc141830905c21c7a0f9c3f501d242147ac841f019e00dc81380f303e602f417690fb09c217860398283061e1a6c2efc47121e907ce8428f5907ea03a420f80cf006e07cc39d873d24de0254164830d08e243d434d90fb0bbe072c8af90f88bbf3d6402e807f0796137426d90f921e217842ef918d02c514b60998bea83e7033c01b81f289c31cec39e813324de05e41528094897703a40eb83f5042e11c487a85e908e643da20fc0cf006e06540cc90ab204e0fd40eb8149209607cc39d8e890fb619a20f9c29700e5065e1578f5902da3f6c067803721be421487482eb072e065c3f28245056a42fc3a28283012a025c16481f3204e0acc87a841f01da42ac19d83eb0611107e1578f5921be43a4175816d1fb6033c0cb87e5217e00dc8428245056a0a0c3a28097012a0b240f99027056643d424a8eab1d4e0b9607484fb09fa1a742f342b380aa119429690ee83e709143ac80f30f8e04340878219065a108412b805921dd065e84290e90392437c1cb82eb055e3d640b68fdb019e00dc02e807f1d563a9c0ca90ab01d20b940398283052242fc0cb830905920b841599263262e4c343a68795092a138487a85e709f5065e8428fdb0332409c02a8283032a42ac86f90e9072e0bac0cb87c524c60adc159821903e50b960ca90ab01d20664813819121d207241cb82eb019e017403f873b0f3e1f0c1e582b30592065c186847121ea1a6c87d84dd21f207642f08216832f0fac336814900dd05b61578f591d563a9c06f816d05060a4485f92e700a22de20b6c0df010a0abc7ac90851d56437c7538197215603540b682b521d2107c01d803d007242fc877902725ce0b940d8871e883f03540df83ff00e60fac39d87411d1204cc39281f11592412c07a87990cd205e40bd85b106860e3c87c81e507c10e562d3871e856b091439d8073000a001c0bb4245872e0bac099879f1836003415b416d81aa037c02e807f0322064c9739027217e013c10e803b014e02a403982c90e761cf43e78e890f3e1c8417582b5048a43a41c7817102da1a141ca83e503c2412c90b8668872b0b8c7558ea705ea1c7c2d384bb15b2107c877419781be02141578f591d56437c8428ea70fae065c87483f503ae29cc85f803b072a02d406b90f50f3a43c43c481ab204e1f241648b2385420c223c4c2170bd21e22539c3f501be4b9c02882df16a11dce591830c872b01cc39e872f072a06ac81380f314e5065e06f8f59032e06ac81380f3007205dc60d821d0ee642fc39f805105be01cc05580d721ea12d423590ee98370e5c0e481788faf037c04282af1eb2437c842819125ce42fc0cb90e907ea075c10b839501ae43d43ce85e921e21e2622e90f6872b075c01d821d00ba01cc1ca902702921f5c82543958e7a1c84397873b00fe03cc19986850486091c08882c9083e306a0cbcf5925ce42fc01d80df1d563a9c1758397032e1e8c39f807301ae43d41ca902723e6013c4a082e30e3d0e560cb87a30f1200ec10e80f306661f241ca82470592106c60dc0a700a643ba60cc3e518230f9c5efc32307550abe157829317bd2ffe90a920897fb0bac1cb83ef06752fae0bc8be9871e0f9258cc0e5008e13ba3c2c3db01951dde17085bd0d9608ac19e825c855f421486f82af21561ddc7ed878517bd1f7e014885d023a09723c2c0d1032a06fc10e8041059a1f9404a8be90e921d2c81392310f121c940a582430fbe07ba3bbd08521be0abc855877721d206fc07280651d563a9c042804717ce42fc10e8785016a036487a8af121f22c640a581591282412c87b80f50a7604d43b2926305620b2423d80aa96333a9c7558be7217e) (q (ReplayFast.packedGroup 6 0x3f141a582a486770fac1fa907103de0d2c3dc8786848b0394174821f03220cec7e2838b0d06075c838819b201e012412246838716064419d8fc501ca0194174821f0196005c122c34b0cd61e2c3cb907924c60a7c122438b83220cec7e283eb07ea41c40cd834b201e0e2c0ac90a286770ba410f8a7d0592282415840f7869619aa002c005018a039406f80e901da3cc47a68f89032a03dc7a0828d06750d469318be9056d0cee0df82e906760fac42d83510f06133426781f11efe3e342e6918a867706fc174833b03de0e3c3c3928f07ab1a0c33540f7837e0ba410f80f502ea0e3c1f281bf0f99001614680f70f963d340df82e907aa3d040f0806706a63cc40ca87e501963d4400b802b0f8e00143a283eb10b60c343c1878903e205347c586fb0baa3e2434e869b0b722f823a2c1bf05d207bc3c3928f24c2183430a84471efd00160ca81bf05d2087c16482f50562216c3fe8745071e025400281748f9703dc1fa83d51e82078460c4789802e00a43ac87451e621f947a88f39107e03cc01f82c9021a0cb412f43d5851a2062122c245061103de17480f7011a0f543c487cb0fca0a340f087dd0fc7019414f804b0f8e032a3eec1e100ca032c0a581530366435437d846708b6222486690cf0a8645923e5c08d14011e261ea82e90f121f9414687ca8f9b0fac3e681ee8f97121c3d747c790ba1f7c0d947af9032410a3c4c08d032a0d5c82080490f110f560a783f505d2087c1ea828302aa0c2416482b10f464c5c918874d1072194e4c7900087ab075c1fa82e910b61d1416787e50556410c14f8155061240041648836859f06640aa881a81ef0b3c1ea80f70ca60b3c07b81e100ca020450080cb0296054c0d98fa91fee2174079829f1fae2afc22d8ff081ef078407b43d587aa20ec329c285090e3f5a1eac3d107aa194c3d78e3f1c822f9c20047af8f8e021403282e90102032c0f287cb0f5e03d444081f10f9b267c3c347cb9e363c641428be721ad1f1e73b8e7917ce1f1614290a88ca70ba410f8191032e4b9c16482b10f4648c44c78401850a410a1eac08507a20194174821f010201841ea88192082032c2009257258605bc94793170e4a19ac15b81ef06860e3c1f583e28803079483184dd099e4194420869b0ca613f42d1881c87ab011c1e882e9043e02040308191032e02a407b82c905c607941589263261a206471f8e4120c6133c3e5884087a306fc0e39040859f053c167435185d2087c040806124ae4b0c947931710ad0b3e0eb83f50fd60ba4167819105563edc71f81ab14e6400482180f3050a2a1442d87588557075c1fa82e9043e071c07a8175071e0f841a18813055619a2167c1d707ea0ba40aa82cf1f6e40049738a7d20860b2414287cc859f0ba410f80f71076263c155c2830eca0c24931824585920ac207bc06506a5004e05e82e9043e0204030801301ca037c07480ed1e923dbc7a68f3103e63e241cb8195055605d415b824503e200149318745261a138c04b4013817a0ba407b90951e920d4483881c307aa3f14009903907a2066c010c14b201d004e1ea8fc506a241c40e18e5d1cb20ba410f808100c20d543e2900f007e066c01080f10eca1dac8c4801324de1cbc931873302de203404b810f04de0b3c20e85090bfa10fc20086fe8f8b0d541a890710386056485183ef051a0e2e335879b23121c94394813703ea15d41c5478b85d2087c16682b10f464a3c2f0866a87ab0d4483881c305d205f40c883d187de0d1c0f7878b01de0f521a8c3d106a2138650183470356403c0e680f123ee1dac399828d0cd50f460be83519f8a280c1aa81cd054b0a941a7c155201d0a96174821f0102018401f80f123ee1d943b591890d0e1ccc0b783f904de10fc3068447213905f6174821f25ce29f483c82c9050a0ac41a3884c81ef02f4174821f0102018415283d103e616cc2708dc71b963dbc7a6839702ee0d4415582b701ee0b3c0f887a524c60d3c98691c10fea05f2270c2e90fca138424390c689c3087c3e3844109c116ce04682e9043e06541ab8f4d21620e5c15b87a324620a540a5904087a3087c3ed85b31ede1f1c22083d08b670ba43f285b3218e012c3e245b3843e1f1c22085b28fb70234174821f03321f5c7b783fd072e0adc3d19231052a05247a047d78fae055481647d785d2087c1cb82b70f4648c414a85b3829e055480042b380de19aa152c0bd05d2087c0408061054a0acc0f987d71ede3cc47a683970882021415582b71e8207c43d2926300ce0d3c986817d0b663e340f180ca8faf1f5c7f18bfd1fa51f5e05e87db029607cc3eb90b1008e0ba410f902d01e61f743f182b08fbb1e8c3d2875d0e4a2a140f790c707d62dd23edc7d7008e1e2482a47d7843e05dc22080f309c313840a58bfd203d13865fe904085670a9405e821f05663dbc0bb844101e60f467a081491e710ace15280bd05663f8c22083d085670a9405e82e9043e0acc0d584bb09c21e8c15882c90f320214032881905060c240fe80ca8f8b1e243ccc14f20a91e2640c85e1850613ba270d231029e0aba25dc21f02ee11040798810854b02f4174821f0102018425d81f3054a3dbc7988397010a065c15b82e30f46498c918930d052a3d0403380cb03c63e3426784dd1f123e3c34d8a38854b0ba410f82a503220ba410f8a7d0592) (ReplayFast.packedGroup 6 0xd4401080f3150a14b43ac4351829e42b40c98020868b0c6c8c8433b9ece3b2c7638be72186086c04280e500ca413c07a834b131e1d943b5872f0e66099c13582f10c1a444406581e503ae443c856833b150a22cc814815922190cee0428f6701ca019406581d7032e0be434742a59ece011c072908d07d60fd417a90ad032e29f405581bf03de16ac3c381b52462263c0a5904e81ef00147b380bd01ee05ae142824481ef00148808f6701ca423405e834702d63f7c07b90c3053e0a94184833b0587012c14f814f02aa0d9c3bb8ab6854b001405e908d220203dc861829f1fbe0d1c07283eb054a42b40ca82c3209e052c3f181b3027a27ea07bc34705de086c133879b23120a5482780f707de053c856433ba15a06541f782c313fe0d6482742a5840a053c0aa8367205206644fd416b9ece4404072908d02d60a945ba90c2854b02141a382ef00ca086c07b826707de1e6c8569189052a11148274245890e430a0b9c0f3150905ae880908d07d603dc861824507ed03de1a382ef0436099c3cd91890e520a541c3904f066600860a590288027250c8854005817a0014009802101ee3f1414580371cba39641e182e9043e01cc39d91a30f3e19ac15b82b107660c6495740f78516008406f808501ee1cec910807320f200d401e82df0156426c25a8471214103de8d1866b06962b2481c4021851600840df81bd05d2087c0b580f71fa600dc4d0807281ef03dc0b5c021038e072c008808502d605cc19d8067068a2bc423882a4868b435c78c8a7286771ebc71f8a72854b434c7898a7282e7037c0428ac907a105ae0de82e9043e26849104021851600840b5833b018a03b40b982a5006e00e47fa8fa908de05347fb42a5843e0ba415282b7071e01cc39d91a307a905ce174883b02e600dc532893700e50cee10f82e9054a0ac415b838f06761cec8d1866b06860d140f083e8868b0ba4164833b0e76468c93087410e4a1cf4937806101020f2c41d8173006e29940ca83eb03e2025c18684e310821a6c40c861120c90cee039803d006e3fa441d81f388be11cc7f88ff7080615548bf416b804203de17483f503ae216c39d8073006e00e4423883a80430084145808501be0ba4030808101ee1cec1e58ac9043e1e7c15882c9056e0e3c3a0872523463a24008866b068605cc0b583450ca505ae04280df1592013c053819103de0fac18683e103ca05aa0b9c0c1208105ae02791e7036202ac0c886750e3e39dc71f8f1903e203d444040f785164884039803501be03dc97382df015616ac042847115920ba4060881c81ef037c0428ac90f5d008617483f503ae008439d828f10b500860eb80df010a0044910828f00e600e406580670f5e29cc97381ab1c39004e0028013017a008484a828b1f8a00dc039873b2346136a010d09500420a2c0e1907101ee1cec910807320f200e497381ab201d03de174821f23461e7c33583cf056d008684a802120e20a2c06f82e9043e0fbc1a3866b0f2e1e6c39992630e4a1d0c15881ef00e60b240c88035014d008684a82e9043e0a2c1a3866b0f2e1ccc9318743056201cc164803923e6403a009c005017a004c06f80e901da00848589127051620641a2846f20aa40b40a69128804307cc174821f072e0adc14582a48027001405e828b000a02f4174821f0102018407b8013039207cc0108fe3006e01cc39d873d0f3e49bc39782b7056205ac0b982cd0292025c34290c7205a12541fc810f0a36107456a91168043072476f8edb03e60ba410f808100c2023401091f3205a03cc01c80730e761cf48d1879f0d0a1cbc3359261056e0ac42fe86e507320e4c0b5810f0a121acc3d48a8505ad0ad60d7871e802702f400280f705d2087c040806100260a9415b8709072e0e6476d8fe3006e01cc39d873d0e82468c1e5926f0e5e1c9433592610dca0ad481681492162065404b81f1092a1734271912709fe1a6c308912a856b04cc19d42a585d2020403087a324c61cfc947930d00e6498401e8037087618347f491651fe1004e05e800501ee004c00882e9056a3b7401082a521620d14816804f014e02ac0d88772868b03cc3f88039032601cc39d873d23461cbc3358373021901e633885bc80270fac1a2801300f23f8c53290b080270fac17482b521621fc4816802100250ad6174821f010201841cb82b5056e06443d1926325ce1cfc947930d244201cc930803d087618348669165219d0d161f582e9043e020403082a500f23b6c76f8fe3006e01cc39d873d0266468c1e5926f0e5e19ac93086e5068a0524816833b81e60664342817b012e043c2fe843f0a1a107437e42a583aa019c1a94245840a4b9a07bc2e9043e091482a8397056a0adc0c887a30e7e48840399043006e03da122c2e9018103de9738fb680430b2416f87cf218d004e76e8011009e029c055819103620ffc38f803d097a445a002c0bd002600147a4824501ee40e407281e100ca0ba406580851f8a008483c829f029e052c8079071010a3f140d9819b10b9008654a802081ef03dc122c285090e41e207bc2e9043e09140de81c120e20fd407b83510f2d0916072806505d2087c0408061048a0cec1529071069619ac3cb879b0e66498c8c4872525860ac409b81f1059216d418490a5053e079483c80cb059a02147e242a581ca01940eb80cb010a))) (q (ReplayFast.packedGroup 6 0x2dba037c0c100de3f14068815520e101be06080cd00de41c406c90a102fa06c472d8e5f0092065a060c0b3201e03047e280d120e20d1c14681778cd61e6c8c4814f207203c48fb40c1a01e01bc838848720f20d1c1f78333050a20f2037c4e102f9004e00280bd00260a34037817701823cc406888311e9903061468155029603020bbc06f02ee0a346e48485009e033440c8f4102923d3406c8f89039725040cbc09b0e3d05de027817f029605da0bfc0cd0bc105de0668aa9009e20bc06c88411282209404dc2e3108901be10f80b3016a01bc04d8f3907fa3cc407980d102ea3d341c7816d87ea034e0eb83e48137087c05880b3016a0334030809b06ae0a9407981750e120e641c9828d018207843f180d301a237fc7eb804302e61d6409991a30d0a05ec33592610a1a1b942fe915081a73f4c54a90a8818320ec068882e8137053c1fa821f016202d4066806101820a0c18482c905621e8c98b875d24621d3432980f302da034c0cc803f0556043c349809b20c210748eb905a82db263c7db40c1816a033441d82cf0556400454a8487208501be066808500de0a3440c8ac91e8101be06680470bc203345548085159201ba04bc04708ed01be10f80b1016a018424387af00de2064800817301e6010c3ac91a30d0a49841fc860d0c2a20a2037c819018100860eb80ca8027001405e80130042025c0b682a700de3cc40688f4c82db025c0108013017a087c00280b502da3dbc7a68397056e0c3c3d2416d809e033403785e11032052c82a406f843e02d41cb8441056e1e94995814b208201bc1f7866c812f004c05e8005016a05540a480968043004c08380bd043e001405a81770b6600847e98fe303d605b2010c0bd000a02d4009819125ce00847a8828502fd008610f80b5019a041c0bb819705920ac43d192310bbe087c15887a3251e041c0bb85b30322052c01082b282ef06443ed87d71e62025c0e5817e802702f410f8005016202d4066801303de08841578177205a42c407980d9224e121c8638285008e087c03080430f922a1416487590156468c34284b524c20fe488b860d22ba0fec88f4177843e0e5c0bb82b701e61e9480f830fa6560fbc1a3866c855f0a940798177054f3f8c06890b0854b407c0688fa8844302f410f8005016a004c11081ee8447087c0b5422189760a3440c879883df3dbc1b78f388027064400981ef06ae4b9c11081930f890886142902483df004c0c887db0042072c0a78f3083974b9c0a782851ea1008610f80970042087c9738a7d05920ac43d19231055e0a5420040219fc600847db4097843e3dbc7a08021872e0a5496382b6802706440bf80210fb6004c97388488043087c0b58096802705fc0c887db0026053c010417f843e3dbc0b5c397068e213415b40218f5e008441d804314fa03de16487c8818341040c99000812f40b40c990b080433dbc7a083551025004e3eb8f38800b02f40028ec91d8a423400980210516025c81480f701823f7c01b80730e761cf4744926f131e0254827816b0472052485681bf14ca0fc48a5416b800a02f40098021012e40a4846828b01823f7c01b80730e763a244c7904f01ee1cf49378095059201b40a490ad037e29941f58b2301da298c88540c1812e40a4145908d1d963b1c04280df018206c40b5922100e6430c01e8409220905ae39d8e89131e2b2482740f7812e40a4145908d032203047ef8037032a01cc856873b1d12052419d40c1812e40a4145908d1d963b1c06f8a3b25ce029c05490c305920b8c10d803b24421cec39e8e890e42263c121904f065a03e41ca812e812f0a2c1e1908d01e600e4039873b0e7a04cc937872f012e05cc086810f06620cbc0608fdf012a0b443d4928110020e6c0bc817f0396141c2cd40c1a11a0a2c01c80730e7a1cbc04b817321861cec744898f209e07847658ec714e642b43f883eb1831025e145803900e61cf4390819103323f7c06f8a3b25ce029c86182c904364a92010c013000a423405e910105de0a2c1a380210182413c0e48ec5012e40a407b8fdf006e01cc39d873d0266468c9378267001a05ac04a817902f60e448a6416b832a052485640f785de0a2c1a3802121860b7c97391f3032242b41f783ff03de001c3c3928f04cd025e177828b068e008486180c1209e07247628ec901e600e4039873b0e7a04cc8d1926f0e5e099c13682230442184c04b8fdf033205e40bd8095021e0e4428382d10ee21aba04bc067010a037c97380cb0322075485683ef07fd008610d92210eb6099a009c005017a3d9c07b816b1ece0394032908d054a3f7c010809706120c3c33b82a705ce012c1a88155029605643ef90ad07a2413c88680f5131e22cc744910f0f062bc40094351809642347ef82a7059240a43bb803f140e02540d98749029e48c419dc98f209d0a9e0cc8195205205548564097a11a3f7c07283eb07ea42b40df819503de1e1c3ae9231131e413c0f0814b0fc640a40b990c280430a7c861833b209e0084020821b00fe01840798333033205cc3ac8761054e1a14395874b07f2091c04b8609092a4414026843086770a7c8618041043601fc03080f50696263c3b2876b0d0e1ccc1fc826b0c1a18542239106854b0a9458c8f66854b3d9c84682a5067606fc0e38a1521590cee7b38ecb1d8e2f9c861833b03c2) (q (ReplayFast.packedGroup 6 0xc6436b83b106e60dd44ae88a9035a0f0c17a830311a227b427587350cb620cc4f286970cfa16e23a6c085010e05340a881b28e9715ec3a4c5070e8b0a9c427472f87221482349c0c7004e051c34991af12921cbc18189450c7624f2397c8ff018e009c0a391af12920df444a46fda012066c7df46af832606547d14693804e031c0a38693235e2522349c92d06f623fa343c22d04f51a1614c82ac8d07089414c827a8cdb014c055466b8282143c29791650ac9196e1548a60846708cc11a86ce8aeb2acc2ba85b11006205c2ec44ff81ea13fa329c2ef03a2495a143c2870436090a309c121068117f62fe85cf0baa42e22fed13b0ba642da2f0c0df05b602aa2efc0e9004116ce07481d9019514f6160830b0cde1572296c2d9044e0afa28dc5f90c15143630f8280812b4c0404a450981e203d47cc44ff80be48b2271c0590065138630086f10d9d136e13d84d7803613ba25ec1db01fe051a25dc54f089111ee0e09233026d11de06f80aa835b0fdc0d6871e888b0f6419183a4888316ac05281ba887f2e2c1de8b2888770efc52644398b221c021e9c2130b420f4a21acaf10be510be1a4904c885b14142b68522883b16442d285ec8837047419e42458b52091220cc6c10813049419e44018d820cf21fec5a10e3d0fee2d0852e87f319bc38f43d58816111a1e9c5f30bda2bc41fb43d1885a007421a439981c202aa1c8c7630e050e2e37591ac86df1d4c2504359863a0eaa1abc31d06790d4e8e0874f0cb50d463798568869f0c6c15a433b8de60daa197c50f0a650c468a482d4861f1bfc167c7550cb90b0e2878530856f1d3c3d442b58de605041b542b38dbe1c7a158c20d07ed0abe40b85d68557061c2838805054f1fe429142a58ede1c4a14ac24f068904a6094853484d31d3c8e042578d621c7a105c20b03f6032a123c12b067d091608f85308447042c0d042218fe6087e3b882d483e7470418b9281074107be3a9880683d70c741d241cb862e0e820d7c08300fa06ba0d8c0830102065a0d7c4eb094106ae0f6819e832f17e432e41878a0e167a0bfc08309ae0f2a0bec0850a79027e2d5809f019602140db417b872e0f5a0bcd2871df610148ba417783b203ac06541758dbe09720b9c5ff0ab905ae2d281ba8267011c054411183b603fc0c3410f8cf2131a086c34923ed03de04a8aad03e103060a3855102cd02f607d81d3034a061a05ac25904b60c7c19e40b38a7604e204dc60707a501be30c861d0d9d010e207840d0d9d004e04082eb23a900462d184be800b02f400280cd016a00447638ecb00263d9c06a80d7019e42b48858fdf02d642347658ec7008603dc8614043810a010c0eb879d08be441a021c287043640a401c80f32202010c8278333068e099c3cb879b0e5e1ca408883890afa0544886404386aa0a545a682668027004400280b1016602d405e8013215a010c06c910b01a23f7c76380cd008e026c765810e808742b48468ec51d920184814848701e6064c861821b008605cc19987590ec204cc8d186850e560fb40bd850d050a086c13382690bfa090c18c83b3068e0d3444c839a8027055405e80050022004c7ef828d211a02cc05a9029033201bc1fa81d7048a03cc10d81730eb204cc8d1817910aa099a037c011211a004c7ef9029033200fc00280b5017a285488080f306aa0a543b2876b0e5e1ccc0868267065a086410d90c3053e012c16182568027055405e8011051a42347658ec720522f9c86180430666004c0c881730eb23a244c78a148027086c0a78a7d209e0b244c782430e561daa008c005016602d406680bd0026004406a80d7019e01bc72d907121423f14060900f02d7013c0e5410f92821c7a060c28b010a03040eb879d08be4272060d0951cb6004410f80c120720d1c335879724c60ac4164810f02d606bc3e1830c82d7029c0a88053214611a484d410f9cb60fac41e833320f203de9738051035e065a060c35501e219ac5a691f680df001400980cf01aa02c405980b5019a02f40378fd301820a2c43240c1851e3ea407980c11fc6075c1fa8039043e018442d8759107603dc0c88175021e0e3c1f083430cd61e5c343841903e63fa207bc1d707ea214c10b40c18516088a037c0050026035c06a8011019a02f4037804f0516030473b81cb2179030602781ab029202a4421884080df001400980bd00de0a2c04280d5019a0304564882e81830fd40eb8c18812f101c217406f800a004c06a80bd043e02c405980b500c201bc858901f072e03cc01c82b702ea1e8c0c8928f0d264b9c1fc90a9050e498421c860d088e42ea037c013017a0a2c002801301ae004405880b5019a02f4037809701e600e41118edd018203dc02890c70f920b240bb82b50d3a081418840f79dba02d4066809b056a4b9c05380f7218d030601c821f00c203040288053218e445c19987c9059205dc0c8816b150905de76e8011015a12dc23d416b8eb21d84342872b0836091a060c09b1dba004403682a1056a4b9a04bc21f02d640b2037c21f02d6449a009c005016602f40098f4900de3f140689071051a0d3c0bb834b140501be72d8e5f019a011c037815520e203640e590a080df01bc84a8047016a033480780c102fe397c72d8be720f2403c02180b5019a1f2416480968183397c72d8be720f2010c02383f5050a) (ReplayFast.packedGroup 6 0x27441be857b07661b4c384801f010a0224389877f0f4a18ec31887a911460c0c4f047a9811602244f8866f060616f42ff88a08f4b0c641d982a907920e841a48fb520a206540cc903d02ae3ff23d1c0c704260fa41fb4799823e06e2357c433098d01ee35781ad072e01ea3cbc7510f651d3604280870e991e2608381b88ecb16842c082c283431c4c3b781a080f70214043807b03591d6e434817112d11abe04486af0eb606540cc90168eb71abc04280891f42064c7e54759818e022c1f4800e879f0f3c441474d8b4a08340db473987661c2436988eb11ca1d2c474473788fa166a396c5070a451a5e2918507121d1a4e154847d2202413c1aa90de80f701ec1aa8ffb2066066c7d9465b806e01ca03dc085010e419c802819b1f75007e00f8027018e051c03d858b13ed01ee0638027028e007c03d41098e12022404383a11c9e1ce203dc38b13ed007e00f869300f60424445865b0d2e13ac44583b507861c7436987090116022451c83cd0b724b4c4f4875b0e261dfc1d082a911ad1a5e32d8693003e01ec084888b076a0f0c38e869725a61d6c18184eb0e5a0df4457472d8da61c24045808911621c4c3bf83a1055227a42de85ff123218c448e46af810a02240438fbd20d2066c80346978d260f34084465b82121a4c32d82fd079b0f34495465b80f61c740448693003e222c0458a390b72196c4f486fb076a021404386af0d2e429c7e4814d02a2404c0cd90768d5f022c042808721463f140a68151201e066c83846978da61c2432a87130efe0e8418c892a8cb71a4c00f8551911613ae0b889b08213007c084888a87931c241d9865a8213042403d8693018e0fa41e4448f8dfe1cdc34b43cf82e226921e4d2d30e3a0f241da86d30e121d6c389877f073a05c4487837711f50f26045808907ee052419e83410eb61b2c2de83c9049e0bf41e7891906fa227a1e7c6430c7622921e4c0170052096c18183c9119a18ec46243c9876a0f244f0863b138d0f2636983c78e12196a1c9c24f05cd0426349874d003e218c3ac83b50da61c2438187130efe042419e8313073a05c41c941098ece1d8c349807b018e0f843a6801f10c6240c3ac8085010e041c0a4814d024a24241e385a3072624140b88507030e04247df43c78ec2244c0f690b2835b0214043817f891e0f3a084c49b0a4901ee00f8693004e031c0a38085010e05fc2c4814d02a21abc39683e100f604240d68171079d042604388631206244c0b881ed20d501ee39686af004e031c0bf815102a605340a385850b12154400f86930116021403d808709d61d9443188591212240c0b881ed078e0f248018fb920e241d47a183850212135492147658e9a1cb600f888b0d2605fc0a6875b0d5e054438483b502e20fdc1e1872c8eb70c4c18c8317067a236a396c39d0efe1b4c38946fd8dfa236c1c188928dfb0ddc1be888e8d5f19044ce417f82fe26c2247c6af203206647e6417f82fe1d3449543cd878a258a0bfc0c7004e051c3ad82c3003e1a4c0bf8213079a1bf40b8848f0f111bf63cb8166891f15f44c643cf8dfa41aa1e6c863121205c42be878882ff0fac0638027028e1d6c161801f0d2602140438765029e123c0b8817f12121d848088fc71e96042c08480cf079a0e1c039872d0e850f36014808705060a2c13c908682ff009c0a780c7028e0b0c247831902e20ed43698709255e053c1e683cf0df6022c042807b0052021c80890a31f8e3d2c1be8347007e01740678073210e1cec140817f0796429c269861f213d123e044808710c621dc437857b091e0ddc1be834710c221741a08299210e0e5c870448f891e0c64369870906ee0df4430885d0dbe0d0438f824f10fa217c1d9865b110618ec33788848ecb031c01381470eb60b0c00f86930eca218c3b081710f130214043878920211d9696b81670eca1e5e1bb88610f17121c1a0476586321d923c4d07303363f1a3adc0c707d21d6a3c3c77f07391d963698709076a05c4957475d8a0213123adc14907ee1d6c09287588eb70e4c0a481070da6007c34987090e9a218c4848903076a05c428387030eae1d9c0ce859d03da16bc2f689128e9b0dec4b14393921e0dec4a941ad86f6219a04fd097216606547f2401f8d26009c06381470e9a06b43b2875d0eca06b43698027018e1d340a391830d261c2400f8085010e0f84102809f0eb606cc083811d0726242446d8913121e141c1d887838af61d121c9c6d30e12022c04483190dc20ddc47288e111d623a4283857b0a461fdc3b186b3072617d42de88f087271c240458089010e11f488690a307261c0a3aec75d0ee708141fb4765810a021c38e81b7029206e23aec08b001e460c04480870eb21b7c08e833d0e3e1d6c36585ab0b7a1dcc1bd875d129e254c3b2895a8ee7022c04480871212244c482890f123e15ec3b2c47d221a44a41cb90a28ec324242bd89128ebb25442bd89548eb7021404385a5040e06da3acc75912060e0446d475986f60ddc46f44eb92aa0f1448941ad804e031c3a6814723061a4c0428087035a08140a481b90e3a0e2c492898712ba1b5c1e283af06321c24045808906e60de447a88a906820cf412786cb11a216f432d89e4835b009c063874d028e460c384808b010a022404381b3036e047438e87170e3616ac2d2838b12ee26f4492898711ea)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1bfa0cfc2b70e3a01fc041807d0102260c33988b913020ef412082d50f5a1d5c3af84a109be17bc0f4820d033e21b244fc2b7010601f404089b70ce623044d9889b877a226612082d50f5a22563af84230945223e44782b7010601f4415875f112713a4250488f8362273a416c36f0dfd0b4e8a482d2856f273c03e80810c7a223c15b86750ce2277c46581b104820ef410f882c856f223c03e808112ea22dc3378241077a25c416a82b70361223e33b867912e9222e1918368910b00b400c825c84fb089413e48838d9618a2440c6cd06d921de14c91dc90eb2ba40b3486f84360a141334869884e146a433c5a10a61219607680e90be1218e31e86350c8e35ea408c811231d21861d582d92335204622f881090bf192c3238afa812b00dc04a485d84360bbc133413381b604ca42dc22704b52166301803290af0eac1f44095819e02540394105834a041242ac0d500e5214e33886050916157240ec5a51039213602980a6909700748bf4849876e0c548a848478b5606ea422c5a70a6920c62838520807f00fc41848439096176a420c5e30e3d20fe03e80831fb520ee2a28134907311ac2389132906f11ac775483385e20ba4884483183362ac2406c80d1eea118c7c0480d88ae2032417c2a917dd20a623584732269209617492608cd71bcc335481d8cee1c7a40dc06900ca00948f2881580021212408c47108e644fa406c4511ef1202636f91588c570bbc63246278c561af431347ff8ffe41bc0cc8fd08fff066c0c98fc289ff19e405284c8838f071c27f45c98b923cd479481951e6517262e48f2d03323d0a2e4c19b03263caa2a4c5490a8e172403580650ffb115c2388f848b93032437585c88a931524380413984de2d3409c45498b16163c2b587f523561ff42a4891a8ffb03242c585c90ffa151c37489db087a26523fec06b00d2019c82f834b21e51fd637685468fe30b6418447eb85fa096a3f2c06900ce0c6c1b645499222242c48385050a92175c3f1c7ff102905d60ba82e68fc3006c13c47df8d921b3411b47dd858e0c8c1d347db846209e21ebc0a722b202aa0e8c1d105e60f5a3ebc0dd034e029a078c1cd01e204323e7c2db0f9b08b416047cb8dbe45ca10ac21509e617ba105c4f304161e8a3e4c6ff0eaa19623e3c7bf0ece16723e2c755100d1ee603380650426057a3d7c70d0e3d1ea637986ce8f4716942f7478783ae4a2a28ec6a90a3a182a37ec3c10df91d6e38e81b7036a013c05547398ebe208237ec0930dfe1d4c25246978cfe17ec32c4649811602243f045878b0e042417e8649114a18e44ea46498b0e192c31a88a08b0f042417e86970dd21bf432485868d2f042417e85470d2e1bf64f6892106fa229234bc6970c9318ec324889e8d2f151c2c3c8a90c7e27322a8c10905fa251417a88950c7e24f2084c94d1256154408488d70e9a222c2c380c7136205c42c891ad0bea0fa434b82a913d11a5e044808720fa0d1c84545f58116022435e86e90f65042608489f68b8b1b942fd91508aa304244fb8551235e265a2a8c551018e0fa43b94587805246ac14045518a7224ac00f80c70052021c2e285470dd20a042c3855120760d2c8444587938616c44d844eb8b2246b21e7c5870715042649588d70d2e007c39c83cf0dfa1b4c1bb8109133213ac474410986320ecc3848085002e021c0b8871302121dfc2fa839d059a0d1c1a490370d0a40d237ec01f10ee0ddc43084eb8b1a084c0928160879f235c34b801f0e72222c1e782a906320ecc369808501120f2408489c306923ed40ca821320790f3e46b8697003e1d6439c83cf11161e8c4dc837711d61b7c275839f12d513ae384897f07661b4c4dc89b50e061d7c24a8093084e13ac252866f09d226ea357c21307ed17d618c8fb306920e72275c3190dc20ecc3698709011602140448029010e16f42fa85ff0f920a0404984eb0f8d166604580850056005c33886ae879f0c6400f88d70d2e1ce4369808b01121ebc2d183cf0552166443a886908fa1ee4827459986321b4c15483b30e121c4c08487710f521d6a1e7c8d70d2e007c39c87af0b461c7418c86e107661b4c3848085010e1e1c2cc83cf0116005c04480290b7a0c0c365825b23221bf23c3c08b011221bc43a88830a0e1f122ccc31907661b4c3848085010e16641e7c973079e024c7d9871306921e1a2ccc6e10da6022c04280890052021c2de85f50bfe0a0400287c9012645443e38599134e18ec4ce47c992ca454428389688f8f3ecc1a58fba8f8b16f42fa91508f5f0df43d7889a8f730d241e447af860626d431d89ba8e731d3448987b90e711e963b185208d2f235c04280870f4a1a5c3d787a50c8221f23b0c47d15651a5e34b888b0b9a1ce60428087040a06cc083811d06ee1ce234bc5cd07661b4c3848085010e218c3dc876112121c0c3b182050366041c34b47b9810a021c3d7c5a9040a06da3d2c8d707661b4c38487590112021c3d287af12124704400890f02e21994486857f0b0a1ee484782a9123d1ee636e8085010e16147e38093120a169c1cf47af8f4a263427589b111ae1ebc1d986d30e1247044008665132e173400f80c70116022428785c70b0a158c8bc86ef0f6716f42ca866f0d1d1ebe4f483b306320aa427581088f53024c16947a591ae1e9448c86430c76224c18189208f4b) (ReplayFast.packedGroup 6 0xaae155888e8aeb46a429043d7870235d21d1cbbd145e2ecc2ba8bda859f0164219415f82be0b3c2548efb08260be417f802f003a04bc012919301160e8c56484ef0f0e05721d1c2b9074e1f743608279254e1a7a167cefb080a0b6c012808b05f20bfc017801d025e1c3426487c30d7213bc1d3878715920572155c37f07022c0a0afcefb005e0074097840508220bf43869193054611d40b483a3031203140ed81d305b60b6417c88d711b60b3c15584a90f8613bc35885690b26057a155c6d905461e84155882d11310aae3d086d9005e007409782a305560edc2ea83d715de0e0c6b143d7876e1de42e742ab91460f5c15588948f4300bc00e812f113a20fc663851f114a1de61eb810b03da1eb43d090150c121de2167c4751162237c16788cd145a289c32189f891bf2a8c5e2864317a5236e77d841308221b6c46986cf09521ba4348869e85571b641df810b0baa0aac65548cd877623322bac1ed0ae90b3e1678b8e91af13c40bc47798ef220040c383811a950b3e5c88b95030e17e416788068417082c945487590ea059246ac3b70f031e041f9467f993a0dfc56e43538baa36146be867f06a523362ea8bca919710948ce48c98baa361a462c5d51a31230e2ea8d34918333141b98c38917b0dec60448b5916a32fa45cccc70702365a45bca2f07762e7a44ec89d193922d61c08d8683e71b640f98c5891671e4441348b18da61b5c5d548a98baa3592451c8a3077e0edc52948a59ada0e0465948a39146358c1c08cb091471b642ea48a19ada0ddc610447b80be11ea187c705061d227e0f68842913b0e0468f489b87620efc52343a18e261bfc3bf8755074122662ea8adb0706345a44aca5d070627fa449c3b70ba9223e6628383159d22361df83b714bd21b62ea8cbe907f0efc1db8a588efb109428d419d8216149c3be819c905b20b41df83b7149d20b651183bb171d20a636a85d48f7728ac1dd8b988f5b042c3d0877d0a4d1e860f6819c8f2b07b4664475997362dec1bd8bd68eaf109430546ab930a0ddc483466b974e288c5c08ba90ca61b542fc83b5061d175638285f9061d07ce38481f28ba3042c0d08e251c42174c70745cf87022a0228fc3811515068636b83bf021606821ebc56b07ae173c2ea85fd0a3e408a1ebc3d72272174485a43a18cba1aac2fc83a1170919865c283b5144d194e3848705170d16661bd8b7e86a71c141a944ff970e0ed451544e98e0a2f521ebc51f2062174481040f78e1a0f5a068c0d101ed03060f180c080270724009403f81a200fa0bac71902e90266145809889430184329441d8b0a19aa0bdc2eb02f5073e22f88288167073c059436f840e1072143c03b050d04360e6810c856f0bac3d0428983be171a110c5ab09fd087e2d1859883e3033c3ca41b18e1a0634017870b240a3bec0ee800e833f0ec414441058e1a1d62056c0ad0cde04144e488f9056e01f404180810ce6226c46540ad820a23e40cf80ad00fa020c11082b6815b02b403e80830cc202047ef88f90cee0b041138fd7139e090446a41af81f60622056c8f9020a06bc33080df015902e6354859e815b067c1b782b7092a02ac027866d0e3a01fc04180ad077a230c0d888bd10561d9c2cf81870a0614d445c40ad892a02ac0288047015a064438286d90162000c05c807f010601f404087ad221e42348618f67034e087c85680730e821c940f885d31059087e11f823b1185067e15b808300fa02040cf83bd043d0a2603f8081039509a600e8490835f041447c82b7010601f404084a1035e067c10fc899138906be47c810509421b6403e80810e0a1984144826904721c4c10f81ae84d3020404190c300fa3f7c36c82b704d212543ab80af009e13a23abc083010201fc846807d1fbe06a4274c33320510a2633088f9020a13a436c84a104d2020c03e87cd0f760b04113830501be20fc7eb82890ead1eee47c86d9020a128413486610f7601fc03e80831f8a077c16087f380464a2a3ddc2b70f5b1254055801b05811d5e44e82411119198647c82b7092a4a1a274c6d9056e128413484950cf509a63828677139209a40d844a1877a067c0d7c2b7010601f41b781af11850dbe15b808300fa19dc110c9c9035f06c444a882a833f277c33b88c8820b23e41b7819f11f20adc041807d010219cc25081af0e0e22f44cd81050482109c16a84e909450416250867300fa020445e899b12fa0904110810489d31dc43f944a18ce60ef446a41af91f21b643dd88f9056e01f40418892820b020c03e82b70942137c2518417111e06bc44f86730e3a01fc040858d0be614dc1fd81d923e604147e286611f790dbe44789e6833f23e40cf82b70db2020c03e87570ce61eb443686ff09d20dba436c3b7077a22d23d6c707135d13a627482b68eaf223c3ab889f056e1b6438e807f010601f44d189590e0e0edc37f87030ea61d9c250818709be260c2c685ea8eaf223c15b81af0fe61d4c3b887570ce61eb23abc6d91346256438383b70dfd067e47c888f033e227c44782b7035e1fcc3b887570f5b23541de807d0102235419a89ce8eaf19cc4f3419f91f21c740cf82130bd90cd612082d4833f223c15b858d033e0cd4041807d09d2108425087ed0ff246742c48990866b15ac15b86d9010601f421384a30fda1d4c3c787f90a4e1484353851d066a)) (q (ReplayFast.packedGroup 6 0x2c32416c6db0f5d208e3c7886890072d9c61d8241062a0cda3dfc32307b20e9a3cbc6f1111518ee2be85228623024c18842ab97560aac64f443b8c7610ea3c0c797066d1dd641088230eea1d8c370c3370d5a1492368c67d0cff137c34f45d199220dcc60044ff86fa2a7a264c37718750e461c8852687af14143a243a38e1a0c8c27042ab86e630320d0caa506f22df20cec0b905fa067425782e705f222140d081ab03ba3bec11484fe8357062460841a1874a0ca43df825c833b02e417e870d08ea234c0d084f10bde17ac3d781e90ad61b4435c83ab074a05a41e182f9033a20b40d5867f0e0a2354650419d87460aac0ce83b7077e295452884250ae9067638288d50e0a223c6558a51084a06721d1c8b7035713a43c08b9e83431c3446982fd034222a45d641a18172200c2e88efb080a1324017801d025e1044018870d11a60bf48c9847503560e8c0d083d7196d17460e981d70751132600e8031095621b417c817483431c34469888d1162132404685d1034207740f083ab06261b042b486e11169224e2828d288dc31c1436b85f90e061d9c4498507156645443708d429127307c1bd8d5e8343223445883a902d206822e8c88d0e0a224c0b483a90756078436085690dae1c0c3b38caf156632a20d0c5d1114a0e0438281a114a5174638286d7112617443818767030e28dc1bd8a7491630c8c1ef83a487471c3446982fd117106ae4018efb08221c3446980b905fa464c23a81ab03ba07841d586c10ad20e8a0d5c4e91df6101417e8475074a0ea435c816910da13240468bc3116e1b5c38987030ede1d9c0c38a2503562e42401c0b910060eac35c87ae915332841c08d26914b1c140d08a7891271c1436b82f904ba0b9c04687030ba21d9c0c38a5087472f0c1d18b9e90db1c343e147c98e0a17e43e4483f8c9a18dc57a46e18dc23052415c78f0a351eee41f87ba900706240178efa8f7f007477d41298b4e10ac09447ad86ee30aa351cd8f0c6636122b0c13f0ac10abe40182ae817302e4436463f87020e0c569457186fe2c2a27fc01d04b903ae01691d0817302e415184750ae21efc45280eb09fe1b64449463b87020ddc5f644ff81d620ac4528571054611d43d686a281d720ac45282a301d6349468c863f05ea2b82075c0a5114613fc23a863b01d6065c6b2857b040a22c231dcd5d0c763532415c8a90e1a16ac4698d268d471b6441586a2916714143c848a9914a0a8c45448b18a0e02942d58441036e041c0b485232352061a454c70d0b56234c23a88a901d619742fc8d8691531c342d588d31abd229644d866a9147009477d489b9b2a18ec6c048958a2a00ca3dfc0b90ae20a8c3df82fd112a226c36c84751146224e68c88931941228e23a87ad81d61eb41db865d0bf232fa3d6c6d90f5922761c08cbe91370bf42d5870d11a611d444cc6d91b0e224c666489585461b6423a8d4d0baa0bf4415c3b7195d1efe05c87bf0ae1209e0b481868f7f19ac17e88428cd716ac38688d31b2d19861bd8b968ae30a8c23a8bd5177a15c40758bac8ae319742fc8bca81d7141c05285ab011611d4413882b0ff21d9c0c381690372041c292841704423bec01280ea89ff16ac045820d042a06dc0c180ca88772e3c1bd8b7281d706dc07581cb83ee032a0afc70d014a16ac0458efb004a101411084f501961c7c0c186b9036e075c1d340b982be02e40e583b108750e862d188d283970e840e582a308ea19ac33085f90cba20ac3b38187171605c451743a197060ed451241cb913613fa05cc15f054611d41d081cb0f7e1b642ea87050ae202e40b88c7a8f7f1b6415184750d4717546a641cb82be0e846ac8a8d054611d40e587070db2316463b85070216213c3fc81f3884a14920e5c17103961efc3b3818703e51a863b188208743057c1d040b981721a84351865d0f8a167a05cd1c1061e200405c488fa2a6061a1d0c2a308ea0e8433546538de20da21d0c6d70ca64704400888f0baa0e845c28bb702e2289a447cb87177228ac0b8818690db0b1c0188efa90870e0466347dd86d60d4e0ed80ff03110a9e55991a90859057e1a9815f232611d415347ad870221b235bc3bf076e2972198ca2d07762e72153c2a30662168c38686b70e3e1b4435c86b10fba223c42187ad0d621b4444a82a70c762a0a2b8c5d515050a9e38283bf021615c418782a7109d225636888c9077e2a4a421c2a310862a422b8c56b0ae2157c461488f9a42365c54686b70b460efc0858d590e0e141c42791c10ff2200429181870ad615c40b485eb0bda157c4c983a709e61e1a3a4c56b0abd0cc63ee86d90e921eb436c833111520efc53d43318db2223c549857b14ee141c54185f90baa197441387f90662148a447c7050db20efc08588c9061e213c2bd82a78d520a9a421c3bf0baa36123a4cd211ade2a3436c83bf0216365c2bd8d590e0e1d223eecbd917b618ec5e5451f8a3e2962152c2a503451b968d485248d2f0e44292444b89da210a1a9c15f054611d422587f523561f7436c870506a60efc5368a8315222a2453b8a3f0bf21a5c28383150dca22ca3eecbd9179618bc5e847ad94da0efc462444ba3561fd45ea86d91ab22a346908d8b1b0230ec3838507077e17dc18a844a8f430f7c1b547798dd2188a2e7c37f06e62aea28bc5170d9d15d62838575030d) (q (ReplayFast.packedGroup 6 0x254e4ad857d12a5256e67e85771a1925668bf862692ab021c01487d692a715bc69845738ae63402451c5a9023e163c451853092a316a408f86670cda06e24a7cb0f07722e324a2cbbd0b622eca0d0c1a11739250e5cf83b9162d25060eb81b4854f0a9c5cf4937874e0ea4044832a925b021c04483a8830b06143eb492b96a619945a4432b86520cac019491f810e02140dc491b8e0e1c146ab491388fa0aba488cab906fe2fe2442c3b71109243e2c78700911716a444542af8b620abc559490d876e0ef459b490b823e4ac2484c6f11b35241e1b98c16920b1bb48e5477387b21dca481d17f0c5123fe0f291a08f770a8c3dd488b8b1e222a47ac3c303d20fca3c4c7071ab10b5636c884f0dfe467c1b8833705aa02343c448f183d206d246bc3bd16cd23262128d80917315e42fdc7070bf5210e19186ed108522de1ec83f69163055c1fb48a99b2618f46bf48a58b1e365a451c6bf239522660d28188911b0edc1de8b329117047c29b47b18cea234a05cc0b90f624a1a442c3bd165921b61de866b848219aa421c88b074920b61db83bd166920a637886030d9d013e027882781be029a401cb1107722e4a3ebc2c1075516662cc8b9e8f9316a408f85348f770f0c1d447b18dba19d42d387ae8f4b11b4233845b226519ae427919f0f1e0cdc335860a8f2f190454143d38b1a0f4a3c1c241109e1dd63c7874f8846146a370c373163919ae20b81070a6902e633580b923561a5e68c86331a3919fe36d870d06461bb4367466b8cd619fc17e88a32326022c34b8efb0062104c34882c1088a0c0c18382790dc21b0431446978cea0bf4451808b0d2e13d42548efb0f5e00c435c86e181960b041ed83a48d2f19d434f467f8cd602e4248803105fa0b046938445114a2eb2335c0b9115202e45d6457b8f4a208228fc5051a590e864368a0f0772287a10ac3b7077e0ef450940b9817219d4943415f86ee30ba05cc0b902be085436d8a8d033a4a1a110c4e72271057e10a80b904421b840af8a8c844302e41108d591b022f545b38d971ade1c1c28383bd0af6109439742218172088417e83a084430bf41108d80874302e410a83a117aa210c33543a18a3e28aa110cd5917aa331c6cb8d6f19ea1c1c28383b70af6082e213872e81ef15e42128520817302e410a80f70db61c34943819d041612a4469420b88ea2a0c51786d7143a0ef445887c8833b1c348ac40f781721b6c3d792870b56067205cc3a10dc202e494385a30bde228c0458efb02f2007406e80f70fae029c35c83ab03f6082a0afc2070f4502e61d0815f0cfe13c405c819d0442029420282cf05cd19fe23a82fd0cfe361c666874f19f119fe3ba85070cfe0edc6498cbf0afa1a5a33fc381192619fc65f4775995e3534670874f876e19fa0afc215145e057c943464382d20a8c1d545fb8a0e1cba1d0c2150742190c2fd474986ee2c6a368c3d904ea1e5a321c7050dae1b4432187491b0e2db43a5c3bd048223223a4c475250e190428387050dae2a0c5b08d650b560ef42bd884f23821fe44008523030e041c0b492e08c87357c6a6864306062bb2368cbcb0c822f6a34bc4270da21fec29045fb874211d42fd8697197e190466646978d2e1c1436b83b70702226415191c110020dcc0c38c4102d22f7a34bccaf0702357a2fdc7050dae2c5c5e58bbd173e2f6c1dc88290b3247041518323100223d22b8c3b90e050e8617e83a10bf6333417c85708bf70be431f43a1973e2f6c17c82a7870a2a9a10ac5fb054e1a5c36b8bd502160efc10a88df1ab2360440187070f6108565ea83bf0216064436b8d590742365c3838507042a1e0c6b746e189e24a1a34bc191054e1eec2fd8bd502161b5c6ac8d8116ce1c1c120884f233e1fe421286e08bf706440ce82fd054e1eec1d0c6d71ab236045ea8cf50e0e141c08584270d2d0a9e4428191250e067415383a1077e042c38286d70e1a11d43a5884f23821fe43a787490d3e19f43e486591b0e1aa42fd8523111a35f23a4c3bf09521d2445c474b8dae11d45b08b6d0f92234c33e84a90d3d0e860c8821508ea0efc08587050dae0e8442791c1233e1fe440083770c7630bc6a688270f7d0e8638286d716aa1d2c5ac42a7916e0644943819d110a0efc085870d0eea361c1d082a68eeb0efc38286d708ea1f24427867d0ff21a7c254882d0e9309042128774854f1c1436b919308ea361c6a68d650a0e0a9c77d884f1a6a10443fc86eb0e92148a45bc8850c82227210acefb003a168c46b8215014d22160c888f1250e06745e588850dae11d43e4867d0d3e12a445b48fb8d621ad431148f5904e0eaa478c641179506ae0c481ab075123ae2a28fae91d3024c37f837105ad239638286ac91c30a8c0cb477582161dd428d48df864611141ec86ed0f9a0da246dc323119b1bc41b6472f8dae1cba464c6ff0ea21df2462c6f30282158a45cc70d11a6361a416c10b105a22e2461c4f10bdd22e621285270af21a7c2788b56916f20b45ed4305860a032a445c7cd11151ce625187390c151b462fc87530eaa127c3688658916319f434f48a586ee303a447c051015d22362b585428ebf1b042a346ad884e1b5c381884f0baa1d7c3c784a3059a21a233fc6d70cfd18ee12083370d5a18ea33fc4270e0a1c0c3e4875f0cfa19fc24f488587822c5a436c3c10776) (ReplayFast.packedGroup 6 0x16641bb838117f51c461bd8ca08c8706fc6c381bf16da190c4cf81bf0daa246c5ed874b1b2d1c3e5ed8ccd06e63102356c6f3238d1a86416898c8caf14542704643837e349a2eacb350dc22c522e2c42709d21e4c293452192361b5429085f916ca0b546ab45218b8a0ef449585211639171642787030cba1d9c3328c1c8a43197440244e98daa1c14411442d8cea06721f6c52107531a8428d41ef83de127a169c57b10d106fe0df8d65037e0b4c6b743158e0a1ab2169d1af037e0b4c46f91b50e0a17e436a8d4516b22f0c1d483bd109d0b4e0df91b5085a0b4c18a83230e0a1b546a28d3319ce142c8e0847d100213a218ac1bf236a0fb465b42d3837e46d41694185805a0612169c5ab05a60c8c38687b1085a32dc6a286d50e0a47044008b591a660c5428584e98b3e190c2ea442d910a200a1f6cc2506e62f0a169ccb716b217e438286d507720b4c42783a9984a34cc3878bc2862b1c145e18d7304820b5a169c90717690b2e0508846837f46bc16988df05960ea48da838f03221e241f58d351a9a36045e58c2f0a1616c436c8315238217144008d7d0cca1ba40df91cb1a310ea61d482cb05a6228c3c486d511be0fac0c8870d071e0fb43c191c1100210b436a884f238220042fc84e90e2225f42838657037e455c66d46578b62165c5a588e519b50fb63c486d507d606448e0880107da10b66ac8d3d1a4219942d881be87db1b5437f83712382200442783eb032217e432b84e9040a1c44283897f22ae05a40df8b4b19b609042d589b0837f213c3fc8735102e15b421691b90bae0fb40df80d917fd1c466818c0f0e1f142c32ec3150dce1e4232bc5f90daa213c27485b10c7a3502274cd2f183e342418a86e711650ea636a82cb05a646d42748bb317aa2ef44a2850b2382213c8ab88010ff22e8c33285ab040a269c0b481b4859746bc16591b516c20ef45e542cb85a6237c3a791b507521c4438786570bf20b2c1de8b4b167e2c7c285847d062a1b9c8d28ab2859717e45d98b17174611f45598805100e1e3c3aa865d0596146c434841711162eb21d4d1b50e1a16ac3d8863d07511d3e8da874e8f0716ac3d8476197720ef45a7474f96aa0ef45de465791ae2f521d4cbd9077a2daa169d1af05a60ea432b8d4d236a33b46c08d351796142c2d886d922ad195e1d489a3236a2e541dc8b12875346d43b083a917aa0dcc3fa8c3a87530b4c8da878307521b543b088490f121bfc3a887e30e9e195c4c18b448e9f1e0c16991b507521b543b088490f121bfc3a887e30cae1d3c4c047e3974633d459f82410a36195c2128cd48ec30b4c8da87830752195c3f18ca087530ea442186d50f1221248e08801111a2d9c3b08b4a911b1b543c486ff0ea2470440087130ee222345ea8d3d048219941b9816918760c8c1d582a305a1223623e8ab317661d3e120874e90930edc4a148438752253c36a87890dfe1d448e088010db62e8c66d8cf5167e090433283730a3605a4601841706461bb444585188f0746d41698caf0daa1e246ac8b55177a33841dc87828d5b11f43564793820e08e419f448f80aa0ab21d4c6d5192632a46578cc7173e142c2d8890d22ad0b5e23a83b90daa1c4c3b882d7011a1e4c37f87510a36195420b888d091d0b4e8d782d302d21e241d48cbf16c234d46a683b90cca1d9c38186d9236a2f2a3ddc4170c150b561de82d4875346d436a82d302d21c342d587b10f120ea43dd83b90c7a454c33347bb96962d5458b8665121a454a1d4c3a9121a2e7a333cd5d0cca35021d4ccaf19520b568a9866485a70b4c8da85ab0f121b6c65f8bcb0db20dcc61783230dda210c28c83c3023e23c446a42d38daa46d42d5878905a6243433383c310860e9c1d487bb06260a8c424824105a926ce08f858f0a61212636a8789163e2d2c5aa850b0dce21242fc8b668ccf1c342d587b10db626cc19186ed0a32199c18649b3921a1e243dd83730daa2c7c12086ff11aa0dc40f489b185ae02340db47bb8daa1e245fd8caf1952331c18a86e70a1617e48a842d38f12250c5ea8b9f162e2ecc2b887350ec61f444d381b9036a02340f482d30f760fca4d3c107023e10b45d649a3876e0ef459742d387720b4a45cc4250bf5223626f84c08fc71f8c5cc8425111a22e23f1c7e313062cac2bc89a1884a0ef42fd48239046213a470c47d084e20c42ba87fb02d21d5447083aa92a7109c4a9494f876e253a28cc70d0fae0eac01685189337010c0c545198062146411948218e0a1b5c213886910421d443b186ff0a4214144cd47e393062e322b8c7050ae117663f185d8933f0c7420d448f8772123a4ccc7f91332148a4cec8010b39266e65183b9168d2666083833c93032eb42bc8980932f1084397497d8cca336c4be8d0293270dcc60f475b932203140eb875a93230f9c1d344a3859a128a4c6c3b91739261e210919c9303141c4c0847d17a9260e283847d0af2260621084e70a42127c3a987fa92ff141c2ce40dd836a06e406e80aa92fb141c89247898e0a1e224bac82d173a0ee458a44ff92ea0dec27f4975953a0e145b849738afe343a4b8c579184525ae606837515bd0e0e1c18377155d25a62bf8c9692cb15f4603491192220dcc1ba8ad092b70e041c18377155523fe06388fe8ebb021404580c30eb9254e282872e8ae7254c2bc857f0ae5)))) (q (q (ReplayFast.packedGroup 6 0x364a0d2c5cb0349128e08f8160885b03141f342ab96c609045e741fb82be1694386899111fe07ec155423f848208fc54c430f840e17ca0d2c5a5061e06942f643ed8d8246b21d4c15f0b1a060a1b7c40303150c563198d8c861f14dc25985ea830719040c142d78e9e4642155c30f036d060e0c183130d720c7419182d706de10b4155831517b60ea461c837506062c0a1d4c3ed084a0ea4213c24116d90fb660e837506062baa18ac15f041a16945a18d1f19a62eac12085f91a0e11f421186e10e72041c26442ab8d7210b4191831d12ea0aac18a88c1084e0fb45b6442796a6128c66f431592ea0c521f6c2410752109c2e8436f83060b5c2cf431597422f4c58a831517750c3e2d2871f09721e8a16bc15f0d8213aa0cbcca1175a0dcc60741838daa057c2d2870d12aa065c16b8235061e246c1b78b6513c633cc6ab84270a0e20c43fc83ed03062d9433d82b3109e0ef45e943ed92361b9a1b7c30f032e0b5c11a836f11c22cf421283a9047209048c88ba086df0c3c16b8197046a057c1f689550b4a1c344d484e903070dbc0c1820889d319ec1598b5319be2eec1de84a3848213a21f6c91b07da238459e87811921127e33d871e87db1b543c98b5319be213c27487f9048217145dd430f832e0b5c11a815f1686347c6698d0708fa0c3c26f8423093e1fb43c785710a350c3e6698d1f0b4a0c3c1069218861f341c23e85f90e0a1b5464f83b908461bfc18787510ea6128c28d42d7832e08d44cf82d71a3e2d946ab89a117a50b5e4cf82d702be349c1f684f11abe109431e83a90a332da41208bd687db057c10685a524310b5e69382d716ca33143c08d5685af349c16b86750e1a20246af897511710ea61d4883085af349c6af850705ad0b4e2388db2846b0f3c0af419787da08d40cb8d971abe238467c419787da08d4169891b0daa340468f8cd30bf20dbc0b48d07037e11f48928805100e1d540cb82a3088a303432e841b17550dbe0af820d0b4a1f5c1d581b700361782169c91b1a4e0b4c0df891b19f223843738b6485a71e4c359423582be169438688d30cf608d43c88955074e1f5c1ed8023041108d60af823502d20b4c8da85191a42141c46488310fee20042ce85af06dd14663c48cdd1a5634143b0895285a746d416985190e922384646894f11711d2664a8ba506e61fd460245198a1608d40b4851911c2324c5d183730fea300a169c2d319f62d1c66b8baf04822082169cce116aa34245de84270a0a09041694519968a33543a491250eea201211ac15f0b4a1c3446983a70fae0eac3ad823514b619fa1f6c15f0b4a14641f6820d0b3e13c42f787638b961be60c188fe8c8726748e0459f8c7a36621f6c3ed1b2d15c611c824123222eaa1f6c70d16da350c693850505ae19d44048bdb048210941f642d796da33341dc891b0daa057c2d28d991abe15c439a87630ece1f4429181070c8605a42cf82d70472090419f8bda8a33057c28c86f90f23060c2e5836e8df3057c10685a50e1a234c0db84b90b2217ca28cc6f90a323484663878116cd1466386815f0b4a1ec437c863d0a32332c5b58781877222e228cc70d02be16943d88d250a321ba43178d1c8a33057c36d85a50a3205a438386d5168a328468185710a161d9c2cf82d70e9308e4120919117591be6386815f0b4a1ec43a486e90df218cc6a846f98c5e1be23a4c4eb02bd1be68d58d548dcf347c6628cf30772082a359cd2d12a6337a321c3a711ea06d20dfc5070a1634020c2c7c52249057e0c28643037e0c8c18e815e8c87190c3b98185037e106c0afc15f1795190e32181bf030a470c350c89d179519ae45e8c988c8706140df863b997e0dec61744c9811a06ea0dfc185037e361a0c2c1bf030a0c7419184c90c7622845df463b8cd6190c31d85a90992061419183130d9a1a843a44643837e13240c2831d17821b3431d85a916ae0c4c350463b8c8613240c28323062619ac3a485f90e0a1b5412083bd06ee1c0c37f91c1109e301c37c87630ea21acc8cf851d0c7519ae2648185063a2f0a264c1850cd61b9c264866b037e365a264c32309911b9e0c2866b063a2f52370c241077a1e0428d466b8c8219aa350c5f90e0a1b54436466b8c86460c32185a90bf21c140c2832306261b540df866b0dc22c745a48b530dce142c3c888050d4224aa370c1bf0daa0614189831d06461c142fc86430cd61b3437085a910d91b862d48b7d17621b9c5dd850b0f22201433286a182d2047c970466b837e1a840c283230dc206fc350882d0c8616a42fc8705030a0c4c36686d50cd51a860c2831d037e1a845dd41858c820612411c63d1ae11f8e364851112051e6637786cf0a43180442c4185830a06fc6ba4335885214d216ac03104b50616320864323061f8c0df841b066a06143df81690e0e1b546a18bdb05aa2db20c2c3350fc606fc20d81850f322f6c0b48d430a1614823ccd19b074e0eac2e18d4317b62db462083db0f9a16c4120814721820d2c8224335837e1f8c20d8bdb0e0e190c19a8169037e2f6c41687070daa470440086651a850cd641685a90daa0eac5b682a30e261dc419a808d0f311b863708b348d43190c36e81bf0daa2f4c58a8bb10d4216c42859157174210b4401c63d17ad1f8e0df8d5e8f2732b41dc8b528e9f092c12980328e972a9c1bb8aba8b33) (q (ReplayFast.packedGroup 6 0xeb451a89e90f67022c04487b2946b007c01482810112193c3488a35146e18544ee4a379ea619547b04a3580520a040458f6f1e823d644d68355123928be49689f8945b24b4515c2f502110d66044808706b1288e5118a25a35627da511ca23144a289e31989cc944b151c01485f50dda1a441408f870c223d5a511c9d900521fd4140891d1eae031c04480870a8e1b0442b83471ed91eee28186a90f7626d250fc24f09d128561738a0f81be02a2504c54106ae01544e2462d8c5a14fc2ae4a0785b629f2501c5d3038a07d20f8d30103e1280631b8641184d27e617e810893e3084c2c9496b82a20daa1c1c6db0dba1b7c1c1896b17550e0e36e83830dba1b7c5b9837d154105d635c80290112005c04287f702ea04224f6c20d0bd9279e39d80728217042c5d049e18b9617b24efc6dd1de6373c782804d0fcd275636e87e6939f18f469149c9840a059a4e3c0df0375271615d82bd04b5270e8ee8279045e4642421c3b3108524be00d892e8fe7077c3f949bd8a1e1bcc0a0856481b716940c44047808e036a4ddc051073126e63b285a10b0226de02b852e8e6f142c39b47778bfe1dda4dac5a90a690046278801093671a240b9426d85de09b2264c6bf0991126e166849b129d26c62d38536935b26b4878860f21f526b630a86112279064e4d6819903263f3a4d6cfc1033641b24d3c9a71f4d26a63468a350d1d269e80e8195201908f657d8aa504822a6211dc23b047a2f224d1c9a315f618f458349a38c9619146c149a1805610c24cec233057d263607684fc9307031427e4981803226021cec31907392606017843092ff070491b91f68b9f0d2c2e7497d845a09e24b9c40b031525c612c82ad12d30c6c02a833c92cb03b414e84ee92b705040b24959909218fc356495580b2097a4a7c943167a2ce42a386e90c662cea3afc75f23212516359803302260cf2424c601088618a23b3c31b10921d9a4a1c641167124de36686c10ac5211e36f8846925704941a049118bfe18921bfc0590f5103fe033893701fe00ca0fdc1fb12220dd41bf8bfa92232e7c1bc8b7e921b30cc6608373179d0a6e14d91dc920f039c0328be48cc7198c34648ff85f2097a1cac675072919960b8866491eb18dc4ed45db81ae176a2e7c34921cd15262e7854891e301a403388218d961af41b647e58de21f9235bc61f04f50cc68df825c83931adc198417b839205ea3bbc66f1041043e052810e874316a44d94215842a0e82275c6ed09d50996179826489870b643bb44c189861c7426048e5868e21720e3c07f038d1246278868909211cd636a873491c3093c8c848df828e0c8419e48678b1a219a46bc24f0a81232630b85bf0c59147e042808b098d073e0e7851f1ef5231609d836c9183050419dc8c50d9a0cea45ec6f104ea240a06dc0db015522e60ad81ba90b3216464f48b3827a0f922bfc6f10c5112e62bf84b89143144c8e8489d8b52047c48f488d864e47423b0c7611999222e0eb81b2910b145420a486d86461ab2434c2c705cd21662b78ca690930894356484786361382421c2a905a117162be85c490631c243828c84905b1c1c3848c6e90431a2430b45178dde145a403c5bf0fd11fde0438089075503ae07582be8f53022c3d447f383ca0e9a3f4c627094614fa3ebc4a312b11f1606284fa8f63089c16247a9880a00ca3d1c3b307622c5a3c9cd270f2635d227fc4ff19f11e4e6cb8cf91306357a3c8d1e5001d1e06366833c8aff15fc4b24775818a172a3b9c4f107311d9e13d86ac8dcf1b9c5b647638a8a071a3b0cc8b078a31023add1d103691d5618d87a88ea70e141bd8aba8a3f11447c141bf837e147c68347498de218fc367473988061aca37dcabb158e0f1456940c18182057237cc0c507c91b9e6cb82a919151b9615f85bc8dc3045c01946b3863e0c84019463f864a18fa0d2c06903491aae02987e88cbb2d645aa85b1169518fe19380328bc3339c23e8d448b9f26fc4d685b1132908d611a863f16160dfc6664571837606e40fb91d0854f0a9c2be897289ff108469344f382820d9a274c11d068113263668368897325c4606430f861e327c2bc8cb4861f15f44b442a79a4e15e46ba41cb8406072a11ac2a717b5043e2d5810e83f72a9c2e78ad2836f139c0db41a580ce03241f28366834306940d041b7884215e489b41a1922206820d2c95b09fd060e0fd8773030607ec0db815f0b4a15ac10685ed133e1bdc37c85f3034a1d342be8bad0d563ba20dbc15f0b4a060c2b581fb041a17cc278830f036e08d426441b782be16940c1856b03f608342f6830f0be613c437c85af09e606944cf823509d21ae4693819d1abe12e428381b702d605a408384250dca1672274c5711a4e05a46af85070b3a1094402878f0c7a146428d430f82be16942b5820d09d107ee0c1856b02be16940fd84f1061d10ee31e8b6883f7060c37d859f030615ac8dd81fa875305e48bd41fb830607ec0af856b075107ee4cf81fb030615f421d45d18afa15dc67f45c58aee32520fdc99f0e1e057c1e781830ad60fb40af86db0f2207ea2b8c7d70fe60eaa251c6ef0c490696386815f0b4a1b7438f820d0be617b425984b90df214bc0db850f03490ea62d29183023e081c25184bd0369060e0c1918302be0ea4103815f0b4a13a63b185ec884f109c5ed44c98c7a) (ReplayFast.packedGroup 6 0x1bc41af8143080d002600480cd026e031426b40099f2e00241768f9680133e6c0eb8fa303b23ebc0e98f99021a09ec13c80090c1a0d0c7d88669039a1daa086cf9b03ae3e8c0e98f99016203240638ddd1bc208bc1168fa1075a0e5c0e581fd13fa2af41dd82a481df031442584ee819b03143f040b18162033414d82931f390336066813d1f2d033607780cd016103be14182790036031427780b0819b033413b8131026d033614180c509b502c614b8f2880131adc0048fa680bf078c0ec8f9705da3e6a004c1c3018a24844e840038506000c0eb80cd1f35000e14e8fa305063ca402f8003001202c4039873b1d12043202fcf291f460bb47cd805f00760a647ce405f83b23ebc26e81d30a123e64179828300be06f4062872301ae3eac1a4810d0ed603bc0bd81d11f420e3c239822d057e3eb417c818e819b07747cc807f053a3ca417581c7019a0cea0e3c1e51f5e13740ee8f9900fe14240de8f2901aa0bac3b181c71f4d0d8e03f9228867708947ce42ed83d204c40ae42eb818a032417682f31f423e8c3c381e102b9071e03f81c7092614e401e8a431f4909be02e82f10c221eac1e5800713cd03360eb81e51f36247c7d740818052008c040861f019a23ac7d34081845a3e841128f9d0a7200c4014802303163e9c2a28faf01022f92132c1e1028d070e22f8f28826f039414e827b09de01347d2801d0c1a3e5c0598f9b03860a7400983431bc6377c0b0846308a23eac7d3861f0f3a45fc30d8fb10a72153c2ab81371f5e0d6c3b58fa3039b03bc39882648383035c50140878c2a086c0598f9b03820194135879b231204dc8fb85450a123ebc04380e517c904e610d861504d5038e1a48f96816702cc14180e305262a6c7ce40b3829e003400980e301663ebc0ec8f008167003414e85af1f2e056c7d6853b02b6003405989d504f20cec573400d93a625bc0e6800d08b63e9a006c14f1f2e04e41418f9f002600348b28a431f42183429c882513b206f43ce41cd88da3eaa09cc15b1f5a11b47d5846723ae3e92059c06501c6075c00980ca801b038c03280890f0e3e8c065841f05de07640e98f971f5e0d54284800d0ed61ccc4378f9d053e0b640fe91a6801b02cc4e9400b839a017c1aa800b24ae4a14947800d04dd002e004800b0271070e0e081c31f2e0d847d140cd818a030c06684d11e5108c622a8fac819b187c4ee408181ca3ca401d80e91f3603b47d580cd0382288c7cf8081099613341188fa91f4e09ec140897305060d0c29c8073117604da040c0cd01ca3ca40748f9b14463e7c0e0803b0102378c6ef8a271f4e289413d828105060d0c03987270e760bac7448fa3026e0d6c1b185391335289e0728f2901da11647d54a258062111a118cde31bbe132c26684cf1f523e9c7d7823112e5288e0e082e9013127a622c8f2893bb117c7d349d98f3646241a5813689a3019426844e381020bac92b4407880e138a4eac0e509ad23ae5f288ea93a7056c7d649d188a23e924e6c29d0fc31f8427749ad82a63ca24d3c6691f3126966328f9692df119c7d2409d813a06ea4b1c9631ef6116489b4963889a114c7c848b5916a2f2a1e3c3b306320f1a4aeccc319020f1461a455b985e32fc1e28c7a8aaf154c2a686ce8463155c2ad8230893b3a44743849d1bd505160a286f30ac5255e30f8448929b16ac25f493fa2fe00744b2493d803a111a499c2f905fa1b6c36f8234825f015c097460f8c1e184430a8f0e8c1f3ad43078ea092430134277491f89ba1c9a48ec05313a9246622b84711b8524462028432913f0eec44f48ff8d122442479c293052e3d3a463c3ab03ba0e9245fc1ff0be122be6078c5d078a3282441c463227d1ffe00d8031086519267c9845f2281004e009864113a117d608e891e8803022c0448a20872702140448392802727dc009802b2356111a1e6c6730c91018e33c915880270244512806306b2004c49f86331279004e3ff806309a62894009806d080225741e6895689a70d645154401944a018c3ff801300da0fac4578a27079b031c1ac83e100520a040458089010e0a841e6824f1106151c37585f50b961a444d684011596165c26988be915f031c031835907d60f84512802905021ffc009806d13b224741e282a1115e093c46382a913a623be2fa8546915f022422f90fe90fb1b04365862280c7004c3ff89f710fa258c8d587f500da005c0148281054223fc0314883a126185483f40638fea220c031892106e623ca441c8ef06e6247241cc45f107121f60638089010e1fd42a38a2d0d82215a3ffc013052e22ba269c93305522692200c4010c22183c86e4401a2121854871407b8ffe269a009c013012201ec4fb40f58d82220a03dc0c7011200a404385470e02056c36086e902a6056442b83ad050201ec31989dc80f7021404381b3123221f403d893c81e710042a340918fea27da031c62f13a1004e0098a2500c61fd44ec4063802618cc3fa89cc8027289451189e9002618542a389d8802700a414080c70112021c7a98f4500261a443d986cb10ae3d541d683971299004e014828101163d6426980851e5e021c7a280891ea6018c0638a371ec2183c4ec89d30b72165433986710d9646b4463896f10ae03cc049809100263d52079c0871e8a03cc07a8f37029a3cea4f4c6bd0d82031c044808710ae))) (q (ReplayFast.packedGroup 6 0x39c032829d12ca24fc03089cd002e1bbc2ef817701de158a19dc17b12890cc61e088e886571a3c2ae43178b4e14ba18ac2bd046d0c4618b83b1066d0bce0ee83e685e30fb48c8418588fa061432c42ef808e0572176c67103390bae1ec832305690ade8df834502420ab2152c42504d10a6e04d8a20852700c4481428f884a108c668427b8d321b92137c6990e3d09b61368a13075e2842136c3b907662902135c06b0e7109a636b839084cf010c8bf423380ae29c2118cefb098108be24b86e2842f015402881b8818f030c063821681fb03f444a421b853a0d9a10cc20f239107d60fa82190b1e16146a1421983ea169c10c858f19f1086610c81f50b4215ac10d858f09ce244c6af421b8b1e35d210cc8a503eb07d43208d8083eb07d410c85a70f12086c2d085a70bc21b4c2b5847d09ce227c657864d15da191c1818d5c843308642d3821b8c8233b210cc21b043219046a6421b8b4219046b242198ad6139c15786410b0a34d20faca8d0b4e29a42d08a7b09ce29dc23e856b0f2e2a4c2c182af14dd07be3778275238e13cc0a0886d0d9a158c37c8be483c70f145f787bd07e5077e14688f283a7218c0e986410c6e35e20e9c8631b06218c18a41d180620afa0e6c02d0032096a0e3c675228d070e28785111179070638583f8831f04f419187a082f725a41a2416f8636048419f404b8282162409b827504ee0d14025851508861592025c04b0271050e30084430c45012e02a804b02c504e60198113066104de18d86ac826b0c6c1a291bf06d2015434241318b623502086c323111903be35f86cd06d503ae4b184651f05038623e81ef0e6d03662c282c281af0f0418840d580662fc421489b4819b038405340bf83a603ac1ab80fb113102ee36586bd06d102ce0ee888a81631a6c1864087895609a41cc4081a3261302039c67102e5003627e805f22e5001e39587428007004c0038f290006117c0068fa680c324f4277405f89fa168c280400d8f3a021a005c61b0c421b3a003c00300261342001c1bd00063e7c0038fab00be02c479480b31f36002c7d781e303ca077c7cb8fa31f321424177835500fe48a427280808017001c7d580b11e5202cc7cd85d3099e017c0018f9f00c206f40058f9703c2076c7d18f9905de01fc0b7872500e5002e0038fab099e02c479480b31f36017c0068fa700063e7c05d81dd1f460bbc1aa800b0c1a11241ea85391f52020c23d40bb80063e7c0588f29090e3e7410d8f99000e3eac0598f9b0ba6133c0068fa7037a0d2c4c782850ed61db4399874704d6183422483d50a723ea42cb85ba8163001c043c4711f5502061f7897e80e70fbc0fa400b80063e7c0038fab00be01cc0de82ef001a3e9c1aa800b0f4e14e414180ee80e7001c7d5805f001a3e9c0018f9f010601fc05d8fa91f32102c0ed81dd1f2e3e8c005853922fd017e06b80d9010100d611382d9058100360038fab13d200347cb8153000e08c47d5400d800e3eac26680031f3e06f40068f9b01b200d42a28faf03ca077c7d18f990a120bbc1aa8362806b00d47d180071f56116479480031f3e121c7ce82850696021a01ac0071f5600347cd84cd01b2000c7cf82ef0c2a002a006c0071f5613340018f9f001a074c0ec81d71e523e647d78fa301ae151423c400780063e7c1468035000e3ca40018f9f00be3e5c0f08fa311ca121c7ce405f80be001c79480b30262058202fc035000e3ca40018f9f018a121c7ce88e504363e8c0f08f970696099c135813905e218347d38fb108921a6c2c48500806b001c79480b31f36000c7cf81bd0f36462499580351f2e263c1a58f9903ba3e8c1778680806b07847d1805f006a3eb202fc007135900d63cd8729000e3ca40598f9b00063e7c1a383ef0f69001e0018f9f051e001c06a8f9b03aa075c7cb8fa306aa04343b58733026e183413640098d361402003c9dd01623ea404180031f3e0a3c02f8faf001206f406480c71bc6377c1378fb108e63eb405f846b244201cc7d28f9d006a001c521840322ca1bbc2a6860d0c321b3c3d5832b05d214b47d040bf8106000c7cf873b0e7e3a242508fa303c207747cb898f1f3102c6058846b1f4902de11982c6816314fc25387c50eca0f42004c0031f3e0a3c06280b700123ec402f8faf09b213547d38fa9081611ac1ea8fa5094e1f1424884fc80bf000c7cf81bd03c607947cb862b1f45002605b80bf00063e7c0de84dd1f5e078c0f289a51f45000e00481bd02863a2414e8f290006017c02e80b11f463ebc3a0873f0e4a03347cd80d507de07d417681c10b9a3e5c7d581db1f3201fc071869b1f620bac26e925681c7031428040cd83aa038c08640819f3602cc794400382863a240668009037a07840ee817b1f2e14247d38003026a3ec4040850c82f706f40f081dd03ca3e5c284883b1f5d050e004873b01620a7479440b1801202c414c8f9d007604dc42a8f9b08be07547d38f970c3e000c7d840cd801209d40668f29026f11ac22f8fa522ca3e9a086c1d503a6269c7cb40cd853a0026004810d1e5204f4066410d821a00240ea8f9b01aa01740f18faf03b63e640f08fa3016206f406280730e761cfc3cf813704f225f410c8fa109c60adc26e84cf05920c2c7d8869b1f5504de09e8008821b002406480c71bc6377c01d803d1f3a3e94112827b04f2) (q (ReplayFast.packedGroup 6 0x23d2012c27704ca257c1a481a500ce01940b291c3236227cc3f2806700d20f2c40d88f1086a00941f7857d0aee25e21f7c06700d20f2c40d88f1086a26540f4806700d20d9c1e1831b13120eec28289990fa60fca012c06b004a0054435887f10e215f421e843310f2109489a434984ca257c4f9837b124d09de132895f11ee0e044f9426584ca09da157c06b00d2019c1a4427781920f9c035806900ce09dc157833108be0d262e79052866301a403380651eaa0d2c79f42af80d601a4033806506920d1c79d845f209109de48a85470dd218cc4ed4265819201a40338367079623c433f83e484c7112c4df414f88120d0413182af0d821b2c190858f029e1d3c25080690c520d6a0a7c14f068208e420486cd0b2e094c19a827706060fbc32386d30e1209943208b5d066233aa1f7c2630b1e163420486cd066a0c0c1a082530b2e09dc0a783ef0daa208c31e8cf70846163c2738b6d15261c2437e43ef84c6163c6c3437f8d1e185a1adc30303a5039e1ad84090d9a04941a080e7016a14d2073c35b04c6049420486cd0d821b2c36380e7068246c436e871d0b4e096c00e837f03e90f4e1e986390c8a35ea1e9cafb0c662bfa1bfc48d05dd02d602c80b482db121c0b6815c86b704942048321055e039c1a0825500660d6c1f7840b0b2e098c26181f486b704941a084090d8e1b2c131835b05c246c429686170dba07d438f435b824a46fc1a0859708121b74184827d0d820bf44d443098d961b0436386cd0fb618a2157c125237e46c4269858684c704948df83412362098c06184d3003e2a6c0b14263824a0d0420486cd0a66016413585310b4e219c073826309f20aba177c99d0b790abe243881084c7016418187ea845f0bf430c414f824a46fc8d88551029e0f4c2c687b8829f102436091cb06421b3409283412362053c1778533136a21142c2818d0612165c12980af045e31e46298a4b18c631b4593842309ce16c40498feb1fda000c1318192845f0494184859708121b3417785330b0a15ac42289b5029e46c41ad837f0e0e1b4c32084e7148a318459282af0dfa16c41e0822e86ff1904627435b8c8231a2184c4090d82472c8d8835b0c82193456142efa362049420486c123960bbc2cb830906b731e43228ac4861346c409291bf05de165c184864117c50c261be864115850bbe092834100b2053c8d891bf0aa2102419080e705de0c2449c8032861304941a08059082e102436091cb0d9a46c419a8c4f04ee2c9463c84e7148a1b4c37e870718d10bbe092834100b2105c0a791b1237e154420486c1239608e419086cd01ce1904593894706fe00cc19a827718a6292c2738093094a18cc35b87ed18fe1e3c23c851b190509de09291bf0b52460c06e8205037612f4177414fa362102436091cb18e6190463840e7863e1022030c5a90a6d006e32c917f04ee006c0248964803719648bf82770036053c0ad806080370a7432c917f04ee039c2778017003604fc780401b892619648bf827701ce13bc00b8b19090e01940658621031e05842c484fb0cea005c00d864306124be449983bf0e3e12a423c427780ca039414e849309de050400b804904ee153c2d9816084ef188430f849300ca039414e84ef002e032c0c7804904ee2c6424386d90c361be40ad835b0cee0fdc18446778cee1a7a1adc35b07ba155c97c83088df30504460816d02c11b962c488be8db31c6434f4659853a196235bc63d190d1a0632086470955196e44d88a88cb3124c3fa86188c870f741fb462b8ee2210a30cc9a30c82217c3268af88c23114444145eb8b8a21622f0c6d50dae345a2efcbf10a690cee045859b0675174e2e98c2d156a0e145f945d38ba62bec1bc8cbc8ba70df41bd8acc8b7716ec2e98a3306fa29722e9c379070a28f22ddc9fb14160dec4ff459b8822211a148c29110a907662f981d90bd516663848c8a8b2f093c1a04583999e109467444cf899e29322b1c56f1a8515160f081d507ee4c0a29dc461036514e607685008a13168c27884c501be0612272c6c10d9618920c2c4c5109a12fa0b8c50b02e20612271c0171341137e276889e828b17040a241ad835a222226ec6411599136e5fd837d15a50e760b885070f8e0e7226cc24904a200ca267c4cf14bd135e067865a89ab143c1fd44cf878a28fa266cd710f2a2a3a265cbc70f5a360a05bc6c10d721b1c36680b689571eb45e342658c8229fa080c10104c9040e081818c894316148bf44978c8235821cac6dd072903862d884e701c10e5e08a812300650bb6176839683eb16a40fa400981da00220a1c6ef0285124e07289cc816303b405843358b4e0cd2008c67500211246115895488fb16144de447b8dde212223cc66f136511be28789b888c3076c8f644558db223521dfc67710d1088e1df8222886b1b7c3aa441f864a20a21fcc641107d0fbe201840d0a690fb602a91b687971afc44040eb81d6258c22e8455089e3de2075c0eb079611a42308f80879744cc2378f7481d703ac89a43ad8bae166c26f847512990e5e0af867903390e4613b8236871f1b5c3a242b18b4a10d4158436b82e2190a1b1c5a513d90d7e33c87ae86ab14144cb433f8b46230a075c0eb227d0a166ae8171152105de3ac817717ee0e0461e417786e60ddc66440f18b321c3a077c285069603c45a6885c80c3) (ReplayFast.packedGroup 6 0x231c0d745e1993232944c38c8e87f30eec1d78a3085730abc15c87de80d70c7403540c1a38603021e9c3f907a50fbe38583ee80cf13c403342478b52091a1b5c5c10dc90a4601d829086bb1b4c2f0410186ba040219ac511066901c638a807105cd0976384836a80971bbc0254139827209722a8c6f30aa1017602e872283c70ebc0f146618cc2243207fc92d01fd1d4e5ee83b5146517163a98a5f07822cda2bbc5c50afa15dc602479b882a1afc31447998142016a3cbc1250f02219a3c4c3590c4104b60968409068109ce21e8788846f09cc11b4795823e16a40da47918f2229141dd8c448f230ebc1da8a548f13129401680688f0f0b7c23b406b80d60d5a3c2c2130d5e1dc643a81e102c9184e1298612846f0ae411b41db83b60aba3b5c21302cd076e15c876a8353076c0d4815c86131ae418441f987ee07e4104476d98ae30246898b41105e3262398c16f1401174e39885d314a919863b683770cc11db65fa838116ed10fe21f8a190772295a21fc3bb07822cc2093c7a3087d008e09382530496008a3b5c2730fbd1d962a283f703ca15a2093d1910682049c21e4023887a008c19e475387761d9226dc75309b51d961dc8a1c85e70c742a0876505e6466a3b2c31d0a8246641d243db87b607aa3b1c02f09491d6631b86411a21160e2108582850b0a1464444ab8c8e05bc2554755907220323a7cd4d0b6234d23a6c43d025a0cf22e9c3c1165d12e6320863a85630ac425c420d8b120832060c6df0836047427486c701810f1e1e3864102de1bdc32385d30c3230ac1bd82f51975174e1e3864102de1bdc17e82f90ba51d2e2108cea89bb15f464c43c7878e05bc3208647185e3614181837b197d0f1e1e384dc8c9b148431243c787861bdc30c816f0da6004c32686410e962bdc54b83c71586174c3a4c3db0411137637b86190e9a1d2426e474d80261d0a3a5c16f0c822ad23a4c16f0ea51d1e0b787458c9a1d2a3a1c3f703fa082239fc213062f0fdc2f683170be51cee062830a8e731c145824737872e219a27bc4f715910f7e09e83df06cd0f761ee86d889eb13d406547338c6e330a398c3b90776285a395c63719711b863ef801484db09b437083b507822c82393c031003a096a0b7c16f0c8218dc6be4725855e1b3a387c77711fe0bf42df405380a606ea34fc66f0d121a7a36cc13d06cd192e1ef80ca825b04b4325416f82de1b62297c5a70dfa14c42978429072d1bf62d38511055e0e5c21585368df3180c3648601072e14c2370c3bb04d91b66326864115f91ace38e85e30d3d13560ff816488df11bc26a46a1936e14c226ec64d09b905be31f86a102dd135621884d48d4309d4378801302821544279830311b601d4150867f81a601540ae46438c823462094c11f02510da603a82a082df18fc18186410d4209d4378832700261b7c18d816f06d2190c1b640fb81f6063231fc6410c7d19de19183d90fba1efa32ccc490f21192e08c8032864f0c9c462464383c21484624857f008622f231fc6471b0905be129816e85af0c6c8df82d7232118861ab831d2322092c12986df0e1a16ce07e81130acd145628a856681830c84060416b8b021352060c5a5040e05ac40e81c71376011c06085ee82c304740b045138cea20221b1c97d0fd10c3e2d980a50a250ac61bd830e841b08343a682b106c511862d28207036a11840b045c586f6171230dc5a30f95177e02c82ae829f0c0406540e7824a053c07345cf824a46fa289c5a90a62144c2b845b38b5214c429b85130a2216ca094c12901a916ce21880530ae1070e36481c289a31344150458783ba250200ac0150bbd0cee00a833a81cf005407343ed802a0fb226cc01509b10e5e00a8396856300541584305802a0c1214dc0150535012e00a804a8273005409c40fd802a03f2290c0150a41159e00a879883df00540f74551802a25622a7c0152469101e00a84068a9300547344021802a008206ac01501a9130e00a8748894b00544a241cb802a072a250c0150f51112e00a8784887b00543594435802a18fa204c0150e9d0f5e00a85b282fb00540be4331802a2f9218bc01515e1082600a820885af00542b340cb802a032a019c01500650abe00a8bf084ef1b7c18d826684c717fc46441a584ea04da04dc015013501ae0898069802a0b5a033c67522e901963839154804b10a418b4023802a049c3704015802a0abc8d78549002b10240128331114e0bd403480650542005401189cb04be01ac2b580250662229c17a88cf034a221c1e086d500ce01941eb89470e12098c0ae8107024a0a944c24263804a0cc445382f5119e221c1e0830313d607a4109826280d700941988409114e0194181806b04ee14e440844098662009445583030c8e27ba1f7c6710b460aca198c64d0662192c4f5433185060cc21f0c297051a3d72123c12b048e1b3429843c5876a0e720d2c02500ce019410281a4866300940348065002a008c3f581de855f164413bc02500ce0194109816484cb06ac1f241a5823a0572064c12b0f0226d2012c95f004a0dec0d28641122900964af8265034a00942b582770192248c1eb83e1128e0f14157845f06610f5e03580690a820d5c8d88239020e26144e584250a4e1fec3a8851b0c66278c4eb863d0c4e1a244f541a584ca09dc0d289f286931b5c1eb41a58fca))))) (q (q (q (ReplayFast.packedGroup 6 0x138c497812b048e177c29841e1823a272201bc03708c611ac7c841df8b5216ac1e84097800a081408e809683bb1a2423c83630eed073e3448262836f3db42268f70800b039c00241b180ae022c202874c82c719bc344862c80e70d64084406f8f0214ca02cc5a7098d001602c806f06061ed40e9806f00b2058c8c880050a7e008614e80f4800b01bc0d88a7d00b2058c1a086df23221b2c010870b0d8205643da83450a8205540728303063e0c8436684d30c9e0bbc38e8671031a0f4414e82bf062e170c03980050ae606dc04c84630bfa191c24b41b7a1b244dc7fc849b222506c617a805882c7121c03740eb8116122c139407389f2038c004854f00e501be02c830300b2184c037834509a6464421e831f06421b2c2a0834100420c0417a82bf01360a843af828102c61e140d880eb0a7e187c2ca416382ae164c1f786af0196260c0f287550bde14fc30f871d02e5026e1e884a100f101be02c830300b20a640db806f013607f41fa81630672073c269814e839f194c0e9409b80b201bc0b2830100420fdc0f0809b07de13f42e585f0813701bc0b383390dbe0084385816507ee1dc41b2823304ee06dc2b981ce80df01640db82990602184c01086df0b2627c41f786af012e0f440898339029a077426981d301361c2c34a86bf09fa1d5429f806f0b2a112c29641dd85320c041ee836d119a1af43d980ca836f008439d80590c261fd426982730362151c35e91ab0f460f444888671065506c627c800910a5016625980588133450c67b8d23036e35c202cc059004202648c885410ebe1b0438783d28133016404c81210362083c0fe82fd019600a412d41b180b202640898121004219bc17e83f703621a6c344844904ce07740ef426781121d2429641df9442181c12d41dd92221d52067c2bf019d06c642d80ce80b3186402c875e800f001c14341af8ce6198c2458a1480b301640108357063a28241ed81af075505c61e884f90ea90406074830a80b3016430c40cf8c2e16e4045809a80b30084380854723561fd436086bd067a055c1df852d0ce60dfa01bd13708e23dea010c0590f6e016436f8037068a46442a086c1063e151c067820f068a15044fc80210e85033e36382fd060609f413c859303be071c1e984e50cfa0f1c57d8ae514162c0c5628ad715d617e40b8403780b20264181803681330cf43608547012e07f4109859302c5025e08083f6806f016402a803703fa052417e80970d0a0d9c5178208812f0fd401bc33900b21b7c17e83f7006e059413e80970e020f4a04bc36506c2025c34d8098812f1894361809681330e34408409784ce189a01bc05925ce0bf48cc80990e76044c0a680cf0d3206c419c81dd08921b7c247829700aa0fac19687551222205428480970dea0d0c1e3803705160a341c340cf8dbe016404c82fd091e0a5c0ee80550d6617bc25d80ce852f13c434e8841250e20520eec05905fa123c19c80550dbe0a5c0ee838d8a7e45fc30e88150085077602c82fd0132015424786df03ba033a14bc62704b600c48bf41dd8d3a1a6c42086270a7e205204cc14d0b260fdc04c81dd035d0a2e7ab84571eb5026602c91ab0d06151c35d87f50dee4b9c1fb82fd23320ce402a919b10ae112404c80cf85aa1d5204cc3f70d2206f41fc83eb0dbe0cb43e187c5095212c414b80990f4e2c1432286391aed02661458b0508d61eb422f80cf20b220cc04c4297885e0a5c3d38f5f24d23d6214bc297071a1ca43a084d708be3f623dbc48706820124181883482c746fc0b141b187ee05942c981b103ba036c159442fa10642042298f44868f10bc1a5834720ad10be21790ea8967121c259416391be058a2e8c5d11b2d0b5616a843280b3016432d805923564ab46ca47afa37e0c6c4b8814d06d90e1e1c3883d0f6e3cf44078f468f5b3f747f486551fdd01661e380590e471c8c6cc469584ce18a2259d1d9068109f60b2854510e901661f584b30f6a151c3609191067a01543fa91ab04fa1a2c380873b02ae22c497387c700b21e8c1b78911006a1ebc3d684571f0e1a5458447af851a1ef23d1c4490ea90166196805906de00de3d78297006e1e8a02cc29700b21ee23e3c0e307d206bc43047b5890e1ed2080c33d020205723deca371eb112ce39d84b28f4f1ef422887a68f7b3d8c7be86551eed1e9e7bf8f870caa3d923d1c38d0e521d0442a84d70f4d01663a087290719015e02b8059068112ce25991ab05060fac196861306020e3439487410fea1c042a382f509a61afc35d86c10d7a029c139833d02b21e8c07184490a9e10523d1c7b90f4614fc40647a389821e8c2d688d28f73135c238846b1fd51ed61788159068112ce8d5836f07a20a0c1f5832d0c260c0417a838d014e1ca43a084b28f5b3e547c486551ed112ce8d582830e02151c35d86c1067a056425987ad09ae1ebe238845f1fe51eb62e187ab02623e1422b8f928f5718d43d4c63d1af91e9e7ea84591fa11e8e33d8827098112262448481089a120a098c1311ae51e8636584148f3f315c1548b408ea70aa45a143c5950231e461683c51a951cee275859105e2121c3c247238c7a361a259c4b30962234a098c1311ab90fe60f283e8877f0fdc39d83e885ff138429084c281530bfc05483be84070fe43a9409d8406027238ac5a1024a1e0429846e58756) (ReplayFast.packedGroup 6 0x1c2c1cf4135a25a3dcc22c912282631b5431e86ff051e1d44305410992ba18cc2ad41058eee17fc23c8689100d0406337827b0ab903d627d809681d3031418640e783122642001c3e30006133c04b40db9ee6114c89140d7878a345a05fc31d074a0e9c25e80bf02c901ce6af8cf900e62a4a005c00b026102d66918c3d151e356c1ce8c86816720b41348d26810b122c03c40818c0a1652039c70701ad012668a872d1a91002e00580490c5e1d3a024cd550b6234e2005cd6b0c5e3592002cd751abe16c46a14001800200142438344800b00143db8000800b000400282f5096500160008487000a46bc039919100020d04024843d000a124c23d81d28003002c8e1800080170004002820d00160bf40058001000a0814073811d03c20574220855502e1003636086cd0b8e15a2005c0010836002c00683030e4e01cc0008339087a014410480b303f10036000841b0016003429c8339016a21dc365875504c60204002405f8e96345200bcd0b0842338a006c339063a0c84000800504a608140ae813f0a761e1c2d5875a801713a4000c00500160f3c000800d052a08ba006c001001a1b1c8c8800b000a0f3c00b805f0c31000600686c72322001400583cf0002093c1174001801a1b1c8c8800101ce003438591930d8e464419e8055000a002c1e7808506060b5413340858e16464c36186bb0d1a188c0e9400d8016084c006800b000a16244ad400d8016084c04280050016003417e807307ee0c0c2c4816702ca0ce402a813f09ee036a042c0050016003417e83f70606464412385450b82162449b400d800a002c006808504aa186c36f82d905c20ff408083f701ea0d5c0748589032903d619c80f482030acc36f85e70bca065207ac00b07ee00142c48165027e0d4c42b40858016001404285890ed50216006800b000a0ce402a80f5010a0fd418580c501da036e42d81cd0b12036c42b40f580e602141fa800b060200142c48ac902c903a64c183e8801b002c0068005079e1862061c58102d6100c23740858d5e002a006c00b000a00341fa858902ca04fc123407b88762d7a006c00b0602134c1fb82010195002e00291af001a002c002807b05fa005e18186c723220cf402a801680f71864006800b0d8e464402fc6c30e160a6440a91930afe074a006c00b0d8e4644002800d0606041435d870b0d8a00048c980f4801b00148d7861900160414363833d232201543858273000210148c985390911000624288770001002e00291af00be0bf4006834500be09340058679052a0014379831b02f61b7c0738a7100ae01ec3b34057810a015c3ae407b86361b7c32b813880bf0014006817b068a005c0068005068a0a6409b40578116030c02f84c0802f0ab409b400d802e0c0c1e9801705fa01cc18182090a8a05b400b830305fa01cc00680050412151400586df009e015c02a833904b607f40db816480af001422186ef05fa01cc18186df0a82464436686cb00ae1f6c4ce8777046200243eb4017801a039c00580050a72005c03d8341067a21dc97386cb0642015c260840b07aa1024040c4a301d2064a03dc00b01ce003429c801700f6020200bc017010a022c3f384c0810318641ea82f5009e0d8412987e70982038c3ce407b801a039c00580050dbe1bbc221853902120a5c973805506720404126807b14e20202080c33900aa1b7c0e685210ace155c2ac810102c9042600680050dde039c36f8109232208cc125825306ca064a084c005001a110c309843c81eb0bf413b8208801b039c084800d01ea046618183d28213039c00680f503a5003636f80170056030c1ac810913f20034219875481eb001437780f506060c2419e919100aa21dc0d2822b0c5103d600286ef01ea046409a833d00aa069411582250c5104d618480f5800a039c09a824b04a6069419e887701e9069636f83390b6504d600287890dde0d048c886cd0d960c8418f8121051645ac17a82bf0eaa21f404d868c82330c248c8400b800a0a341a28287034a1d9c002813509f20a341a291bf02f60a1c08c831b0dbe04dc005854d0329046618d86f30dbe010c287811907da111c271800b119a15540c941a58636001437986df0086111c0d28004851b0a348d78004851b04d427c8005051a134c1808307050e039c1b0824b04a60d8c0ca83658dbe155c20784a486c7001419c8195019615540fe815c85170a2c2b44361a3220c5e150831f05010c1e14684d3000a0a1c22183070496094c252430789a60d0414bd191024210f2074c0050aaa057407481fd0616032c1e6868c851b04d430c428b829a157a131c727088d04d600291af000a0c0c17e82630de604d41fa86f3068a1ebc4ad426385fa01cc183830301961514131816d86821d0c1ab816c84c70a1c17e807301ce098c18180050dbe16b413783d10326154c2a6812102261f6c32683d2850f039c131827d87a21d5202bc05704d509de2a2876507ae15a2131c6df04c6039c2d642678906114424042638f8613e206dc5f30be2170406d41b78456155a0cac811126a064e01b847308ce11b47bc4097812e06dc22984652241025e88c8f6b08b2445203dc70b0bfe098a001c07b0b92114c0c98003012e065480542638a2e14540194097a036114c80e4005800a1e2c04b4005823a0012123c3450a820fa2107c1df07a2)) (q (ReplayFast.packedGroup 6 0xf8c0d780cb082a13f40de81ff06d6194415081590aee011688d8fe52192027c859804501a1005e00182f900062384363801700021f2c3098679072609cc127892b07c6002c02483c7015e0c7c12780a90286074a057c5930ae6170c002912e815319e416382e7095e28e2024c0010006093c49585970c26005c4708679072609cc17b86cb01d6021428080490fce074c20b810700161b0436683e3019600840548135029a164c2b485af015e035c05a863d149102d631e80b4815f20b4320879104d219aa054c56b030215ca024c2db0981005e001824f1256238418f859700020f8c3098017078e02a43b083d109f213fc88c80992286055c26690ae802f000c127892b11c219cc36385ad0565002e0a887608007000c21c800b000600041f186df0092071c27880170cea003c1e381790ec229f423f404980920004057805f1b0d02be00080030f2e0f440248613015e0f8c08486410c6606b47f08cf116c6024c54340498002000c3cb835d0016041406283d1009103161e3876101e9012600083c70ec2184c001879707c606b4009827300620b1402490fc8167213c415819280930f1c373400b8006002c21c81d2802f1e5c30980eb043e0124139824b0c0a044a005c003002e000400580b3078e000c3cb835d0ec203d43cb835d106209b4427878f078e1d8406282391b2e1df431e8d24818b0d748c883130cb61adc1e4807a8167184c07585ff0092092c089400b800610e400540178b22150a005c00b000218ec6c3400b80161c0400b81d280df146c32d40178006002c38a854307a201bc11c80010c2602bc13683e3105a005c059812d067a040c063857d084a3f8481590910c7a0312096c239105a04c435486d5109e1fe408381f3025901be000800b0a86000c38a86d504da0d04083882d109e1fe403780c70afa109429285071abd031e0638c0e825b19044e740c780021c4469340b38ec215f4457406f87a209b41f1806f0ec206b488d400b8002000c2c8858d0ad609b40058239002e19042cc40178c8204c40d686a90e5e273a005c001000616442c6856b04da0d04083806f035a02ca001c00104da0f8c0018017001620c43808547235e15ac36086e9067a464408382390f62031c2ad812d109e1c4c3fc877f0eda0e3c3968892818f09b441886d5109e1e3c063412d8dae3ae43cf8d128243056418b40c78c6606243ab8d1c80af0a04150400b802e000c00580490496094c02b80eb0a8e1af408040498e160d048c881210d9a1b04365812c8017002c38080168017005c005875f0496094c47784a48017005c2c581a500060f4400086df0362002c8d5844909f20f8c0cc400b80020f8c0d2801d015e031c00b86df000606c42c5856b04da0d04083800b00921b5c68c4049909e1fe42f080491506137c6b2400b8b8600041f183d12356002c86585c30c12002c88e41a5834a005a0d8c5ad0381069600091ab0211064e68f8cf312a634ea07acc79185a35fc18c81a4802f03d411c8001000609b40c980170b320d746cb884f1b0e1e3c3be8d26802f064c00b80f504a6092c0d880eb020218144fb84a48363064c00087610006005c07a825304960f8c0d88605002612920d8c3d1020a1c2c12586df02020f542d687c30333121c04b41938002005c1e3810500bd031e3848df3149a31540498b2880bf190431b872b06f6309a00bc723000203d400183e3078e054402b80c709f20f44158911b225a190402f84ed002d015e385825304961b7c075867102261b2c35e8605067a08cc02b84a482270afc03c40c78006164c00083c702a20f4427c80c70bfe074a063c001078e1c2c1f186df018e0cf42ab8159012d031e07a888f00020f1c1f1833902061904063815b02fe2a0a063c2530496000404b8555232e05740638273057e0204221868e81eb03d48c8831f0d961b0418986c70d9a0d040908113020e0004001826d03260d740cc87610b3206c40b58d97034a0a9c15241b180021d84090811307c6040409691970942361c0d69115223611742b982fb1ed506b6211842519a5066600083e3078e0404096919709420544158912308a2446a0c9c341020e000c391800104da0ac403740f58ad6464418f86cb0d820c4c36386cd068204840838001000609b42c9819306ba06643b0859901ea04b46cb816b054a069663c83c916bd05ae0b58b4281eb464418f800107c60d0436686c10d960564001859303261b1c0cc876107a21e4c080810507aa0a2c8b480f483330564090811300020f8c1e38101020a04b41ea84a1051645a40a880f48327000c1a081070e4600042b5826d00dd0546320855a80df20b4037412d8dbe03ac33882ee80df1b4c42787f90c82191c024400380020f8c092892b067a092c12986cd0d820c8400191cb0ec205440968335111e040c03780050b8642648178fe703322a4a037c58500de09ac2b2855f027e171a0a8c0c7035903160cc8a8e8007049419e83210d9624ac129824b00020f8c1e38103032616142e1863f020a040420080eb036214fc4478003018a156c318895c818b0c1406281e702b603d2001c15102a6051c3e2800283270cf436586c10d8e1b3436f853100de1c740d882ee80e701cc5b641898d4a1aa42fb838f1a3905ee1e083b914b905c622b8451223105b609c82f282d7347c1e48c5a8273) (q (ReplayFast.packedGroup 6 0x199c6b9400b800601ac00782f90006003c006800b00520f1c00f8403002e00be0158d86803f00c41628001078e0f8c064800d0ec2361c00f8143005718cc6c8401f8ae6164c88d801f220500a617c8028803f109400f4029803a00bc018866f019d003e001800f001a074a00fcd1f0ea6316a007c00b001e214c1e391ab0e45005e43e841a801f005c007840300060324000801f07c600a43d58d84805313e431e863319de0a3c6b384e72231007e0008108802f003c20784030006032400b800b00020f8c22184f900560f1c8d585730b261d8404c912c801f000c014800107c6007c00780370dbe020201bc01f000600dc20d408183be0f440958597093d00de36687a0803f002c209801e8053002c30280290057157433981d1010100a60058605003f007c3bc840509f200041f1810902e244542319120803f10142088003019213e413e80490b26056420d8a1f0d8200da005c00107c6000c0058017001e007c2d585f50046100c06480850a2600041e383e30d16110c8d58761015d007e001800b002e00041f1802b004600a4044801f0a1a17d438e8393010e0f1c34891ab13ca26ac4bb88d112921a4c49240878bea022438e8a3908f2111a015c0030016005c0188403081e032401580870116151c3748690811700041e3876107c602bc2218690810f287c080402b801600ac8d591af089100ae001800b0806032400083e300560f1c3458761088602ba015c003023a007450f86df0016005c207840d00020f8c007841b0d820bbc38e80dd08060324347802b0886164c25e81cb02c1005e045840b0045002e00083e30006002c00b800f0a26021a04bc6ff04d21cbc3a8851c810b19c42d5851f021e008c30281d10109021e001800b0b561b7c09c868c802f002c0018017010e1e0c35d8546810f000c04580230016005c17c800109160f1c20280c9005e16ac1f1876108360474189835d0ae205ac0628087084a05c488a40178006022c011848b0d19002e00080030016005c1f1841b0d961b3400786df012e077c1374097882a01ae0098022802f000c00b84f9041e012200bc00309d2047450f801707a2138c0ef918312a212f40358073808e22e2035c1cb02b9005e064801680bf18043cd400b8006002c006c11d01e5002e001811d0116008c202800b009213ec3e0807702cd002e001808b0046101406485930002000c20d86c1023a287c0458023080a104400e83e3001600dc04b83990f8a1f0429d800c806f011c0ad815303660a242b4401789f2121c13e400380060d64035803711ae000405480010006235c02f803706b201ac00b8403063a0d5c017807301621302039d1e701cd011603b821102c9005e0008003002e00dc2d188d70dbe05b200bc00306b201ac2a088d70002011405a8073090e005a05ac02f063a039a054c85305e501ce001835702b215ac022805f006e041c2a0823906b201ac8d888d7063a00043f982f30ce2214c30285bd054601cc35f8415082e164c374832b0d361a5c29387fb06e2171405487fd0c9102a6168865c80e7000c8d885470b250116000800306b201ac017831d008a039c3f98560808b017c001835900d6000430988d7008a1af444284170dd61b7c1ab803101fa00bc18e870d0ace15ac00080032362235c039873106f61cca039cd270b8a17ec6af405f806e000c46b8613000203ac179404586b20d5c01880fd063a1c3436f86cf0c0a0bca01bc00311ae184c1ac806b005e0c7438680010dbe02fc2058043006e1c04074805f008a1bd202fd1b106ae041c2a0823906b21bbc179829b05461c041ae805f00e615f4054837b09ba18cc64d405f8e020f44063805f09fe02d477c826881d3000c8d880370a82184c243898d032900de01b80bf00060c7438686df06b201ac021840b11ae000407a8045005e03a407340f58b12164437a40bf8006150424380be81af0eec50d40c78ba618cc21f40bf80060d6446b80bf006e035c38686df018e0b941828165027e005a063c00306b201ac017831d0002031c07340d7806e02fc001835723621c3436f815904fa178c3e140c78fe622fa05fc00323620f441ab835900d600bc18e8001018e02fc02440c782b21d5405fc98301cd00de00191b111ae000436f803703620bca05ac6431a4d02a660486331815011623c82f2806f000c1ac806b06ae46c418e870d0dbe00dc02280a900861bac22440a989f209f40ac84f907a201263d28611226e115c89a404583a600de00191b106ae0d64035831d0e1a1b7c01b86e90a860f4427c804302b21d5201bc00306b218842a091b107a213e42c98573090e00da00bc0bf03ae1dc2001c003049e005c1788003049e165c47080172356048200bc003002e2384363861b00060be4001824f125600041f183d1001601141e384ff03a6238418f824f0c260cb430690c505920a0c50782c71fc243f4020821d04861e3439091a30e7a209426b90e509263daa022c0010006093c4958597002e23843098673072609cc0e980fb009219cc00583d10d961b341f182f7008a05cc205802109fa025a022ca0f05ee19cc50a80fb00160f442e682c907c606bc065841509fa06f40ff836b0ca20a840ac88bf008a16bc2f580d7035a02d41f890ae809319cc36586cd009205cc205887c8093283c17b8673142a002c1e885cd0592) (ReplayFast.packedGroup 6 0xd0c150807500ee148445e83a3019606345b68bdb027a090409a90452182204c83d4043802a05bc02481d3022a048c00180610a42010c12f80311179010e00186dd00861c3419182ff0a2214ac38f80ff0cf5012627c801502de000c029812d03a6000c10a86d50102470440080690dba1bc413a80650e1a0c8c46d8353013a08a48cd825f0bfe0074367917f0a52012204ec1c30a69019603486d5030a14cc031c56b001b02040068a931aea137c666405383a605bc00a86dd00061bc413a832700a61c5c03080430646070c150807505fd01862c281ee80a71bc413a832700061b7406c80430e1a063c38f867b035617fc32f86248087085436a80812382200400285c309f22db45ed824121b6450c5478d711a7e321c3328d5a802b010c17a8043002a047c2d486dd088207dc05281b90cf21c7c09c806318924aea00ac04300c2092412882af0742014c08f85a904a2092400a8431055e260436e8275074605440b087d90ae10186451804302de014c0409183000a170c04e811f0b521b7400186f104ea04341938151095a04fc38f82dd05c615c408281bb06460e9420b81e907862f6c22a8cb5194e324466280e11959014e17c81d28087047c0298335008603d405084350606228c06a813b01f2074a029c0430b52047c10281b501ea011c087830311460c0433687c911421b440e9404382de010c0808065120a000c4ba9183000a0204030805280cb24148c181290181018611c811f066a24148c186d50dfe1cd48e08751102e20043dd806508ea01e43e48061038615ac0e98675075901e611c8003082e12444aa88bd044e01e405f4101823e010c19a890502de000c4ba91830306046c21a85c3000a02040af80c102d21b241578101030105a608f83352306062c122856b0daa1b8c5ed824108ae43420afd1830251014e48291830c6604a46a94043920a05bc0018975023e1b545b680530472020437f91c10ea21eec400816f120a460c002811f0b52010c0b4859d1abd014e482816f00a61b243628503023e460c2d486dd00061b544ba8005010205e40af817304de19bc2ae861708ea0a8c0328135177505e60298181055e01d415082750055014e08f91830b52000c12289b5074225d4002808100a618cc0bc40538ad61b548dc81e90376014c23b417982f235a208dc16f02362db20c2c6cd226222cc4844183823e01d42158798830309c426488b30795046e2c783a10a5e1b24366827102a213241f281018202060a07cc275119903ae10985ed25be03ac0a0895b120e086a075c2130b960f7409e80f881ab047c19a8205023616a40da80d504e20f748e8844501d6057a09bc13700060ada095c325025505ee2d386dd0b1a13c401281d90cb2071a06dc4790a7e036a094c11f066a1bc413a81c3117a0c9c301812882f316a408f8275054201cc00f4173861a45b44e341218e160482031c6c70d72018a0a1c6ad02860a820b8c5a70839028e03a80a282db1c2c2cd8478828b09d42c4814109e621b4898814507c905ae10c80ca821b09d40a88161113a1b74378832700ea043419181db05fd04360a8811f061e054c0ad88cd021a1e520b0c6c7189224220a8c5a9023e04f42c38366813b16a408f809c816f04f405b836c827f0f3406540d387be04f41b380d302c904262c680250b4e09d437883270dba1be426c813f02a21c3419181090dfa1b3a0a8c3e501a604f413a88cd02ca050e03a8434827f09d448484c9064a1cda051c0a3024610ac02d41398d76095a08dc11b059504d636a8241229504c63858394825b24bc4aa412b84e21ab206ec16f01b9030e061847c824317fc26140dd897205bc06e41138a16044a06ec0010d02037418187448053092401441098c06042208bc0030ecd03ce30180f2804b144401240c981922142089c3b504b9043e0d381a882130ca411b41058a6a016c37041038eea2192029c11b00a50406138831481ff10d401982bd118e06aa006c285001903e614e816481eb16a448540f3864a0e42039c15900e503ae1ec82bd01fe0d9a074c4450f7e1a1c1a9836681cf07c426b40dd8002000c26d40db8cde073a06bccd301262d0a067c1dd0c31032600186df11f901a62c2832e80bf000c5044043842e0372017ca05076a2b02001c6df005e03243868359063a000c3788275119a46fc1a280f90496101c034833b0086017a064c02f0002000c18d8275119a22cc32940af815e29741da8c4a81170aec37240899a02341c3328d0c810f13ac0e9402f800600bc8dd8089000600bc045831b0dda053495c402f810e00ba063c6d5103d031669b8d1b0ada35a2060c6331ad102fe305851b0bee362205ac7090e0a320a057c3bb075e292a054c6f104ea23fa04cc7750b960cc436c408ba37e000a044c3450005021e0b78002810b033425f40818e0e357a035c17b166a05ec06b40378b420fec35087ee8053180c11b4023874a231c1f3401f8a620b0c35f87e2802f13d40c2400f89fe1d6431b85828017003c00580da801f44547b5845d2235002e234844f1ed9000e001800b0182003c18e841b0005003e007800b000604742c88460801f074c005800f0006169408e84e9040e06d425e829f02b9003e00186df001e1c341ac831d0a820d5c0118253022e1452007c00b000604742c484608017000c4cf800a801b)))) (q (q (ReplayFast.packedGroup 6 0xe8c8de8350804b00840198345237e041c00b87f500560c6c0b7804323860b5c092816d1236009401bc0350dc900960df86d5015e470442788010ff200942b985228067008409b80058042470c00b802b0dbe001402186f1006608e40e68727008a00dc386835722fa0fb201bc7f502de01ac36a8599006e2db4389862b191501162e78020808700143fa83d2806f1bc43fa816f01b6365a019c345004100ae0008020804b29ac0448c5a80431fd4002816f0042191455240218fea001411a8025040a22dc01040258fea001411a8021000a0f6401540218fea001430c82fd000a1fd430c802502de00143fa85990c8a2a640108ac4805703a43788676804b0f4c37887770b7e23fa010cb0305520ef409a401f8ada2b8200ac6d50041004e10083f6801b05bc04840058026000c0b7801509d6001400682f5042622dc021400d82de000c00a84eb006e00160028303002a00140068086800b001417c802a800b007c191801509d60014001816f004a05042c482b5008a192a015c02b010e0052012cd27084a00945ed402b805600540a284eb000a05bc6938033084a009636a8563004a2db2019c4eb00062f6a00fc01f00570be400a816f09d6167a00fc16f000a005400f803309d600aa019c4eb028a00cc6938d430b3214142b7820b19f100ce13a8305027a07fc1b381e5067d007e00a84eb03a605bc0028015028a18f42758d2700061b540198d3f0a3215bc0104015803e005402491bb0dda014c19183d912d622da029c2f50006049a024c35b000605bc36891ab00860bf400186b70762200a021c043162a0ecc5c44043877a0ec45934015802a0c0c00f4015808646bc0e9863d02de001400f8043235e0bac0a0827507ba05ac2b58d2700062f5c01980148087010c3fa81d28087001400f816f00061b5436891ab0ae6349c2cc884f0ff2232c2128bb1002b166400a401f82de000c00f80170fea0be44ba40258482008200fc63302de007c3fa8d91028209d42a8847b11b613cc03a867f0285007e0128425003d009600b82f9000a005c00f87f5000605bc02180a9000618cc01240438ae6246c00a8bda803f00143fa801e806f2f6c1db8ccc8067109469140298a7e290c26340178fea005a012c6d505560314010c0970d4a1a9c2bd860a803f05bc69340178c7a05bc6cc40158daa09a41998096800b00142d0858d01d6001400a817b002a0be40028015002e163414e8305027a135200bc0c30b1a000c00b801f00420fec09682a0804316342d083cb027a05244f0401f818616342d08155029617b41b381e50b95005e001858d0b42219c29b8511025a0da42184015800a005400b84eb0212074a00bc005002a021c2d0858d0df209d400b81230052061401b857e802f16842c68275003d00560028087028a1634081830c800b00141818005120a074c006c27507ba053a002c01705f2027400b82f900d205bc00a800d022a001400b81230a4200a42cc80030392014c36a91c1100200cc0318024800b005c17c8069002a05bc00b800d0246045429080290006072402986d5009202d437f875100420012014c6f10dba1c3419180290e490016034816f0daa13e42e180050086108c110882280931b5402483230115012603480030392014c339827501024704940884f233e026438581150246041c36e80fb030a2f6c17f8313066e08e450a82a3054213440aa814b03ce0f0c1cd8c8a808733646728a6718a6337c2d88112801b005c17c8017001a0cd401981d30b1e26c44a5852f0856092413882b9030100ce2d386dd0de209d419384d906be028c0c285210066048426180f3016e0582006c09d002e0054001816f0daa1bc413a806100d20c9c0e485c30102001437f8751001a008402180590a6607d429a404384ea1b74128807500b612b4171871f03ea059c069817c804301a400a8275002e1b7420b892f00de08e41508075026610c4157807108060084270400d82de01a400a800303921bc413a832700c2005c36a870b0bfe010c024800d00b314440c284d90571003604091c110021b7429986cf0ad60c8c00640498ce60074128807500b6123416d85bc808709d403085ff008610c4201857e808717fc00e88bc802f010c00a8003042a05bc36a804902e201943fa86750b86020405281070246028437f8751017602e402c842900f219d4091801700b3169c0428058802f19d42d38429072e09c415083df00ee005a05dc081042a1b54427919f084e2f6c1888c8a814b05bc3fa8043002a01240b88003014235d410a86d501021c0c3b486ff0ea200146cb84270a36105c4d8856b08c6175a050c0650262010a032c16f002a0194021409d920a074a032c90503a6012636e800300c201a4040809d038601940248335108a124445e409d8de209d419380690006085436e809d020e048c050870d0646070c17f40a18daa0204427919f16da2f6c12083110d6d02763788275064e018419a809d0856148445e409d8b4e0272034c58f0a85014e095847d08860e5a021c905002a05bc02180530056019608a81230dba000c378827500c214840e188ff117a246c018825f0091014e021816f002a00ac00186dd0de209d40308327038623fc48d8049025a027438b841f01920b0400e88bd104202ec09e8264809300142e18003042a1bc413a83270506) (q (ReplayFast.packedGroup 6 0x1ad4358871922fe14fc22480310c4a1a6c05880090d5e28e422582be8027003c00682c9002a1c6c38c8013008a005c14e8047009a3ab435a86b10db61b7c78286290c2a01640e94017808a003400982c9002e373c22f8f04808b003400780130592011400b8918808b005438d8719008e0114026c53f0097247425f4045853a00d635a86b10db61b7c31481d3060600d2009c0150e361b7438c8e0308c637dc1e88029098a37ec2028459086601346d2400f801a0b24009800e806f005438d86dd0e3200dc701845908ca37ec6fb802907a100de36d86df01061b6c36f8459002e01c4745401781be005438d87190a7e247425f884b0155003e36d86df0c32003c03483c7006637ac7488b1905a5004e16480150d6a1ac436d86df0026005c30c80690d360f1c47d86250066290c49f8080802f1b6c1e940138db60f4c076830b0d36005435a86b111f6189429f822d0a79003616486db011a005c006801301da0114185869b11f60f4a009c2c9002e0034007c0150d6a1ac436d861907a61a7c16087cd0525003600b808d0592005438d86dd0e3200dc007800d00520f44009804900ba36fa024c46b08c6373a009c6dd0e36005438c808d0592005c01b800f001a00a41e8853f0db601bc164871b0db61b7436f8ef31dde11b424c8ef700e6056406e8a6700923862006c71b0dba1c64782846308e23bac0068dc2801f005435a86b10db61b7402280131dd611ac2338dc31e120a742c9862903a6019c0074045810a005438d8719005245fc29f879d089200c44c18479058100de22f808d0e361b7438c845108ae00dc7798dcf001b0f4404787ff009a003201bc45b08a210dc04680150e361ad435886db0dba1b7c0098dbf1d0e3bdc14e859302b217a43148e9d1c3206ec7388615033628a2009c0ed010a1ad436e871907a21ffc25382bf058215742a480b10012112c0094017811a005438d86b50d621b6c36e8719006e0f440478029008a117c3ff8075002e0a740268629009612840e983c7098a364434d860e80eb36e41668db2806f023400a871b0e3200dc03a802908a2011203ac6db0dba01be06e84fe808b3a2c1668ec0806f3a1c1668ebc802b01fc02783030db61b7c00a86410c8e00da00ac6db0dba01d4693807f009e0bd436d8303010a01dc36f842500f6208c31e8579008a14641de8014809f1b6c03086df0e8e2bec552804f000a01bc35a84250c32033c499873916062a6401985f9077a031a042c00500fe1ae43fb8a2b02e9020e3a380331d2102066d9846b1d0d01fe36d86df00a501f636d86df0ba901e6076830c80ef1c6c2c4873e80df1b6c03781d280eb1b6c6c3406f8db6046403740718e8e00ca037c6db0dbe00d202ec4711de5015602a805c80d717fc0b140698eee0f4a031cb0b00c3018c000806080470f8c216802280c301841bc8645197d018e030806306fa01a48d58bda80d3018c31c8bd0804f150401381ea80cb10648e5406386ea01860028645185d017e120801480b7016c5768005183e017c1ba8bbc80bf016c576800100bd016e6a6805b0c7a357202dc05b060632ba02fc379195d016e02d800315da0de40028c1e80b72ef4002899280b30c0c0124055800a016c02c805507020e1446c80031121016e02a837b00b30164000800500aa190448b837711d9016602a800500b2240446e837d0006225a02cc055000a0ddc480405580b2016c47c8003115a01541bc896080b7016402a837312c10166002892880ab015421c89f480ab27044fa8001135e1c042c780ad235e15ac36d807f010601f402c880b0ede1dfc02f819f00b601844bd8575044601540ce887280c31c042c7898b0a1646bc380858f00b2202c3bf819f00b61dbc40287f900fe01f411186db01ee261c43d82ed12d9017e02c88050ff2239c471850b01ee23b202dc059100a1fe4498850701ee24ea02cc07f0106061c559897a80ab46bc2108966806b009431988b4805b30d41ba8b00804f14b402f80348033051c016802700321d8a029c00501e101160228bd6809f00141c1404b811e026a024c0d70126042a010c0212242117c7b840458c822f1a021c00502ed001e08e80450086012402986fb21d6001c7b9815502960d1c82b89fb01f6425c04f8819140e440a003c04900a61bec08380450086001c0f48149017a0d1c82b90971556080c4fd866907e646243e887410ef6135c0d1400780da0114021804900a61bec875832d2166001c02586f70b760594088809e8097014c02486fb008a0cb402190eb2166001c7f284d70e821ca402583470711012e37d80451fca044404f804b012a0e2c164930315d1001e973804f21920b24003829080a7476402183e0809701142dd8761013d012602281eb0a820d5c02a89c50069011621683e303f61504011c7f10045010e02189c30341010e2a1827e80470c740114037800a132a019c23d006608ec11f8b1480672bec11d8b5e805700141f14025800a1982010c47108ae3db200bc0e5124100163fa800502de361a006c4a1098900160068021004a00141a2804b022d001601091c3004a0c6c3fa816f008600148df82d7024a0d140408001002e05b40158037047202bc36a84ff018e02cc2fc85d080574b9c27886750751009601086df005600cc8df834504aa093401280fd05ae05041a781170886) (ReplayFast.packedGroup 5 0x1437d847e804734e43198c12800f000c003401d8006008a007c00f00a5006e386802a802f03746c3400f81ba003a00ac0dd1615004e06e8d9880232f2c0018afc801f000c031400980121f62006c0610df5002638d87190dbe0054042800f0022013c004800d22fe290c0098dbf00921e7434d898300520a8416f82608027013c0068013002e0bd4008869b0db61b7c021863d1169004e0278487001a005452184490a7e10dc004800f0e361b6c36e87190dbe12fc00d89df1d22182427f80130955006e00a800d01ca121c5218009010a1c6c36d86dd08da118c77b8e9d1d0e164c0ac815b02a617bc70c8e39066203bc76a400d801200d40274009809e0044007800d010a005436e86df12ae0a7414c8dc3008e36cc22b845b07a2023c6e78dd3092a12d42a480090bd236940de85cd1b5e0104068803f032204bc6d44013800a003400a86b112660c0c03583c700f9004636d801307a6004c36e801b0d060a740088047000a1ffc02b401b802600542248013001a1b6c0e9860f126636443208b5a8027003c00a86b50d621b6c38c86df0c4a23ec29f855d0022004c30c83c7126609640198db280270394277801d0035004638c86b5002a14fc2ae800f0e361b6c36e829d053237646d983c7002200a41e884ff1b7d00461e3800f002a14fc6e486db123a1f3c6df8db90c1219546bf400f801e1b7c00882f50db6014a007c00f002a1c6429f871b002600a448e84bf22fe023400886df04c200ea009c6dd07a201b4009898d08e2012477940138dba11cc0088015001e14fc00686db0dbe24cc181844908f2004c1e3897516862d2448d83548023003c00a86b50d620094076917f089200c400884fd0d36189400282788023003c00a86db0a7e1b745218473007a164c0088618804b0054007853f0e361c64012804b00510096012800d0db61864499894e804b1b6c01289330c31009636e86db092a0f4436f8259006e0234038849c8027003436d89431679003e030800f0dba0f4424a800d08e2117c78284b501ce37ea007c06d008d003600a86b50d621b7436f82c9001a098412c8487059e0a64481818b008d00361648015001a003c0098025008a45fc521801d007636946d98dbf002a1b6c36e86df0c12119c6e985930ee612ac6c3403b802a01148bf801d14860a0c01d846b0dba005436d8473007a164c2f485dd01da37dc7388efd014e1dcc0e2819100f20fac1ff403d88d63bda01dc03d00763a1a022c025008a1aac023c047106e370a023c45108be36fa022cdfb08be3692012c6b50d621b6c14e80170c52074c36d86df06061a6c3078024802f0a740768085002a))) (q (ReplayFast.packedGroup 4 0x1e00380011795001e0038303000201845534007801e0004319863d23562f32001d1af001d0006002800f235e007400b8007097a0004030800d004a000c00a801b0032004c0ea8449001605341a0802101c61f1433a8809003e014425b80090199008600b8015001a1124010401f801a000c0bf8a0c8033003c03280070032023c0a34019801e005c1b780030002005400d8065001a00641e886750042003c03283d109620aca00cc01706de0054006802501c6008200bd1ab001d004e00c8007804e003400b8e35000e004c00381e90051001e007802b000600340008065002e411c00383571ffe40fc0308ad315762b1c5738ae1069a15b4282905702b63cfc01c801f0bb2152a00fc3af0b6e16d41f981e30faa0ba43b485db00a9001e007802b002e003481f800300c201940008157000e007c573402b80c2000c0128af2805315ac00a81648027003c0f48025000601840328001002600540ae8107023a00a45718d0f005e0d22014c00315a607b450640178006018455d8025001a01841a5805b0b86005c87640278006270a00ec0010039009621c800e803b004c1f1401780062b9c00185b115e5005600184b2801b004c000800500060032009c31d23220004002801d004d003e00b863d00c200540098303001d006e38680610036) (q (ReplayFast.packedGroup 2 0x45bf800f2356000c00286351869000e0078005001246ac0018022801300140048c3f05f215bc00383b7000a30bc58f842500bd001e00791ab000e32fc31980071985002e0038001000a065a003c0070c6a005c3d44007800e005c3514007860600241a18061002e001c016863315f9002603080051575) (ReplayFast.packedGroup 1 0x1e0004487800a8003003c003800306e6018400091ab17a218cc0084003800a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39093 : (runProg 6 (evenMask 217) (s39093,get4 s39093 0) p39093).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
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
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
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
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 36] [60] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 30] [60] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 36] [57] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 46] [60] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6199 := (m.poolC false [10, 30] [60] 0 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6425 := (m.poolC false [18, 36] [57] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6427 := (m.poolC false [18, 36] [60] 0 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6579 := (m.poolC false [30, 36] [60] 0 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6615 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  intro h28 h36 h46 h52 h54 h63 h64 h76 h87 h88 h94 h100 h103 h109 h114 h127 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u24 := (R u88 Z1182 88)
  have u92 := (R u28 Z1394 28)
  have u116 := (R u52 Z2666 52)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s39093 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3733,Z7047,(R u1 Z3 1)⟩,⟨Z794,Z4910,Z794,Z794⟩,⟨Z1680,Z5462,Z1680,Z1680⟩,⟨(R u121 Z2547 121),Z6080,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4104,Z7324,(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z969 u87 87),(R Z5045 u114 114),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z1888,(R (R Z5580 u63 63) u127 127),Z1888,Z1888⟩,⟨Z2828,Z6352,Z2828,Z2828⟩⟩,⟨⟨(R u65 Z427 65),Z4319,Z7654,(R u65 Z427 65)⟩,⟨(R u88 Z1225 88),(R (R Z5186 u63 63) u127 127),(R u88 Z1225 88),(R u88 Z1225 88)⟩,⟨(R (R Z2081 u100 100) u103 103),Z5759,(R (R Z2081 u100 100) u103 103),(R (R Z2081 u100 100) u103 103)⟩,⟨(R (R (R Z3123 u92 92) u116 116) u128 128),Z6628,(R (R (R Z3123 u92 92) u116 116) u128 128),(R (R (R Z3123 u92 92) u116 116) u128 128)⟩⟩,⟨⟨Z625,(R Z4567 u114 114),Z625,Z625⟩,⟨(R u28 Z1407 28),Z5330,(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨Z2269,(R (R (R Z5859 u63 63) u114 114) u127 127),Z2269,Z2269⟩,⟨Z3458,Z6864,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3782,Z7077,(R u65 Z25 65)⟩,⟨(R u1 Z825 1),Z4941,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u36 Z1723 36),Z5490,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨Z2659,Z6151,Z2659,Z2659⟩⟩,⟨⟨Z291,Z4172,Z7383,Z291⟩,⟨(R (R Z1020 u92 92) u116 116),Z5078,(R (R Z1020 u92 92) u116 116),(R (R Z1020 u92 92) u116 116)⟩,⟨(R (R Z1948 u46 46) u54 54),(R (R Z5616 u63 63) u127 127),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u57 Z2935 57),Z6422,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u76 Z480 76),Z4360,Z7777,(R u76 Z480 76)⟩,⟨(R u121 Z1271 121),Z5222,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2157 u46 46),(R (R Z5785 u63 63) u127 127),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3317,Z6680,Z3317,Z3317⟩⟩,⟨⟨(R Z677 u46 46),(R Z4633 u109 109),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨Z1472,Z5371,Z1472,Z1472⟩,⟨(R u126 Z2386 126),Z5930,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3519,Z6889,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3854,Z7196,(R u1 Z41 1)⟩,⟨Z882,Z4966,Z882,Z882⟩,⟨Z1791,(R (R Z5508 u63 63) u127 127),Z1791,Z1791⟩,⟨(R u52 (R u36 Z2680 36) 52),Z6212,(R u52 (R u36 Z2680 36) 52),(R u52 (R u36 Z2680 36) 52)⟩⟩,⟨⟨(R u7 Z317 7),Z4227,Z7498,(R u7 Z317 7)⟩,⟨(R Z1072 u87 87),Z5108,(R Z1072 u87 87),(R Z1072 u87 87)⟩,⟨Z1972,Z5645,Z1972,Z1972⟩,⟨(R u121 Z2957 121),Z6466,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u76 Z529 76),Z4406,Z7824,(R u76 Z529 76)⟩,⟨(R (R Z1340 u92 92) u94 94),(R Z5271 u114 114),(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨Z2202,(R (R Z5815 u63 63) u127 127),Z2202,Z2202⟩,⟨Z3355,Z6758,Z3355,Z3355⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4671 u63 63) u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u62 Z1520 62),Z5401,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2434,Z6000,Z2434,Z2434⟩,⟨Z3596,Z6924,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4060,Z7278,(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z916 u114 114),Z5005,(R Z916 u114 114),(R Z916 u114 114)⟩,⟨(R u36 Z1829 36),(R Z5553 u114 114),(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨Z2755,Z6276,Z2755,Z2755⟩⟩,⟨⟨(R u71 Z364 71),Z4272,Z7574,(R u71 Z364 71)⟩,⟨(R u88 Z1115 88),(R (R Z5156 u63 63) u127 127),(R u88 Z1115 88),(R u88 Z1115 88)⟩,⟨(R u36 Z2031 36),(R (R (R Z5731 u63 63) u109 109) u127 127),(R u36 Z2031 36),(R u36 Z2031 36)⟩,⟨(R u57 Z3022 57),Z6580,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R (R u76 Z595 76) u92 92),(R (R Z4467 u63 63) u127 127),(R (R u76 Z595 76) u92 92),(R (R u76 Z595 76) u92 92)⟩,⟨Z1384,(R (R (R Z5302 u63 63) u114 114) u127 127),Z1384,Z1384⟩,⟨Z2237,(R Z5840 u114 114),Z2237,Z2237⟩,⟨Z3418,Z6817,Z3418,Z3418⟩⟩,⟨⟨(R u71 Z748 71),Z4712,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1600 u87 87),(R Z5423 u109 109),(R Z1600 u87 87),(R Z1600 u87 87)⟩,⟨Z2489,Z6031,Z2489,Z2489⟩,⟨Z3645,Z7001,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3739,Z7059,(R u1 Z12 1)⟩,⟨Z798,Z4918,Z798,Z798⟩,⟨(R u65 Z1695 65),(R Z5467 u114 114),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u52 Z2576 52),Z6100,(R u52 Z2576 52),(R u52 Z2576 52)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4116,Z7329,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u52 Z974 52),(R (R Z5050 u63 63) u127 127),(R u52 Z974 52),(R u52 Z974 52)⟩,⟨Z1897,(R (R Z5585 u63 63) u127 127),Z1897,Z1897⟩,⟨Z2852,Z6372,Z2852,Z2852⟩⟩,⟨⟨Z458,Z4332,Z7672,Z458⟩,⟨(R u88 (R Z1229 u87 87) 88),(R (R Z5191 u63 63) u127 127),(R u88 (R Z1229 u87 87) 88),(R u88 (R Z1229 u87 87) 88)⟩,⟨(R u57 Z2091 57),(R (R (R Z5767 u63 63) u109 109) u127 127),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6638,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R Z647 u109 109),(R (R Z4586 u63 63) u127 127),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨(R u28 (R Z1418 u12 12) 28),Z5338,(R u28 (R Z1418 u12 12) 28),(R u28 (R Z1418 u12 12) 28)⟩,⟨(R u76 Z2275 76),Z5864,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3472,Z6869,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3806,Z7112,(R u65 Z29 65)⟩,⟨(R u65 Z845 65),Z4947,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1743,(R Z5495 u114 114),Z1743,Z1743⟩,⟨(R Z2663 u116 116),Z6168,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨Z295,Z4184,Z7405,Z295⟩,⟨Z1032,Z5088,Z1032,Z1032⟩,⟨Z1952,(R (R Z5624 u63 63) u127 127),Z1952,Z1952⟩,⟨(R u57 Z2945 57),Z6427,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z484,(R (R Z4367 u63 63) u127 127),Z7783,Z484⟩,⟨(R u121 Z1279 121),(R (R Z5234 u63 63) u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2163,(R (R Z5790 u109 109) u114 114),Z2163,Z2163⟩,⟨Z3321,Z6713,Z3321,Z3321⟩⟩,⟨⟨Z683,(R Z4642 u109 109),Z683,Z683⟩,⟨(R Z1497 u94 94),Z5378,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u126 Z2393 126),Z5958,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3527,Z6895,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3873,Z7220,(R u65 Z63 65)⟩,⟨Z891,Z4976,Z891,Z891⟩,⟨(R (R Z1816 u100 100) u103 103),Z5518,(R (R Z1816 u100 100) u103 103),(R (R Z1816 u100 100) u103 103)⟩,⟨(R u52 Z2684 52),Z6236,(R u52 Z2684 52),(R u52 Z2684 52)⟩⟩,⟨⟨(R u71 Z327 71),Z4239,Z7535,(R u71 Z327 71)⟩,⟨Z1076,Z5118,Z1076,Z1076⟩,⟨Z1976,Z5650,Z1976,Z1976⟩,⟨(R u121 Z2961 121),Z6471,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u76 Z573 76),Z4416,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u28 Z1347 28),Z5283,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2210,(R (R Z5825 u109 109) u114 114),Z2210,Z2210⟩,⟨Z3375,Z6773,Z3375,Z3375⟩⟩,⟨⟨(R u7 Z719 7),(R Z4683 u114 114),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1556,(R Z5406 u114 114),Z1556,Z1556⟩,⟨(R (R Z2452 u103 103) u127 127),Z6006,(R (R Z2452 u103 103) u127 127),(R (R Z2452 u103 103) u127 127)⟩,⟨Z3610,Z6931,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4080,Z7295,(R u71 (R u65 Z126 65) 71)⟩,⟨Z940,(R (R Z5011 u63 63) u127 127),Z940,Z940⟩,⟨(R u36 Z1833 36),(R (R Z5560 u109 109) u114 114),(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨Z2769,Z6296,Z2769,Z2769⟩⟩,⟨⟨(R u88 (R u71 Z368 71) 88),(R Z4284 u109 109),Z7599,(R u88 (R u71 Z368 71) 88)⟩,⟨(R u7 Z1141 7),(R Z5165 u109 109),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u36 Z2042 36),(R Z5738 u114 114),(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R u121 Z3046 121),Z6600,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z599,(R Z4524 u109 109),Z599,Z599⟩,⟨(R Z1389 u92 92),Z5310,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2241,Z5845,Z2241,Z2241⟩,⟨Z3427,Z6824,Z3427,Z3427⟩⟩,⟨⟨Z758,(R (R Z4720 u63 63) u127 127),Z758,Z758⟩,⟨(R (R Z1605 u87 87) u127 127),(R (R Z5430 u63 63) u127 127),(R (R Z1605 u87 87) u127 127),(R (R Z1605 u87 87) u127 127)⟩,⟨Z2498,Z6044,Z2498,Z2498⟩,⟨Z3663,Z7010,Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3756,Z7064,(R u1 Z17 1)⟩,⟨(R u76 Z802 76),Z4923,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R u65 Z1703 65),(R Z5473 u109 109),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u52 Z2620 52),Z6112,(R u52 Z2620 52),(R u52 Z2620 52)⟩⟩,⟨⟨Z263,Z4131,Z7362,Z263⟩,⟨(R u28 Z984 28),(R (R Z5055 u63 63) u127 127),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R Z1922 u109 109),Z5606,(R Z1922 u109 109),(R Z1922 u109 109)⟩,⟨(R (R (R Z2877 u87 87) u103 103) u127 127),Z6382,(R (R (R Z2877 u87 87) u103 103) u127 127),(R (R (R Z2877 u87 87) u103 103) u127 127)⟩⟩,⟨⟨(R Z464 u12 12),Z4342,Z7677,(R Z464 u12 12)⟩,⟨(R u88 Z1234 88),Z5201,(R u88 Z1234 88),(R u88 Z1234 88)⟩,⟨(R u121 Z2117 121),(R Z5774 u114 114),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u62 Z3190 62),Z6652,(R u62 Z3190 62),(R u62 Z3190 62)⟩⟩,⟨⟨Z652,(R Z4599 u114 114),Z652,Z652⟩,⟨Z1450,(R Z5344 u109 109),Z1450,Z1450⟩,⟨(R u76 Z2287 76),(R (R Z5868 u63 63) u127 127),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3491,Z6874,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3824,Z7164,(R u65 Z33 65)⟩,⟨(R u65 Z853 65),Z4952,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1761 u100 100) u114 114),Z5499,(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨(R u52 Z2668 52),Z6184,(R u52 Z2668 52),(R u52 Z2668 52)⟩⟩,⟨⟨(R u7 Z302 7),Z4196,Z7455,(R u7 Z302 7)⟩,⟨Z1046,Z5093,Z1046,Z1046⟩,⟨Z1961,(R Z5632 u114 114),Z1961,Z1961⟩,⟨(R u121 Z2949 121),Z6436,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z493,Z4383,Z7795,Z493⟩,⟨(R u28 Z1300 28),Z5242,(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2185,Z5800,Z2185,Z2185⟩,⟨Z3325,Z6725,Z3325,Z3325⟩⟩,⟨⟨Z696,(R (R (R Z4648 u63 63) u109 109) u127 127),Z696,Z696⟩,⟨(R u62 Z1507 62),Z5388,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨Z2402,Z5972,Z2402,Z2402⟩,⟨Z3566,Z6900,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3877,Z7234,(R u65 Z67 65)⟩,⟨Z902,(R Z4983 u109 109),Z902,Z902⟩,⟨(R u52 (R u36 Z1821 36) 52),Z5538,(R u52 (R u36 Z1821 36) 52),(R u52 (R u36 Z1821 36) 52)⟩,⟨Z2731,Z6248,Z2731,Z2731⟩⟩,⟨⟨(R u7 Z336 7),Z4248,Z7549,(R u7 Z336 7)⟩,⟨(R (R Z1098 u24 24) u54 54),Z5125,(R (R Z1098 u24 24) u54 54),(R (R Z1098 u24 24) u54 54)⟩,⟨(R u7 Z1987 7),Z5714,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2965,Z6484,Z2965,Z2965⟩⟩,⟨⟨(R u76 Z579 76),Z4432,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1352,(R Z5289 u109 109),Z1352,Z1352⟩,⟨Z2222,(R Z5829 u109 109),Z2222,Z2222⟩,⟨Z3384,Z6800,Z3384,Z3384⟩⟩,⟨⟨(R u7 Z725 7),(R (R (R Z4692 u63 63) u114 114) u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1574,(R (R Z5411 u63 63) u127 127),Z1574,Z1574⟩,⟨Z2461,Z6012,Z2461,Z2461⟩,⟨Z3615,Z6939,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4086,Z7301,(R u36 Z160 36)⟩,⟨Z945,(R Z5031 u109 109),Z945,Z945⟩,⟨(R u52 (R u36 Z1837 36) 52),(R Z5566 u114 114),(R u52 (R u36 Z1837 36) 52),(R u52 (R u36 Z1837 36) 52)⟩,⟨(R u126 Z2806 126),Z6318,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u1 Z389 1),Z4300,Z7612,(R u1 Z389 1)⟩,⟨(R u7 Z1148 7),Z5174,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2070,Z5745,Z2070,Z2070⟩,⟨(R u121 Z3059 121),Z6608,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z609,Z4539,Z609,Z609⟩,⟨Z1393,Z5314,Z1393,Z1393⟩,⟨Z2245,Z5850,Z2245,Z2245⟩,⟨Z3443,Z6851,Z3443,Z3443⟩⟩,⟨⟨(R Z780 u12 12),(R (R Z4728 u63 63) u127 127),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u28 Z1618 28),Z5436,(R u28 Z1618 28),(R u28 Z1618 28)⟩,⟨(R Z2505 u128 128),Z6056,(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3677,Z7016,Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3762,Z7073,(R u65 Z21 65)⟩,⟨Z811,Z4932,Z811,Z811⟩,⟨(R u36 Z1714 36),(R Z5483 u109 109),(R u36 Z1714 36),(R u36 Z1714 36)⟩,⟨Z2651,Z6138,Z2651,Z2651⟩⟩,⟨⟨Z270,(R Z4160 u109 109),Z7367,Z270⟩,⟨(R u88 Z997 88),Z5071,(R u88 Z997 88),(R u88 Z997 88)⟩,⟨Z1928,(R Z5611 u114 114),Z1928,Z1928⟩,⟨(R u88 Z2908 88),Z6404,(R u88 Z2908 88),(R u88 Z2908 88)⟩⟩,⟨⟨Z476,(R Z4348 u114 114),Z7771,Z476⟩,⟨(R u57 Z1248 57),Z5209,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2131 u109 109),(R (R (R Z5778 u63 63) u114 114) u127 127),(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R u126 Z3204 126),Z6662,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z657,(R Z4624 u109 109),Z657,Z657⟩,⟨Z1464,Z5348,Z1464,Z1464⟩,⟨Z2313,(R (R Z5872 u63 63) u127 127),Z2313,Z2313⟩,⟨Z3501,Z6885,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3833,Z7182,(R u1 Z37 1)⟩,⟨Z864,Z4961,Z864,Z864⟩,⟨(R u36 Z1768 36),Z5504,(R u36 Z1768 36),(R u36 Z1768 36)⟩,⟨(R u52 (R u36 Z2676 36) 52),Z6202,(R u52 (R u36 Z2676 36) 52),(R u52 (R u36 Z2676 36) 52)⟩⟩,⟨⟨(R u7 Z308 7),Z4215,Z7465,(R u7 Z308 7)⟩,⟨Z1054,Z5100,Z1054,Z1054⟩,⟨Z1966,(R Z5638 u114 114),Z1966,Z1966⟩,⟨(R u121 Z2953 121),Z6457,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z519,(R Z4398 u114 114),Z7809,Z519⟩,⟨Z1322,(R Z5262 u114 114),Z1322,Z1322⟩,⟨Z2189,(R (R Z5810 u63 63) u127 127),Z2189,Z2189⟩,⟨Z3341,Z6742,Z3341,Z3341⟩⟩,⟨⟨(R Z703 u94 94),Z4660,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u62 Z1515 62),(R Z5393 u109 109),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2412,Z5982,Z2412,Z2412⟩,⟨Z3585,Z6917,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3914,Z7265,(R u65 Z71 65)⟩,⟨(R Z912 u114 114),Z4987,(R Z912 u114 114),(R Z912 u114 114)⟩,⟨(R u36 Z1825 36),Z5547,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R Z2740 u54 54),Z6269,(R Z2740 u54 54),(R Z2740 u54 54)⟩⟩,⟨⟨(R u7 Z343 7),Z4255,Z7557,(R u7 Z343 7)⟩,⟨(R u88 Z1103 88),(R Z5149 u109 109),(R u88 Z1103 88),(R u88 Z1103 88)⟩,⟨(R u7 Z1995 7),Z5723,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6576,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u76 Z587 76),Z4455,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1360,(R (R Z5297 u63 63) u127 127),Z1360,Z1360⟩,⟨Z2230,(R (R (R Z5834 u63 63) u109 109) u127 127),Z2230,Z2230⟩,⟨Z3412,Z6812,Z3412,Z3412⟩⟩,⟨⟨(R u71 Z740 71),Z4704,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1580,(R (R Z5416 u63 63) u127 127),Z1580,Z1580⟩,⟨(R (R Z2477 u46 46) u64 64),Z6026,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3620,Z6964,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),(R Z4098 u114 114),Z7314,(R Z190 u100 100)⟩,⟨(R Z964 u87 87),Z5040,(R Z964 u87 87),(R Z964 u87 87)⟩,⟨Z1876,(R Z5575 u114 114),Z1876,Z1876⟩,⟨(R u126 Z2818 126),Z6328,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4311 u63 63) u127 127),Z7620,(R u65 Z415 65)⟩,⟨(R u88 Z1221 88),(R Z5180 u114 114),(R u88 Z1221 88),(R u88 Z1221 88)⟩,⟨(R (R Z2077 u100 100) u103 103),(R (R Z5752 u63 63) u127 127),(R (R Z2077 u100 100) u103 103),(R (R Z2077 u100 100) u103 103)⟩,⟨(R u52 (R u28 Z3080 28) 52),Z6615,(R u52 (R u28 Z3080 28) 52),(R u52 (R u28 Z3080 28) 52)⟩⟩,⟨⟨Z620,Z4554,Z620,Z620⟩,⟨(R u28 Z1399 28),Z5323,(R u28 Z1399 28),(R u28 Z1399 28)⟩,⟨(R u36 Z2253 36),(R Z5854 u114 114),(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z3451,Z6858,Z3451,Z3451⟩⟩,⟨⟨Z787,Z4905,Z787,Z787⟩,⟨Z1659,Z5441,Z1659,Z1659⟩,⟨(R u57 Z2512 57),Z6072,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3710,Z7027,Z3710,Z3710⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3735,Z7053,(R u1 Z4 1)⟩,⟨(R u76 Z795 76),(R Z4913 u109 109),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R u65 Z1689 65),(R (R Z5463 u63 63) u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2548 121),Z6082,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4108,Z7325,(R u7 (R u1 Z207 1) 7)⟩,⟨Z970,(R (R (R Z5046 u63 63) u114 114) u127 127),Z970,Z970⟩,⟨Z1893,Z5582,Z1893,Z1893⟩,⟨Z2829,Z6356,Z2829,Z2829⟩⟩,⟨⟨(R u65 Z430 65),Z4320,Z7656,(R u65 Z430 65)⟩,⟨(R u88 Z1226 88),Z5188,(R u88 Z1226 88),(R u88 Z1226 88)⟩,⟨Z2083,(R (R Z5760 u63 63) u127 127),Z2083,Z2083⟩,⟨Z3124,Z6632,Z3124,Z3124⟩⟩,⟨⟨Z628,Z4575,Z628,Z628⟩,⟨(R u28 Z1409 28),(R Z5332 u109 109),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨Z2271,(R Z5860 u114 114),Z2271,Z2271⟩,⟨Z3469,Z6865,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3783,Z7079,(R u65 Z26 65)⟩,⟨(R u1 Z827 1),Z4942,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u36 Z1724 36),Z5492,(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨(R Z2660 u116 116),Z6152,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨Z292,Z4176,Z7384,Z292⟩,⟨Z1023,Z5084,Z1023,Z1023⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5617 u109 109),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u57 Z2936 57),Z6424,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u76 Z481 76),Z4362,Z7778,(R u76 Z481 76)⟩,⟨(R u121 Z1274 121),(R Z5227 u109 109),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2159 u46 46),Z5786,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3318,Z6688,Z3318,Z3318⟩⟩,⟨⟨(R Z678 u46 46),(R Z4635 u109 109),(R Z678 u46 46),(R Z678 u46 46)⟩,⟨Z1490,(R (R Z5372 u63 63) u127 127),Z1490,Z1490⟩,⟨(R u126 Z2388 126),Z5950,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3521,Z6892,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3861,Z7209,(R u1 Z43 1)⟩,⟨Z885,Z4968,Z885,Z885⟩,⟨Z1805,(R Z5513 u109 109),Z1805,Z1805⟩,⟨(R u52 Z2681 52),Z6216,(R u52 Z2681 52),(R u52 Z2681 52)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4231 u114 114),Z7506,(R u71 Z318 71)⟩,⟨(R Z1073 u87 87),(R Z5109 u114 114),(R Z1073 u87 87),(R Z1073 u87 87)⟩,⟨Z1973,(R (R Z5646 u63 63) u127 127),Z1973,Z1973⟩,⟨(R u121 Z2958 121),Z6468,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z531,Z4408,Z531,Z531⟩,⟨Z1341,Z5275,Z1341,Z1341⟩,⟨Z2206,(R (R Z5816 u63 63) u127 127),Z2206,Z2206⟩,⟨Z3357,Z6764,Z3357,Z3357⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4672 u63 63) u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1553,(R (R Z5402 u63 63) u127 127),Z1553,Z1553⟩,⟨(R (R (R Z2448 u103 103) u109 109) u127 127),Z6002,(R (R (R Z2448 u103 103) u109 109) u127 127),(R (R (R Z2448 u103 103) u109 109) u127 127)⟩,⟨Z3606,Z6925,Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4064,Z7280,(R u7 (R u1 Z101 1) 7)⟩,⟨Z917,Z5007,Z917,Z917⟩,⟨(R u52 (R u36 Z1830 36) 52),Z5557,(R u52 (R u36 Z1830 36) 52),(R u52 (R u36 Z1830 36) 52)⟩,⟨Z2761,Z6280,Z2761,Z2761⟩⟩,⟨⟨(R u71 Z365 71),Z4275,Z7577,(R u71 Z365 71)⟩,⟨(R u88 Z1118 88),Z5158,(R u88 Z1118 88),(R u88 Z1118 88)⟩,⟨Z2032,(R Z5732 u114 114),Z2032,Z2032⟩,⟨(R u57 Z3032 57),Z6584,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R (R u76 Z596 76) u92 92),(R (R Z4468 u63 63) u127 127),(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,⟨Z1385,Z5305,Z1385,Z1385⟩,⟨Z2238,(R Z5841 u114 114),Z2238,Z2238⟩,⟨Z3422,Z6821,Z3422,Z3422⟩⟩,⟨⟨(R u71 Z749 71),Z4714,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R Z1601 u87 87) u127 127),(R Z5425 u114 114),(R (R Z1601 u87 87) u127 127),(R (R Z1601 u87 87) u127 127)⟩,⟨Z2491,Z6032,Z2491,Z2491⟩,⟨Z3647,Z7003,Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3741,Z7060,(R u1 Z13 1)⟩,⟨Z799,Z4919,Z799,Z799⟩,⟨(R u65 Z1698 65),Z5468,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2585 u54 54),Z6104,(R Z2585 u54 54),(R Z2585 u54 54)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4120 u63 63) u127 127),Z7334,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u28 Z978 28),Z5052,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z1903,(R (R Z5586 u63 63) u127 127),Z1903,Z1903⟩,⟨(R (R Z2873 u87 87) u127 127),Z6374,(R (R Z2873 u87 87) u127 127),(R (R Z2873 u87 87) u127 127)⟩⟩,⟨⟨Z459,Z4334,Z7673,Z459⟩,⟨(R u88 (R Z1231 u87 87) 88),(R (R Z5192 u63 63) u127 127),(R u88 (R Z1231 u87 87) 88),(R u88 (R Z1231 u87 87) 88)⟩,⟨(R u57 Z2095 57),(R Z5768 u114 114),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6640,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R Z649 u109 109),(R (R Z4587 u63 63) u127 127),(R Z649 u109 109),(R Z649 u109 109)⟩,⟨(R u28 (R Z1419 u12 12) 28),(R (R Z5339 u63 63) u127 127),(R u28 (R Z1419 u12 12) 28),(R u28 (R Z1419 u12 12) 28)⟩,⟨(R u76 Z2278 76),(R (R Z5865 u63 63) u127 127),(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3473,Z6870,Z3473,Z3473⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3808,Z7137,(R u65 Z30 65)⟩,⟨(R u65 Z847 65),Z4948,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1756,(R Z5496 u114 114),Z1756,Z1756⟩,⟨(R Z2664 u116 116),Z6172,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨Z296,(R (R Z4186 u63 63) u127 127),Z7417,Z296⟩,⟨Z1034,Z5089,Z1034,Z1034⟩,⟨Z1954,(R (R Z5626 u109 109) u114 114),Z1954,Z1954⟩,⟨(R u57 Z2946 57),Z6428,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z485,(R (R Z4368 u63 63) u127 127),Z7786,Z485⟩,⟨(R u121 Z1280 121),Z5236,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2169,(R Z5792 u109 109),Z2169,Z2169⟩,⟨Z3322,Z6715,Z3322,Z3322⟩⟩,⟨⟨Z689,(R Z4644 u109 109),Z689,Z689⟩,⟨(R Z1498 u94 94),Z5380,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u126 Z2394 126),Z5964,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3531,Z6896,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3874,Z7221,(R u65 Z64 65)⟩,⟨Z892,Z4977,Z892,Z892⟩,⟨(R Z1817 u103 103),Z5519,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u52 (R u36 Z2685 36) 52),Z6240,(R u52 (R u36 Z2685 36) 52),(R u52 (R u36 Z2685 36) 52)⟩⟩,⟨⟨(R (R (R u71 Z333 71) u87 87) u103 103),Z4243,Z7536,(R (R (R u71 Z333 71) u87 87) u103 103)⟩,⟨Z1081,Z5120,Z1081,Z1081⟩,⟨(R u7 Z1981 7),(R (R Z5651 u63 63) u127 127),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2962 121),Z6472,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u76 Z574 76),(R (R Z4418 u63 63) u127 127),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u28 Z1349 28),(R (R Z5284 u63 63) u127 127),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2212,(R (R Z5826 u109 109) u114 114),Z2212,Z2212⟩,⟨Z3376,Z6775,Z3376,Z3376⟩⟩,⟨⟨(R u7 Z720 7),(R Z4686 u114 114),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1558,(R (R (R Z5407 u63 63) u114 114) u127 127),Z1558,Z1558⟩,⟨(R (R (R Z2453 u103 103) u109 109) u127 127),Z6007,(R (R (R Z2453 u103 103) u109 109) u127 127),(R (R (R Z2453 u103 103) u109 109) u127 127)⟩,⟨Z3611,Z6934,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4082,Z7298,(R u71 (R u65 Z127 65) 71)⟩,⟨Z941,Z5019,Z941,Z941⟩,⟨(R u52 (R u36 Z1834 36) 52),(R Z5562 u109 109),(R u52 (R u36 Z1834 36) 52),(R u52 (R u36 Z1834 36) 52)⟩,⟨Z2770,Z6300,Z2770,Z2770⟩⟩,⟨⟨(R u71 Z369 71),Z4288,Z7601,(R u71 Z369 71)⟩,⟨(R u7 Z1143 7),(R Z5170 u109 109),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2044,(R Z5740 u114 114),Z2044,Z2044⟩,⟨(R u121 Z3047 121),Z6602,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z602,Z4528,Z602,Z602⟩,⟨(R Z1390 u92 92),(R (R Z5311 u63 63) u127 127),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2242,(R (R Z5846 u63 63) u127 127),Z2242,Z2242⟩,⟨Z3428,Z6848,Z3428,Z3428⟩⟩,⟨⟨Z772,Z4722,Z772,Z772⟩,⟨Z1606,Z5432,Z1606,Z1606⟩,⟨(R Z2501 u128 128),Z6046,(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3666,Z7011,Z3666,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3757,Z7067,(R u1 Z18 1)⟩,⟨(R u76 Z803 76),Z4924,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R u65 Z1704 65),(R Z5475 u114 114),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u52 Z2622 52),Z6120,(R u52 Z2622 52),(R u52 Z2622 52)⟩⟩,⟨⟨Z267,Z4132,Z7363,Z267⟩,⟨(R u52 (R u28 Z985 28) 52),(R (R Z5056 u63 63) u127 127),(R u52 (R u28 Z985 28) 52),(R u52 (R u28 Z985 28) 52)⟩,⟨(R (R Z1923 u103 103) u109 109),(R (R Z5607 u63 63) u127 127),(R (R Z1923 u103 103) u109 109),(R (R Z1923 u103 103) u109 109)⟩,⟨Z2878,Z6384,Z2878,Z2878⟩⟩,⟨⟨(R u76 Z469 76),Z4344,Z7678,(R u76 Z469 76)⟩,⟨Z1235,(R Z5202 u114 114),Z1235,Z1235⟩,⟨(R u121 Z2119 121),(R Z5775 u114 114),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R u62 (R (R Z3194 u46 46) u54 54) 62) u64 64),Z6654,(R (R u62 (R (R Z3194 u46 46) u54 54) 62) u64 64),(R (R u62 (R (R Z3194 u46 46) u54 54) 62) u64 64)⟩⟩,⟨⟨Z653,Z4606,Z653,Z653⟩,⟨Z1455,Z5345,Z1455,Z1455⟩,⟨(R Z2289 u100 100),Z5869,(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨Z3495,Z6875,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3827,Z7173,(R u65 Z34 65)⟩,⟨(R u65 Z854 65),Z4953,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1762 u100 100) u114 114),Z5501,(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨(R u52 (R u36 Z2669 36) 52),Z6188,(R u52 (R u36 Z2669 36) 52),(R u52 (R u36 Z2669 36) 52)⟩⟩,⟨⟨(R u7 Z304 7),Z4200,Z7457,(R u7 Z304 7)⟩,⟨Z1047,Z5095,Z1047,Z1047⟩,⟨Z1962,Z5634,Z1962,Z1962⟩,⟨(R u121 Z2950 121),Z6440,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R Z514 u12 12),(R Z4392 u109 109),Z7798,(R Z514 u12 12)⟩,⟨(R u28 Z1302 28),Z5243,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2186,(R (R Z5801 u63 63) u127 127),Z2186,Z2186⟩,⟨Z3326,Z6732,Z3326,Z3326⟩⟩,⟨⟨(R Z699 u94 94),(R Z4651 u114 114),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u62 Z1509 62),(R (R Z5389 u63 63) u127 127),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2403,Z5974,Z2403,Z2403⟩,⟨Z3568,Z6901,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3878,Z7258,(R u65 Z68 65)⟩,⟨Z904,Z4984,Z904,Z904⟩,⟨(R u36 Z1822 36),Z5540,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2732,Z6260,Z2732,Z2732⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4250 u63 63) u127 127),Z7552,(R u7 Z338 7)⟩,⟨(R (R Z1100 u24 24) u54 54),(R (R Z5126 u63 63) u127 127),(R (R Z1100 u24 24) u54 54),(R (R Z1100 u24 24) u54 54)⟩,⟨(R u7 Z1990 7),Z5715,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6492,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u76 Z581 76),(R Z4440 u109 109),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1353,(R Z5290 u109 109),Z1353,Z1353⟩,⟨Z2223,(R Z5830 u109 109),Z2223,Z2223⟩,⟨Z3385,Z6806,Z3385,Z3385⟩⟩,⟨⟨(R u71 Z733 71),Z4696,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1577 u63 63),Z5413,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2463,Z6014,Z2463,Z2463⟩,⟨Z3616,Z6940,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4087,Z7303,(R Z162 u12 12)⟩,⟨Z947,(R Z5032 u109 109),Z947,Z947⟩,⟨(R u52 (R u36 Z1838 36) 52),Z5570,(R u52 (R u36 Z1838 36) 52),(R u52 (R u36 Z1838 36) 52)⟩,⟨(R u126 Z2807 126),Z6320,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u1 Z392 1),Z4304,Z7615,(R u1 Z392 1)⟩,⟨(R u7 Z1149 7),(R (R Z5177 u63 63) u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2071,Z5748,Z2071,Z2071⟩,⟨(R u121 Z3060 121),Z6610,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z611,Z4540,Z611,Z611⟩,⟨(R u28 Z1395 28),Z5317,(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨(R u36 Z2247 36),(R (R Z5851 u63 63) u127 127),(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨Z3445,Z6852,Z3445,Z3445⟩⟩,⟨⟨Z782,(R (R Z4730 u63 63) u127 127),Z782,Z782⟩,⟨(R (R Z1630 u24 24) u64 64),(R Z5437 u114 114),(R (R Z1630 u24 24) u64 64),(R (R Z1630 u24 24) u64 64)⟩,⟨(R Z2506 u128 128),Z6067,(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3679,Z7017,Z3679,Z3679⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3763,Z7074,(R u65 Z22 65)⟩,⟨(R u1 Z814 1),Z4935,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u36 Z1715 36),(R Z5484 u109 109),(R u36 Z1715 36),(R u36 Z1715 36)⟩,⟨Z2655,Z6144,Z2655,Z2655⟩⟩,⟨⟨Z272,Z4164,Z7371,Z272⟩,⟨Z999,(R (R Z5072 u63 63) u127 127),Z999,Z999⟩,⟨Z1931,Z5612,Z1931,Z1931⟩,⟨(R u88 Z2914 88),Z6416,(R u88 Z2914 88),(R u88 Z2914 88)⟩⟩,⟨⟨(R u76 Z477 76),Z4350,Z7772,(R u76 Z477 76)⟩,⟨(R u121 Z1265 121),Z5215,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2136,Z5781,Z2136,Z2136⟩,⟨(R u126 Z3205 126),Z6664,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z663,(R (R Z4627 u109 109) u114 114),Z663,Z663⟩,⟨Z1469,Z5349,Z1469,Z1469⟩,⟨(R Z2316 u46 46),Z5890,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3503,Z6886,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3837,Z7185,(R u1 Z38 1)⟩,⟨Z875,Z4962,Z875,Z875⟩,⟨(R u36 Z1771 36),(R (R Z5505 u63 63) u127 127),(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u52 Z2677 52),Z6204,(R u52 Z2677 52),(R u52 Z2677 52)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4221 u109 109),Z7468,(R u7 Z309 7)⟩,⟨Z1058,(R (R Z5101 u63 63) u127 127),Z1058,Z1058⟩,⟨Z1968,(R Z5640 u114 114),Z1968,Z1968⟩,⟨(R u121 Z2954 121),Z6460,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u76 Z522 76),(R Z4399 u114 114),Z7812,(R u76 Z522 76)⟩,⟨(R (R Z1336 u92 92) u94 94),Z5263,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨Z2196,Z5812,Z2196,Z2196⟩,⟨Z3351,Z6751,Z3351,Z3351⟩⟩,⟨⟨(R Z704 u94 94),Z4664,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u62 Z1516 62),(R Z5395 u109 109),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2423,Z5984,Z2423,Z2423⟩,⟨Z3586,Z6919,Z3586,Z3586⟩⟩⟩,⟨⟨⟨Z87,Z3918,Z7266,Z87⟩,⟨(R Z913 u114 114),Z4988,(R Z913 u114 114),(R Z913 u114 114)⟩,⟨(R u52 (R u36 Z1826 36) 52),Z5549,(R u52 (R u36 Z1826 36) 52),(R u52 (R u36 Z1826 36) 52)⟩,⟨(R Z2743 u54 54),Z6270,(R Z2743 u54 54),(R Z2743 u54 54)⟩⟩,⟨⟨(R u71 Z361 71),Z4256,Z7558,(R u71 Z361 71)⟩,⟨(R u88 Z1105 88),(R Z5151 u114 114),(R u88 Z1105 88),(R u88 Z1105 88)⟩,⟨(R u7 Z1996 7),(R (R Z5724 u63 63) u127 127),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6577,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u76 Z590 76),Z4456,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1378,(R Z5298 u114 114),Z1378,Z1378⟩,⟨Z2232,(R Z5835 u109 109),Z2232,Z2232⟩,⟨Z3413,Z6813,Z3413,Z3413⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4706 u63 63) u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1582,(R (R Z5417 u63 63) u127 127),Z1582,Z1582⟩,⟨(R (R Z2480 u46 46) u64 64),Z6028,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3627,Z6965,Z3627,Z3627⟩⟩⟩,⟨⟨⟨Z194,(R Z4099 u114 114),Z7317,Z194⟩,⟨(R Z966 u87 87),(R (R Z5041 u63 63) u127 127),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨Z1877,(R (R (R Z5576 u63 63) u114 114) u127 127),Z1877,Z1877⟩,⟨(R Z2821 u114 114),Z6332,(R Z2821 u114 114),(R Z2821 u114 114)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4312 u63 63) u127 127),Z7622,(R u65 Z418 65)⟩,⟨(R u88 Z1222 88),(R Z5181 u114 114),(R u88 Z1222 88),(R u88 Z1222 88)⟩,⟨(R (R Z2078 u100 100) u103 103),(R Z5753 u109 109),(R (R Z2078 u100 100) u103 103),(R (R Z2078 u100 100) u103 103)⟩,⟨(R u52 (R u28 Z3091 28) 52),Z6616,(R u52 (R u28 Z3091 28) 52),(R u52 (R u28 Z3091 28) 52)⟩⟩,⟨⟨Z621,Z4555,Z621,Z621⟩,⟨(R u28 Z1401 28),Z5324,(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨Z2254,(R Z5855 u114 114),Z2254,Z2254⟩,⟨Z3452,Z6859,Z3452,Z3452⟩⟩,⟨⟨Z788,Z4906,Z788,Z788⟩,⟨(R u1 Z1663 1),(R (R Z5442 u63 63) u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2518 57),Z6074,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3712,Z7037,Z3712,Z3712⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3737,Z7055,(R u1 Z5 1)⟩,⟨(R u76 Z796 76),Z4914,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u65 Z1692 65),Z5464,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2550 121),Z6084,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4112,Z7326,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u28 Z972 28),Z5047,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z1894,(R (R Z5583 u63 63) u127 127),Z1894,Z1894⟩,⟨Z2837,Z6368,Z2837,Z2837⟩⟩,⟨⟨(R u65 Z431 65),Z4328,Z7661,(R u65 Z431 65)⟩,⟨(R u88 Z1227 88),(R (R Z5189 u63 63) u127 127),(R u88 Z1227 88),(R u88 Z1227 88)⟩,⟨(R u57 Z2086 57),(R Z5764 u109 109),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6634,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z631,Z4582,Z631,Z631⟩,⟨(R u28 Z1412 28),(R Z5334 u114 114),(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨(R u76 Z2272 76),(R (R (R Z5861 u63 63) u114 114) u127 127),(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨Z3470,Z6866,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3801,Z7089,(R u65 Z27 65)⟩,⟨(R u65 Z840 65),(R Z4944 u109 109),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u36 Z1726 36),(R (R Z5493 u63 63) u127 127),(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R Z2661 u116 116),Z6159,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨Z293,Z4180,Z7385,Z293⟩,⟨Z1025,Z5086,Z1025,Z1025⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5619 u114 114),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u57 Z2942 57),Z6425,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u76 Z482 76),Z4364,Z7779,(R u76 Z482 76)⟩,⟨(R u121 Z1276 121),(R Z5229 u114 114),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2161 u46 46),(R (R Z5787 u63 63) u127 127),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3319,Z6700,Z3319,Z3319⟩⟩,⟨⟨Z679,(R Z4636 u109 109),Z679,Z679⟩,⟨(R Z1495 u94 94),Z5373,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u126 Z2390 126),Z5954,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3522,Z6893,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3866,Z7212,(R u1 Z45 1)⟩,⟨Z887,(R Z4973 u114 114),Z887,Z887⟩,⟨(R (R Z1813 u100 100) u103 103),(R Z5515 u114 114),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u52 (R u36 Z2682 36) 52),Z6224,(R u52 (R u36 Z2682 36) 52),(R u52 (R u36 Z2682 36) 52)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4232 u114 114),Z7531,(R u71 Z320 71)⟩,⟨Z1074,Z5113,Z1074,Z1074⟩,⟨Z1974,Z5648,Z1974,Z1974⟩,⟨(R u121 Z2959 121),Z6469,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z538,Z4412,Z538,Z538⟩,⟨(R u28 Z1343 28),(R (R Z5276 u63 63) u127 127),(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨Z2207,(R (R (R Z5822 u63 63) u109 109) u127 127),Z2207,Z2207⟩,⟨Z3372,Z6766,Z3372,Z3372⟩⟩,⟨⟨(R u7 Z714 7),(R Z4679 u114 114),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1554,(R Z5404 u114 114),Z1554,Z1554⟩,⟨(R (R Z2449 u103 103) u109 109),Z6004,(R (R Z2449 u103 103) u109 109),(R (R Z2449 u103 103) u109 109)⟩,⟨Z3608,Z6926,Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4068,Z7282,(R u71 (R u65 Z115 65) 71)⟩,⟨Z919,Z5008,Z919,Z919⟩,⟨(R u36 Z1831 36),(R (R Z5558 u63 63) u127 127),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨Z2766,Z6284,Z2766,Z2766⟩⟩,⟨⟨(R u88 (R u71 Z366 71) 88),Z4276,Z7597,(R u88 (R u71 Z366 71) 88)⟩,⟨Z1121,Z5163,Z1121,Z1121⟩,⟨(R u36 Z2035 36),Z5736,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R u57 Z3033 57),Z6588,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R (R u76 Z597 76) u92 92),Z4516,(R (R u76 Z597 76) u92 92),(R (R u76 Z597 76) u92 92)⟩,⟨Z1386,Z5308,Z1386,Z1386⟩,⟨Z2239,(R (R (R Z5842 u63 63) u114 114) u127 127),Z2239,Z2239⟩,⟨Z3424,Z6822,Z3424,Z3424⟩⟩,⟨⟨(R u71 Z751 71),Z4716,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R Z1603 u87 87) u127 127),Z5426,(R (R Z1603 u87 87) u127 127),(R (R Z1603 u87 87) u127 127)⟩,⟨Z2493,Z6036,Z2493,Z2493⟩,⟨Z3649,Z7005,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3753,Z7061,(R u1 Z15 1)⟩,⟨Z800,(R (R Z4920 u63 63) u127 127),Z800,Z800⟩,⟨(R u65 Z1700 65),Z5471,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2613,Z6108,Z2613,Z2613⟩⟩,⟨⟨Z247,Z4123,Z7337,Z247⟩,⟨(R u52 (R u28 Z979 28) 52),(R (R Z5053 u63 63) u127 127),(R u52 (R u28 Z979 28) 52),(R u52 (R u28 Z979 28) 52)⟩,⟨(R (R Z1919 u103 103) u109 109),Z5599,(R (R Z1919 u103 103) u109 109),(R (R Z1919 u103 103) u109 109)⟩,⟨(R (R (R Z2875 u87 87) u103 103) u127 127),Z6376,(R (R (R Z2875 u87 87) u103 103) u127 127),(R (R (R Z2875 u87 87) u103 103) u127 127)⟩⟩,⟨⟨(R Z461 u12 12),Z4336,Z7674,(R Z461 u12 12)⟩,⟨(R u88 (R Z1232 u87 87) 88),Z5195,(R u88 (R Z1232 u87 87) 88),(R u88 (R Z1232 u87 87) 88)⟩,⟨(R u57 Z2100 57),Z5772,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6644,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R Z650 u109 109),(R (R Z4588 u63 63) u127 127),(R Z650 u109 109),(R Z650 u109 109)⟩,⟨(R u28 (R Z1420 u12 12) 28),Z5341,(R u28 (R Z1420 u12 12) 28),(R u28 (R Z1420 u12 12) 28)⟩,⟨(R u76 Z2281 76),Z5866,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3488,Z6871,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3809,Z7139,(R u65 Z31 65)⟩,⟨(R u65 Z849 65),Z4950,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1759 u100 100) u114 114),(R Z5497 u114 114),(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨Z2665,Z6176,Z2665,Z2665⟩⟩,⟨⟨Z297,(R (R Z4187 u63 63) u127 127),Z7428,Z297⟩,⟨Z1038,Z5091,Z1038,Z1038⟩,⟨Z1957,(R Z5630 u109 109),Z1957,Z1957⟩,⟨(R u57 Z2947 57),Z6430,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z486,Z4372,Z7787,Z486⟩,⟨Z1288,Z5240,Z1288,Z1288⟩,⟨Z2177,(R Z5794 u109 109),Z2177,Z2177⟩,⟨Z3323,Z6716,Z3323,Z3323⟩⟩,⟨⟨Z691,(R (R (R Z4646 u63 63) u109 109) u127 127),Z691,Z691⟩,⟨Z1499,(R (R Z5381 u63 63) u127 127),Z1499,Z1499⟩,⟨(R Z2396 u109 109),Z5968,(R Z2396 u109 109),(R Z2396 u109 109)⟩,⟨Z3533,Z6897,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3875,Z7223,(R u65 Z65 65)⟩,⟨Z895,(R (R Z4978 u63 63) u127 127),Z895,Z895⟩,⟨(R u36 Z1819 36),(R (R Z5520 u63 63) u127 127),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u52 (R u36 Z2686 36) 52),Z6244,(R u52 (R u36 Z2686 36) 52),(R u52 (R u36 Z2686 36) 52)⟩⟩,⟨⟨Z334,Z4244,Z7540,Z334⟩,⟨Z1082,(R Z5121 u114 114),Z1082,Z1082⟩,⟨(R u7 Z1984 7),(R (R Z5652 u63 63) u127 127),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2963 121),Z6476,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u76 Z576 76),(R (R Z4420 u63 63) u127 127),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u28 Z1350 28),(R Z5287 u109 109),(R u28 Z1350 28),(R u28 Z1350 28)⟩,⟨Z2217,(R (R (R (R Z5827 u63 63) u109 109) u114 114) u127 127),Z2217,Z2217⟩,⟨Z3378,Z6787,Z3378,Z3378⟩⟩,⟨⟨(R u7 Z722 7),(R Z4688 u114 114),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1564,Z5409,Z1564,Z1564⟩,⟨Z2454,Z6008,Z2454,Z2454⟩,⟨Z3613,Z6937,Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z141,Z4083,Z7299,Z141⟩,⟨Z942,(R (R Z5020 u63 63) u127 127),Z942,Z942⟩,⟨(R u52 (R u36 Z1835 36) 52),(R Z5564 u109 109),(R u52 (R u36 Z1835 36) 52),(R u52 (R u36 Z1835 36) 52)⟩,⟨Z2771,Z6304,Z2771,Z2771⟩⟩,⟨⟨(R u88 (R u71 Z370 71) 88),(R Z4291 u114 114),Z7602,(R u88 (R u71 Z370 71) 88)⟩,⟨(R u7 Z1145 7),(R (R (R Z5171 u63 63) u109 109) u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u36 Z2047 36),(R (R (R Z5742 u63 63) u114 114) u127 127),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u121 Z3048 121),Z6604,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z605,(R Z4531 u114 114),Z605,Z605⟩,⟨(R Z1391 u92 92),(R (R Z5312 u63 63) u127 127),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2243,Z5848,Z2243,Z2243⟩,⟨Z3430,Z6849,Z3430,Z3430⟩⟩,⟨⟨Z774,Z4724,Z774,Z774⟩,⟨Z1609,Z5433,Z1609,Z1609⟩,⟨(R Z2503 u128 128),Z6048,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3674,Z7013,Z3674,Z3674⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3758,Z7068,(R u65 Z19 65)⟩,⟨Z804,(R Z4929 u109 109),Z804,Z804⟩,⟨Z1706,(R (R Z5480 u63 63) u127 127),Z1706,Z1706⟩,⟨(R u52 Z2623 52),Z6124,(R u52 Z2623 52),(R u52 Z2623 52)⟩⟩,⟨⟨Z268,Z4136,Z7364,Z268⟩,⟨(R u52 Z986 52),Z5066,(R u52 Z986 52),(R u52 Z986 52)⟩,⟨Z1924,Z5608,Z1924,Z1924⟩,⟨(R u52 Z2884 52),Z6392,(R u52 Z2884 52),(R u52 Z2884 52)⟩⟩,⟨⟨(R u76 Z470 76),(R Z4346 u114 114),Z7769,(R u76 Z470 76)⟩,⟨(R u57 Z1239 57),Z5206,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2123 121),(R Z5776 u114 114),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u126 Z3197 126),Z6656,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z654,(R (R Z4618 u63 63) u127 127),Z654,Z654⟩,⟨Z1459,(R Z5346 u114 114),Z1459,Z1459⟩,⟨Z2308,(R (R Z5870 u63 63) u127 127),Z2308,Z2308⟩,⟨Z3498,Z6877,Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z35,Z3829,Z7174,Z35⟩,⟨(R u65 Z856 65),Z4955,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1764 u100 100) u114 114),(R (R Z5502 u63 63) u127 127),(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨(R u52 (R u36 Z2672 36) 52),Z6199,(R u52 (R u36 Z2672 36) 52),(R u52 (R u36 Z2672 36) 52)⟩⟩,⟨⟨(R u7 Z305 7),Z4203,Z7463,(R u7 Z305 7)⟩,⟨Z1048,(R Z5096 u114 114),Z1048,Z1048⟩,⟨Z1963,Z5636,Z1963,Z1963⟩,⟨(R u121 Z2951 121),Z6446,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R Z515 u12 12),Z4393,Z7799,(R Z515 u12 12)⟩,⟨Z1305,Z5245,Z1305,Z1305⟩,⟨Z2187,(R (R (R Z5806 u63 63) u114 114) u127 127),Z2187,Z2187⟩,⟨Z3331,Z6733,Z3331,Z3331⟩⟩,⟨⟨(R Z701 u94 94),(R Z4652 u114 114),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u62 Z1510 62),(R Z5390 u109 109),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2406,Z5976,Z2406,Z2406⟩,⟨Z3570,Z6905,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3879,Z7259,(R u65 Z69 65)⟩,⟨Z907,(R Z4985 u114 114),Z907,Z907⟩,⟨(R u36 Z1823 36),(R (R Z5541 u63 63) u127 127),(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨Z2735,Z6264,Z2735,Z2735⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4251 u63 63) u127 127),Z7553,(R u7 Z339 7)⟩,⟨(R Z1101 u54 54),(R Z5140 u109 109),(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨(R u7 Z1992 7),(R (R Z5716 u63 63) u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6570,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u76 Z583 76),Z4444,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1358,(R (R (R Z5291 u63 63) u109 109) u127 127),Z1358,Z1358⟩,⟨Z2224,(R (R (R Z5831 u63 63) u109 109) u127 127),Z2224,Z2224⟩,⟨Z3386,Z6809,Z3386,Z3386⟩⟩,⟨⟨(R u71 Z736 71),Z4700,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1578 u63 63),(R (R Z5414 u63 63) u127 127),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2472,Z6016,Z2472,Z2472⟩,⟨Z3618,Z6941,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u76 Z181 76),(R Z4092 u109 109),Z7304,(R u76 Z181 76)⟩,⟨Z952,(R Z5034 u109 109),Z952,Z952⟩,⟨Z1871,(R (R Z5571 u63 63) u127 127),Z1871,Z1871⟩,⟨(R u126 Z2812 126),Z6324,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u1 Z398 1),Z4308,Z7618,(R u1 Z398 1)⟩,⟨(R u88 Z1219 88),(R Z5178 u114 114),(R u88 Z1219 88),(R u88 Z1219 88)⟩,⟨Z2072,(R (R Z5749 u63 63) u127 127),Z2072,Z2072⟩,⟨(R Z3069 u127 127),Z6612,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z615,Z4543,Z615,Z615⟩,⟨(R u28 Z1396 28),(R Z5319 u109 109),(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨Z2248,(R (R Z5852 u63 63) u127 127),Z2248,Z2248⟩,⟨Z3446,Z6856,Z3446,Z3446⟩⟩,⟨⟨(R Z783 u12 12),(R (R Z4731 u63 63) u127 127),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u88 Z1640 88),Z5438,(R u88 Z1640 88),(R u88 Z1640 88)⟩,⟨Z2507,Z6068,Z2507,Z2507⟩,⟨Z3689,Z7022,Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3778,Z7075,(R u65 Z23 65)⟩,⟨(R u1 Z817 1),(R (R Z4936 u63 63) u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1717,(R Z5486 u109 109),Z1717,Z1717⟩,⟨Z2656,Z6146,Z2656,Z2656⟩⟩,⟨⟨Z287,(R Z4167 u114 114),Z7377,Z287⟩,⟨(R u88 Z1002 88),Z5073,(R u88 Z1002 88),(R u88 Z1002 88)⟩,⟨Z1937,Z5613,Z1937,Z1937⟩,⟨(R u88 Z2920 88),Z6418,(R u88 Z2920 88),(R u88 Z2920 88)⟩⟩,⟨⟨(R u76 Z478 76),Z4352,Z7773,(R u76 Z478 76)⟩,⟨(R u121 Z1268 121),Z5220,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2145,(R (R Z5782 u63 63) u127 127),Z2145,Z2145⟩,⟨(R u126 Z3207 126),Z6672,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R Z675 u46 46),(R (R Z4628 u109 109) u114 114),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨Z1470,Z5350,Z1470,Z1470⟩,⟨(R Z2318 u46 46),Z5902,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3505,Z6887,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3839,Z7190,(R u1 Z39 1)⟩,⟨Z877,Z4964,Z877,Z877⟩,⟨(R u36 Z1773 36),Z5506,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u52 (R u36 Z2678 36) 52),Z6208,(R u52 (R u36 Z2678 36) 52),(R u52 (R u36 Z2678 36) 52)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4223 u109 109),Z7474,(R u7 Z314 7)⟩,⟨Z1067,Z5102,Z1067,Z1067⟩,⟨Z1969,(R Z5641 u114 114),Z1969,Z1969⟩,⟨(R u121 Z2955 121),Z6462,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u76 Z525 76),(R Z4400 u114 114),Z7822,(R u76 Z525 76)⟩,⟨(R (R Z1337 u92 92) u94 94),Z5266,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2198,(R (R Z5813 u63 63) u127 127),Z2198,Z2198⟩,⟨Z3352,Z6752,Z3352,Z3352⟩⟩,⟨⟨Z705,Z4668,Z705,Z705⟩,⟨(R u62 Z1518 62),(R (R (R Z5396 u63 63) u109 109) u127 127),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R Z2425 u63 63),Z5996,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3589,Z6920,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4052,Z7272,(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z914 u114 114),Z4989,(R Z914 u114 114),(R Z914 u114 114)⟩,⟨(R u36 Z1827 36),(R (R Z5550 u63 63) u127 127),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R Z2744 u54 54),Z6271,(R Z2744 u54 54),(R Z2744 u54 54)⟩⟩,⟨⟨(R u71 Z362 71),Z4263,Z7571,(R u71 Z362 71)⟩,⟨(R u88 Z1106 88),Z5153,(R u88 Z1106 88),(R u88 Z1106 88)⟩,⟨(R u7 Z1997 7),(R Z5728 u109 109),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6578,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R (R u76 Z593 76) u92 92),Z4464,(R (R u76 Z593 76) u92 92),(R (R u76 Z593 76) u92 92)⟩,⟨Z1379,(R Z5300 u114 114),Z1379,Z1379⟩,⟨Z2233,(R (R (R Z5836 u63 63) u109 109) u127 127),Z2233,Z2233⟩,⟨Z3415,Z6814,Z3415,Z3415⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4708 u63 63) u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1585,Z5418,Z1585,Z1585⟩,⟨Z2485,Z6029,Z2485,Z2485⟩,⟨Z3642,Z6974,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4100 u114 114),Z7320,(R u7 (R u1 Z195 1) 7)⟩,⟨Z967,(R Z5042 u114 114),Z967,Z967⟩,⟨Z1879,Z5577,Z1879,Z1879⟩,⟨Z2825,Z6340,Z2825,Z2825⟩⟩,⟨⟨(R u65 Z422 65),Z4313,Z7652,(R u65 Z422 65)⟩,⟨(R u88 Z1223 88),(R (R (R Z5182 u63 63) u114 114) u127 127),(R u88 Z1223 88),(R u88 Z1223 88)⟩,⟨(R (R Z2079 u100 100) u103 103),Z5754,(R (R Z2079 u100 100) u103 103),(R (R Z2079 u100 100) u103 103)⟩,⟨(R (R (R Z3119 u92 92) u116 116) u128 128),Z6618,(R (R (R Z3119 u92 92) u116 116) u128 128),(R (R (R Z3119 u92 92) u116 116) u128 128)⟩⟩,⟨⟨Z623,(R Z4559 u109 109),Z623,Z623⟩,⟨(R u28 Z1403 28),Z5325,(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨(R u36 Z2256 36),(R (R (R Z5856 u63 63) u114 114) u127 127),(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3454,Z6862,Z3454,Z3454⟩⟩,⟨⟨(R u76 Z790 76),Z4907,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R u1 Z1666 1),(R Z5456 u109 109),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2521 57),Z6076,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3713,Z7041,Z3713,Z3713⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3738,Z7056,(R u1 Z6 1)⟩,⟨(R u76 Z797 76),Z4917,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R u65 Z1694 65),Z5466,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2551 121),Z6092,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4114,Z7328,(R u71 (R u65 Z231 65) 71)⟩,⟨Z973,Z5049,Z973,Z973⟩,⟨Z1895,Z5584,Z1895,Z1895⟩,⟨(R Z2850 u63 63),Z6370,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨Z440,Z4330,Z7667,Z440⟩,⟨(R u88 Z1228 88),Z5190,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u57 Z2089 57),(R Z5766 u109 109),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6636,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z646,Z4584,Z646,Z646⟩,⟨(R u28 (R Z1415 u12 12) 28),Z5336,(R u28 (R Z1415 u12 12) 28),(R u28 (R Z1415 u12 12) 28)⟩,⟨Z2274,(R (R (R Z5862 u63 63) u114 114) u127 127),Z2274,Z2274⟩,⟨Z3471,Z6868,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3805,Z7101,(R u65 Z28 65)⟩,⟨(R u65 Z843 65),(R Z4946 u114 114),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1729,(R Z5494 u114 114),Z1729,Z1729⟩,⟨(R Z2662 u116 116),Z6160,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨Z294,Z4182,Z7394,Z294⟩,⟨Z1027,(R (R Z5087 u63 63) u127 127),Z1027,Z1027⟩,⟨Z1951,Z5623,Z1951,Z1951⟩,⟨(R u57 Z2943 57),Z6426,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z483,(R (R Z4366 u63 63) u127 127),Z7782,Z483⟩,⟨(R u121 Z1277 121),Z5233,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2162 u46 46),(R (R Z5788 u63 63) u127 127),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3320,Z6708,Z3320,Z3320⟩⟩,⟨⟨Z680,(R Z4640 u109 109),Z680,Z680⟩,⟨(R Z1496 u94 94),(R Z5376 u114 114),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u126 Z2391 126),Z5956,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3524,Z6894,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3868,Z7218,(R u65 Z62 65)⟩,⟨Z888,Z4975,Z888,Z888⟩,⟨(R (R Z1814 u100 100) u103 103),Z5517,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u52 (R u36 Z2683 36) 52),Z6232,(R u52 (R u36 Z2683 36) 52),(R u52 (R u36 Z2683 36) 52)⟩⟩,⟨⟨(R u71 Z324 71),Z4236,Z7533,(R u71 Z324 71)⟩,⟨(R Z1075 u87 87),(R (R Z5114 u63 63) u127 127),(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨Z1975,(R (R Z5649 u63 63) u127 127),Z1975,Z1975⟩,⟨(R u121 Z2960 121),Z6470,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z545,Z4414,Z545,Z545⟩,⟨(R u28 Z1346 28),(R Z5277 u109 109),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2208,(R (R Z5824 u109 109) u114 114),Z2208,Z2208⟩,⟨Z3373,Z6767,Z3373,Z3373⟩⟩,⟨⟨(R u7 Z716 7),(R Z4680 u114 114),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1555,(R Z5405 u114 114),Z1555,Z1555⟩,⟨(R (R (R Z2451 u103 103) u109 109) u127 127),Z6005,(R (R (R Z2451 u103 103) u109 109) u127 127),(R (R (R Z2451 u103 103) u109 109) u127 127)⟩,⟨Z3609,Z6928,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4072,Z7294,(R u71 (R u65 Z125 65) 71)⟩,⟨Z938,Z5010,Z938,Z938⟩,⟨(R u52 (R u36 Z1832 36) 52),(R Z5559 u109 109),(R u52 (R u36 Z1832 36) 52),(R u52 (R u36 Z1832 36) 52)⟩,⟨Z2767,Z6292,Z2767,Z2767⟩⟩,⟨⟨(R u71 Z367 71),Z4279,Z7598,(R u71 Z367 71)⟩,⟨(R Z1127 u94 94),(R (R Z5164 u63 63) u127 127),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u36 Z2041 36),(R (R Z5737 u63 63) u127 127),(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R u57 Z3034 57),Z6592,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R (R u76 Z598 76) u92 92),Z4519,(R (R u76 Z598 76) u92 92),(R (R u76 Z598 76) u92 92)⟩,⟨(R Z1388 u92 92),(R (R Z5309 u63 63) u127 127),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2240,Z5844,Z2240,Z2240⟩,⟨Z3425,Z6823,Z3425,Z3425⟩⟩,⟨⟨Z754,(R (R Z4719 u63 63) u127 127),Z754,Z754⟩,⟨(R (R Z1604 u87 87) u127 127),Z5427,(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,⟨Z2495,Z6040,Z2495,Z2495⟩,⟨Z3661,Z7006,Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3754,Z7062,(R u1 Z16 1)⟩,⟨(R u76 Z801 76),Z4921,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R u65 Z1701 65),(R (R Z5472 u63 63) u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u52 Z2619 52),Z6111,(R u52 Z2619 52),(R u52 Z2619 52)⟩⟩,⟨⟨Z259,Z4128,Z7339,Z259⟩,⟨(R u52 Z980 52),Z5054,(R u52 Z980 52),(R u52 Z980 52)⟩,⟨(R (R Z1921 u103 103) u109 109),(R Z5602 u114 114),(R (R Z1921 u103 103) u109 109),(R (R Z1921 u103 103) u109 109)⟩,⟨(R (R (R Z2876 u87 87) u103 103) u127 127),Z6380,(R (R (R Z2876 u87 87) u103 103) u127 127),(R (R (R Z2876 u87 87) u103 103) u127 127)⟩⟩,⟨⟨(R Z462 u12 12),(R Z4340 u109 109),Z7675,(R Z462 u12 12)⟩,⟨(R u88 (R Z1233 u87 87) 88),Z5197,(R u88 (R Z1233 u87 87) 88),(R u88 (R Z1233 u87 87) 88)⟩,⟨(R u121 Z2112 121),(R (R Z5773 u63 63) u127 127),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u62 Z3183 62),Z6650,(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩,⟨⟨(R Z651 u109 109),Z4595,(R Z651 u109 109),(R Z651 u109 109)⟩,⟨Z1447,Z5342,Z1447,Z1447⟩,⟨(R u76 Z2284 76),(R (R Z5867 u63 63) u127 127),(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3489,Z6873,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3823,Z7142,(R u65 Z32 65)⟩,⟨(R u65 Z851 65),(R (R Z4951 u63 63) u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1760 u100 100),(R (R (R Z5498 u63 63) u114 114) u127 127),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u52 Z2667 52),Z6180,(R u52 Z2667 52),(R u52 Z2667 52)⟩⟩,⟨⟨Z298,(R (R Z4188 u63 63) u127 127),Z7453,Z298⟩,⟨Z1044,Z5092,Z1044,Z1044⟩,⟨Z1959,(R (R (R Z5631 u63 63) u109 109) u127 127),Z1959,Z1959⟩,⟨(R u57 Z2948 57),Z6432,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z491,Z4380,Z7791,Z491⟩,⟨(R u28 Z1291 28),(R Z5241 u114 114),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2183,(R (R (R Z5795 u63 63) u109 109) u127 127),Z2183,Z2183⟩,⟨Z3324,Z6718,Z3324,Z3324⟩⟩,⟨⟨Z693,(R (R (R Z4647 u63 63) u109 109) u127 127),Z693,Z693⟩,⟨(R u62 Z1504 62),(R Z5382 u109 109),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2401,Z5970,Z2401,Z2401⟩,⟨Z3534,Z6898,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3876,Z7232,(R u65 Z66 65)⟩,⟨Z901,Z4981,Z901,Z901⟩,⟨(R u36 Z1820 36),(R Z5536 u114 114),(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨Z2719,Z6245,Z2719,Z2719⟩⟩,⟨⟨(R u7 Z335 7),Z4246,Z7546,(R u7 Z335 7)⟩,⟨Z1084,Z5123,Z1084,Z1084⟩,⟨(R u7 Z1986 7),Z5712,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2964 121),Z6480,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u76 Z577 76),Z4428,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u28 Z1351 28),(R Z5288 u109 109),(R u28 Z1351 28),(R u28 Z1351 28)⟩,⟨Z2220,(R Z5828 u109 109),Z2220,Z2220⟩,⟨Z3382,Z6793,Z3382,Z3382⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R Z4691 u63 63) u114 114) u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1565,Z5410,Z1565,Z1565⟩,⟨Z2459,Z6010,Z2459,Z2459⟩,⟨Z3614,Z6938,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u36 Z157 36),Z4084,Z7300,(R u36 Z157 36)⟩,⟨Z943,(R (R Z5028 u63 63) u127 127),Z943,Z943⟩,⟨(R u36 Z1836 36),(R (R (R Z5565 u63 63) u109 109) u127 127),(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R u126 Z2800 126),Z6316,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨Z387,Z4296,Z7606,Z387⟩,⟨(R u7 Z1146 7),(R Z5172 u114 114),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2054,Z5744,Z2054,Z2054⟩,⟨(R u121 Z3058 121),Z6606,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z606,Z4536,Z606,Z606⟩,⟨(R Z1392 u92 92),Z5313,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u36 Z2244 36),(R (R Z5849 u63 63) u127 127),(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨Z3441,Z6850,Z3441,Z3441⟩⟩,⟨⟨(R Z779 u12 12),(R (R Z4726 u63 63) u127 127),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u28 Z1612 28),Z5434,(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨(R Z2504 u128 128),Z6052,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3675,Z7015,Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3759,Z7070,(R u65 Z20 65)⟩,⟨Z808,(R Z4931 u114 114),Z808,Z808⟩,⟨Z1712,(R Z5481 u109 109),Z1712,Z1712⟩,⟨Z2632,Z6136,Z2632,Z2632⟩⟩,⟨⟨Z269,Z4139,Z7366,Z269⟩,⟨(R u52 (R u28 Z990 28) 52),(R Z5067 u114 114),(R u52 (R u28 Z990 28) 52),(R u52 (R u28 Z990 28) 52)⟩,⟨Z1925,Z5610,Z1925,Z1925⟩,⟨(R (R (R Z2902 u24 24) u54 54) u64 64),Z6400,(R (R (R Z2902 u24 24) u54 54) u64 64),(R (R (R Z2902 u24 24) u54 54) u64 64)⟩⟩,⟨⟨Z472,(R Z4347 u114 114),Z7770,Z472⟩,⟨(R u57 Z1242 57),(R (R Z5207 u63 63) u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2125 121),(R Z5777 u114 114),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u126 Z3198 126),Z6660,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z655,(R (R Z4620 u63 63) u127 127),Z655,Z655⟩,⟨Z1461,Z5347,Z1461,Z1461⟩,⟨Z2310,(R (R Z5871 u63 63) u127 127),Z2310,Z2310⟩,⟨Z3500,Z6884,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3830,Z7175,(R u1 Z36 1)⟩,⟨Z859,(R Z4958 u109 109),Z859,Z859⟩,⟨Z1765,Z5503,Z1765,Z1765⟩,⟨(R u52 (R u36 Z2674 36) 52),Z6200,(R u52 (R u36 Z2674 36) 52),(R u52 (R u36 Z2674 36) 52)⟩⟩,⟨⟨(R u7 Z306 7),Z4211,Z7464,(R u7 Z306 7)⟩,⟨Z1049,Z5098,Z1049,Z1049⟩,⟨Z1965,(R (R Z5637 u63 63) u127 127),Z1965,Z1965⟩,⟨(R u121 Z2952 121),Z6448,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R Z518 u12 12),Z4396,Z7808,(R Z518 u12 12)⟩,⟨Z1313,(R (R Z5246 u63 63) u127 127),Z1313,Z1313⟩,⟨Z2188,Z5809,Z2188,Z2188⟩,⟨Z3335,Z6735,Z3335,Z3335⟩⟩,⟨⟨(R Z702 u94 94),Z4659,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u62 Z1513 62),(R (R Z5391 u109 109) u114 114),(R u62 Z1513 62),(R u62 Z1513 62)⟩,⟨Z2408,Z5980,Z2408,Z2408⟩,⟨Z3581,Z6911,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3881,Z7261,(R u65 Z70 65)⟩,⟨Z911,Z4986,Z911,Z911⟩,⟨(R u52 (R u36 Z1824 36) 52),(R Z5545 u114 114),(R u52 (R u36 Z1824 36) 52),(R u52 (R u36 Z1824 36) 52)⟩,⟨Z2738,Z6268,Z2738,Z2738⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4252 u63 63) u127 127),Z7554,(R u7 Z341 7)⟩,⟨(R (R Z1102 u24 24) u54 54),Z5146,(R (R Z1102 u24 24) u54 54),(R (R Z1102 u24 24) u54 54)⟩,⟨(R u7 Z1993 7),(R Z5717 u109 109),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6572,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u76 Z585 76),Z4452,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1359,Z5296,Z1359,Z1359⟩,⟨Z2226,(R Z5833 u109 109),Z2226,Z2226⟩,⟨Z3388,Z6811,Z3388,Z3388⟩⟩,⟨⟨(R u71 Z739 71),Z4702,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1579 u63 63),Z5415,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6020,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3619,Z6953,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u76 Z184 76),Z4096,Z7306,(R u76 Z184 76)⟩,⟨Z958,(R (R (R Z5035 u63 63) u109 109) u127 127),Z958,Z958⟩,⟨Z1873,(R Z5573 u114 114),Z1873,Z1873⟩,⟨(R u126 Z2813 126),Z6326,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z4310 u63 63) u127 127),Z7619,(R u1 Z405 1)⟩,⟨(R u88 Z1220 88),(R Z5179 u114 114),(R u88 Z1220 88),(R u88 Z1220 88)⟩,⟨Z2076,Z5750,Z2076,Z2076⟩,⟨Z3071,Z6614,Z3071,Z3071⟩⟩,⟨⟨Z618,Z4548,Z618,Z618⟩,⟨(R u28 Z1398 28),Z5322,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R u36 Z2250 36),(R Z5853 u114 114),(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3447,Z6857,Z3447,Z3447⟩⟩,⟨⟨(R u76 Z785 76),(R (R Z4732 u63 63) u127 127),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R (R (R Z1655 u92 92) u94 94) u128 128),Z5440,(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R Z1655 u92 92) u94 94) u128 128)⟩,⟨(R u57 Z2509 57),Z6070,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3707,Z7023,Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3780,Z7076,(R u65 Z24 65)⟩,⟨(R u1 Z823 1),Z4939,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1720,(R (R (R Z5487 u63 63) u109 109) u127 127),Z1720,Z1720⟩,⟨Z2658,Z6148,Z2658,Z2658⟩⟩,⟨⟨Z288,(R Z4168 u114 114),Z7379,Z288⟩,⟨(R u88 Z1008 88),Z5075,(R u88 Z1008 88),(R u88 Z1008 88)⟩,⟨(R (R Z1945 u46 46) u54 54),Z5615,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R (R Z2925 u116 116) u128 128),Z6420,(R (R Z2925 u116 116) u128 128),(R (R Z2925 u116 116) u128 128)⟩⟩,⟨⟨(R u76 Z479 76),Z4356,Z7776,(R u76 Z479 76)⟩,⟨(R u121 Z1270 121),(R (R Z5221 u63 63) u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2151,Z5784,Z2151,Z2151⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),Z6676,(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩⟩,⟨⟨(R Z676 u46 46),(R Z4632 u109 109),(R Z676 u46 46),(R Z676 u46 46)⟩,⟨Z1471,(R (R Z5351 u63 63) u127 127),Z1471,Z1471⟩,⟨(R Z2320 u46 46),Z5906,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3517,Z6888,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3841,Z7193,(R u1 Z40 1)⟩,⟨Z879,(R (R Z4965 u63 63) u127 127),Z879,Z879⟩,⟨Z1777,(R (R Z5507 u63 63) u127 127),Z1777,Z1777⟩,⟨(R u52 Z2679 52),Z6210,(R u52 Z2679 52),(R u52 Z2679 52)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4224 u109 109),Z7495,(R u7 Z316 7)⟩,⟨(R Z1070 u87 87),(R Z5107 u109 109),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨Z1971,(R (R (R Z5642 u63 63) u114 114) u127 127),Z1971,Z1971⟩,⟨(R u121 Z2956 121),Z6464,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u76 Z526 76),Z4404,Z7823,(R u76 Z526 76)⟩,⟨(R Z1339 u94 94),(R (R Z5267 u63 63) u127 127),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2200,Z5814,Z2200,Z2200⟩,⟨Z3353,Z6755,Z3353,Z3353⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4670 u63 63) u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u62 Z1519 62),Z5399,(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R Z2427 u63 63),Z5998,(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3595,Z6923,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4056,Z7275,(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z915 u114 114),(R (R Z4990 u63 63) u127 127),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R u52 (R u36 Z1828 36) 52),Z5552,(R u52 (R u36 Z1828 36) 52),(R u52 (R u36 Z1828 36) 52)⟩,⟨Z2749,Z6272,Z2749,Z2749⟩⟩,⟨⟨(R u88 (R u71 Z363 71) 88),Z4264,Z7572,(R u88 (R u71 Z363 71) 88)⟩,⟨(R u88 Z1114 88),Z5155,(R u88 Z1114 88),(R u88 Z1114 88)⟩,⟨Z2030,(R Z5730 u109 109),Z2030,Z2030⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6579,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u76 Z594 76),(R (R Z4466 u63 63) u127 127),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1381,(R Z5301 u114 114),Z1381,Z1381⟩,⟨Z2236,(R (R (R Z5837 u63 63) u109 109) u127 127),Z2236,Z2236⟩,⟨Z3417,Z6815,Z3417,Z3417⟩⟩,⟨⟨(R u71 Z746 71),Z4711,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1591,Z5420,Z1591,Z1591⟩,⟨Z2487,Z6030,Z2487,Z2487⟩,⟨Z3644,Z6976,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4102,Z7323,(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z968 u87 87),(R Z5044 u114 114),(R Z968 u87 87),(R Z968 u87 87)⟩,⟨Z1885,Z5579,Z1885,Z1885⟩,⟨Z2826,Z6348,Z2826,Z2826⟩⟩,⟨⟨(R u65 Z424 65),Z4316,Z7653,(R u65 Z424 65)⟩,⟨(R u88 Z1224 88),Z5185,(R u88 Z1224 88),(R u88 Z1224 88)⟩,⟨(R Z2080 u103 103),Z5757,(R Z2080 u103 103),(R Z2080 u103 103)⟩,⟨(R (R Z3120 u92 92) u128 128),Z6620,(R (R Z3120 u92 92) u128 128),(R (R Z3120 u92 92) u128 128)⟩⟩,⟨⟨Z624,Z4564,Z624,Z624⟩,⟨(R u28 Z1405 28),(R (R Z5326 u63 63) u127 127),(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨(R u36 Z2259 36),(R Z5858 u114 114),(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3456,Z6863,Z3456,Z3456⟩⟩,⟨⟨(R u76 Z791 76),Z4908,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R u1 Z1672 1),Z5459,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2544 121),Z6077,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3716,Z7044,Z3716,Z3716⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39093 ok39093)
