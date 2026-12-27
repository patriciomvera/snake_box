import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s20382 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 125358553464916) (lf 155653) (lf 155653)) (node (lf 97318390292621) (lf 999903577189777470) (lf 97318390292621) (lf 97318390292621)) (lf 15101304989) (lf 3178833)) (node (node (lf 9731940489) (lf 1130496974890811412) (lf 9731940489) (lf 9731940489)) (lf 33539064422427) (lf 131407143297191) (lf 94568469331996)) (node (node (lf 10404224882845128286226) (lf 1130512369530224682) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 12027736550504854511682) (lf 2007267) (lf 8412535047308448284716)) (node (node (lf 15235080355) (lf 7305577262904345001996) (lf 15235080355) (lf 15235080355)) (lf 102762974726246480931749908) (lf 3162371) (lf 123157785346106))) (node (node (node (lf 2483101701) (lf 9150621006130030886998) (lf 2483101701) (lf 2483101701)) (lf 91882494582086001678942224) (lf 1843297) (lf 3490145)) (node (node (lf 10403111059) (lf 1130525562327777302) (lf 10403111059) (lf 10403111059)) (lf 4094074909) (lf 13282160193960349040680) (lf 126454307012636)) (node (node (lf 85837127663781805736230924) (lf 138001460625470) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 118760544960648) (lf 2007221) (lf 8855464070661142249516)) (node (node (lf 127005875298467) (lf 7969849200743446724620) (lf 127005875298467) (lf 127005875298467)) (lf 52232641470535) (lf 3162383) (lf 125358553464916))) (node (node (node (lf 11342520453) (lf 1130494775062216712) (lf 11342520453) (lf 11342520453)) (lf 4094074901) (lf 843875) (lf 3408241)) (node (node (lf 117110136348821) (lf 137999446999072) (lf 117110136348821) (lf 117110136348821)) (lf 12819316894) (lf 16175177957) (lf 9150593952646429409308)) (node (node (lf 2080595991) (lf 138004682850378) (lf 2080595991) (lf 2080595991)) (lf 1062970472097464460) (lf 13872496543863466164312) (lf 7896161325630509187124)) (node (node (lf 2751766537) (lf 8191327230915257237530) (lf 2751766537) (lf 2751766537)) (lf 9076798002144061571222) (lf 3162407) (lf 126458870415456))) (node (node (node (lf 1216014783430770704) (lf 720652914045222924) (lf 1216014783430770704) (lf 1216014783430770704)) (lf 135252212498582) (lf 134155788370116) (lf 3441021)) (node (node (lf 2214780949) (lf 138002265882660) (lf 2214780949) (lf 2214780949)) (lf 11953940561512599404548) (lf 1657386792527921232) (lf 8265060171711282511912)) (node (node (lf 8191210140627843104918) (lf 8191075019440519381000) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 62128917192783) (lf 2105581) (lf 136351656640566)) (node (node (lf 10994520702001000833058) (lf 972874282441244708) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 136903762043093) (lf 3195197) (lf 131955086458956)))) (node (node (node (node (lf 548883) (lf 8855446078252865290324) (lf 548883) (lf 548883)) (node (lf 8707709976289488486540) (lf 999903577860980798) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 1826911) (lf 3342673)) (node (node (lf 11879456905) (lf 1130514567077117972) (lf 11879456905) (lf 11879456905)) (lf 32439015923739) (lf 1108012517094375590) (lf 100066027552796)) (node (node (lf 102814874558611) (lf 1130525563669954602) (lf 102814874558611) (lf 102814874558611)) (lf 15503843527) (lf 2023635) (lf 1409068)) (node (node (lf 55528894308389) (lf 8191020978444014092300) (lf 55528894308389) (lf 55528894308389)) (lf 117112149942421) (lf 3318163) (lf 9150611983537613340730))) (node (node (node (lf 4630618117) (lf 136354743648356) (lf 4630618117) (lf 4630618117)) (lf 132503030833321) (lf 53332287299617) (lf 3424613)) (node (node (lf 1220629) (lf 137999044345882) (lf 1220629) (lf 1220629)) (lf 12685107373) (lf 199018853187658) (lf 112160655638556)) (node (node (lf 88521223348365) (lf 130854635348030) (lf 88521223348365) (lf 88521223348365)) (lf 1486230763086635074) (lf 974951) (lf 102266661453876)) (node (node (lf 126456052375714) (lf 8191075026037589147668) (lf 126456052375714) (lf 126456052375714)) (lf 122610110882003) (lf 3293455) (lf 1753174))) (node (node (node (lf 9887652997286160605188) (lf 1130512367248523272) (lf 9887652997286160605188) (lf 9887652997286160605188)) (lf 134153036538004) (lf 15369789635) (lf 3473779)) (node (node (lf 954862087049461892) (lf 855771897982861344) (lf 954862087049461892) (lf 954862087049461892)) (lf 4765294659) (lf 15906676909) (lf 102265856147496)) (node (node (lf 6375596055) (lf 138004682965080) (lf 6375596055) (lf 6375596055)) (lf 5436465223) (lf 136905708437720) (lf 123157382692916)) (node (node (lf 7046832169) (lf 792721502327144480) (lf 7046832169) (lf 7046832169)) (lf 53332287348821) (lf 3326247) (lf 131956697071716))) (node (node (node (lf 13825720464) (lf 1130496974353940492) (lf 13825720464) (lf 13825720464)) (lf 450601) (lf 57731273482311) (lf 3359103)) (node (node (lf 270359) (lf 1130496976098770982) (lf 270359) (lf 270359)) (lf 15369609413) (lf 132507124990128) (lf 8412670153098246389800)) (node (node (lf 53328528777233) (lf 6494019600652427411464) (lf 53328528777233) (lf 53328528777233)) (lf 12396716473473078771728) (lf 2007261) (lf 9150611981338590085174)) (node (node (lf 12483657899) (lf 999903577189629988) (lf 12483657899) (lf 12483657899)) (lf 16711885013) (lf 3547567) (lf 8855446073854818779212)))) (node (node (node (node (lf 1335429) (lf 9150666041026793046100) (lf 1335429) (lf 1335429)) (node (lf 3288719399) (lf 999917870841004112) (lf 3288719399) (lf 3288719399)) (lf 123710025162959) (lf 3490133)) (node (node (lf 1543675923) (lf 137998775910422) (lf 1543675923) (lf 1543675923)) (lf 1126004373065261210) (lf 66527500755045) (lf 102265050841116)) (node (node (lf 102265185853586) (lf 1130512369932877872) (lf 102265185853586) (lf 102265185853586)) (lf 1035945575865442498) (lf 1126035163149254866) (lf 136350985551916)) (node (node (lf 10846928735012546469922) (lf 972854491231846412) (lf 10846928735012546469922) (lf 10846928735012546469922)) (lf 9003002018649834406036) (lf 3227913) (lf 123158993305676))) (node (node (node (lf 13221568645) (lf 138001460928574) (lf 13221568645) (lf 13221568645)) (lf 131953275011240) (lf 1153045214564942040) (lf 3457383)) (node (node (lf 5704687637) (lf 1130507970409906202) (lf 5704687637) (lf 5704687637)) (lf 12684992669) (lf 893005) (lf 116558702215196)) (node (node (lf 8117414157133615939724) (lf 1130514570432561222) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 13826089154) (lf 16712130775) (lf 117659824472116)) (node (node (lf 57727112241189) (lf 8191075027137100775446) (lf 57727112241189) (lf 57727112241189)) (lf 122610110881943) (lf 3293463) (lf 131955757547606))) (node (node (node (lf 112711552966797) (lf 1130525561388253192) (lf 112711552966797) (lf 112711552966797)) (lf 4228309015) (lf 1035953273856082082) (lf 3424633)) (node (node (lf 100615985488019) (lf 137999447359520) (lf 100615985488019) (lf 100615985488019)) (lf 13624713411) (lf 16108085478) (lf 117659019165736)) (node (node (lf 12819112095) (lf 16846274664) (lf 12819112095) (lf 12819112095)) (lf 6375989319) (lf 892989) (lf 102266795671606)) (node (node (lf 96768366002312) (lf 7969849211738563002400) (lf 96768366002312) (lf 96768366002312)) (lf 6510288983) (lf 3522861) (lf 136355548954736))) (node (node (node (lf 3288473613) (lf 1130514566540247052) (lf 3288473613) (lf 3288473613)) (lf 8120606761) (lf 65427854647335) (lf 3473791)) (node (node (lf 729111) (lf 1130514568285077542) (lf 729111) (lf 729111)) (lf 15369543813) (lf 974965) (lf 9150548923247225389096)) (node (node (lf 123156108132508) (lf 5682263784414951669772) (lf 123156108132508) (lf 123156108132508)) (lf 14430150867) (lf 9445858999802391134396) (lf 117660227125306)) (node (node (lf 26941055131685) (lf 792726999885283370) (lf 26941055131685) (lf 26941055131685)) (lf 6510321749) (lf 3211591) (lf 9150611993433217990732)))) (node (node (node (node (lf 1597603) (lf 136353804124246) (lf 1597603) (lf 1597603)) (lf 4228243495) (lf 123160269340830) (lf 3277151)) (node (node (lf 5570256915) (lf 1130507970141470742) (lf 5570256915) (lf 5570256915)) (lf 4094124085) (lf 66528037642341) (lf 117658213859356)) (node (node (lf 33537319477275) (lf 138004682637360) (lf 33537319477275) (lf 33537319477275)) (lf 14564237449) (lf 958517) (lf 8265096202707324796972)) (node (node (lf 10847144912193109418018) (lf 7969786150348663422988) (lf 10847144912193109418018) (lf 10847144912193109418018)) (lf 1761367) (lf 3195149) (lf 136353133035596))) (node (node (node (lf 882786900221427845) (lf 1130484879457419272) (lf 882786900221427845) (lf 882786900221427845)) (lf 3959873587) (lf 1153045214430691488) (lf 3441003)) (node (node (lf 117108525670547) (lf 137999044706330) (lf 117108525670547) (lf 117108525670547)) (lf 4228309039) (lf 7584194605) (lf 9150539909450900865052)) (node (node (lf 2214846491) (lf 138004682817606) (lf 2214846491) (lf 2214846491)) (lf 59928820162635) (lf 16577650871) (lf 126455917625396)) (node (node (lf 2751782921) (lf 1071961174985654294) (lf 2751782921) (lf 2751782921)) (lf 122609976631447) (lf 3277083) (lf 1884262))) (node (node (node (lf 918828892453707908) (lf 1103463281961631756) (lf 918828892453707908) (lf 918828892453707908)) (lf 135801968320663) (lf 107598678076773038304280612) (lf 3219847)) (node (node (lf 117658348609682) (lf 138000118136868) (lf 117658348609682) (lf 117658348609682)) (lf 14161633475) (lf 16040902862) (lf 126455112319016)) (node (node (lf 14966579355) (lf 6493884492663606050824) (lf 14966579355) (lf 14966579355)) (lf 14966972615) (lf 2056429) (lf 123157516910646)) (node (node (lf 1400875) (lf 972865487422292000) (lf 1400875) (lf 1400875)) (lf 8120901717) (lf 3424565) (lf 8855392030659290234956))) (node (node (node (lf 5435957257) (lf 1130488178797658132) (lf 5435957257) (lf 5435957257)) (lf 1531963) (lf 131407143526567) (lf 7822176177757792567324)) (node (node (lf 270345) (lf 138004682555430) (lf 270345) (lf 270345)) (lf 1468220762757849154) (lf 679987) (lf 98967589650476)) (node (node (lf 2617548835) (lf 6272559594774731063308) (lf 2617548835) (lf 2617548835)) (lf 14430134419) (lf 210014640521278) (lf 126456320278586)) (node (node (lf 24741897609229) (lf 1071975470381858864) (lf 24741897609229) (lf 24741897609229)) (lf 6241820701) (lf 3342663) (lf 8265105231896812109908))))) (node (node (node (node (node (lf 286725) (lf 136353669906516) (lf 286725) (lf 286725)) (node (lf 846773498580123788) (lf 8191327250706466537534) (lf 846773498580123788) (lf 846773498580123788)) (lf 14832804045) (lf 3211601)) (node (node (lf 10805715085) (lf 1130507970007253012) (lf 10805715085) (lf 10805715085)) (lf 34638576115755) (lf 1108016365720846534) (lf 98966515908636)) (node (node (lf 1270031589472165906) (lf 1130514568553513002) (lf 1270031589472165906) (lf 1270031589472165906)) (lf 14430036163) (lf 2007251) (lf 102266124582956)) (node (node (lf 15235113123) (lf 7453151215494289850380) (lf 15235113123) (lf 15235113123)) (lf 102762974726248130400518164) (lf 3187075) (lf 126456320278586))) (node (node (node (lf 4630585349) (lf 125359358771296) (lf 4630585349) (lf 4630585349)) (lf 11216124826914795126800) (lf 53332690018385) (lf 3514795)) (node (node (lf 14161207443) (lf 137998776467478) (lf 14161207443) (lf 14161207443)) (lf 4094009373) (lf 13282196222757368004648) (lf 131951865233436)) (node (node (lf 88521223397525) (lf 1130522266477199422) (lf 88521223397525) (lf 88521223397525)) (lf 14497136776) (lf 2023543) (lf 9150611975841031946284)) (node (node (lf 100066833784994) (lf 855760901994168332) (lf 100066833784994) (lf 100066833784994)) (lf 65427317907527) (lf 3211535) (lf 126458065109076))) (node (node (node (lf 11342585993) (lf 1130496974085505032) (lf 11342585993) (lf 11342585993)) (lf 3557072917) (lf 811075) (lf 3457393)) (node (node (lf 117110136283269) (lf 1130494776672829472) (lf 117110136283269) (lf 117110136283269)) (lf 12819284126) (lf 16175177933) (lf 94569274638376)) (node (node (lf 4228112411) (lf 138003608223824) (lf 4228112411) (lf 4228112411)) (lf 1062970472097415308) (lf 1153058410315284696) (lf 116560312827956)) (node (node (lf 7046766629) (lf 765699900402073632) (lf 7046766629) (lf 7046766629)) (lf 9076770979996205891734) (lf 3227943) (lf 131956428636256))) (node (node (node (lf 1302673) (lf 1130491476795719692) (lf 1302673) (lf 1302673)) (lf 1107989974220062870) (lf 1099008066820260036) (lf 3473789)) (node (node (lf 1543675913) (lf 16844980260) (lf 1543675913) (lf 1543675913)) (lf 14295802051) (lf 1657386792527921200) (lf 8412634124301227360296)) (node (node (lf 1318945) (lf 747672307484622856) (lf 1318945) (lf 1318945)) (lf 62128917192781) (lf 2105565) (lf 7822338321638029361206)) (node (node (lf 102815948431523) (lf 96764002959396) (lf 102815948431523) (lf 102815948431523)) (lf 15101272279) (lf 3277119) (lf 136353133035596)))) (node (node (node (node (lf 548899) (lf 9150593983432754987092) (lf 548899) (lf 548899)) (node (lf 1062952877763674252) (lf 130854635241534) (lf 1062952877763674252) (lf 1062952877763674252)) (lf 6510338135) (lf 3375445)) (node (node (lf 11879587985) (lf 138004682407956) (lf 11879587985) (lf 11879587985)) (lf 11584834534455804051498) (lf 1108016365720617126) (lf 7527091322972686172188)) (node (node (lf 86871888846994) (lf 138000118644778) (lf 86871888846994) (lf 86871888846994)) (lf 15503909063) (lf 2056419) (lf 125355869110316)) (node (node (lf 55528894341157) (lf 666609717644263436) (lf 55528894341157) (lf 55528894341157)) (lf 121510599237781) (lf 3350935) (lf 9150620990736868098106))) (node (node (node (lf 4630814725) (lf 9150612004428334268512) (lf 4630814725) (lf 4630814725)) (lf 132503030833297) (lf 12986944728738600517712) (lf 3457381)) (node (node (lf 46732801122323) (lf 1130494776270176282) (lf 46732801122323) (lf 46732801122323)) (lf 12685107357) (lf 199018853187626) (lf 8265060165114212745244)) (node (node (lf 6936696433977169445004) (lf 138004682752062) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 113263389532354) (lf 974935) (lf 102266661453876)) (node (node (lf 1384489) (lf 1071961174851436564) (lf 1384489) (lf 1384489)) (lf 119311441748167) (lf 3326223) (lf 123159664394326))) (node (node (node (lf 9887797112474236461060) (lf 1130514566271811592) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 16376045716) (lf 15369789603) (lf 3252619)) (node (node (lf 954862087519248516) (lf 1130507970812559392) (lf 954862087519248516) (lf 954862087519248516)) (lf 5033730115) (lf 15906480301) (lf 9150422822457658785832)) (node (node (lf 6375858207) (lf 138003608305758) (lf 6375858207) (lf 6375858207)) (lf 6376005711) (lf 140754200461528) (lf 126455917625396)) (node (node (lf 57727649128457) (lf 7231979448788838760480) (lf 57727649128457) (lf 57727649128457)) (lf 66526426882133) (lf 3195179) (lf 136354743648356))) (node (node (node (lf 1187857) (lf 1130500272888872972) (lf 1187857) (lf 1187857)) (lf 8120623145) (lf 65427989127239) (lf 3383707)) (node (node (lf 5972959255) (lf 1130500274633703462) (lf 5972959255) (lf 5972959255)) (lf 13758931077) (lf 1153054011731837104) (lf 9150539916047970631720)) (node (node (lf 6509830161) (lf 1071961174046130184) (lf 6509830161) (lf 6509830161)) (lf 12396716473473078755344) (lf 1941725) (lf 9150620988537844842550)) (node (node (lf 102266125508770) (lf 104460584468516) (lf 102266125508770) (lf 102266125508770)) (lf 16711950553) (lf 3178821) (lf 9150593979034708475980)))) (node (node (node (node (lf 1597573) (lf 125358687682646) (lf 1597573) (lf 1597573)) (node (lf 4228259887) (lf 130856379940944) (lf 4228259887) (lf 4228259887)) (lf 123710025162911) (lf 3359063)) (node (node (lf 1812111379) (lf 1130494776001740822) (lf 1812111379) (lf 1812111379)) (lf 1126003273486385306) (lf 57731273498665) (lf 8264979100320919928860)) (node (node (lf 1286173) (lf 1130514568956166192) (lf 1286173) (lf 1286173)) (lf 14564253893) (lf 991349) (lf 8412634126500250615852)) (node (node (lf 10847144907794660253730) (lf 76972793561100) (lf 10847144907794660253730) (lf 10847144907794660253730)) (lf 9002984002601856041108) (lf 3293449) (lf 125358016593996))) (node (node (node (lf 10000375941) (lf 138001997799494) (lf 10000375941) (lf 10000375941)) (lf 1080961228892078224) (lf 1013431976714764448) (lf 3309929)) (node (node (lf 46732801187861) (lf 1130511268944838682) (lf 46732801187861) (lf 46732801187861)) (lf 1564735) (lf 892973) (lf 8265096193911231774748)) (node (node (lf 8117414155484147122316) (lf 138001997496390) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 1679437) (lf 16712130743) (lf 1474612)) (node (node (lf 3288670247) (lf 855766397941694486) (lf 3288670247) (lf 3288670247)) (lf 135804250415303) (lf 3162395) (lf 136353804124246))) (node (node (node (lf 774704907479523460) (lf 137997836943368) (lf 774704907479523460) (lf 774704907479523460)) (lf 3691307031) (lf 1876069) (lf 3449251)) (node (node (lf 118209782145171) (lf 1130525562998865952) (lf 118209782145171) (lf 118209782145171)) (lf 14161584323) (lf 131957436235982) (lf 1376296)) (node (node (lf 14966595743) (lf 5460866824533992112136) (lf 14966595743) (lf 14966595743)) (lf 13893198023) (lf 761917) (lf 116560447045686)) (node (node (lf 11812544678) (lf 8191210140623480274976) (lf 11812544678) (lf 11812544678)) (lf 8120901719) (lf 3178801) (lf 116561923440716))) (node (node (node (lf 5435957261) (lf 137998105182220) (lf 5435957261) (lf 5435957261)) (lf 991285) (lf 13208400238713586335782) (lf 3506559)) (node (node (lf 2214764553) (lf 137999850012710) (lf 2214764553) (lf 2214764553)) (lf 125908377182341) (lf 958547) (lf 123156577386536)) (node (node (lf 123156108132496) (lf 5903624713299868942348) (lf 123156108132496) (lf 123156108132496)) (lf 14295916739) (lf 7986733119) (lf 1523770)) (node (node (lf 33538393350187) (lf 1071953479746322474) (lf 33538393350187) (lf 33538393350187)) (lf 6510321741) (lf 3227975) (lf 8855473095452583051340)))) (node (node (node (node (lf 106663500726404) (lf 8412724221582542372950) (lf 106663500726404) (lf 106663500726404)) (lf 1450033) (lf 123160269275294) (lf 3318163)) (node (node (lf 10134659219) (lf 1130512368188047382) (lf 10134659219) (lf 10134659219)) (lf 4094124077) (lf 62129454227497) (lf 1277980)) (node (node (lf 51129505521691) (lf 1130511271360757822) (lf 51129505521691) (lf 51129505521691)) (lf 14497136836) (lf 2040053) (lf 9150539918246993887276)) (node (node (lf 100616656707747) (lf 792710507210866700) (lf 100616656707747) (lf 100616656707747)) (lf 52232775721031) (lf 3244301) (lf 117661971955796))) (node (node (node (lf 1122313) (lf 1130485978969063432) (lf 1122313) (lf 1122313)) (lf 1482805) (lf 1859683) (lf 3457387)) (node (node (lf 117110136283283) (lf 1130525562596212762) (lf 117110136283283) (lf 117110136283283)) (lf 11732412989545260630046) (lf 7315693645) (lf 125354795368476)) (node (node (lf 2214846487) (lf 138002265931850) (lf 2214846487) (lf 2214846487)) (lf 44535388921869) (lf 2039929) (lf 131953475846196)) (node (node (lf 7046766631) (lf 8191327228716233981974) (lf 7046766631) (lf 7046766631)) (lf 118211661586583) (lf 3326235) (lf 1966192))) (node (node (node (lf 385055) (lf 1130484879725854732) (lf 385055) (lf 385055)) (lf 104465886920854) (lf 107598678076771388835266596) (lf 3375485)) (node (node (lf 117659959222418) (lf 138000520839204) (lf 117659959222418) (lf 117659959222418)) (lf 15235375299) (lf 1974385) (lf 131952670539816)) (node (node (lf 12819095703) (lf 7010438362724686807048) (lf 12819095703) (lf 12819095703)) (lf 16040714439) (lf 2056413) (lf 125356540198966)) (node (node (lf 3154485291) (lf 792724797103849508) (lf 3154485291) (lf 3154485291)) (lf 8120967257) (lf 3211577) (lf 9150539935839179931724))) (node (node (node (lf 3288604689) (lf 720657312091734036) (lf 3288604689) (lf 3288604689)) (lf 34638710399027) (lf 127008828350631) (lf 8264898035527627112476)) (node (node (lf 729121) (lf 1130500274902138922) (lf 729121) (lf 729121)) (lf 1468229558850871362) (lf 13651122103079349665842) (lf 7527082324569524437036)) (node (node (lf 2885984291) (lf 6493920523659648335884) (lf 2885984291) (lf 2885984291)) (lf 963886882651390098) (lf 17249018097) (lf 131953878499386)) (node (node (lf 33538393350181) (lf 130853695717424) (lf 33538393350181) (lf 33538393350181)) (lf 6241755165) (lf 3162443) (lf 8855401042256591503444))))) (node (node (node (node (node (lf 548869) (lf 8412724220483030745172) (lf 548869) (lf 548869)) (node (lf 1062952877965025450) (lf 972881980096708670) (lf 1062952877965025450) (lf 1062952877965025450)) (lf 14832803997) (lf 3244369)) (node (node (lf 11879456909) (lf 1130511268542185492) (lf 11879456909) (lf 11879456909)) (lf 34638576115739) (lf 1108016365720846502) (lf 98966515908636)) (node (node (lf 1270046982769180699) (lf 138000118448170) (lf 1270046982769180699) (lf 1270046982769180699)) (lf 15503777987) (lf 2056439) (lf 112161729380396)) (node (node (lf 124256223805603) (lf 666609716033650700) (lf 124256223805603) (lf 124256223805603)) (lf 119311307530437) (lf 3252619) (lf 131953878499386))) (node (node (node (lf 1409392645) (lf 126458870415456) (lf 1409392645) (lf 1409392645)) (lf 11216124826914795094032) (lf 53332690018337) (lf 3375461)) (node (node (lf 14161240211) (lf 138004682424342) (lf 14161240211) (lf 14161240211)) (lf 11658617006051033448476) (lf 7315480619) (lf 136349911810076)) (node (node (lf 88521223397517) (lf 1130525565012131902) (lf 88521223397517) (lf 88521223397517)) (lf 14497120392) (lf 991351) (lf 9150620983040286703660)) (node (node (lf 126455112851618) (lf 8191327223218675843084) (lf 126455112851618) (lf 126455112851618)) (lf 52232641372183) (lf 3244303) (lf 131955623329876))) (node (node (node (lf 92368641532036) (lf 1130500272620437512) (lf 92368641532036) (lf 92368641532036)) (lf 93091568025196665124454420) (lf 811043) (lf 3482023)) (node (node (lf 954848892909928580) (lf 1130496975696117792) (lf 954848892909928580) (lf 954848892909928580)) (lf 105015844192414) (lf 16175177901) (lf 98967321215016)) (node (node (lf 6375596059) (lf 16845176912) (lf 6375596059) (lf 6375596059)) (lf 1695823) (lf 140754200477940) (lf 8486457135990288580660)) (node (node (lf 57727112224777) (lf 7010510433512864399392) (lf 57727112224777) (lf 57727112224777)) (lf 9076798001593970114710) (lf 3260711) (lf 136354475212896))) (node (node (node (lf 1695889) (lf 137998104821772) (lf 1695889) (lf 1695889)) (lf 450613) (lf 134156258156740) (lf 3506557)) (node (node (lf 188437) (lf 16845176868) (lf 188437) (lf 188437)) (lf 15369543875) (lf 1657386792527724592) (lf 7896161319033439420456)) (node (node (lf 6509830175) (lf 765686706262540296) (lf 6509830175) (lf 6509830175)) (lf 12396644407632502292496) (lf 2105533) (lf 117659958689846)) (node (node (lf 102266125508770) (lf 130853695258660) (lf 102266125508770) (lf 102266125508770)) (lf 16711885015) (lf 3309887) (lf 8412724216084984234060)))) (node (node (node (node (lf 1161964990027153412) (lf 9150611997831264501844) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 1062952877965025420) (lf 8191327255104513048646) (lf 1062952877965025420) (lf 1062952877965025420)) (lf 6510338079) (lf 3391829)) (node (node (lf 792721505079361672) (lf 1130488178931875862) (lf 792721505079361672) (lf 792721505079361672)) (lf 105015911211163) (lf 9076870067985174806694) (lf 7822239228152575868956)) (node (node (lf 102265185861787) (lf 138004682588202) (lf 102265185861787) (lf 102265185861787)) (lf 127008023044291) (lf 2056403) (lf 126455380754476)) (node (node (lf 88255274414891845003001860) (lf 1071938084570038284) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 119311307415701) (lf 3482023) (lf 116561923440716))) (node (node (node (lf 9463472261) (lf 9150621011627589025888) (lf 9463472261) (lf 9463472261)) (lf 132503030800529) (lf 12986944728738600517664) (lf 3506533)) (node (node (lf 3557007381) (lf 1130496975293464602) (lf 3557007381) (lf 3557007381)) (lf 12685058221) (lf 925805) (lf 8412634117704157593628)) (node (node (lf 8117288054694580748428) (lf 1130512371275055172) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 13826097355) (lf 974903) (lf 112162266251316)) (node (node (lf 2751782949) (lf 1071975468502810644) (lf 2751782949) (lf 2751782949)) (lf 119311441748119) (lf 3227927) (lf 125358687682646))) (node (node (node (lf 9887797121270329483268) (lf 137997836746760) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1499191) (lf 15504007363) (lf 3375481)) (node (node (lf 1237015) (lf 1130512368859136032) (lf 1237015) (lf 1237015)) (lf 5033746499) (lf 132507192058063) (lf 112161460944936)) (node (node (lf 10805829787) (lf 130856782831710) (lf 10805829787) (lf 10805829787)) (lf 5302214727) (lf 2056379) (lf 131953475846196)) (node (node (lf 7046766601) (lf 7305766425083811184672) (lf 7046766601) (lf 7046766601)) (lf 5973401685) (lf 3309867) (lf 131956831289446))) (node (node (node (lf 1140957193) (lf 1130507969470382092) (lf 1140957193) (lf 1140957193)) (lf 991287) (lf 57731273252903) (lf 3408255)) (node (node (lf 188425) (lf 1130507971215212582) (lf 188425) (lf 188425)) (lf 15369674949) (lf 140753663541424) (lf 8265105207707556298792)) (node (node (lf 88521290514576) (lf 1071975467697504264) (lf 88521290514576) (lf 88521290514576)) (lf 1728595) (lf 1941693) (lf 112162668904506)) (node (node (lf 12483649698) (lf 999917870841004068) (lf 12483649698) (lf 12483649698)) (lf 1117015867454570708) (lf 3195205) (lf 8486529206778466173004)))) (node (node (node (node (lf 1335443) (lf 126458199326806) (lf 1335443) (lf 1335443)) (node (lf 3154468903) (lf 999917871512141912) (lf 3154468903) (lf 3154468903)) (lf 123160269340878) (lf 3424599)) (node (node (lf 1812127763) (lf 1130496975025029142) (lf 1812127763) (lf 1812127763)) (lf 1126004372998013082) (lf 66528037642343) (lf 112160655638556)) (node (node (lf 18143888236565) (lf 138000521101360) (lf 18143888236565) (lf 18143888236565)) (lf 13356277897) (lf 958565) (lf 8855355984270085161004)) (node (node (lf 10847144912192706764834) (lf 7969759128750899150860) (lf 10847144912192706764834) (lf 10847144912192706764834)) (lf 9003002017000365523092) (lf 3326217) (lf 126457528238156))) (node (node (node (lf 13221601413) (lf 16845283408) (lf 13221601413) (lf 13221601413)) (lf 131953275011216) (lf 1153045214564941984) (lf 3359083)) (node (node (lf 46732801122309) (lf 1130512368456482842) (lf 46732801122309) (lf 46732801122309)) (lf 4228341815) (lf 7584194661) (lf 8412670146501176623132)) (node (node (lf 8117414157133615890572) (lf 1130525565549002822) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 44535388921925) (lf 16577781975) (lf 123157382692916)) (node (node (lf 26940786663433) (lf 8191210135125922136086) (lf 26940786663433) (lf 26940786663433)) (lf 119311441649815) (lf 3195163) (lf 1835104))) (node (node (node (lf 918820095555379332) (lf 138004682309640) (lf 918820095555379332) (lf 918820095555379332)) (lf 34638307581975) (lf 57731139018789) (lf 3506553)) (node (node (lf 118209782210711) (lf 138004682506272) (lf 118209782210711) (lf 118209782210711)) (lf 15235326147) (lf 16108085454) (lf 123156577386536)) (node (node (lf 10671579287) (lf 630578717038575624) (lf 10671579287) (lf 10671579287)) (lf 14966972619) (lf 1711431637323710524) (lf 117659958689846)) (node (node (lf 11342758024) (lf 855771897110446112) (lf 11342758024) (lf 11342758024)) (lf 66526963769429) (lf 3309873) (lf 8265096220299510841420))) (node (node (node (lf 2214731785) (lf 138004682342412) (lf 2214731785) (lf 2214731785)) (lf 991273) (lf 108203214755541699262988326) (lf 92369446043676)) (node (node (lf 270357) (lf 1130525563401519142) (lf 270357) (lf 270357)) (lf 8412670172895966150788) (lf 974931) (lf 8412724196293774934056)) (node (node (lf 123156108116112) (lf 666609713080860684) (lf 123156108116112) (lf 123156108116112)) (lf 14295916691) (lf 25636552798) (lf 123157785346106)) (node (node (lf 26941055131661) (lf 7231979454286396899370) (lf 26941055131661) (lf 26941055131661)) (lf 6510321693) (lf 3260743) (lf 9150621000632472748108)))) (node (node (node (node (lf 1089541) (lf 8855446079352376918102) (lf 1089541) (lf 1089541)) (lf 62125695672361) (lf 1008928926440472734) (lf 3375457)) (node (node (lf 10403094675) (lf 1130514567211335702) (lf 10403094675) (lf 10403094675)) (lf 4094124061) (lf 66527500738601) (lf 123155772080156)) (node (node (lf 15944730714125) (lf 1130512370872401982) (lf 15944730714125) (lf 15944730714125)) (lf 118760544960648) (lf 2007269) (lf 131952938975276)) (node (node (lf 127004935774371) (lf 1071953477733056524) (lf 127004935774371) (lf 127004935774371)) (lf 52232775720983) (lf 3293453) (lf 1736788))) (node (node (node (lf 1188972292932182020) (lf 1130488177992351752) (lf 1188972292932182020) (lf 1188972292932182020)) (lf 3557187605) (lf 6913040483) (lf 3285391)) (node (node (lf 99516339626117) (lf 137999044902938) (lf 99516339626117) (lf 99516339626117)) (lf 105015911309471) (lf 7315693613) (lf 136349911810076)) (node (node (lf 4228128799) (lf 1130525565817438282) (lf 4228128799) (lf 4228128799)) (lf 44535388872717) (lf 8121147497) (lf 136351522422836)) (node (node (lf 57727112241161) (lf 1071975468637028374) (lf 57727112241161) (lf 57727112241161)) (lf 122609976533143) (lf 3490077) (lf 2031736))) (node (node (node (lf 647199) (lf 1130485979237498892) (lf 647199) (lf 647199)) (lf 135252682399910) (lf 1099008066820260036) (lf 3391869)) (node (node (lf 117659959279767) (lf 138001460477988) (lf 117659959279767) (lf 117659959279767)) (lf 1613893) (lf 62129722695761) (lf 136350717116456)) (node (node (lf 14966579351) (lf 8191029983444245594120) (lf 14966579351) (lf 14966579351)) (lf 16040845519) (lf 2056381) (lf 126456051843126)) (node (node (lf 3959791659) (lf 972870983906312228) (lf 3959791659) (lf 3959791659)) (lf 123709622509781) (lf 3277113) (lf 117661435084876))) (node (node (node (lf 5436088337) (lf 1130491477332590612) (lf 5436088337) (lf 5436088337)) (lf 34638710399019) (lf 135805726941383) (lf 8412471988117571960860)) (node (node (lf 729097) (lf 1130507971483648042) (lf 729097) (lf 729097)) (lf 1468229559387742274) (lf 2023669) (lf 8855247897879028072492)) (node (node (lf 2886000675) (lf 7010429357724455305228) (lf 2886000675) (lf 2886000675)) (lf 102762974726248130400632900) (lf 17249018081) (lf 136351925076026)) (node (node (lf 26941055082509) (lf 8191237178713918963774) (lf 26941055082509) (lf 26941055082509)) (lf 15101305045) (lf 3195211) (lf 9150548947436481200212))))) (node (node (node (node (node (lf 286739) (lf 8486511196778003169364) (lf 286739) (lf 286739)) (node (lf 1062946280693907596) (lf 1071975471321382974) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 14832738461) (lf 3293521)) (node (node (lf 10805715081) (lf 1130512368053829652) (lf 10805715081) (lf 10805715081)) (lf 34638576050203) (lf 1071983720075411622) (lf 8486313007608072929308)) (node (node (lf 1270046982769172498) (lf 1130522265135022122) (lf 1270046982769172498) (lf 1270046982769172498)) (lf 14430101703) (lf 2023651) (lf 116559775957036)) (node (node (lf 55528357437477) (lf 7969660049559096819724) (lf 55528357437477) (lf 55528357437477)) (lf 119311307530389) (lf 3260675) (lf 136351925076026))) (node (node (node (lf 2483134469) (lf 136354475212896) (lf 2483134469) (lf 2483134469)) (lf 97318390276241) (lf 53332689952801) (lf 3391845)) (node (node (lf 945840594210685075) (lf 1130491477735243802) (lf 945840594210685075) (lf 945840594210685075)) (lf 12685107381) (lf 6644391979) (lf 7822338307344378200092)) (node (node (lf 86322065875085) (lf 138001460822078) (lf 86322065875085) (lf 86322065875085)) (lf 1663051) (lf 8121147495) (lf 9150666019036560490540)) (node (node (lf 126456052383911) (lf 8191029990041315360788) (lf 126456052383911) (lf 126456052383911)) (lf 103367511432038939215151126) (lf 3260687) (lf 136353669906516))) (node (node (node (lf 42334217805837) (lf 1130507969201946632) (lf 42334217805837) (lf 42334217805837)) (lf 16376103093) (lf 15504023779) (lf 3359091)) (node (node (lf 954862087519248530) (lf 1130500274231050272) (lf 954862087519248530) (lf 954862087519248530)) (lf 1597507) (lf 15906676941) (lf 8412526037910170271784)) (node (node (lf 4228112407) (lf 16846274640) (lf 4228112407) (lf 4228112407)) (lf 5436465227) (lf 1153058410315284696) (lf 117659824472116)) (node (node (lf 3288670217) (lf 765699904562872352) (lf 3288670217) (lf 3288670217)) (lf 1777753) (lf 3309863) (lf 126459138850916))) (node (node (node (lf 1695903) (lf 1130494775330652172) (lf 1695903) (lf 1695903)) (lf 8120623157) (lf 1892455) (lf 3539325)) (node (node (lf 2214780937) (lf 16846274596) (lf 2214780937) (lf 2214780937)) (lf 14295867589) (lf 140753663541484) (lf 8265096200508301541416)) (node (node (lf 6509830173) (lf 792708304429416456) (lf 6509830173) (lf 6509830173)) (lf 12396716465226540220432) (lf 2007277) (lf 9150548930943806783542)) (node (node (lf 11544125602) (lf 882809985133166628) (lf 11544125602) (lf 11544125602)) (lf 15101272277) (lf 3350935) (lf 8486511192379956658252)))) (node (node (node (node (lf 1204357) (lf 9150621005030519259220) (lf 1204357) (lf 1204357)) (node (lf 3288719403) (lf 8191327257303536304202) (lf 3288719403) (lf 3288719403)) (lf 12913153249393488019486) (lf 3424597)) (node (node (lf 1204243) (lf 1130491477466808342) (lf 1204243) (lf 1204243)) (lf 1126004373065261226) (lf 62129454243941) (lf 102265050841116)) (node (node (lf 102265051635858) (lf 1130507971886301232) (lf 102265051635858) (lf 102265051635858)) (lf 127008023109831) (lf 1859795) (lf 131952938975276)) (node (node (lf 1368103) (lf 7010483400919983849484) (lf 1368103) (lf 1368103)) (lf 9003002018649834406084) (lf 3178761) (lf 1671244))) (node (node (node (lf 10000343173) (lf 137999447662624) (lf 10000343173) (lf 10000343173)) (lf 97318323159184) (lf 12986944727638820388896) (lf 3359079)) (node (node (lf 5704491029) (lf 1130500273828397082) (lf 5704491029) (lf 5704491029)) (lf 12685058205) (lf 893029) (lf 9150503880653881835548)) (node (node (lf 8117414157133615939732) (lf 138004682801220) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 13691871426) (lf 16712130791) (lf 116560312827956)) (node (node (lf 22542605918217) (lf 7010483406417541988374) (lf 22542605918217) (lf 22542605918217)) (lf 122610110881991) (lf 3277079) (lf 126458199326806))) (node (node (node (lf 95118293049477) (lf 1130522262853320712) (lf 95118293049477) (lf 95118293049477)) (lf 4228309031) (lf 15504007331) (lf 3408249)) (node (node (lf 10256777044239291965458) (lf 1130514567882424352) (lf 10256777044239291965458) (lf 10256777044239291965458)) (lf 13356277955) (lf 131957436235982) (lf 116559507521576)) (node (node (lf 10805829783) (lf 138004683014238) (lf 10805829783) (lf 10805829783)) (lf 6375989323) (lf 893021) (lf 102266795671606)) (node (node (lf 97318121824393) (lf 855771895499833376) (lf 97318121824393) (lf 97318121824393)) (lf 66526963769431) (lf 3326251) (lf 136354877866086))) (node (node (node (lf 2214731789) (lf 1130512367516958732) (lf 2214731789) (lf 2214731789)) (lf 434217) (lf 56631493189671) (lf 3441023)) (node (node (lf 5972877321) (lf 1130512369261789222) (lf 5972877321) (lf 5972877321)) (lf 14295801989) (lf 140753663525040) (lf 8412679160297501147176)) (node (node (lf 1008894837821505680) (lf 5534689831825006821388) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 5839167571) (lf 1810621) (lf 116560715481146)) (node (node (lf 1417261) (lf 7969786166841337839658) (lf 1417261) (lf 1417261)) (lf 1810525) (lf 3162439) (lf 8855464088253328293964)))) (node (node (node (node (lf 1597587) (lf 131955757547606) (lf 1597587) (lf 1597587)) (node (lf 4228243499) (lf 130856380072024) (lf 4228243499) (lf 4228243499)) (lf 1008928926440472734) (lf 3490135)) (node (node (lf 3422773267) (lf 1130500273559961622) (lf 3422773267) (lf 3422773267)) (lf 1548349) (lf 66527500754985) (lf 116558702215196)) (node (node (lf 18143888236557) (lf 1130525564072607792) (lf 18143888236557) (lf 18143888236557)) (lf 14564253833) (lf 958549) (lf 9150503889449974857772)) (node (node (lf 10847144912193109426215) (lf 765688909446594572) (lf 10847144912193109426215) (lf 10847144912193109426215)) (lf 9003002018649834291348) (lf 3178765) (lf 131955086458956))) (node (node (node (lf 13221666949) (lf 1130480481410842632) (lf 13221666949) (lf 13221666949)) (lf 131953274978448) (lf 1153045214564909216) (lf 3391851)) (node (node (lf 99516339626131) (lf 1130514567479771162) (lf 99516339626131) (lf 99516339626131)) (lf 4228341807) (lf 7584194637) (lf 8486457122796149047324)) (node (node (lf 1302559) (lf 138001997692998) (lf 1302559) (lf 1302559)) (lf 51132727140427) (lf 16577781943) (lf 125356405981236)) (node (node (lf 57727649128487) (lf 855766399552307222) (lf 57727649128487) (lf 57727649128487)) (lf 122609976631495) (lf 3244315) (lf 1867876))) (node (node (node (lf 918828891648401540) (lf 666609718516678668) (lf 918828891648401540) (lf 918828891648401540)) (lf 105015642742935) (lf 107598678076773038304280644) (lf 3187075)) (node (node (lf 100066162565266) (lf 137999849668644) (lf 100066162565266) (lf 100066162565266)) (lf 13624729795) (lf 131957436235982) (lf 125355600674856)) (node (node (lf 12819095707) (lf 6272523563778688778248) (lf 12819095707) (lf 12819095707)) (lf 16040714443) (lf 2105595) (lf 1490998)) (node (node (lf 11812544648) (lf 1071961175656742944) (lf 11812544648) (lf 11812544648)) (lf 6510288981) (lf 3326257) (lf 8486457149184428113996))) (node (node (node (lf 3288473609) (lf 1130485979774369812) (lf 3288473609) (lf 3288473609)) (lf 1405189058061565992) (lf 131407143526599) (lf 7527028272577902870556)) (node (node (lf 172041) (lf 137999850209318) (lf 172041) (lf 172041)) (lf 1630279) (lf 811091) (lf 6715425585324827770924)) (node (node (lf 1335331) (lf 6124985642184786214924) (lf 1335331) (lf 1335331)) (lf 14430134467) (lf 25636552766) (lf 125356808634426)) (node (node (lf 33538124898341) (lf 855777394668585002) (lf 33538124898341) (lf 33538124898341)) (lf 6241820749) (lf 3293511) (lf 9150666036628746534988)))) (node (node (node (node (lf 872488965) (lf 9150593984532266614870) (lf 872488965) (lf 872488965)) (lf 11215841098488869093392) (lf 122609909481630) (lf 3440993)) (node (node (lf 14161191059) (lf 137998776270870) (lf 14161191059) (lf 14161191059)) (lf 4094074925) (lf 66528037642281) (lf 125354795368476)) (node (node (lf 18143888187405) (lf 1130514569895690302) (lf 18143888187405) (lf 18143888187405)) (lf 13289160840) (lf 2007253) (lf 9150593961442522431532)) (node (node (lf 127005875314855) (lf 7231979437793722482700) (lf 127005875314855) (lf 127005875314855)) (lf 48934106488855) (lf 3326221) (lf 123159530176596))) (node (node (node (lf 9731907717) (lf 1130491476527284232) (lf 9731907717) (lf 9731907717)) (lf 4094074917) (lf 827491) (lf 3375473)) (node (node (lf 117108525670533) (lf 138004682457114) (lf 117108525670533) (lf 117108525670533)) (lf 12819316918) (lf 7315497005) (lf 8412724189696705167388)) (node (node (lf 6375612447) (lf 138002266128458) (lf 6375612447) (lf 6375612447)) (lf 1062970472097464516) (lf 8121032793) (lf 8855355988668131672116)) (node (node (lf 57727649128485) (lf 7969849208440028119066) (lf 57727649128485) (lf 57727649128485)) (lf 9076798002144061571270) (lf 3195173) (lf 125359358771296))) (node (node (node (lf 647215) (lf 1130488178260787212) (lf 647215) (lf 647215)) (lf 135252682399894) (lf 134156258156770) (lf 3416479)) (node (node (lf 963870386419851410) (lf 138001997414436) (lf 963870386419851410) (lf 963870386419851410)) (lf 55531042086981) (lf 62129454063665) (lf 7822338313941447966760)) (node (node (lf 14966841503) (lf 7010483398720960593928) (lf 14966841503) (lf 14966841503)) (lf 1071978770998051014) (lf 2105589) (lf 131953610063926)) (node (node (lf 3959808043) (lf 93465468026916) (lf 3959808043) (lf 3959808043)) (lf 14564384981) (lf 3359035) (lf 123158993305676))) (node (node (node (lf 5436219409) (lf 137998641692692) (lf 5436219409) (lf 5436219409)) (lf 34638710399003) (lf 135805726941351) (lf 9150341751067296202780)) (node (node (lf 1269787) (lf 1130511270018580522) (lf 1269787) (lf 1269787)) (lf 1468229559387799623) (lf 2056437) (lf 100067101294636)) (node (node (lf 11476983971) (lf 7231790286609372577804) (lf 11476983971) (lf 11476983971)) (lf 102762974726248130400632852) (lf 17248952545) (lf 117660227125306)) (node (node (lf 90673421238059478307651620) (lf 972881979022901310) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 15101305037) (lf 3342667) (lf 123159530176596))))))
set_option maxRecDepth 524288 in
private def p20382 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x119c59281930b8e186c2d48061169b01e444f487781da05744498b2510ed2d261a3806090ef03b40ae88931696057c44c821900ce2d2443b8192969715340bb817d03da22525a4c15d01da054c44780751126057c44c8219026e171c30d85a900c2019c2858505114a1364244889f0fe60d1c44e4a4180ce136426a846709b629040cb4b47869601825a2c54d0ea129065208224968707b4462459d809216742e34b4182fa0a1c0f781e0967f141459ec2630ee715343ab82b50ee52cee2a68b39850e1dca59bc54d02ee05f45764b358732108420a404b81da012a599c217041e243a598c075165f01e44684b2d80ce0d3449a894f1657120426c4b2989b212044994b2184a2247a582c5570ab213ba555c0e711a9012e534815911422c8c0ab88990096224c5478895042e05344478075026e01842d086570c02019c45284d509b6227c472c42706d121de23384d91149217655589088097012c53481570a0a063c13187568bc706bc0de88e4821f18f42f1404b9642012a079c1bd124d012e534815911422c8c0ab8899043205344478075026e019c2a680610b42195c2cb80f310ba007c5828877013a043c089804b06660cb444e833b113d2c9e0f7822e81e729a40a6888f024e03cc43b4b25835e2242591c34f06a222743f9889a964305340ab825501ce232a58fc34f00c12b0e1a7834b06a22b0c48f4b1d94be253a2e6c61b0b992c6658c88be963705741d880d896330a1c4864b178bce17e2100c54d040207a258ac5a300c128960308369144a1682582c0e316092ba6285850515d12c4e031822e96230a1c0f04b0f899a2c362ab855909cd04362ae855b0a9a08bc0318085021a296404e8134961715742ac854d161307b41054b0786960d3c1a88ac3119d2c16079888e9607141412e459f8bce167a2cec61b0b392c0601088a895ff1554327865f0cb92bf6007802d026a043a57dc06315352be616682f88ca3194c3284af78b52018257ac8b114d22262579c6170c4619ca306c65f0c192bc62ab855915952bbe2a681ec95db07b447e4aeb8a9a29ac0c88aab11592ba6242848915cf0d6c26a4ae58a56102c2bc4ae3849e22aa534c15514d12b860fc88dc824f153404e8127021d2b7e1a8834f06962b0c45b4a9381062a4a56ec1b311e12b6e0d988aa95b314142a68ad784c2056c1604ac78a16141424484d890fb0d441a78ac690f302042e0411f90fa047c42d811510bd047e08f811710f121f643e88a7023a218a56ac5570ab201140328acb89de1352111c4d109b2136c1a2822295832b044468139111d2afe5658abf10d12b4e040804495a3240c3f98900959f192c2e14acd80ee01c441b4acb83fa07d446c4ac98c961642563c8f10fe623ba2d6c0610b5a033a562c07f00c1177e33585de95871fcc4994ac1827605044534abf83e2219255ec54d0a0a054413082c494cb29941104abb8ba60892510c4fb0aaa28843234ab98af219a62aa8a210cd12ade40e8624952b0d6455045c1805a014a2c5c55d0ab600b401781328b1317e4030858b0b55160e2e085c70b0616242c785f715292ad62d280608b0b01842d085a50b0616142c785f3152b2a5401e4ab380c20bec2d28ab18c9617ca557c90b0a7e241a556c5c70c3617da555c17703d92aa60be8192954f0b3417d4aa5859a0e941804aa3802a07b2550c3bd083d2a7e3f989348447088c0304a9d82a20b0254dc02f00892a6603d8a668b5b16b432585a4844716a411185d58b12175254bc141028a228254ac00505f52a4e0948a60952300b4022487f82260454029803310fd16e631e85b8951f1534546c17f03d92a2e0ab82c094ab1534536815b14a904960928a769513137c4a34a878cae1702542c6590b692a0e03182c094f329ec53c4a81868e251a53fc4df12a129f632b85ee94f705445364a7991aa29b40ad80e9114929de2a6810c94eb026c06b4a5594aa0afa539c5890b8d18de32f863694e3171c03085890b5129a62a68a6894df15340f44a6d8a9a0b02535c17d0321087e2e085830ba6087a534c0a10221299e10f8a6580c2174c32b85a094c7044c08a8117111621d4530c03300a5297e1a8834f0c8724e43f989408b1b16343214a5d8ab2142c27f803108c5296e29285771437286c2a04a598a9a044252bc359083d2956282826094a7153426c80670581294628f82e708060e3a2a3c51f07c2151a527c1810a21293629082489497057c1604a37885a145c1b7861f0c1e0dfa2ecc555146e1762307c6530c1d292628d852f0a89291e045822e948b146c2a146138cd6184a148c54d0521290e00a801708a1117628e845d0ad60e3a195c2d706551fce1a982d706611fb63f687f3091e12643fa47f38fee12443f947ed8fe21fbc24a87ec9483170432b85d285271534149416f80ca019c0b74a3f8bea28f631e85ae94770a9c1234a398aaa18a451bc6530cc128d62738a3386ba01a2518c09f06f528be2978548945b026c062417587fe0d0a0b8c17500c605c22a5c3eb0a9528ae28d854a9453022c11a4a278bde289632b860086570d4c19544198a42119220ac41900ce1052511c4070ae12886335865a943f05fc0f24a1d8c9e189e32f86269437193440ec66b0cd11fee3fd8809079620723fdc3cf07aa1fea50cc6a3053a1dea1b9c37306ea006a2a0c5130a81) (ReplayFast.packedGroup 6 0x24aa55ec01f00992aae03b834d15792a9e0de8a7095130d1c55348e189b2119c1a38079042e01842d185a50cb2192c2da85f30b862b4417d8935165623d4470894a94c707cc510493f8c020d9a379c1f50de523860de8aa891230e6406c410192760d2c04940f389b60892049c90312762a3c03c88f10432238403081af00422242025c04b012601e445c806701e6024c03c810111af2ca44a34865951e24122d7c94f074a2292080c50d0202054c282814f05ee0f140a8809300f203cc5478b4d120a15344908943050e0e943bf41019662024e079804b00ce024c08088b5165624fa080c09301e62a3c09b80670202053c0a88153111e16bc03085a30cb216d446b8b2b121a2294432892a91af226c480891d10cb0254143810682032194080815d15562292432c06701e6040459588648203024c07980670202235c53c888e91af040407980930b5e2a3c09b806114f2168c32c85cb0b6a04dc46b8105121a0a1c49548d7826e018c48688d51256298c14381ef10fb041c00381e0820303cc04985af026e019c080887d0c12056c2f3888f0b5716ac030486582ba024c432488f911e085c48e8b2b1255223e54788fd12022cac4474885911e24aa43ec0f30126019c5958865919a039c44d45af80ce0ae452f8935165a235a15ccb2b126a0d2c4994101812603cc03384d51656136c49a88cd11ca24ca049c2b914f2024c15c892a812716bc15c804b01e62a3c09b888f00c2168c32c85b50202024c0a78b19020e0254452436590fe0d02080c2b9127d024e0798a8f0572243404980f3151e16bc09b82b9111e01842d186590b9616d414388650201024e02580f3151e16bc09b82b9111e01842d186590b9616d443e806302260d9408f8115050e2a2408380070126078444281ef165f00d40294115918a0454440436581e62a3c2d781370572223c03085a30cb2172c2da8365050e041c432c00703c207bc4324365822603cc54785af026e0ae444780610b42195c3008063120a231408b886900660154199816706c921fe168833090cb03cc54785af026e0ae444780610b4619642da85a10cae163c43e8063045e06ac01e8001003e008408088c110fe2192544c0610b4a192c2f985a30cb2172c2d086570b1e008c16482fb007a119c0d581a502ee2c9c0f0493f809622fa447c217121916be15c8349128d0ae617b806700760ae41a683491276161619882d1063d0ae603384d509b6136423380f3151e04dc44782b91216251410b8061164a16941b3864b066617cc19682fb059a24fa15cc88f00ce1364233804b01e62a3c2c28a8905720bfc17d83a5058e0b34198889d029e233a15cc1370be617d4325863d0b4a16bc0308217118a22b40a78895012a0e9415c80ce9513019c09b80f3151e1364233888f164a135426d8b2f02a624245448942965f1614033813701e62a3c26c8467111e2c9426a84db118a2344544c21706d2018421085ab162e2a222c2c067026e03cc54784d908ce223c59284d509b62cbc2c2836908422a242f9864b0b4a018410b890902ba039c44a4a8985fe0bec1cc82cd082a2a222c2c88f00ce136423380f3151e04dc2c24b2f80ce04dc0798a8f09b2119c4478b2509aa136c4728585920a085c0e68584964b1814304864b0bce17cc2d582fb00c20b1c16682170662240a583c8ad1172085c565c4271449223e07c888f1196053c0768898911f05440ad80ed111d21f643e80670aae15645658918960b0a8c5104ad1850e00240834abd83961612544c067127a1fcc1988935058e0bea46bc7f31279230e1d285ac90fb2c1443e806709aa2a244a8487d81e62a3c0338b0509aa29e4025854d0ef62c644954877924a057444c485d8b420182379c2870e05178e599821311f903ce379814f01e6230c03a88d7026e21dc47a887d00c2168432b860100ce2af426a84db11ca23ca079c8d700ce2af426c84670de6053c43b80f311a601d442e85e300ce136428585050912250c3f98347127921760798877037a252a2f1c13700c2169432585c30a9a29c4554885c81e7235c0338abd09b2119c379814f009604dc2a685e301e6229c03a8adf032e07b40bb8a70832f22b40be8a7081e7178c46b8067157a136423386f3029e04dc0798197165e2c1c53841978a9a05dc0be8b4281e7178c07988d700ce2af426c8467026e142c282854d00ea122417b87f3164a05dc003817d03da2b441a780610b46169432c864b0b6a170c08382b5032d2c96538834b15870d3c49d48f7850e1e02079c8d700ce2af426c84670de6053c0ad8877026e232c59b892500ea2b0c0798a7091af019c55e84d50de6053c0ad887701da012c2ae855b0aae153446b82190422085457a88cb124a23f448781e9040208a4493813110da10d449081bd1649235e0338abd09aa1bcc0a7815b10ee012c2ae855b0aae153445588c311da23d410b821311d223ac0f48201045223dc098886711ae10d447981c5164b045c213867a964723e410c892a957b1bcc0a780f911a92a7e54f893c912f0184448c5a10cae163c01e46f381da229407688771142019c2a68b25112a224c44881af03d22c8c5a581370ab6155c26c84d508ce2d3453882190422226444b8abd0452223c44f8435084e1bca538ca7103252c96076887711422c8c4498b4b026e019c10a88a509b2)) (q (ReplayFast.packedGroup 6 0x169432585f30b4619642da804b129e107c1cc85f880770bdc0048a8f0b0a00ec49245858096107c20d839908422daa01dc03b121223842c2893c8b2300245478591110a018447bcb2d003a012c5a5840911ed164600e8009151e012c26a84db0b2216ec5a588ca8b77102446f8aca8b23002400e84d908ce135426d8a8f00962d2c17b803b0b2229b403085850099164659288e4803b012c2a682c1003905be2a6878108161dfa00ec01d02de077e0a18b2c82df00745968009151e007444280610b4619642e585b50b42195c2c7806516aa0a1c0838001000e00f40f081ab164d00760048a8f06ba0d5c1ad801f003a24744198901126a24c4143821700c2129425385730b4619642da85cb0bfa04140838ad102030ca41fd80070132025c58281e0803f050c0a28924803b0d740048a8f154e01844968aa700c20d5c1ae8009151e012c46f8a6d003a085c48f82cd0202134426d8927039a007c32b85ef0b660be41cc83a503be2264083808f01b1007e2c78601007a0da407b801f0842220c436812902dd040610b84671512249c2f785f1039a195c32c858f0b6a00f400081df020d00760048a8f154e01841ae88df14da0d5c032804b11fa040400e84d109b6242c0e68591084205ca2c8c3690c0a182432585e70b2216ec01e8001056e041a46fc55b0aae058c213843511bd007654784671512242c2f781cd0cae163c01e80f901da03f407b801d003e008c5368895120e220443488ff02520e345164aa786ae0d740048a8f0b42168c02686570cb2119c2c786010b6a134426d8369154e2494484894b050e0734083800100792a9e1ab85a50c9617cc553891f059a102c17c4aa788162de2536c8cb042e2312496c925042e242246fc54d0f02077c15b88fc809b169432585f30b4619642da8a8905f62ddc48f4009809629b4004804d124121be1fd8a20809b0024025804d068a21bc5a7894690df2c741a28ac70fe62b0c4a1404d8286002402689470096135455e88f3120a08640be8aa6809b00244a3814300120d5c1ad893b11e624cc166821900c2169432585f305f611b44a24009801201345b48b731659024e32c85fc801301340258009068a0d241a38b4f0c8500260a1804d0096002420f8399169e2c8c03085a50c9617cc1638948801301341ae8b2311f2050c03085a30cb217f42e585a10cae163c1ae835906aa0024498892d11be0ca2004c14300c2169432585f30b4619642da804b16ae0a1c083808f0012025417c889111490136049804d153e21bc49288ed028a2cb402584d509b22af423388fd042a2e0254fc34b068e2a7a437c04d17062c8c47c814300c2168c32c85b50b42195c2c7814316aa0a1c083800110dd2e0e0a1804b0a9a2b1c26a84d909b6119c55e8b8311ea23a410b828700c2168418586570efe180420583689707050c10c8b8183722dfe03085a10cae163c01e800314e12af62a681e9125f08ac034404d8126013448e835b165901361a2809302860134591806111f22af42d186590bfa16d40a1834500ca190c5aa8329050e0ccc19a833b020a24bc43a8113168300d402a4abd8b42195c2c7800510df06e401e404d82860d142a6835706b624c4477821900c216842d186570cb2165c2da85cb0bfa24b4194800515a2240410081e910de07bc026492d843201941998335067624b44378201006a24045a0805691bf001401e81af11bd024e17b8093158e2cb417b8093158e2c8c1a4804b028601845a58abc96fb23e42368950957b0bdc56388f78aae156c21a854d129e23545aa842711ed0b1e17c82c7059a0cc44a04093812624944768145165a0d241ab891f059a2af45448b7b88da249a55ec5f10be6196432585fd0b4a0ca4030833b042a219e436820111f9024e1a4804b0286024c591806110ce0e642cf85ae90cf169432585f30b4619642da8143069217e617c8009020e0a1c5aa409382860d24025854d01260e642fc8061042e086447a88e9074a07b4449801501b117e6049839906ae0d2402585a30b4a196432585b50be62ddc17d88a30b3f141412e80dc81270d5c0a183490a9a2de403082170432024c47482cd040207a417c886703de17e419d859f15792de62d185a50cb2192c2da85f316ee0be2451c8a308da23d41d288929147252c1d288a2822b141408a825d01bd04560a1854d002a023c04d81ed020e040c143811496ef050c00482cd020e0a1c0494b75809629b25b9c04b169d2dc616382cd066224ea560c0ff0a9a04e456088cb16df095c1624b6d87c610e25b5c34909aa136426d846716d529ee53d892096d70bfc513836896d30d745964b6790e608044824b6186620b44196855900d202140ba4b5f8096106c2108b649293012c5af841f12722d841d780ef12912d965948b6389aa136c1b44b6192722a544524b4382862d0a553c4d908ce2a9c4a24b5f86b20d7449c4b5d88420da25adc35d128d2d362ad855706b2107c5a6841a96b3022c21c4b5782862d5403048e7836a00f401088e696ab169432585c3121a2a3c47c82b31646012c2a688e7035e05e40f68191002a093412a80d711492d4e1a3893291d7084c10c88ea96a315344778901122207b40da817703252d3e20f841b0ab6142c282855709b212245a6c3af08722d2e04580689687025412a85ac966329ec4684b2d94f2) (q (ReplayFast.packedGroup 6 0x1d4578403580ea012c2a6835b006a29a4088809d0f0a01d42a6804b006a044400a81ed0b5e0274534800906ba17e4111883308ce13aa2d7cb330bc623ea275c643128a24ec5558914844701d401a806d94d22cfa01ac00906ba17e4036835b068a019445788b7117222d410985af09d60ccc19a833b08ce22cc42f803500ae07bc111478786120d7a3c2c7851135190e03c834509d62274071888880eb01d42c2c6430b091dfe12f81a28c8715340258111013a29a445280e31115161600488be856f0e8c1d08a2080eb01d4004822b95ea22c42a6804b02220274071888280eb0024025855d0ab6153415b8075056e012c2c2822b158e190c5a68a9e84571354004804b165601a445a808b045a08ac0864643856e135426c846700da00240258505158e2d3455e85f90ee6098c53488ab117a08640de81968b0b135403682f706922b1c2c280090bf22a3c26d806d009601a4045822d0456043445d8b07114d0ade0368009009614142a6850d068a0d741ad85f910ca190c45c810114d2044444f83c5011e0e943bf82b70f0d2196004835b0096153445a8a690222226c04e878581c6221a321c00906ba17e41ad8357068a01b402585050a9a14343c28643116e24f410b8a69022222741e2808f074a1dfc3c3c2b50b591e163c28a8f00120d742fc834500da012c2a6878714d2044400a809d1066119c2758217112a038c44048338a0a097c0d447878f0a2a3c004835d0bf20d1403688ad042e01842d086570b1e22f458088a9038a00f23c2c00906ba17e41ab834500da012c2a6878711e222dc49e82190f091e1e004835d0bf20d14025854d0f0e29a4088801503da20cc10b8835843223a2419c2cd00da13ac03085a50c9617cc45182f88f0f00241ae85f9068a01b4455821909d61d4623688bc80eb22e453b8111013a1d44034406d8012012c03a806d00f22344439812511711e165348111113a023c12a88c28ea3021404581348e5729f42c746438012012c2a688b712062a8c08845f9828e052c4508a69117516be275806108ce1684268865709b624fa275c58915110026275800900f201d45984591950a17c2275c00900f201b403b855d09fe14142ab854d122a24845b38287048e151401dc72b04e61e1a004cb750a9a00ec59c800912550b1e5818772807700242828b2d121a2a3c12e8772801300ec00480f3868a2bc201dcb75007613ac0798009058e2a3c2f180610b4619642e585b510ca248401d8287020e001c0f081f111c513ae0a18920858f0b1c01d854d16722482163c0f3007615344798905124208640f4814303de1e12079c03b0012245201dc0090aae156401d84ef06920d1c321834509a9013614382550ea100ee0798a7901e600ec54788850012155c2ac84eb0b222cb40a180610b4619642e585b50b42195c2c782c680770134079803b009624e42fc8143028216bc00f404d8b2203cc4198a8f110a2cb40a180610b4619642e585b50b42195c2c78a8f009920ce079803b12720d6400f85f981e616445918b2d01e615342fc81e903de23e43c2c1b514cd17e603085a30cb2172c2da85a10cae163c026c0f301fe243458c804c8b23002448c80f396ea00ec004859101e62a3c57885e306ba0d5c1ad801f106624c449a891d1202018414385a30cb2129425385730b6a172c2fe8ad1020e0ca40038099012e0cdc53181e08b5f2a8444c40f3801200ec2c88af100120d741ad801f11de247410c81b500c216842d286570c96174c2e185af08ce03cc26845af91de2aa45a84591801224441ad8af0807717e453c85f903be17e459685f900762a3c44280610b4619642e585b50b42195c2c780090aae15642758919058f24341438590807700242fc803b16460b1c0ef8060858f2c8c02585a10b4a195c325858f0be6170c1638399083e24641cc804b11f216bc0da803d0006064412680dc8bf3002401d8af0809b00242ab855909de164201dc03b03be00240268a8f007629e42ab855909d6246444280610b42168c32b86590b1e16d42e5890d0b220a1c59645918a9a041c3c28001000e00f410e81e080770134025854d06ba00ec00f8b6f152d00ee025854d05820d5c00485570ab21644599803a8b230d5c0268a8f0012155c2ac88fd11f6084c01d404d809a077c026859114aa2c8a2c8c009009a01842d086570b1e246447388f8809b012c2a6835d009a0b0400f404d8a9a012c160835700120134476890f11ba08440da8021112d013600485570ab223ac01dc061009a119c00ec4ef09a100260258009003a0d1401d85911652297c025894f169a24ca2c8c03b068a0d341a8894312762d8420d403b868a0d241a38a9f0c86106c5958b6112610076004804b003a00ec0a18a7b158100ee01d801d0012235c4a3835b126500ee5ba8009151e007401d894709b22414233892116e2085c559403b807600740808b5b129d04061ae8942807700740048a8f007600744a3403b86ae24ec4908835120a0b3410b828700c2168c25284a70ae619642da85cb0bfa041c0808104803b0024025801d0076050c5a58ac080772dd400e80090076223c03085a10cae18042c885f91292253a2fccb2b16be24d22c8c01d001200ec44780610b42195c30088f7003a00240258b2b16ca109c5a588cc807700740048a8f0b2200ec4428061165a) (ReplayFast.packedGroup 6 0x241215cc0610b4a192c2f985a30cb2172c2da85a10cae180427f85570a0a15142a682b91212252c49a828715a21df417d84970d910ae615c88e511890ae6143822384462c420efc21714da242446f890482530d141a682b8812f0d6c59540758012210c1438074806b00d404b88b702520b1c45f88af117201fc0a988b111d60d7420d841f08420e640ef8201028e223454a8b6b11690b1e04b8035117622c42fc88eb115e22e42c281df8b4a192c2e188ab03be22c2094c097116e00d445888eb115e229c16388bf00f622c445585050dc60d3445a8773025209341318a4115291b8e37986e311711bce03d813d00c2168432b85d302520892371c4df11790b1e01a8097115e229c03d88b1027a22ac47588bb15be01842d2864b0b86077e56d824f15d504a60db88bc812f00d4163891f02522cb4476890f0422142c28285570ab2025c0a9835d0dc6050444c8a9503bd1b8e0a9892100fe0d1c00488470402168432b86010de61b8a04bc90f11da141412e81b3124a007c0048847042224842c285a50c96170c04b889904a62cdc0c84097810e156c2ab814f01ba05cc04b843082530b1c01a891f121e232c09c88ed042206cc490890f119601ec09485a10cae174c11286f389be249a371c08716ba05ca321c54d120a1bcc439459f8aba15642a6820d03d101362ad8557118e245c21a804d1229161603f8b468ae7169c03044cf8012153459c884284030d1c56241df89de122426741b188362db420f419782522454468894300f62c7a094c34700c201fc03e88c680e7155c2ad8435118a2424482804d884e1ed201ac035009a22c445f88ab043222dc09b80670a9a136445e88b908ce0d1c039820103da22a442f8177036215ca039c8b711720d1c03384d908ce22f456388ab001220f409b850b0a1a065c039807d10be229c01681df029e04a20cbc2190376065a026c2c7009a2cb22b9c07314e1013616388ed123e0024423804d006a019c2ad84ff0a1615642a684d51242249c2b981d9040207a443388dd08be0d04114833b03621b8c18a8455123515ce163891f12420d1c01a806709b2119c49388ed166e04dc115857302a602642c2457384560b1c2b9803500ce13642338927124223b448f8009108e0134285850d02c2167c436802d03be04a609480a7060a061400d41df805a018c2ad855903bd167e1a38b37026e01cc2c2c1bb14e115ce163891f12420d1c01a806709aa136c49388ed0aba156c2ac854d019a053c43b88cb013215cc0ec820103d2219c46e8341026208a419d8117036219da2b9c1370b7512362ab855909ce251c43a895106761fb20efc16f00a901d62ab855b086a00242a68851109a20fc2138780809b00d40338ac7058e2cb201ac03500ea2cb201ac03503be0d6c1ae85590ab608041a0854d03da0764282850d00ea247c4908867124a2474026833b11320f141d287dc83bf2af426a4075806a15340f68b3f009b00542828572806b013401a81df117d00d603a88b1028e17e401a888c80eb050c0a0801f113200d654a8034809b01d402688bf091a2cb428282630b3e093c2c2459f850e2d122c2c25111251236026890c82df0c5419f404d8a0a01d41318009009a22c441e808909d622ac44682550a0a143401a88b5078a05bc45d404d80ea12342c2835b020201322c2c50504c6143401a83c50ee623b448e892511320e941298764809b141413180090a9a210441d804d108d123628282630012210c47e88e9112a022412a848d09d70d6c034448d912a1414286803512020f14484816f874a1d9203ac55b0aae161403a88bf02d202240b78a95091a167c1da843102e512362c28075117e05bc59688bf152a253c2ad855709d505be59685050a1612340b7893889d710d427589468ae7097406b44eb8a9a0a1c3c0842711a905be2a6828716fa1e0a0b4c00910a901d603a808b00d20d6c1ae807501161414286859f077e025e1f1817280eb08ac0048075107a22e4453808909d501d62c2822b00ea2b1c26c8a9508ce025c47a893d11a6250c4a5817d068e06ec03e8a70812f155c2ad8a95086a002404b8287108e04060448068812f00242a6878102de01a41da8089109e108c42640758b0a08ac1a2835d06b601d404c8105012e234c03e8100820b24ec03e88ce812f0a1c2ab855b086a153404b87810cb2102c2f8816b15f2233204cc92100fa232a04bc5fd0b9616d42a6828715a2088c0f08781020e041419485730966129c04c809707f60a8c0b4882f1441178e004883f00fa21322c2c2c711f913ae03e807500d108ae1158217042a23b2115c83511f901d61ae834500c201d411584eb15c622c2275c34506b601842d2864b0b8613ac0d5858511da24745bd8aa88b0b09343b944eb868a01842d186590b9616d42d086570c020d740328237045e136c0f7887d050e248446588e5124908ae1a2835b00c2169432585c3045622ac45a817d0ea20662115c34500c2169432585c30b4619642e585b50a0a097411581ab14d61dcc476422b86b6019411781ef10fa0a1c476891d124e05f423681988447001c083411595d2134203ac5a70c7a18642d186590b6a0d1447e88ad120a24244628427081e0e6408a403586ba2b1a004cb75001200d4115404b868a0d34595891c806b01d401a858506ae2bc201ac585006a)))) (q (q (ReplayFast.packedGroup 6 0x2b7401d88cf029a04944388071006a167c481403b804a009c4898add11e2141400e8a6904be2274590891f0a9a1d3c0a3821300f600d44818a6f03de2a640798940806b29ac0ee821e804b007407f850514d2097c01380090a9a00d40a6812514ee04440898123002a00ec57a8847121e21b4441808700e200940308a8f11fa07d45968049012e012c2cd806903522474325835d08ce17cc552892480c3007401a814d024a00ec4368a770246220c01280ff15ea009c487854d0222005408988ed04a606cc576821100e229ac0fa859c806b007407f850514d2097c0138035035600ec57a88cb121e04ec03088ed151e16bc47e88dd03e22cb40258a9880c303fc57a82530ead00ee00e850514d2097c3b94035803a009c030803b006a29640318044806b027401a406194d20024282884700de01845478b3c80df053453b8123022604945348009108a20ec56688371072084c0a3802500de01242cc86590b460804426406f801207bc0fa8a6f108501865348009107620fc03080e1107101860048843108a15742ac8127106e08240fa8708806b00ec2ae855b008a2b4c0318034804f007453480090a0a009c03081cf04be1dcc4234061804e007453485050a9a01840a68111002a1dfa030c01d001201840138a8f003a29a42ae85050ab2097c08681a3041601bc0088ad280df009c00e8009109601bc42a4073802e0bd2037c009107e04f45478a690a9a025c03a846709b220cc03380150221009e00e8a6901fe157427f85050a9a098c013814d024a29dc0888123002a2bbc3b98af511da21b444188fd15c2092446e8b0b04a6090c37b4027803a03fc0138af5123e23b4465813b00de06ac129807314de08a408a8b2c80e723b411588fd14d6171c30d85a9124202645a4406f80120186030884680db022402240618112011401dc02f0aba156c2a68afc806b04d453b402780da007200fc02d15a500762ae8559006a2a3c00e88ad003e22bc03788a8803f007445b8035151e22fc04b88b5059a0d3445888ad042e002441e81cf011222e4013801f114d009e09e807d00c216842d286570c9618042f982fb08ce134426c84db06ba239445d401d806a2a3c2ae8559003a009c47e803b121e2374037c20503e21c2201dc009108e021c547855d0ab201ba013c55d09fe009c14382470aae13fc28285450a9a00ea013c035151e009c00e80090aba13fc28585050aae156442188fb1216151422f820511b2091c0398a931102090c39e8737155e11540ef4073957e1c22037c1cf00de2a44105406f839e291a013c01d011600d4004802700de212a013cb3b004d01be0e7801f9522073c0458a8f0aba14142ac820b0466007c00881a3034a097c587804d829e01a2013c035003a2a3c004855b0ab2210c4828027005e00b42c58a5d0062220446c834110d223fc19d811d12161154356402780122a3c421801f839e022c022401d803a247c01a801f165a012c4658139121e01ec54785af012e247403085a70c7a18642d186590bfa0b3447e88310aae156c2a6892115e20d7421a8925084e0ca43c0840f094a129c19b828105120ada00ec035151e007459d8902803b007401a801f0aba05a4547855900de2434143804d040a041454080270102156c2ac816f00ad009e2ae8559006a2a3c00f8073040a06ac00e890d028616bc013891914fe190a082c55d09fe091c2ac82050aae14142a2804d0a16120c08f80810aba156c28285570ab2143402b85c1067e04bc18c82e7019210e404d8104823f142c27f855908be156c1a0848c80e700d40b48a8f003a2434143804d00de01142ad855700c601940d8406f967601ca013c02700de231c038886280df01ec037886a804f01842d086570b2e047c46388db10d6045c01381f90091047e55f8a64809b1534017802d0b16047c348401d806a007c2ab8143151e16bc2ac8af106ba01cc02681970b46169432c864b0b6a17cc568801d151e025c0a1846702520bec49a8933119a24dc03f84df0b7505a654784ce820b0f0c20a401f806a007c082816884470c2c1e141058aae15642738089039e08da00fc01f006a00241ae809709aa136426d8467020a211c48f88cb0096248404c891d059a0bec2f786570c020da41b38429066a248c18c891a820b00d400f835d09b2119c26a84db012e2a3c0a18223120624ec0828931042e0d2403085a10b4a195c32586010be60da459a82fe8447050c01a801f06ba136423384d509b6025c5478075039e0224094822f03de0ae410b8223058e233416682fb0be2230432c817b0b962c42163c21703de025c09484d908ce01f459488e3059a05ec58885cf162e0bea111c287042e07bc094814300c2168c32c85b50b96088a15cc129151e2314482890100fa0b3417d85ef0cae18041b4836708520cd448381df863223fa094c34d16a501d600488430bc621344248217068e0b34559401f806a007c03a891f165a24941a78009108e02240e788cb151e025c4908099123a237c16680610b4619642fe8329066a246c018804480eb00d4547807512060a1c004884b0112073c49e88cf0ab6155c2a684351276109c022802f005a162c08f869280eb00d454780751676243203ac01f006a2a3c2a680750112025c09481df039e08bc11b81ef09b60b1c15c807d16722312163c54d1672) (ReplayFast.packedGroup 6 0x17060a485c090d312bc4344107828a041a419c51f10650e760a4839c910715fc2774881898613ba282c07d0a0913fe03d84fe8be70ff42f942cb868e0b2a265c407099521f60a780d888b712bc22d487782b62dba32cc48f0cb118d61f88634899f15f4267487586c610aa37bc0b10ded21ce295857490e30f7c08a45c5854e0a422c1c5c50b0521b60bc81ad032121ae1ae815f083521a616f845a8d530fe41fb86a890cf0ff409448658a6e111c2414863811208da1dbc3b714ad217e214836890bb05e410c8190886f020421b4855805e28b2429c51105aa2146227801a909f149450d857485970b2c19a8328909b05fc0f3484b805611541704849855a0442332c22f098a08da161c15b058518ce21e86330cb1173626f8a2488af0f341e883d3101510be25d8456812b025421741e183c21734332409986f6144201ac0350131211e21f84af08b12116223812c9083143c28383c28917148442044878916141c2434611827625ba265c4cb0c21171600580030b89210e1b7837c826b0ac409a4841855e288a129c447091106360bc85f10bee094c53982a5031a065413384a28347011400881a28b7f04f42df45838b06064a41fc1ed03ce20f615482909077019c03281729073019426c483783920892276c2db0a2113a6274856109d90eee05183bb01bd20d6293854090670dc4418c5390a2120be21f84568fdb14942a0460f87e2183a3eec44702451e1629c83be8c270b94178801a80e7003c039460b8c16184c1d3478387e2145c11c82b505151dfe04a842c87d70fac5224773903a15da111c53504451d961fe83dd0bf11d464d181f913d51cae21f84588def0dbc1e6837e8de708ac19384568dc7077422085e08b8f0d342e345e18bc212aa349c6690aed0a2e14d828a822f26fc4e88117134117a62f4821e8d2318541be45d98a261762337c17f034919ae25982470bbf19b4331428b8966077412185df0515060e0c185108ccf14440c182928ccb083c57b46638a5215da330c08b0cbf0544034465d8116196e0a980688c97005c32583730189196625a86388caf0c0c00d445b887e116a077c98701de25ba329c0831309170e1a485c305fd02561cb82488123024404a89708c971134324c5370a21191e0aa80a101bd19161578a4c8c8712ac31ec2b303b203ca09ac40700a204d22a9c5530c6a102c305881d0ae918ee2a983c9146d18e621e84588c6b0dbc1e4837e8c6711cc15c86248c1f0dbc30746318aa60f242058ae50c5f10b4315c3970ce5183e1e48ae506fe183c33746298a66032e2bd810c818f032c00780c68c470454310c50f0245186e2848a448c33119431c45718af615c230bc4c109dd18561c982488c2301441a146098a720f12301c53904bd17fe045843102a628d22fec57f0ae117ee2bf84388bf30dc409445f387ce04522f7c3c708610e461c8824888bb0bb422e45ed8ada159427345e98c1e0dfa2f3c2870c05179616e84568bc7112c224801a8bc30b1c12145dd87ce10c22eccaff0a8103060608a4c8ba3194431c45cf8ada15bc19f420988e60cdc10445cb865a0cc416881748b8f0b342e2c2fb0b871cac01e45c1874a0d3c51f80ce8b7f084c15d45bd804601dc0e5803c886f00b402a4071814201c2219c4370ac610ca1cec39d019d16ee23b847d0a2116d61de80d88b67022c0b645af962e0be22d4c2af0221169e26184e68b4b141c08645858b0a0652122c5d90489168e0ad80688b43057406b459f85820aac149459d82be28ca2cdc2e7067d166608880ca8b2f0f7c1b88a508b17026c06f45878326002c17d4585955a0bfa147c28f0b89160623185ab0b1e2c5c01e800505f115561d280ce859f0b3c188454b88da081e16482fa8407081c2b682028a9328e422d45478692118a16ac2d505a614422a2c57b1455150e0438a9a8a0b0d2c47244ff8426089227dc21916850d3e1a78aa4899f146c2a5445b8a2a116a122c51904890e0e28b83828703145c1c0437f8a2e0dfa1bec51706f9115e28a845688b3145422c40618a360182246c6530c2911963298628848f197c12344638cae21720d8c6570361118632b85fa88bf17a42e843978c4618821cac6230c2d0e4e31186108723188c2de438f8c8a18ea19bc6450c610c9e322862a840319ac10042c78cd618d215cc66b0c5d0ade2f38608854b186c31942958c7a1862147c63d0bb9077e32c81de850f19642f642538cb216fa125c6670aa909263328554848f19742aa42438cb61552115c6630aa9087e33085548413192427d42018c8e13ea0efc5e1054900362c3800c836316040064197850e050c10b82ba82df14c42a341698a3628ba096c51d08bd04ae290824a8253147c1c841278a3a1192092c51d08c1048e28e8462823f147c1cb411d8a3e0e4a08ac51f071d044e28f839482231484123410d8a361512082c51b0a9103fe2a6829481e715341474035864e00d2070c52114750026004884e8133002442540758012214a038c14f01ad01be096856f025501861f285310a85012e26382e9067d01260a9841e8077186c2f24035803a153415f8ad90039009e2f385fe804b195c2d9401d8aba14142ac854d003a29a4013825f004a2274590874f006a2a3c48181dd040a1bfa01ac505003a29a412f80270a9a009444e8b211226247c3a7821311e2)) (q (ReplayFast.packedGroup 6 0xf8c190477384e61cba3afc26d0ebd1d9e1f185fa8aeb14ac25485748a5b14ac29687668afb14cc1f5c57d07d51cae40183f70fc5076e24781da8cd30f4c40d463f84e61cda317c8890e6d186626f8a648bf314d428885bf889a21422cdc4c30b3515c6227819d091114be1ec83d30ff112a657983a6801b12a4139800c89530384399448d87be17e2232c537033e1134182848888b7130c1a143e184da1d6a0fbc8b30e65003600687bc83b712f428a81db048e090c45f8641058e138c0f8866683b7076c32086270c6e1cac0fb866683c3083c0f043618a2a1192165c22d09d107ee24683a683e722bc434418b8ee618fa0b2c5331231003600687b4812718bc2bc400d801a1edc006809301c21aac48181650a2a1aac3c787330e120a7c0c5822b064e116c434806105ba1e742b183e082cb240c28a891f02ca1c220edc43f09c607cc0fd86190ccd024e006854d0556101c2b8816b012606c629881b082d712b425984af0e41024e049800d0f6d05960b286690e65024e384854d0556101c2b8891f0f76024c1f8879d02ca19b431385bf0e66062c32c87b90a5e2462049c91f0a2a024c123866d02cb21cc3d440938a9a0aac20385710f76247c3d4852b07a210fc2ba866d0ce6189c31b83970cce12a4216842b03ee076c0b2816b06c2116c58a80930595200644986668ae3130c2b84667887e12aa149c54d0cce0a4a3f4c5330209190e1f888008b7f0aac06044e586ae13b4198446588ca087a251c515117d11161b787a8888704bc0988033019100360068733055604421bfc4c102590db61bb8510847702f4526400d84760032152c52b11c9080620588a4801b23c4100800c812b0a94251400d801a131c28c8931126e1f4c12182c705560252006c00d0af629242a682ab001a246c20389210a9a246c1f7851904860b1c28c8094840300342978200847b0fdc3f44201923a21120d8c3e50209043e2bd8060816b091c3368574801b1ccc00687bc81570c2c191400d898e23c43da893f116624dc3e989210a320aac2a68243058e00341b6893b012b1c2432187b8801b24841ea851904920e4c348837f015602d416e85191242090c126845304f2149411e82010876110c2228123098206c4115858d048620743dd800d06c6043c04a85770b7e139249fc9370f3906c60d885eb05c11ffe22381248fbf14dc3ef46438cd6110432147df861612223e9c7df0ffe0fcc3e9493d89ea1a4249dc51d088e1922482c9050e79131e17484c6927309c4367493785da044a45ec44109551d1e20587468227044c05f88bd0249044e20281130a1e049249ac2ab01060a44499c151025d10962128a010852274a212c4250846273a099c9d113fe109c5014083825e04cc041817290e30dc44384931896212cc2568714925b11043218662925712b4259871c924f12cc2568726924b12c42598716924714dc0cf84470909248625884b30e09247e20587a8923b1584086491b898215c248cc3e9020922f6202850f0896112445e8112898f131c09343e186e20f8408a4917892a138247cc2ed11f124560af82909153131c454484f88160f3c42742d985b20cc2334c29f0cd1244e2a6885292230b44197490f8982049a486c54d1065242e14f870c921315ec1f48a2a920f209c1f987e2920b0a7c388429383ce0a4a481c3f30f1d240650e854091ff0c7c43c834291fb0fd43da47918f221f1247dc44b025923e626087dc91d714d428847eb895e23aa3f2c19f11c11e461fa86a48d5b1ab435783f30d811ab61fd83f50fd51a763f283f307ea1ab234ac6950f220fec34e469587e60fd434a47e58fca0fec35f48f78a6e214a47ac4c1108923ce1b788188313062c0c486c28d671acc34148df8542237a46ec3f911b923c614f870891df0fc43da48ed833e22b23efc3f707e21f7a475c4b30e1523a61ff843091cf0e944c448cd854a17da316c8cd0c592396205857491c708b427748e18a6e0982468c51704920e4c46846918a2e1a4237bc5170dee092246fc29f0d0123761f8869c8def0e4c37b48db845a01a246cc53506160efa46bc3c7063513b616c84ec8fab14cc08646ab895e1aaa359c2a30df1119623288688d5712cc25887128d2f1e7c1fa86968d4f1aac3ea86a707e61aca3eac3f507f61f52355c3f707e20fe4355478d8d521e3246ac6b907f61f6a3c6c78d07f61a5a469c19f091123461c182dd024d233e1148204919b0e4c1c148cb8c26049a21bc1d7086e083230ac6150705231e29a8482918b102c3bf48c3863600c419148c186ae1362079c2a901e522fe21f84af08b328e422c48bd8172006a45dc06500ce05b234fc1670d3d204e205881291730a643b748b785321dea45ac2730e6522ce133875691630ddc00d488b85d2132a442c885111522be1c9862c915b14dc12e439187221cf2455c495106922a617487dc87230a84352412187220482453c43d091e12d437948a58a5215d2351c2a10d45228e1bc8510914315fc273489f8136098244ec37901a6182244dc045063d226626c84e6912f12bc3df45718a3615c244ac57f086919561c986550fd9224e1c786710aed223e150869c911b091c32787ec8c33186422c488b8e520a74341488984ce1d6a443c36f0411221614c82a10d1d18ce2478632906f084c41b45538a56154a2e1c0790b85) (q (ReplayFast.packedGroup 6 0x95c323417b930a008425084670b1e2a1c0bd8977035f12044c6417b82f608540d7819290bb02244a9808b1097039c4b9428787320e9414340718292051409f896f12e201c44b9421b81fa261a046c21b02c6023418b866581f6261a32ec3bd1311196e1a58aca8bcf021c4b985bd862e03ac4c3458581d225ba161c0fd05850cd609b813b027225bc4b883b101420362161cb1b130d0aa617d820b88da262a101c17f040626141a4898b012a082c4b9428781be25ba105c17f040602244c2897910c6199426d820b0aca0aa451a8989058214144be82b7042e299a015c2c90692263404a897b00fe137c01582f9050e0d5c4c183350bce212a143c087009a01a44b7815311cd00ae01582c90be20a1c4258983162e16542508953131a02541ab82c312f5128603c803c85872c5c2ca8ab1069201fc2de8953010e01a409b8151156a084c4be418d89420bea04ac251130e0c644bf82c9010e0d244ba88fd0056070c0c68977039e01140958011034a119c3ff82fb0d8e17dc139809484a3094417b88d684a3021c0188251059a260c4c68357009a03c44b74251931a021c1a4825105f20e7c1cd896f1312053c5194251810e0d242fa8ab1147a1814161825112f6196c1b44251810e19743308069009a26244be814d12de0244128855485872ac430285f714e6021c1a4835d13120e6c211836912f603c4022896f12ea06ac0e7897708da21740bc858512fa0934161436980fe137c1b4465b8846196c4c448cd930e0c644bf44a1919a128216cc35505b10eee4c284670422216c42c8b7f06920d2c4c0898d13122a5c4b980e712de05741858477077603640518648952f11dc23e885b10b2054c1db851087770eec2dd41bb8376262a54ac04106492a4e39682730f31237e46f8a930df11e863df83d50f412a4e46f829b0e510ece3ad82b50eed0eae1d983ab0a212a4637f82b50e051c662d480c5025511d621e847481671e9c35280b30e790a3e1478718947703541e0c5390781237e14f82990e05217e1ad88df0902006418846b78692217a19ac33514751a1e35b80b10d0d25a636a81670ce9259636281890dad23ae1b888ea92b30f9c2fd462185da18842f9495785da21c24aac2dd10e1234e469895712aa07c44ac495783ea07e44b349018aca043247ec97508aa25fa273c4e90cca139a2c8cab105f50d3e1a78591020d234e4ab896503fa25a2417c507145d1b06480882e8d731ae41f886c08d6b0fd41f886b48acf23f434d40558416021402a450186b6013227ec50109fa0c2c469455f8abe159c27745eb94fa17aa0e8c1a903a11bce21e86f2951f0f6c40345ff81ae00540d445698ad2157c2b385fe9503197427345ff910617fc2fd441782be105a1c7c21b071d29fe449801a94f7147c12e826102b6246441980d883ff0a6c0ff40598066016253cc4c9108929de264812c9147228c00d465d86ba197249fc4c109cd24560ac8914895314ac254857881030dbc2958ae508160f24254402d805a0202168c93f05a20072537c76507fa0f7401b811494db0d7426a4a6b88da2962244c5350ae2122400d4a698ef20ad43ae4a67827a01f42d54a63833e074a52fc403023d297628b83f9048d25261f3886681bb057406e44258baa13fa099c319087104be21281328107020c0a7812e86a702844a440c9805e032216bc35305ae0c420c6c46d031a0bea52cc58905f6295e0058a7094ab102c529c1670d3111d624884749483026c06d4a3b868e0d9a2d2c1110ada15942d2812c94730ff42bf85dc946f111c517c1110ada04b2244c44d061a122238cc71b07ae1c7a147c3db07b21c62127c24f10ba0a3c13b4a2d86e60452512c56f0251288e159818f04b90cde33183370ce119663318ab70cb1287603f834b14cd0e3e1c78a1c90970cd44254a21869a2be22aac1490aa901de03b803c90eb0fcc43a4a1d8cce07641024a1b8c1a210a2e5c32d0986172a41fc183107d237e24081a491bb0ab452646338a5218ca333c4af0ccd166e201859a84770abc11d469791ba1a5a359c8df0d65280e2648126905f12bc4174a01899223ea4ffc2a7149921f604d887c8c970064325418d8386063242ec24f10b920de1098af70baa20da4a8c951001927be215862b0af11fde25684b10fed27ae0698840918f034c130430f861e133446340818102015a4f0c2c104b9277609689bf8a0e097a40dc5251035268e23f8510934314dc2444827806e032240cc819104d2666196801c932b112c1bf499180360424148436d8a720db2459c937116507fe0ee81fe92a3153415585fc929f20e4274494b929627bc4cc81f913c1252e4a581f103fa26524a5c99103ea27724a4c15501b1251e541822e928b20e4117494380ca08ba4a0c2d1003524fe198801c9273098412e815b01b1206e295881a926f09cc13a86c4923b23cc40145a38b460982138c73104e21b4248dc9390e5d2466130890381461442478c12d0892112c52688e5816e006a060c2af018122fe529801c8ec31df415a87609033102c40c486987a621a2451c539114517f620085fc91671cf413786dc915f1dbc15a87528c1303543044893813e1442296c5250a5922260ae825a87a70f641e94873856615da1e9c3d30f3521a63d383cd0f6521461e185a1077d206e2948820902f0dbc40b47e38616) (ReplayFast.packedGroup 6 0xe94104896f050606ba038c071028b05240a581c4828713ac073c00701cd04e64c38b1b1311041e1088027000e2b24567805f01de040e12680d6819f06d403f83ba8143009c003889080ef0a34546403d8b12295c1804027804e0952001c0030079017e0da80770007000c0c8403b8b3a2632013c98d004e028c00b885b10b2136423385bb1302050c0678007004e01a4035803b12ee02844b8805f069a296409c89730056160c4a940cf804e00ec4bb81371315009e01d89770376009c2758980804f00ec4bb80eb019e25e40be8345014225c402f808f10ae26341ae83571312260c0a282cd0ae62ad42d58a710b722ac4013846f08e2041c0818a2106520a0414483a1094a21ba067c0a112e2033c0a2898906ba2632067c345014225c402f85730b722634047801506ba2624067810682870cc44c14137800e06dc0de897b0202254a08cc34b130900ee0758137130202844b8811904ae25f40a1824d00be26141a48af70076050c02f8015032e0aec0678978826f0464051885b10b2096428880d3002e11ec13f898c8233216442d80a3002a06a408d898c81d701e44c240cf84f207b202fc05f1319025609b80ce80bf03ac047801502320d6c1ae8357130226244c1805f0352093404a896f074a155409bca3f1441025600a80eb00be06a442d88590142028c12c825712fa20fc04a40a58142095c07f405f82320d6c4c0835713060b341ae898901d6017c047885b10b2119c17d85f1150a04dc13c8107023602944b841378232119c1ab898306ba26241ad898101d6023c00a800703da25e410b897d058a21dc12685c112dd04660758015000e01a408c81ed12f2083c4bd813702f625d209bc4d3045a069208cc0eb10b6216408c84d9023711e44d14119802e09e4075808f000e028c052837912de0cc44b8898309b2119c2408981069e066207fc83d109a03fa075c015000e25dc1088215131a25ec4bc80eb03ce24bc26a40eb92ee08644be8007058226341ab898306b62604166835d131208544bc821912fa017c0478279051a25c408385b715620aa2073c06901160c4204ac21712f10086010897480ef06d403b409186d2262a03ec42900f2262c26f80e706d501ee1ad8007020101be0f88a64800f2614037834b1312001c0aa895280df01bc4a9800780f625cc003898100fa25bc18b8095130d01f600385bd130101be4c28079012201bc4bb8137131606f45bf8219023625f203cc07900fa0462048c46700ce0242073c3330655024626c898c800f261403789770692001c4b7815b029e25f44b9821900fa02444a9820b0b0606f44c54091930a0d24003896f026e01bc4bb814f12e601f40ad897d04322ad4558815d1312019c32d84db029a261c1cd82ff08ce135c4c64007930a0d240378977026e03ac4c3809112e601f400383a51312057c4be8219156a2ac40738953029b0c644c5854b12fd001e0a68985012225cc003897d02be2624213834900fa019c4c682ff156218145b1414d80de082c4bb4007930a02444b9834900fa01bc4bb82190416001a048c985069201bc4bb8091029a054c0a8895312e226244be8079074a13ea075c985069201bc4bb839f01d625cc048814d02a2254c4b8897d00f213ea08dc15102b6046a0c1c18303d905560ae81530237212c4b7406f80de25cc03dc02b029e0a12037c06f026e03e44a981cf01d2262c4bd896f00f6056c0ae897d131226141a584df106d04664b9802b12a501be1ce806304aa05540ae814f12e201bc4c4897306ce254c0d180d5008a00440d2812b08ce018c022803112fe03ec4c38317130a26044c587ff0692109c16488fd0dea0634377867d0d8e0f9c26e811902361bdc374436784aa053c188c0f912e509564b7825512de00ac0748972850b09544b741a380c6068a119c23312f502560a780fb12e500660bf8979073200644c680950b3a26241d28981090209fe1ad8310812b083c42e897a809b022c0264025931a019c1a480210942165415b858f08c2009453e807906ae0d744c18989059a2a2451083a50742119c2358469073225bc13f83670672025213fc46700ce0084250858f08c2009426e809590ae03642ff8353011e095c4b8810712fa050c13f8285020621bc19440879312262c21383688057262c1ce802b130e021c04a439d931609460e18974810f021c1288501131909464b7839d01e2261a04ac98504a22602048c98d12ee02544bd8091131606dc015898704a22612015c98b130a0c5c4ba802b130102564bb898b130a0254048c091130100ae0158251119913ae1ad898c873b0c5c12ac0ed12a502461ad80870cbe25f4034804d0432054c0a6896f13120954048839d0b6229cc4368974873b0e7419ac317130d0886236898109d6263203fc07f1309066620f8988800f051c12a8ab50b5a2b3c0038198827b04ec09e81c592de06be12b897c82f712044c0898b00d60194031817b12a6021c080898512e625ec1a484df041e07c40df8a65044204fc2eb8989056e0cd435b898682f7262c0358021038a00f42c7859302f617544bd820f03e2088426f898482f726140bd8349035e26020bdc08b12e6261403580630042119c42d885902f626042e183990c8e085c4be898d08f211fc06f80e712dd037e12b890301bd191e073846312de04e409e897112fa))))) (q (q (q (ReplayFast.packedGroup 6 0x1a1c05780ad0e8903be04f88b081d715ec0b740e7813a042a06fc3d50bb1035e16d832e819f23ec46540b7824e02862b68a4c81230b7c217408d89ea0fe42f4408b889a0c34241407f81c22a0a03ec365068501ee1fc80af0bd101e603c86b1015a1d0a03cc0af01621a12038c7270e3e0d8c38b406b88ae01ac1ec83db0ff101be1ec8a8e8007000c4cd899303e2265a035c457103e115c1eb87fc80bf2054205882480bb01744d880ed12c1017607c80e912b9016e4308120807b0b74360403b855a02dc526402b895a22f2013c2e714bd008e264812280330dbc16f83f706f9002e35c83f907ea202a003c5630ac20cfa002c50704b9000e00189f103f2278a001c1fd03ea277a000c255000200140458973000603e44a94005803200144c083bd13120ed44c3800312a625ec0118977020e18144c2834b08460242002c97b004625dc108800312a606d400c8399000a163c53e8a870416064c00582fc800b009c00380d70006254c4bd802312ee00641cc824d000a26241d8821a800b08440018953036a00041a8802b027e25cc32984a100be00142d785c880570004035802a804725ec00c8399000201ac0018953004e001c06b825712fa084c0e3802313020b0c4c48351028a1602011c00312a600641da821a80430f3c1ea879a8003009c00380211302008c03e8359131205244b7800101b10066013800701b1000602d897d004600044b7814900762622000c985007a00844c0800112ee00640018953076a0ef44c389890846041c302809080b7008c0108981028e052c0804023807a00640008977042201fc55a800312a600640008977036a2614564802312fe00844c08313020d008e01184a0807b000c4a9805b01de00f40108981075e2614001895300ba00844c08019000225dc1a38983019e0b5a02dc0211302009c00380d9077a00f608c89888057082c01e4021930a006400089770422000c4a981b500fe0d2410585828003261400c807f0006254c003898b0396137c0348345004213ac4c0898d00de0d741ab81a91312260c1268145000225bc12b883712f900061d280951442000401540219316008418489808043119c1a2801909be001c4c6835d06ae26244c18a89156218141b48505084205cc4b9401992f6262c001895304a2008400c80070441006600c898c80572c5c2ca84a0804325dc07389750042050c4c04025949e0692010c00312a600944c240198006254c003898500d201e41ad83571302260c12880210b8d000e003898d00060064015897b01d61334034402b930a0064001846700f626044c68007069201a41ab80711306181416685908033262c044897b0392000c4c6805b12ee11fc23c898b011225ec4c284df00f626041a48467005625cc003885b10b200644b780a106d218143038ab10baa0bfc27f839901be25f200cc05b12ee262c044897b130a137c03d8981069201ac0018467005625cc013813b011a0da430286070c022ac42ea82fb010e0bfc27f82cd12fe25f42318983006200644a0408d931a2614044897b00d601ec4c0898b005625cc210842713120234109886b12f9023609d834908c6137c55d405b80f626044c58985069202244bd806b00ca000c233802b12e604dc108805b0299000e03d8981131600ac4b9808d12ee11b4001806500d6022409b897b130a0534108834900b702843088a58800701ec4c0898b011a25dc236898d005625cc003805b000625ec09c898500d2260c1a4835d059a262417d8a270a09000e4bb807b1316001c0db80690006261202dc07b1302262c046897708da016c26d80eb12f606dc36c40eb80b608da046c07b1302016c4c5802b12e6001c0d3866f034a04f44bc8975011a01a44c2820301d6136c26f823281d700ac4b9898d130a0d744c4807900b6196c107894312f5023603d8981131601ac044897b130a083c0f881bf0692186203dc98d00f625ec075802b011a25ca080c65d12dd03ae4c6835b00fb001c034405b81d601f44bd8975039e25dc0bc80890356262c0158973004e001c08083450206016c4c2898d00f604e41ae82211302260c4c482cd084e0bec2fa85f7052a29cc0ca824d050e103a081c98b000e01f44bd8101068a073c4bb81ab005625cc4c6807b06ba26044c4846d027e296203ec985005625cc2c2802b12e601f44bb898b09be06ac01380070142035c12b897d09fe040c2eb8981056e0d241b4407d9316137c0d5802b12e6009c003821100fa25bc050814d1302053c2eb82b70a0a16d44c4414f80fe08920a6c211069211b41b4860515622b3c2c3407d842201fc0d5898b005625cc09d807d13020d24535407d829a06ac19a802b12e604ec108898b09be01fc32d89890bce053c1a3898d1306167403e897d084a181a0a7c2110b99053601589730852261c09d82111316137c03f81ab062e08944c085470ba504e61ab8100820725cc013800701b20ed433240a1805625cc0138427085204e2043c349040d01c6015897306920d740434003930225dc1088079068a26341ab835d13062624001820b14b1000e0138007027e05244b9896f005602844a98a210bee2c5c53985950206000a037c98d06ae260c1ae8989059a05dc03c8345004e001c42b818f02fe25d44bc820f03e201c40378ab503c2137c55882f905f6129c14383a30742) (ReplayFast.packedGroup 6 0x1344cc40278a6e00c419e814b00da08cc28f8027009a0cb400e8511028a047c1b94145828a01f2036c33d00620ccc29b8233089e01b41a4835104c615ac2b1856f052613ba08fc1a114f5046e33d849d0d7d039e18f801f0685022628f83730c9101f61778325005e047a039ca1b0cd901362668309009a035c241404d899a1e1a01fc6e5079e1b9a018c333046600c426685ed022224da018c04d007e1054018403f861600fc0d08031009a0ccc29b823300e6120c49b852110d6106c031815900fa2c4c0c88255008a0b4418f407d861614dc24181a115e2046c12a83a9118501ce01f823308f20d3201fc031009a00fc20b8889083900fe29b830b1342098418580d30762230c2df4031809a0ccc29b82330a7601cc1f68031099a0c2419a806d090500c6026853b00e60fb411983330a6e0cf429080e7034201b4070803f10be0c8c18d88c3003e0114541808905a2046c16a8a31006201f4526403f846614dc1998b0d0bda13a42418305007e14840c882bc807f1484117803f057b006c4498a4c81cf14dc45680e71506168a0c8c0110321039e119804d0a7601cc19e80e706660fb429082bd0a6e153417f403f807e0b4c19242bd8a6e142c226847706460c6c461801f00620114261808909de158c272834081cf08cc29b833d066601cc02684850bda13a407382610527113c0458b1301a206442df40e78a6e121428784e90bda14841a882bd067e24bc073829285a700dc526406d88f611e419188c300da13a2071c96d137a038c4d64191855a2934019819082bb0af4034407384660ccc039815d03420cf41a7847905a60d941d6860302220b042b68565055a2c4c277436582fa0d862ae8110869f17b4088411b95e2157c08d42d386162364281850d118609520aec33300e60c2c29b89a10a1e18244f0407381c224da026c2330a6e0ccc039834f067a01340ae8479099a217c1b28a4b06c214841694365899a0a9c48a841e82bb013429b815d14960972026c33d04660d54119833300e60d3c19e804d01c211e442f84cd0a4214dc54e836105a7046c169825e86c30b4400e831f003e172a1acc0130c950136119833300e60d3c19e84cd0a6e05740268355912a02862b78110809b15fc54e8263009a21f405084ee82bb08cc1998073067a14dc1538351057a05721a8c26306a61712169c2a90146018c1bd801305a6226a1a7c233069b17b4088833c86970aa412f415d84c2022e06c809b149901ce18583e306460c6c2b488c302ba00c4039804506ee022c0448ad50bf10d26287844d065604a21a3c57f00d22d64274432b81860caa1a2c57f00ca139a07fc25d058a03fa19fc2bd125e003219ec333126d05e62bf85a6817b02f4322415d8afe130c0bc813f02b9095e1148256866b13341848486866709cc1888732861b0384186430185fa142c287830b09fa27ac46185f884670c0424884990f9a0c041198301093209cc39d831181c20c42195c0bb003501ee1b7807a865301040ea40f38566076407943018602038431f43018f92127c36b83010623067c29b830d95ae0972180c7c9092a1f1a17fc91912710bf60cf87de85f71ad41fc86be85f315ac08a42e1813a03120aec57f07fe10e20acc15d02b203fc131405b808e016a16dc3870c350b3e31282c70ccd0b361b885f88593089c034408386a6020a0abc1571265039e07389fe858b0d4c12f42c38b1a12d41c784e28577130c0ba40bd817a239215bc09b01b10aa648180d8852b0dbc0a641b38366259a144c3fd0bb90a1e1fe8958850b0bb41f48a450ac2158c31142838a0e14241f4845c8503137c4fc40878e8e1d22014c33d00520b2404385eb05c109fe24d86dc84b3145428b880c84af131444142338a761264119425586da228a128c75b0f9609ac36b42458cea1a2413586a4846f0f2c1ea86ec84671f243e8849d0db5089604d8afb01b1054e21c815308610886139873a805722ac2e8802a843700bc53f403180620bd210bc8d507f20fdc35742158afe0ffc2778341010a0842109c4c9024e2804309409187ee0b7c316809084230d04597833e841f083c3f884bf0e45083e25e84bb0e2d082e25784b30e4507d625e84bb0e0907c62b281f503e10826114820880fb15bc2b6807c8413159430b41f584e607d2103c5650ada13ba101c4b10fb107fe2098a3a83fb12b4258873e83eb0ab439941f180c21ef20f3c68f056a1a220f0c16d0871073e40e86628397145c28c872e838b12b43ec41bf8d0609cc35241bd837612d40da41bb8db609bc39d41b7895e1f220dac73704de1b5a0d7c63f0f9505262948148834f147c47541a3896607fa0ccc52708e9022e29a808a832f0dc45374195855e23c20c9c2ab132106462628b08831b12bc400418b89760d820bfc513111905f6290883082f71324467404b87fe012a0bcc57f11d105de20589ee82df03944d84155864a0b3c1914151888e29b4241414f834206120a6c5170bd101ee28b807a82970c2c29a8371077d05262208472828f23d426c41458ade29320a1c18b09c104fe54084ee827b0f0c04d8850804b0094130413b8846229209bc51907e20f5c05881370a320fc40588244826f13e42f4401987920062090c1a104c104661e0878501a6195a085c68105361a3a083c35510fd040e28b86148203004400a80c4815b)) (q (ReplayFast.packedGroup 6 0x1c3c14d877a807f08240bd403b9126031200ec2990d9100260e284b70405000600e8001001200ec13982ed00ee00fc026801d00760bb403b8046807709cc0048001003a00ec24a804b012e28dc3d14097807e1d12025c03b003a0f64025884901c216a401884ad098e025a025c273007612540258738807700043d28001003a002401d83d9008e2124070812b0b5204445178a190ada15942b7841905ba00dc062809b137e01fc11a8a9d03ae04cc40b8697098e24c4348409589621e5a025c0090002007401fc537033e248c57382528077002400e803b04e6025424a804b007e0a5c088874a80970074004803b012a12543d1403f803a002401d803f04e6025424a83d907c6012c2568739012f04ac2d4811101521aa42b688d0812b00041398095052e04443a6409580021e9400e8001007e02541fb83e300961f8204ac01d001200fc000827300761f341f1804b012a21243a640958a2624c438784410bc21d340ee80e10ef5013624a8738807f0074004803b0a72144c263803f092a013425682730e96044414b856d0486033c40e80d304be14f4439404d809a1f9c1fb8806807f007426380010a26025401f8047109204440958931052e15b40548249024e0e4c16e83830f49025604a880907e61f6204ac3f10479011e0008220807f0f641ed88088077111c17e4009803a002401d82ed07ce022201dc001007600fc023403b926e000400e8537012a15642b6893b007614743ff8a4d05aa28c204ac8450039012e174804b0fe60c6a047c6df07f619e203cc3f70ced00260008009007e01e2044c125024e143c17c407980020024023c0470db501de09280b70892112c19540658a0e142c287851d004a026c06c815b02f1011e24a86d8807f127c24b87cc80130074223800905da0492004c001003a011c1788009008a0c5403284d510c9002629d801d000200ec1f6803f088e14dc28e800905fe007428e804705e2111c1728001007600fc29d83ed0012192419185370342217c00d88930146038a01fc7fb093e08dc01f40478ffe007201dc4470a6e0c2c12981a1024a184c0a8889c804f111c17980888003007426080270c420004109800f008e00ec46e82ad0b31011e013800104ae24da000c01d0982009c2bf88a111f6033c00b88f5000202f408888990ade0d7445d84348003007401384c100ee033c47a853f098218843b9853b011e003c441822d114215fc28e889906ae012c45f8057152600042fe8297121e0b7402383f7088a1a42023c53b09622a4a000c53b1526031c0df80790002011c384408f8afe13041f1837901a60f04208889880ef00742608159004e22844a28882805b0f8c0554027803a052c00e84c1025a033c00b88fb098e069c05e802d0452082410284ef0ac607b408489350136005c197808f012e149429d822900d60fb420a87d30982049c16e8a77049a144c5498027137e075c03b89bb141e27044f682b3062a05042bc8a11141a19b419c80950c1a091c421823f0e5d025e11484e9028e0d6c1ae889c805b007426088fb019e005c0d380bd012e007426080cf002e14ec2638415065e05641f6806b001e009c5498a0f14220cec4d2802d0289025e0d3801d098e003429c84c1019e034c1308603001e0de454e815505822a0c5258609012e015c2f6893f0ac604c20d3c159025a007426384c1034e021609382290412021410641a78a7e007426080cf02b2069c088812b01c220bc2b2809b04be0b040338898834f007426386b30a761a9c0df8a93121e0b74139872f034e12fc37c41a7815e040a0aaca8b0c05052e176890e828b015c0328154825b00740ac89370982049c1788995025a13040a581448323034c0124179889606940024085968202144a7415991ea0072010c0210a5d01de2608a770452082410289bf00ee074a0a5c5e3013603444ff81a5058200120a2c50704c223ec0d241299486224a090c2730e7104761fe857f050e0f9c0a988bb11b6042e26c84e881cf0b7c081406d82f2130c4608214809b0fc41f987d6806b0b5c47f401d8f6e124400e87b88063042c14e82a30e05009e1398086803f1334241401d867a00c41998233003a007c06180bb0b7e009c01a804d06160f7c18d4027806a0c2c1ef81a7061e0b4418d401f803a00c419985370466009c01a837107be007a01ac415050e01242668344804f0074018850f004e252408e83df0829009e018850f1292142c00e851f05de23dc20a830b07be27aa00ec233066600c419e801d004e013429b80c3017616fc0368045063e1fcc01a406d8a6e00c419e8027018602ec2df801d0a3e018c541854d121a02241548120806b147c0228325063e0e1c2888b0d012e00d2026c537018602ec2df851f05c60b9c1c4832b1222144448981a11506011401a4027867a08cc00e833313fe23744a38144803f147c288855b02510076018851f066614dc119802700da007c1c3838d071614442ac8b0f003a1fcc073832c803f00c41998233009a130c201859b05ce0d0c00f811f8fe60c7a026c53700620cf4036802707be08cc02688dd023e05161038a4c823f14dc018851f065a00741998b13069501b619e8031089e11341958233115a11e42f68a4c804f00c40a5806d067a0ccc29b8233004e030c08f838906e60c940d0822504c5047e28f8a510a22) (q (ReplayFast.packedGroup 6 0x13440b5876112520684438812b054e05443b082bf055e02ec06d8171137203a44eb41a182a21d8400581a1048e177c10a40ed90e203b2078c0fb01e226ba102c17100d6045e08b80bc80e304ac088856d08320ab415782a70ade0a5c0a8816b0ec201c409682030016091c33682d100822154062809f04460a7a096c12d05b101c608882a702a21d84156856d083205ac15f82af0ade0a5c12c820300160b34123866d05a221e442a817102020d0c12a81eb0f3201c410282df05a50b460a88761063e0c2c145425982220a9c0a88761055a15b420c816b057e0abc2b7829707be2904131825910f20d0c35682d085b3030c51640f789da006a076c96b01da03dc52089aa85af11441d541a18342203c335871a81db26e4076896a85a727d44f381f9133d0b463b0829a842b1e2c392882d0f061daa048c319058d011e0e083b3115e29a415a843d052a0244247804681230a540488214859b1e243b48723101a1e0c41542cb8a9e12bc11c42b58eaa0ad43b84205901620441b187da80ab0154102423982a21d8411c423d847a200a117c22f0f390af60a885150ec2090c40e866305790b1e0d481d4857b05443e7428b903214b42bc42398f121da411c878905161c8a154c42713a90a8e1e386a50f4e01ec3d9429f8a5a15da14dc52d0d250a4e2688a0701e226e2144ca2903ad098e0b8826280bf105402f428785461a92084c00b040604242048829097a2ae2140c0bd04d7059c3e242678ec222bc1ec803103ce2a441d9876100fa22bc25e80af87f202bc04642638a2a082446441d186160c7a031c06303a1051e1b9814680fb0ecc03e876084b30afc0b881510ec203e212bc41502e20afc0a887611032093c4fe89e908aa20a2097c1510ec103ae15f817101b616840758761025e1f1212ac9b301d2273a02fc24f00be26d407489d281f3095407c80e912b509564d780ed12bd094e28a845884a3018c11a40bd817a1a920e8c23503a1093e4db80e913a90916479814c80bf017c3dd41438a52050a0e3c80f07ae20b20e0c1c1097212dc25a87128383070439084bf0fdd070625d84bd0e29017e0e0805f091e204a0e0c05f091e208a032c44700c9005e51a84328027005c00980c48373071c0e081b913b505060a08a16847b0fe435e423b881615d211bc57f0bf6054c2d9422d845a1e3a106c2e70419023604685d884670f6c1ec879e803b007436241f78ca207da117c3f90d3508b61fd869a844b1a8c39d408594f20212110c4450f3906260c48965030e1be2094c1290189087e2bf80b707c61d9c0a9816c842b1c1414d876c8427130420c420d8be615942e782d90511082634f87be823f047c35942038a2609620fbc515043d0236278808c81bf0fc406f41ad835a093a0c5c3f703150716257869f112d069e019834283431c1c14d876e833b0b540cbc03705e906561d984bd1521051e0a385f282f714841b88765032e02ec2fc404987fa15fc1f38287086222ec0244179803e05fa083c7f3020e0f120b0c3f50d7505561888150811714dc0cf825d04c2056c0aa808a82b3067c1864155854e0b020a8c26d0ead051e17782e306560dcc4a441458d8a0a7c36141418502284a09fc2990ef104ce4858738825b06740e9812583aa010c11a411f801a237a026c8b70e75007e026800104da007c24a875d146e000400f849907c104761ed866880ef0bb403b411b81b629041ba8866803f007c000875e80f30dc41ef80790a6a0c2c2b7813d1499042e39c82a10d41042615f817102c1007e0268849003d036618584888157190c3df401f8212007c260804d04760652047c06f09221e8203ec49114d1007e00f807d0afe023c26088a111320d740338839009a05b41aa408f80fa007c047811d050e22ec523810a811f007c03e806d011e1e34055408f811e12443db40ab803e02ac000851301c20364248826d076619ac38040ab803e02aa03ec07d02120bb403b804c8213007c071c00101b212441f040d9800209b43ae40b790720b2a055c001015500d6261859708060b9c01a859a80fb01f400080e103ed02ae31784910eba099c39c408f8d420a8c386407d80fa1a9c000801f011e09b401880011242144c37f86e30e9d023e35380310f2a12c428982470cda1494534857680fb131c34b80010fd600c42928513048e19b403e8491076615da03ec01f0f7101e629a830b07be0dc409e848c803f007c2d4804c803f013429080b707de01e403e808f0afe28e41f38287003e054c09f816d11760d1c2ac8043064a0c8c1c485ba811f02dc1f7807d011e1a5203ec0b7000209b434483f90ea501e605b83ef009a01e447c808f01560a1c523807c81571a7424e80ab07ea0fcc33b40ab8d3a127408d83fb0dc1023e26180aa80f302dc000808f115201e2047c0b7000214ec122825107f212743674079811e09ac03c40b791ea02da05ec26d0d1102de02680e10062000428987eb04860b1c13687eb0e9e1d6c37f843f03ba12aa03ec52107ce0a1c1fe801f110613a403e854301761564191832508fa0e24429401f8afe0a1c51c83fd02a625243b28049076e1424287801e81570b9c2cd834310f2047a047c08f0ec60fec346408f87f20fdc3454079811e0fe403c40a38d6a0bec4024085898a021204bc51f0599013600081f680971c2c0ee8776808f) (ReplayFast.packedGroup 6 0x462d4802d00fa008401480010a72130c29080b7002200f429080e6802300441758041008e0c7c03a806e807b084429c8053068604ac08080ef018a026c083402d80fa008406e83d300fa0084261802d0afe2284036889909160d5c45f402d804201f401480010a760fb40238525016e16a40b8802d038a2762016c03100a605fc1f780a3007a116a010c0290042030403c837100fa1aac01880eb01b60f1c047853903d2000402580ed07de21c401680d58336098412e80d5058103b6289822b064e03b2025c1710412012c4e340ed8a720004290811106e215742b7851110e210ec2f240eb87fa087a06dc0c1000205c41ef89d9041214940bf86c107de255203cc07d004203040248029004203ac1e380c100f204740188001022215bc0768509022a0b7406d40ed805204442ae8021025602ec0758939078e00a40cd812b022215bc05e40eb80520084060803100021aac116817e81cf156c2b781291499038e2bf856d0ade039a037c30305ad00863558029000201f4290812b022216a414b855d0ade008429c830d033a063c094802f0a26087c353817f04860f1c03787a105720c8417b8198804300a4088856f0aca15b414b85a90d56000403e80e70a4a008407140e79142226445d835d1129026608081290026003c228809881c71a9c2ec40dd818200d206dc51303ea08b4379408f944a293203ec02901c201f4002c19b000a074a03ec07d078e023c09581110ade00b416c40bd8176030c290801b05aa0b62047c15501c216a4047409f8cb2288c319408f805201f41e98539078e148409581110202004c2b2855d0ade1144288823308620ee4047400584a207a4160800503090246007809f01a60464047ca4b0c0501f6070802900fa0304018800102d6023c0bf8567041a0442047c031000208b40b5817e80fb16a40aa816b01c200a4018822f0002144c123864f106a1ee203cc3db0f8101c6143871080c709ac352406183b61c4202fc7cf0f320b7c453404785d62a52016c2e3065500a60958061005a044415382bf055a0abc2b785650ada00a401b807111c6014c023814b06fe23ec17080c502a20244163809b0ec20c5402188410409011e08882af005200dc1568565005a15b4471805300e2018415382bf0ade0a5c023801302020b8406282f501220b1c04d809f11020c5402182110bda07940b882670272045c035828f027a148c02f808f0211017e3a889f6808f04441578029055a00b42b6807100c20a9c15f856f052e02ec1c682e700fa05c4023805f00c6038c05e80f104d62742031c0e301d5017e4ea80fb1409011e0ca80628053044401682a7055a0abc2b7856d052e243c0238029099e220c06d82368053044415780470202004c016890f00c20a9c15f82ad0ade157414b852102e20b1c43c804110aa031422888930a4601e40878545078e0c5c22d81a900be00a4127407984060b2c0d0402984c61a9c0b88255005207d4349402982e208244e5898f138a2734236802880bf065402f4047822200b4157856f0ada01f4088802d121e0abc153856f10e224240234061805a01e408882af0ade15b44418237054e0ab4030856514920a5c51b80db82a2080c16583e3054501e6095807902221594030802d055a0abc2b7856d006e004c51b88e305ea08442d384cd066101e6095806102221594524802d04260ab415782a70ade0a5c03c887900822154062845b013e080c0a882cb00160b34054879904ae088c1e380e70f4d01e60a8876102e20afc07c81d1148101860888565149200b415382bf055a0abc2b7856d052e23e403c81510ec201f4131806105960b9c35682470cda0a2a03ec88307ce08da030c12b02221594153802d00f223e452482af008f290412b402d808e0444157856f0aca0184016807d01b6040409540db80860b1a03ec02d022215942b782af008e018402184cf054e0afc1f3815109a21d8450380fd12d500b608885650ade0abc023806100860ab415384cf02a21d8415f81d7145210d401680dd01f1010e021831902590186023811100c204ac038c56514560fa452482af02020242030c111054e0afc15682af052e0184038815109a2249c3b08929034101c60308111055e05c402382a7057e0ab414b82e705da0704031815109a20a044eb406380fa1d8434a83b303ee09b43f683db0eb10186088856d108a018408882af02a2002c15382ad124e0afc023806302e20a5c101829b0a6a0c2c2b8812b006e0314077813d01360c6407c4063854e04ba030c04702220a9c15f82ad055e0a5c17382ed00f207040a887610d5a098c14d405f83ce22bc03d82b4808f0444156856d08320a9c031856514560fa41e382af099e05c45248061057e15bc09580a902022904163887906861a9c023805e80c704442b68419054e0afc15682af0ade0a5c03880db02a213440b587611252018c43c817501da085c15e823881db05443b082bf07ce21c408d829280c704ac08882a702a21d8406d84d1057e0ab4157856f01da0404031828914ea03e2096c15303c1036e0958111054e05443b082ad0ada10640b58071055e15bc14b80db040604b443c804110aa05d40628217013e0a6c1f18222825b05443b082bf0fc6075c1288a290b1603e206dc3e7025901c6088856d08320a9c15f82ad055e15bc14b807102a2)))) (q (q (ReplayFast.packedGroup 6 0x2560d687290e6209ec4434091800a1ce2047c551091e18e432c86330c4a189c10c881d0c82229427084e3081a2872046c041000a047a03dc19f000a01ec06481d4810b021407a816e810b269c07489a880eb105440c8a14808302140d88085099e0214314816500ea145402087b5048e19b415287a881171eac3cf86f70e6902261a98005010601ec43e844280a707cc029408580ee1ef2025c04b0fa101f6069832901b101ee04d87e480e701cc152407991721cba03bc8b5000a09d4369407591de1e72027c453031100e61f18300802b119429b8015033e0ac420280390036238405c80828083114c25a81b68073013c02082ef017e00e200ac015033624e2028c0510562101c09a8131013a209a037c299048d019e31c81cf0c49017e13a86d680b71cc4150869880b309cc39a405385be0e02023c66d0c8204ec48b4043889e053a01fc283050900ae1e6807a804714ac0bb4017802e29e400b801f82a200c429d88b311ea298c0cf8124802f007c00b811305da007e0238023006214ec3b98a93121e016450180310242149c00f83f7024e15b401588df0bb100ae2a080430bb1008e0a880310a7600ac2648023078e22cc17880cf14ee280428783d301a627ac08c8603060e0c540af82c903ad008e01582dd002e00c400f853b0ee62a4c09083f70a4e008c02c854100ea193c306838304821cca011c0310a7622cc178801f045200fc0e98a8d00460acc52d402b8056011e01883d90ee500ae02382dd0062007c02988df0055014e023803112420b7400b801f05561fb4021802a808f00c449080170a3a13044a888df008e1f4c1198178808f130400b8031003e14ec200857f11421dcc54983f711320d742f7817e805714ec3b98a9300560fdc03a40438c9a20743278637125a04ca00bc017008600c429d81bf15260fec459801f0a4a014c02c8085124100ae1398046802f00c400b8059005614943c6801f07a6014e2a0864f0c9a18dc40e806f02fd005e0188017010a00ac00f805300bd00ae00b81f10056132450182f100b60152015c01f0062054400b853b00ce00ac1e3893703e213240678a77086e034c4f5822713ba0c1c0ae4059895a0252015c78d005601640bf402b8216089401580f314b501d628982470c9e24f42a04067810a22ca02fc06700bd01be14b8551110a24b40854017802e14ec43480310a762a4c3b981bf0d66007c25883f90bb2023429380ac802f00c43b983d90062007c359801712621dcc29d80af037d005e01886b3003e14ec00b86a7152608cc0374017898200c43598151003e14ec2bf88b3152608bc1bf88e30a1e01bc1e381ff02da005a037c5250962176202fc78d00bd019e48d83cb04e1017e48d82710caa210a02cc27303f9008e0f1819300b2112401140258a1e142c012405b940207b202cc2f105ca064a023c0470dfa12fc39f405385ba243a023c4b709721bea021c3c7007900c642485a904ea03840028077003e00c41ec86ce806300c400287ed0c9e010c3678a5d0ce900b601686dc808712cc361402d805a1f4201ac2cf108d00b610e8710805309fc3e840118a8610e2002c0290022001429a81588043030c04b4011800a022c01440078d4a0a743be400580220014298810500220f94002c5a90052008400280110a66169429087d50aae0262002c0110a66001429080bb018624e40cd87d5020a155c1c6800680430044014806f1499004607085a9000a00b42618035002200840148539000a148409581110aba15bc0234011825602a401a802d109200c400881110042082c071800b00d6014a01ac849006a00b6095802d0052010c29c80050a4204442b6855d0ade0084023c129006e069a016c02d0087011c01080111092010a023c111002213444248927006200141068791082a20644a6881b0169010e11e8046806b00d4002400781ee001a016c59700090086263800480272a2c54e8130800b16a40708029000a004c1f287e8802700a40028539005a04ac0808043002611440cb80a10022212410780590152148408885650aba05f410d802107c610c420983b70639010e0958029000a04442b688fb0832033c06980910c060c4c525889c805b001401680a110e100b61ef802906e2023c06180bb05c600b201ec2ed01110016014800500331f542b28110800b0044002821710922494018811100861f2c101803d01c6206412382490cda0e4c4528018807b00444248005007a010e01481110ade15942b680050022212409580a9019e106404d882f04be2a0c160806709b217b402d82350086075a002c12b0022212449280590152044400280e300410016014812b01860044424807500be00140a34075822215b405d80ce807b00c410b803c80df15943ea406d8a2a1522030c79903161e9a00cc821101e1fd400c882c80b701ac492803100b5017e4838046807b080c01e87d080b71cac029c245100500860b886ad00e20082025c48f0f9d011e3e887cb00c21f3a010c0210e2100f63e5805f0f4d0086352879900c6016a008c84902aa00442638011022215b420c801102a204ac01b85a900b204442b785650ada0384000853b0042040406281eb013620bc12f8a830582019c26c8899046a075c001804306320a3c0a0871c80430bb4008c15501c201f401080dd002100b629c80d50035) (ReplayFast.packedGroup 6 0x8240b083d10057000c3d6852b0f7e102c049842d0566187440e8201005323b43e34001916a0002010c6d104de1cc200fc6cd04de1cb200ac57d1165003602786d8800300042be87bc8003003402c800d0002005400f84c1005214e447a80cf01a6180c13082b3031e048419b8148803f00a400a801f001a0fbc1f889570ee5007e0068525002a000400f892b023e05fc06f83c7007a1e9401087a2805300340148001109e1cc2014c27300190086289817f048e011a00ac00d0027000c31f400d801a1ef2007c42b0c562292006c1b10c52005400c85330faa15942b18561019e003c006801d04be2a0c00984c700ad00762b285630106034415b401980061eda00ac1b1002a1f0c35981650d2e12b4045401583621acc49587e9078e14cc0b28697002a294c52a81cb0a56092455c83950566097c0668221074d00560638171002a145c279851910f61d04072823a802b247c3bf4011858a0a42005c0650245001e299851b070a1442001c01d0b5200744248077002a006400e800b000e004401081110e2215bc2b682970256000c01980370dba0d0c0c380608007001c00e800b0022008408882a703d2000a010c36102f5004600e85a9003a2124003801100ee006400a801d00e2114c10580210e22061c08882a703d215bc2b6812b0152000c01980370f4e08f448e834300a61e62010c0290cfd000e00e812b002a0444153855d00ee006438885370a421c6401d809b137e01fc4a3804514c21b7446981cd0005004600e8111000e00742ae82a703d21484095804306b20caa003c01d0b5200740038011109201dc00a8019003a0444153853900421b72008c01d109200740888077002a006400e800b000e1c441ee876507fa14e42b2855d054e004441980bd03d2060412e807f128e298446980fd1295008603b801500321c440c3801d025604040d2806304ba00bc4a38038800f00742d4800b0032005403b802b00420074424801d022201dc00a8019003a01b438882a70dba061c0248101034a018c01b80330576001a024c04900db00b4118808480c701dc00a80190e22061c00e87190136096c5418947008a00e2015c12b0039001e0038217094500a6378802b0dd5002e00e88490015008636e84930f9d002e03b801500321c4403a8029003a1454229811101c204ac2d482970aba018c29c807d143e01b4010820b0016092c22f8081010e07240d1877c810f05c44b486cb03ba270a040c1c30db901b600a801d003200a403b81110b52018c29c807d0ade157414b812b00da04040d2407d81c2044412e8947040d01b600a80750032114c03b88330b2e21c421d86ad041e0b7436e81c300d901d600e85a9003201dc0388075003a0054088812b0aba01f4010800b0dba1c440c384a280fb007409580a9003201dc03880150102002c36e8711097a061c12984f7087a01f2040c01900ee0074088855d00e201d400a8453106610ec10586dd0e22061c3c8825280eb006400e807700ea006403b806380e2145438884bd0f8a1ecc031879107a22312014c01d0b52006400a8077005200744248080804302ec0104081802a01dc00c8231005a0202042c4d113f502060b88063139101f60e3814d101d01d6060806b07da01d200ec019002a22ca00cc53307d600744248018803b007400a8066803b14cc082801d07e200541f480798d9e09bc397405b80b619d200ec01910920594299801508a6032c03381bd003a1cbc28a810503620f1c398836f0a56102c03c807d01ea03a4305863480fb0dbc216863b0c3e03940fd4079918a03d414a401d84de005403385330196114c0de86cf03621b4405886f70c1e007415980fe809f09bc39c4019809e059429980cb003201e203dc5a9009604aa03cc01500ce08c40dd807b00f2126c10e89e280f7051436186c50d9e12f409b407984de1be2033c6d504de1cd202dc26f0d05013e2998015009e0136480811080970404020c1a5113e24e201cc1b90366258a00ac077002a00d631487bc802b01040028077009a0e4400a8035033e2384476815b056600e43d983530a56167c0ec818c802b01dc02680410096067c470807d000a23b4159819f11c203343e2890507221ecc00a80810f4d012e03b8005006b016c3be87cf009600d411f873c80b70a6439e404d899e0014026873b008201343e1824102ca06c43d285530f6100d62a8829700ce18f401a404d80820234026805b00f223b4159827903de00140d58077049a09dc39a85db03be059c0b281b10e5e18c43984079800a013429987d50362158407f82b30e720a5c2478663058619c202dc041052e01e40cf87d511c223b42b1815b00b6223c0d882b70105016e47682b3033e238406687d50ac605a41e38297000a05940d88089123e0884254805a80f308fc2998079056601ec04f87c080f7090411f853302ca06c404f87a30c1e1eba03cc533036203fa026c005009a221414b808f05662a0c03c809501221f542b18165036201ec0448a4b02ae021c0b98084812b0a5c24786630ce21f542b082c280f3001414c82410eea05940d880790c1e1dc2047c005009a07bc0d588ed09a2023c39a8091091e05940d88a0b00f2025401a827d0e51023e11f8299027e023c3ba4095800a01340488529091e10f42a880770a2a0254505814309ae0d7441d82a91411)) (q (ReplayFast.packedGroup 4 0xf1c2ab800700f20fc4039400d8012019c4598629037614cc010800f002e00040068105078e102c1008673072e21d4445801e802f00040078a010002003c26480091166019c02d853307ea005c3ee82dd021a04142ab83c7004e01e40d880730041005e004806700b60fd445985330002003c264851d036200fc010807906de0f24205857500e6033416e80250245004e28e850f0a16112429c8191003500460d28010801f002400181b4801300240078013001300240d887bc802314e446340098012003c0098009806a0022007c4c7002d002600484cf001e131c00e400f8012133c00181ae8013003c0048011003b005c3de4011898e003a004c001001e132453c8011056214cc3ea8a03098e158c53b810505ba13441e380cf02ca0c4c18c801d03ae26fc3e984150396035c11382b306be01a40ae866102ae02a401187c10cc619b430687490f020e0c004806e8047247c02e400f800606bc0088001000605943f487bf0f9202ac1e3802b001e058c1b1879300a2132a007c0030f7e1eb41e8840b0046003c15980288023000401b802f0992005c50180cf05ba0bb435380c700220e443fb806b0f4e02cc081401194ee141c285850f14060bc4264851d0faa1fa42b2831900aa07540c18011014a0a340534037898e00be00187bf0f5a) (q (ReplayFast.packedGroup 3 0x63ab8003000228dc00c40038002006442480030a7200140038995034a01f2003c001000600644248005046204ac08880e10b5200c42b6856f00121c4401689570202001c09181eb09a2004c4f289f3006607e44ce40098362000e0008003146e0022001c0030002002429b8005009a0032004c0010b52003c000800900160014417804a801704442b6800505da002a007c12b00010026000800500060024006c05f0f95002600285210a6601ec0958041017624e408881810aca157416d8510800300040048014800f00443094001801222cc0d88001001e132400488b300ce0084299800d088e1f7408282dd021a) (ReplayFast.packedGroup 0 0x6001436982690001000e00082650e65))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20382 : (runProg 6 (evenMask 217) (s20382,get4 s20382 0) p20382).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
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
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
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
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5894 := (m.poolC false [15] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [39] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6109 := (m.poolC false [9, 15] [57] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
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
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [30, 54] [57] 0 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h32 h45 h55 h63 h64 h69 h76 h82 h87 h89 h96 h100 h104 h109 h116 h117 h127
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u36 := (R u100 Z1818 100)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z4437 u32 32) u45 45) u96 96) u109 109)
  have u67 := (R (R (R (R Z4438 u32 32) u45 45) u96 96) u109 109)
  have u5 := (R (R (R (R Z4439 u32 32) u45 45) u96 96) u109 109)
  have u12 := (R (R (R (R (R Z4830 u32 32) u45 45) u76 76) u96 96) u109 109)
  have u53 := (R (R (R (R (R Z5628 u32 32) u45 45) u96 96) u109 109) u117 117)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s20382 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5762 u45 45) u109 109),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1105,(R Z7788 u104 104),Z1105,Z1105⟩,(R u126 Z2390 126),Z3689⟩,⟨⟨(R u71 Z361 71),Z6124,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1455,Z2658,(R (R Z4924 u32 32) u96 96)⟩,⟨⟨(R Z620 u5 5),Z6468,(R Z620 u5 5),(R Z620 u5 5)⟩,(R Z1791 u3 3),(R u121 Z2951 121),Z5216⟩,⟨⟨(R u65 Z853 65),Z6894,(R u65 Z853 65),(R u65 Z853 65)⟩,Z2161,Z3317,(R (R Z5559 u45 45) u109 109)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5809,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1205,Z2454,Z3762⟩,⟨⟨(R u65 Z424 65),Z6224,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u62 Z1519 62),(R Z2689 u36 36),(R (R Z4986 u32 32) u96 96)⟩,⟨⟨Z678,(R Z6584 u104 104),Z678,Z678⟩,(R (R u100 Z1868 100) u116 116),(R u126 (R u121 Z2998 121) 126),Z5300⟩,⟨⟨Z958,Z7005,Z958,Z958⟩,Z2200,Z3382,(R (R Z5611 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u100 Z183 100),Z5980,(R u100 Z183 100),(R u100 Z183 100)⟩,(R u28 Z1300 28),(R u57 (R u53 Z2518 53) 57),Z3827⟩,⟨⟨Z485,(R Z6296 u82 82),Z485,Z485⟩,(R (R (R Z1603 u87 87) u96 96) u127 127),(R u126 Z2809 126),Z5040⟩,⟨⟨(R u7 Z716 7),(R Z6672 u55 55),(R u7 Z716 7),(R u7 Z716 7)⟩,(R Z1974 u104 104),(R Z3092 u64 64),Z5373⟩,⟨⟨(R u28 Z984 28),Z7392,(R u28 Z984 28),(R u28 Z984 28)⟩,Z2238,Z3498,(R (R Z5633 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z6041,(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,(R (R Z1391 u89 89) u92 92),(R (R Z2610 u82 82) u116 116),Z3876⟩,⟨⟨(R u12 Z547 12),(R Z6380 u82 82),(R u12 Z547 12),(R u12 Z547 12)⟩,(R Z1735 u36 36),(R (R Z2899 u55 55) u64 64),Z5141⟩,⟨⟨Z754,Z6790,Z754,Z754⟩,Z2038,(R u126 Z3201 126),(R (R Z5441 u32 32) u96 96)⟩,⟨⟨(R Z1044 u5 5),(R Z7518 u82 82),(R Z1044 u5 5),(R Z1044 u5 5)⟩,Z2271,Z3599,(R (R Z5729 u45 45) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z5771,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1126,(R Z7794 u116 116),Z1126,Z1126⟩,Z2401,Z3696⟩,⟨⟨(R u71 Z366 71),Z6148,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1464,(R Z2663 u116 116),(R (R Z4953 u32 32) u96 96)⟩,⟨⟨Z631,Z6484,Z631,Z631⟩,(R u100 Z1797 100),(R u121 Z2956 121),(R (R (R (R Z5239 u32 32) u45 45) u96 96) u109 109)⟩,⟨⟨Z879,Z6898,Z879,Z879⟩,Z2171,Z3326,Z5575⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5826 u45 45) u109 109),(R u1 Z42 1),(R u1 Z42 1)⟩,Z1221,Z2472,Z3778⟩,⟨⟨Z440,(R Z6240 u82 82),Z440,Z440⟩,(R u126 Z1535 126),(R (R (R u53 Z2740 53) u55 55) u61 61),(R (R Z5004 u45 45) u109 109)⟩,⟨⟨Z689,(R Z6597 u55 55),Z689,Z689⟩,(R (R Z1893 u5 5) u45 45),(R u63 (R u57 Z3029 57) 63),(R (R Z5327 u32 32) u96 96)⟩,⟨⟨(R (R Z969 u67 67) u87 87),Z7079,(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,Z2216,Z3388,(R (R (R (R Z5617 u32 32) u45 45) u96 96) u109 109)⟩⟩,⟨⟨⟨(R Z268 u5 5),Z6004,(R Z268 u5 5),(R Z268 u5 5)⟩,(R (R Z1337 u89 89) u92 92),(R u121 Z2541 121),Z3839⟩,⟨⟨(R Z490 u76 76),Z6313,(R Z490 u76 76),(R Z490 u76 76)⟩,(R u1 Z1663 1),(R u126 Z2816 126),(R (R Z5102 u32 32) u96 96)⟩,⟨⟨(R u7 Z723 7),(R Z6700 u55 55),(R u7 Z723 7),(R u7 Z723 7)⟩,(R u7 Z1984 7),(R (R Z3121 u92 92) u116 116),(R (R Z5390 u45 45) u109 109)⟩,⟨⟨(R u28 Z988 28),(R Z7442 u116 116),(R u28 Z988 28),(R u28 Z988 28)⟩,Z2243,Z3506,(R (R Z5640 u32 32) u96 96)⟩⟩,⟨⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u87 87),Z6056,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u87 87),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u87 87)⟩,(R u28 (R u12 Z1402 12) 28),Z2616,Z3880⟩,⟨⟨(R u28 (R u12 Z552 12) 28),Z6404,(R u28 (R u12 Z552 12) 28),(R u28 (R u12 Z552 12) 28)⟩,(R u100 Z1750 100),(R (R Z2927 u104 104) u116 116),Z5151⟩,⟨⟨Z773,Z6818,Z773,Z773⟩,(R Z2055 u36 36),(R u126 Z3205 126),Z5497⟩,⟨⟨(R (R (R Z1073 u69 69) u87 87) u117 117),(R Z7536 u82 82),(R (R (R Z1073 u69 69) u87 87) u117 117),(R (R (R Z1073 u69 69) u87 87) u117 117)⟩,(R u100 Z2282 100),Z3620,Z5735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5786,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u7 Z1135 7),(R Z7843 u104 104),(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2432,Z3713⟩,⟨⟨(R u1 Z389 1),(R Z6180 u82 82),(R u1 Z389 1),(R u1 Z389 1)⟩,(R Z1496 u89 89),Z2668,(R (R Z4971 u45 45) u109 109)⟩,⟨⟨(R (R Z651 u69 69) u109 109),Z6508,(R (R Z651 u69 69) u109 109),(R (R Z651 u69 69) u109 109)⟩,(R Z1817 u67 67),(R u121 (R Z2964 u89 89) 121),(R (R Z5245 u32 32) u96 96)⟩,⟨⟨(R Z938 u3 3),(R Z6955 u82 82),(R Z938 u3 3),(R Z938 u3 3)⟩,Z2185,Z3353,(R (R Z5601 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5918,(R u65 Z65 65),(R u65 Z65 65)⟩,(R (R Z1230 u87 87) u96 96),(R Z2501 u104 104),Z3789⟩,⟨⟨(R u12 Z456 12),Z6260,(R u12 Z456 12),(R u12 Z456 12)⟩,(R u126 Z1546 126),(R u62 (R u53 Z2780 53) 62),(R (R Z5013 u45 45) u109 109)⟩,⟨⟨Z702,Z6632,Z702,Z702⟩,(R (R (R Z1923 u69 69) u109 109) u117 117),(R u121 Z3047 121),(R (R Z5343 u32 32) u96 96)⟩,⟨⟨Z974,Z7199,Z974,Z974⟩,Z2222,Z3428,(R (R Z5622 u32 32) u96 96)⟩⟩,⟨⟨⟨Z293,Z6020,Z293,Z293⟩,(R u28 Z1347 28),(R Z2556 u117 117),Z3860⟩,⟨⟨Z531,(R Z6332 u104 104),Z531,Z531⟩,(R u65 Z1692 65),(R (R (R Z2873 u87 87) u117 117) u127 127),(R (R Z5118 u32 32) u96 96)⟩,⟨⟨(R u71 Z739 71),(R (R Z6712 u55 55) u116 116),(R u71 Z739 71),(R u71 Z739 71)⟩,(R u7 Z1995 7),(R u62 Z3192 62),(R (R Z5423 u45 45) u109 109)⟩,⟨⟨(R (R Z1017 u82 82) u92 92),Z7457,(R (R Z1017 u82 82) u92 92),(R (R Z1017 u82 82) u92 92)⟩,(R u12 Z2249 12),Z3534,(R (R Z5650 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u7 Z337 7),Z6080,(R u7 Z337 7),(R u7 Z337 7)⟩,(R u28 Z1409 28),Z2633,Z3884⟩,⟨⟨(R u28 (R u12 Z556 12) 28),Z6428,(R u28 (R u12 Z556 12) 28),(R u28 (R u12 Z556 12) 28)⟩,(R u100 Z1754 100),(R u57 Z2933 57),Z5163⟩,⟨⟨(R (R Z807 u76 76) u96 96),Z6885,(R (R Z807 u76 76) u96 96),(R (R Z807 u76 76) u96 96)⟩,(R u121 Z2112 121),(R u126 Z3210 126),(R (R Z5512 u32 32) u96 96)⟩,⟨⟨Z1077,(R Z7641 u116 116),Z1077,Z1077⟩,(R u62 Z2360 62),Z3644,Z5741⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z5794 u45 45) u109 109),(R u65 Z33 65),(R u65 Z33 65)⟩,(R u7 Z1146 7),(R (R Z2450 u109 109) u127 127),Z3754⟩,⟨⟨(R u1 Z405 1),Z6200,(R u1 Z405 1),(R u1 Z405 1)⟩,(R u62 Z1507 62),Z2677,(R (R Z4982 u32 32) u96 96)⟩,⟨⟨Z655,(R Z6532 u55 55),Z655,Z655⟩,(R u100 Z1859 100),(R u62 (R u57 Z2972 57) 62),Z5270⟩,⟨⟨(R Z943 u3 3),Z6988,(R Z943 u3 3),(R Z943 u3 3)⟩,Z2189,Z3373,(R (R Z5606 u32 32) u96 96)⟩⟩,⟨⟨⟨(R Z87 u82 82),Z5960,(R Z87 u82 82),(R Z87 u82 82)⟩,(R u57 Z1248 57),(R Z2506 u104 104),Z3805⟩,⟨⟨Z473,(R Z6276 u104 104),Z473,Z473⟩,(R u63 Z1571 63),(R u62 Z2787 62),Z5019⟩,⟨⟨(R u7 Z707 7),(R Z6652 u55 55),(R u7 Z707 7),(R u7 Z707 7)⟩,Z1927,(R u121 Z3060 121),(R (R Z5347 u32 32) u96 96)⟩,⟨⟨(R u28 Z978 28),(R Z7264 u55 55),(R u28 Z978 28),(R u28 Z978 28)⟩,Z2228,Z3446,(R (R (R (R Z5627 u32 32) u45 45) u96 96) u109 109)⟩⟩,⟨⟨⟨(R Z298 u69 69),Z6030,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1387,Z2582,Z3868⟩,⟨⟨(R (R Z541 u67 67) u76 76),(R Z6356 u82 82),(R (R Z541 u67 67) u76 76),(R (R Z541 u67 67) u76 76)⟩,(R u65 Z1703 65),(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R Z5122 u32 32) u96 96)⟩,⟨⟨(R u71 Z746 71),Z6720,(R u71 Z746 71),(R u71 Z746 71)⟩,(R u71 Z2021 71),(R u126 Z3197 126),(R (R Z5436 u32 32) u96 96)⟩,⟨⟨Z1023,(R Z7484 u116 116),Z1023,Z1023⟩,(R u12 Z2258 12),Z3566,Z5714⟩⟩,⟨⟨⟨(R u7 Z341 7),Z6108,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1447,Z2652,Z4911⟩,⟨⟨(R u28 (R u12 Z563 12) 28),(R Z6448 u55 55),(R u28 (R u12 Z563 12) 28),(R u28 (R u12 Z563 12) 28)⟩,(R (R Z1787 u3 3) u36 36),(R u57 Z2947 57),(R (R Z5195 u32 32) u96 96)⟩,⟨⟨(R u1 Z814 1),Z6889,(R u1 Z814 1),(R u1 Z814 1)⟩,(R u121 Z2125 121),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R Z5516 u32 32) u96 96)⟩,⟨⟨Z1082,(R Z7729 u55 55),Z1082,Z1082⟩,(R u62 Z2367 62),Z3651,Z5754⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5766 u45 45) u109 109),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1123 u82 82),Z7791,(R Z1123 u82 82),(R Z1123 u82 82)⟩,(R u126 Z2391 126),Z3690⟩,⟨⟨(R u71 Z362 71),Z6136,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1458,(R Z2660 u116 116),(R (R Z4939 u32 32) u96 96)⟩,⟨⟨(R (R Z621 u5 5) u45 45),Z6472,(R (R Z621 u5 5) u45 45),(R (R Z621 u5 5) u45 45)⟩,(R u100 Z1793 100),(R u121 Z2952 121),(R (R Z5222 u32 32) u96 96)⟩,⟨⟨(R u65 Z856 65),Z6895,(R u65 Z856 65),(R u65 Z856 65)⟩,Z2162,Z3318,(R (R Z5561 u45 45) u109 109)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5817 u45 45) u109 109),(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z1206 u32 32),Z2459,Z3763⟩,⟨⟨(R u65 Z428 65),(R Z6228 u116 116),(R u65 Z428 65),(R u65 Z428 65)⟩,(R u62 Z1520 62),(R Z2690 u36 36),(R (R Z4988 u32 32) u96 96)⟩,⟨⟨Z679,Z6588,Z679,Z679⟩,(R (R (R u100 Z1869 100) u104 104) u116 116),Z3018,Z5301⟩,⟨⟨(R (R Z964 u67 67) u87 87),(R Z7007 u116 116),(R (R Z964 u67 67) u87 87),(R (R Z964 u67 67) u87 87)⟩,Z2206,Z3384,(R (R Z5612 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u100 Z186 100),Z5984,(R u100 Z186 100),(R u100 Z186 100)⟩,(R u28 Z1302 28),(R u57 (R u53 Z2524 53) 57),Z3829⟩,⟨⟨Z486,Z6300,Z486,Z486⟩,(R (R (R Z1604 u87 87) u96 96) u127 127),(R u126 Z2812 126),(R (R Z5060 u32 32) u96 96)⟩,⟨⟨(R u7 Z719 7),(R Z6680 u104 104),(R u7 Z719 7),(R u7 Z719 7)⟩,(R Z1976 u104 104),(R Z3118 u116 116),(R (R Z5374 u45 45) u109 109)⟩,⟨⟨(R u28 Z985 28),(R Z7399 u82 82),(R u28 Z985 28),(R u28 Z985 28)⟩,Z2239,Z3501,(R (R Z5635 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u71 Z320 71),Z6044,(R u71 Z320 71),(R u71 Z320 71)⟩,(R Z1393 u89 89),(R Z2611 u82 82),Z3877⟩,⟨⟨(R u12 Z548 12),(R (R Z6384 u82 82) u104 104),(R u12 Z548 12),(R u12 Z548 12)⟩,(R u100 Z1740 100),(R (R Z2900 u55 55) u64 64),Z5142⟩,⟨⟨Z758,(R Z6793 u82 82),Z758,Z758⟩,Z2044,(R u126 Z3202 126),Z5454⟩,⟨⟨Z1054,(R (R Z7520 u82 82) u116 116),Z1054,Z1054⟩,(R u100 Z2273 100),Z3610,(R (R Z5730 u45 45) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5772,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z1127 u82 82),(R (R Z7796 u55 55) u116 116),(R Z1127 u82 82),(R Z1127 u82 82)⟩,(R u63 Z2407 63),Z3707⟩,⟨⟨(R u71 Z368 71),(R Z6168 u55 55),(R u71 Z368 71),(R u71 Z368 71)⟩,(R Z1469 u61 61),(R Z2664 u116 116),Z4955⟩,⟨⟨(R (R Z647 u69 69) u109 109),(R Z6488 u116 116),(R (R Z647 u69 69) u109 109),(R (R Z647 u69 69) u109 109)⟩,(R u100 Z1799 100),(R u121 Z2958 121),(R (R Z5241 u32 32) u96 96)⟩,⟨⟨Z882,(R Z6899 u116 116),Z882,Z882⟩,Z2175,Z3328,Z5579⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5841,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1224,(R Z2475 u64 64),Z3780⟩,⟨⟨Z450,Z6244,Z450,Z450⟩,(R u126 Z1536 126),(R (R (R u53 Z2741 53) u55 55) u61 61),Z5005⟩,⟨⟨Z699,(R Z6600 u55 55),Z699,Z699⟩,(R (R Z1919 u69 69) u109 109),(R u63 (R u57 Z3030 57) 63),(R (R Z5332 u45 45) u109 109)⟩,⟨⟨Z970,(R Z7144 u55 55),Z970,Z970⟩,Z2217,Z3390,(R (R Z5618 u32 32) u96 96)⟩⟩,⟨⟨⟨(R Z269 u5 5),Z6008,(R Z269 u5 5),(R Z269 u5 5)⟩,(R (R (R Z1338 u82 82) u89 89) u92 92),(R u121 Z2542 121),Z3854⟩,⟨⟨(R Z492 u76 76),Z6316,(R Z492 u76 76),(R Z492 u76 76)⟩,(R u1 Z1666 1),(R u126 Z2818 126),Z5113⟩,⟨⟨(R u7 Z725 7),(R Z6704 u116 116),(R u7 Z725 7),(R u7 Z725 7)⟩,(R u7 Z1986 7),(R (R Z3123 u92 92) u116 116),(R (R Z5392 u45 45) u109 109)⟩,⟨⟨Z989,Z7453,Z989,Z989⟩,Z2245,Z3519,(R (R Z5641 u32 32) u96 96)⟩⟩,⟨⟨⟨Z334,Z6060,Z334,Z334⟩,(R u28 Z1403 28),Z2621,Z3881⟩,⟨⟨(R u12 Z553 12),Z6408,(R u12 Z553 12),(R u12 Z553 12)⟩,(R u100 Z1751 100),(R Z2928 u104 104),Z5155⟩,⟨⟨(R u12 Z776 12),(R Z6855 u55 55),(R u12 Z776 12),(R u12 Z776 12)⟩,(R Z2056 u36 36),(R u126 Z3207 126),Z5501⟩,⟨⟨(R (R Z1074 u69 69) u117 117),(R (R Z7537 u82 82) u116 116),(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,(R u100 Z2285 100),Z3632,Z5736⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5790 u45 45) u109 109),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u7 Z1137 7),(R (R Z7845 u55 55) u104 104),(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2434,Z3716⟩,⟨⟨(R u1 Z392 1),Z6184,(R u1 Z392 1),(R u1 Z392 1)⟩,(R Z1498 u89 89),Z2670,Z4972⟩,⟨⟨Z652,Z6512,Z652,Z652⟩,(R u100 Z1846 100),(R u62 (R u57 Z2966 57) 62),Z5262⟩,⟨⟨(R Z940 u3 3),(R (R Z6957 u82 82) u116 116),(R Z940 u3 3),(R Z940 u3 3)⟩,Z2186,Z3357,(R (R Z5602 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5926,(R u65 Z66 65),(R u65 Z66 65)⟩,(R Z1231 u87 87),(R Z2502 u104 104),Z3799⟩,⟨⟨Z459,Z6264,Z459,Z459⟩,Z1553,(R u62 (R u53 Z2781 53) 62),Z5014⟩,⟨⟨Z703,(R Z6636 u104 104),Z703,Z703⟩,Z1924,(R u121 Z3048 121),(R (R (R (R Z5344 u32 32) u45 45) u96 96) u109 109)⟩,⟨⟨(R u28 Z975 28),(R Z7260 u104 104),(R u28 Z975 28),(R u28 Z975 28)⟩,Z2223,Z3441,(R (R Z5623 u32 32) u96 96)⟩⟩,⟨⟨⟨(R Z294 u69 69),(R Z6024 u116 116),(R Z294 u69 69),(R Z294 u69 69)⟩,(R u28 Z1349 28),Z2560,Z3861⟩,⟨⟨Z535,Z6340,Z535,Z535⟩,(R u65 Z1694 65),(R (R Z2874 u87 87) u117 117),(R (R (R (R Z5119 u32 32) u45 45) u96 96) u109 109)⟩,⟨⟨(R u71 Z740 71),Z6713,(R u71 Z740 71),(R u71 Z740 71)⟩,(R u71 Z2016 71),(R u62 Z3193 62),(R (R Z5433 u32 32) u96 96)⟩,⟨⟨(R (R (R Z1018 u82 82) u92 92) u116 116),Z7458,(R (R (R Z1018 u82 82) u92 92) u116 116),(R (R (R Z1018 u82 82) u92 92) u116 116)⟩,(R u12 Z2252 12),Z3545,(R (R Z5709 u45 45) u109 109)⟩⟩,⟨⟨⟨(R u7 Z338 7),(R Z6084 u104 104),(R u7 Z338 7),(R u7 Z338 7)⟩,(R u28 (R u12 Z1410 12) 28),(R Z2635 u55 55),Z3885⟩,⟨⟨(R u12 Z557 12),(R Z6432 u104 104),(R u12 Z557 12),(R u12 Z557 12)⟩,Z1758,(R u57 Z2936 57),(R (R Z5165 u45 45) u109 109)⟩,⟨⟨(R (R Z809 u76 76) u96 96),Z6886,(R (R Z809 u76 76) u96 96),(R (R Z809 u76 76) u96 96)⟩,(R u121 Z2117 121),(R u63 Z3230 63),(R (R (R (R Z5513 u32 32) u45 45) u96 96) u109 109)⟩,⟨⟨Z1078,(R Z7642 u55 55),Z1078,Z1078⟩,(R u62 Z2362 62),Z3645,Z5744⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z5796,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,Z1182,(R (R Z2451 u109 109) u127 127),Z3756⟩,⟨⟨(R u65 Z415 65),Z6208,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u62 Z1509 62),Z2679,(R (R (R (R Z4983 u32 32) u45 45) u96 96) u109 109)⟩,⟨⟨Z656,Z6572,Z656,Z656⟩,(R (R (R u100 Z1865 100) u104 104) u116 116),(R u126 (R u121 Z2992 121) 126),Z5275⟩,⟨⟨Z945,(R Z6990 u116 116),Z945,Z945⟩,Z2194,Z3375,(R (R Z5608 u32 32) u96 96)⟩⟩,⟨⟨⟨Z141,Z5964,Z141,Z141⟩,Z1288,Z2507,Z3806⟩,⟨⟨Z476,Z6284,Z476,Z476⟩,(R Z1574 u32 32),(R u62 Z2789 62),(R (R Z5030 u45 45) u109 109)⟩,⟨⟨(R u7 Z710 7),(R Z6656 u104 104),(R u7 Z710 7),(R u7 Z710 7)⟩,Z1928,Z3071,(R (R Z5349 u32 32) u96 96)⟩,⟨⟨(R u28 Z979 28),Z7287,(R u28 Z979 28),(R u28 Z979 28)⟩,Z2230,Z3449,(R (R (R (R Z5629 u32 32) u45 45) u96 96) u109 109)⟩⟩,⟨⟨⟨(R u7 Z314 7),Z6032,(R u7 Z314 7),(R u7 Z314 7)⟩,(R (R Z1388 u89 89) u92 92),Z2585,Z3873⟩,⟨⟨(R (R Z543 u67 67) u76 76),(R Z6360 u82 82),(R (R Z543 u67 67) u76 76),(R (R Z543 u67 67) u76 76)⟩,(R u65 Z1704 65),Z2878,(R (R Z5124 u32 32) u96 96)⟩,⟨⟨(R u71 Z748 71),Z6755,(R u71 Z748 71),(R u71 Z748 71)⟩,(R u71 Z2022 71),(R u126 Z3198 126),(R (R Z5437 u32 32) u96 96)⟩,⟨⟨(R u53 Z1027 53),(R Z7490 u82 82),(R u53 Z1027 53),(R u53 Z1027 53)⟩,(R u12 Z2261 12),Z3582,Z5715⟩⟩,⟨⟨⟨(R u7 Z342 7),Z6109,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1448,Z2655,Z4914⟩,⟨⟨(R u28 (R u12 Z565 12) 28),Z6452,(R u28 (R u12 Z565 12) 28),(R u28 (R u12 Z565 12) 28)⟩,(R (R Z1788 u3 3) u36 36),(R (R u57 Z2948 57) u61 61),Z5197⟩,⟨⟨(R u1 Z817 1),Z6890,(R u1 Z817 1),(R u1 Z817 1)⟩,(R Z2131 u109 109),(R u126 Z3301 126),(R (R Z5518 u32 32) u96 96)⟩,⟨⟨Z1087,(R (R Z7732 u55 55) u116 116),Z1087,Z1087⟩,(R u62 Z2368 62),Z3661,Z5758⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z5768,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1124 u82 82),(R Z7792 u116 116),(R Z1124 u82 82),(R Z1124 u82 82)⟩,(R u126 Z2393 126),Z3691⟩,⟨⟨(R u71 Z363 71),Z6140,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1459,(R Z2661 u116 116),(R (R Z4944 u45 45) u109 109)⟩,⟨⟨(R (R Z623 u5 5) u45 45),(R Z6476 u104 104),(R (R Z623 u5 5) u45 45),(R (R Z623 u5 5) u45 45)⟩,(R u100 Z1794 100),(R u121 Z2954 121),(R (R Z5236 u32 32) u96 96)⟩,⟨⟨(R (R Z859 u82 82) u89 89),(R Z6896 u104 104),(R (R Z859 u82 82) u89 89),(R (R Z859 u82 82) u89 89)⟩,Z2164,Z3322,(R (R Z5563 u45 45) u109 109)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5818 u45 45) u109 109),(R u1 Z40 1),(R u1 Z40 1)⟩,(R Z1207 u32 32),Z2461,Z3775⟩,⟨⟨(R u65 Z431 65),(R Z6232 u55 55),(R u65 Z431 65),(R u65 Z431 65)⟩,(R Z1521 u32 32),(R u53 Z2729 53),(R (R Z4989 u32 32) u96 96)⟩,⟨⟨Z680,Z6592,Z680,Z680⟩,(R (R (R u100 Z1870 100) u104 104) u116 116),(R u63 (R u57 Z3019 57) 63),Z5305⟩,⟨⟨(R (R Z966 u67 67) u87 87),Z7031,(R (R Z966 u67 67) u87 87),(R (R Z966 u67 67) u87 87)⟩,Z2207,Z3385,(R (R Z5614 u32 32) u96 96)⟩⟩,⟨⟨⟨(R (R Z188 u67 67) u76 76),Z5988,(R (R Z188 u67 67) u76 76),(R (R Z188 u67 67) u76 76)⟩,Z1313,(R u57 (R u53 Z2525 53) 57),Z3830⟩,⟨⟨(R Z488 u76 76),Z6304,(R Z488 u76 76),(R Z488 u76 76)⟩,(R (R Z1605 u87 87) u127 127),(R u126 Z2813 126),(R (R Z5075 u32 32) u96 96)⟩,⟨⟨(R u7 Z720 7),(R (R Z6684 u104 104) u116 116),(R u7 Z720 7),(R u7 Z720 7)⟩,Z1977,(R (R Z3119 u92 92) u116 116),Z5377⟩,⟨⟨Z986,Z7414,Z986,Z986⟩,Z2241,Z3503,(R (R Z5636 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u71 Z322 71),(R Z6048 u82 82),(R u71 Z322 71),(R u71 Z322 71)⟩,(R u28 (R u12 Z1397 12) 28),(R (R Z2612 u82 82) u116 116),Z3878⟩,⟨⟨(R u28 (R u12 Z549 12) 28),(R (R Z6396 u82 82) u116 116),(R u28 (R u12 Z549 12) 28),(R u28 (R u12 Z549 12) 28)⟩,(R u100 Z1741 100),(R (R Z2902 u55 55) u64 64),Z5148⟩,⟨⟨(R u12 Z765 12),(R Z6794 u82 82),(R u12 Z765 12),(R u12 Z765 12)⟩,(R Z2052 u36 36),(R u126 Z3203 126),(R (R Z5473 u45 45) u109 109)⟩,⟨⟨(R (R Z1070 u69 69) u87 87),(R (R Z7521 u55 55) u82 82),(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,(R u100 Z2276 100),Z3611,Z5732⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z5777,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R Z1128 u82 82),Z7827,(R Z1128 u82 82),(R Z1128 u82 82)⟩,(R u63 Z2411 63),Z3708⟩,⟨⟨(R Z386 u104 104),Z6172,(R Z386 u104 104),(R Z386 u104 104)⟩,Z1487,Z2665,Z4956⟩,⟨⟨(R (R Z649 u69 69) u109 109),(R Z6492 u55 55),(R (R Z649 u69 69) u109 109),(R (R Z649 u69 69) u109 109)⟩,Z1805,(R u121 Z2959 121),(R (R Z5242 u32 32) u96 96)⟩,⟨⟨Z888,(R Z6900 u55 55),Z888,Z888⟩,Z2177,Z3335,(R (R Z5598 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5845,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1227,(R Z2477 u64 64),Z3782⟩,⟨⟨(R u12 Z452 12),Z6248,(R u12 Z452 12),(R u12 Z452 12)⟩,(R u126 Z1544 126),(R u62 (R u53 Z2774 53) 62),Z5006⟩,⟨⟨Z700,Z6604,Z700,Z700⟩,(R (R (R Z1921 u69 69) u109 109) u117 117),(R u63 (R u57 Z3031 57) 63),(R (R Z5341 u32 32) u96 96)⟩,⟨⟨(R u28 Z972 28),(R Z7169 u55 55),(R u28 Z972 28),(R u28 Z972 28)⟩,Z2219,Z3425,(R (R Z5619 u32 32) u96 96)⟩⟩,⟨⟨⟨(R Z270 u5 5),(R Z6012 u104 104),(R Z270 u5 5),(R Z270 u5 5)⟩,Z1341,(R u121 Z2547 121),Z3858⟩,⟨⟨Z493,Z6324,Z493,Z493⟩,(R u1 Z1672 1),Z2857,(R (R Z5116 u32 32) u96 96)⟩,⟨⟨(R u71 Z733 71),(R Z6705 u55 55),(R u71 Z733 71),(R u71 Z733 71)⟩,(R u7 Z1990 7),(R u126 (R u121 Z3157 121) 126),(R (R Z5394 u45 45) u109 109)⟩,⟨⟨(R u28 Z990 28),Z7454,(R u28 Z990 28),(R u28 Z990 28)⟩,(R u12 Z2246 12),Z3524,(R (R Z5644 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u7 Z335 7),Z6068,(R u7 Z335 7),(R u7 Z335 7)⟩,(R u28 (R u12 Z1404 12) 28),Z2623,Z3882⟩,⟨⟨(R u28 (R u12 Z554 12) 28),Z6416,(R u28 (R u12 Z554 12) 28),(R u28 (R u12 Z554 12) 28)⟩,(R u100 Z1752 100),(R (R Z2929 u104 104) u116 116),Z5158⟩,⟨⟨(R (R Z805 u76 76) u96 96),(R Z6880 u55 55),(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,Z2083,(R u126 Z3208 126),(R (R Z5510 u32 32) u96 96)⟩,⟨⟨(R (R (R Z1075 u69 69) u87 87) u117 117),(R Z7561 u82 82),(R (R (R Z1075 u69 69) u87 87) u117 117),(R (R (R Z1075 u69 69) u87 87) u117 117)⟩,(R Z2291 u76 76),Z3633,Z5738⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5791 u45 45) u109 109),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u7 Z1141 7),(R Z7849 u116 116),(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R (R Z2448 u109 109) u127 127),Z3719⟩,⟨⟨(R u1 Z398 1),Z6188,(R u1 Z398 1),(R u1 Z398 1)⟩,(R Z1499 u89 89),Z2671,(R (R Z4980 u32 32) u96 96)⟩,⟨⟨Z653,(R Z6516 u104 104),Z653,Z653⟩,(R u100 Z1848 100),(R u62 (R u57 Z2970 57) 62),Z5265⟩,⟨⟨(R Z941 u3 3),Z6978,(R Z941 u3 3),(R Z941 u3 3)⟩,Z2187,Z3359,(R (R Z5603 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5934 u104 104),(R u65 Z68 65),(R u65 Z68 65)⟩,(R (R Z1232 u87 87) u96 96),(R Z2504 u104 104),Z3801⟩,⟨⟨Z460,Z6268,Z460,Z460⟩,(R u63 Z1566 63),(R u62 Z2783 62),Z5015⟩,⟨⟨Z704,Z6644,Z704,Z704⟩,Z1925,(R u121 Z3058 121),(R (R Z5345 u32 32) u96 96)⟩,⟨⟨Z976,Z7262,Z976,Z976⟩,Z2224,Z3443,(R (R (R (R Z5625 u32 32) u45 45) u96 96) u109 109)⟩⟩,⟨⟨⟨(R Z295 u69 69),(R Z6028 u55 55),(R Z295 u69 69),(R Z295 u69 69)⟩,Z1358,Z2576,Z3863⟩,⟨⟨Z538,(R Z6348 u55 55),Z538,Z538⟩,(R u65 Z1695 65),(R (R (R Z2875 u87 87) u117 117) u127 127),(R (R Z5120 u32 32) u96 96)⟩,⟨⟨(R u71 Z742 71),(R Z6717 u82 82),(R u71 Z742 71),(R u71 Z742 71)⟩,(R u71 Z2018 71),(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R Z5434 u32 32) u96 96)⟩,⟨⟨(R (R (R Z1020 u82 82) u92 92) u116 116),(R Z7459 u116 116),(R (R (R Z1020 u82 82) u92 92) u116 116),(R (R (R Z1020 u82 82) u92 92) u116 116)⟩,Z2254,Z3550,Z5710⟩⟩,⟨⟨⟨(R u7 Z339 7),(R Z6100 u55 55),(R u7 Z339 7),(R u7 Z339 7)⟩,(R u28 (R u12 Z1414 12) 28),Z2637,(R (R Z4908 u32 32) u96 96)⟩,⟨⟨(R u28 (R u12 Z558 12) 28),Z6440,(R u28 (R u12 Z558 12) 28),(R u28 (R u12 Z558 12) 28)⟩,Z1763,(R u57 Z2940 57),Z5172⟩,⟨⟨(R (R Z810 u76 76) u96 96),(R Z6887 u82 82),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,(R u121 Z2119 121),(R (R u63 (R (R Z3232 u55 55) u61 61) 63) u64 64),(R (R Z5514 u32 32) u96 96)⟩,⟨⟨Z1079,Z7652,Z1079,Z1079⟩,(R u62 Z2364 62),Z3647,Z5745⟩⟩⟩,⟨⟨⟨⟨Z35,Z5799,Z35,Z35⟩,Z1195,(R Z2452 u127 127),Z3758⟩,⟨⟨(R u65 Z418 65),Z6212,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u62 Z1510 62),Z2681,(R (R Z4984 u32 32) u96 96)⟩,⟨⟨Z657,Z6576,Z657,Z657⟩,(R (R u100 Z1866 100) u104 104),(R u126 (R u121 Z2996 121) 126),(R (R Z5289 u45 45) u109 109)⟩,⟨⟨Z947,(R Z6991 u55 55),Z947,Z947⟩,Z2196,Z3378,(R (R (R (R Z5609 u32 32) u45 45) u96 96) u109 109)⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u36 36),Z5968,(R (R Z164 u3 3) u36 36),(R (R Z164 u3 3) u36 36)⟩,(R u28 Z1291 28),(R u57 Z2509 57),Z3823⟩,⟨⟨Z483,(R Z6288 u116 116),Z483,Z483⟩,Z1591,(R u62 Z2790 62),(R (R Z5034 u45 45) u109 109)⟩,⟨⟨(R u7 Z713 7),Z6664,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1937,(R u28 Z3080 28),(R (R Z5350 u32 32) u96 96)⟩,⟨⟨Z980,(R Z7289 u55 55),Z980,Z980⟩,Z2233,Z3456,(R (R (R (R Z5630 u32 32) u45 45) u96 96) u109 109)⟩⟩,⟨⟨⟨(R u7 Z315 7),Z6036,(R u7 Z315 7),(R u7 Z315 7)⟩,(R (R Z1389 u89 89) u92 92),(R Z2607 u116 116),Z3874⟩,⟨⟨(R (R Z544 u67 67) u76 76),(R Z6368 u82 82),(R (R Z544 u67 67) u76 76),(R (R Z544 u67 67) u76 76)⟩,Z1712,Z2890,(R (R Z5125 u32 32) u96 96)⟩,⟨⟨(R u71 Z749 71),Z6761,(R u71 Z749 71),(R u71 Z749 71)⟩,(R u71 Z2023 71),(R u126 Z3199 126),(R (R Z5438 u32 32) u96 96)⟩,⟨⟨(R u53 Z1032 53),(R Z7508 u82 82),(R u53 Z1032 53),(R u53 Z1032 53)⟩,Z2269,Z3585,(R (R Z5717 u45 45) u109 109)⟩⟩,⟨⟨⟨(R u7 Z343 7),Z6112,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1449,Z2656,Z4915⟩,⟨⟨(R u28 (R u12 Z566 12) 28),Z6460,(R u28 (R u12 Z566 12) 28),(R u28 (R u12 Z566 12) 28)⟩,(R (R Z1789 u3 3) u36 36),(R u121 Z2949 121),Z5205⟩,⟨⟨(R u1 Z823 1),Z6892,(R u1 Z823 1),(R u1 Z823 1)⟩,Z2157,(R u126 Z3302 126),(R (R Z5519 u32 32) u96 96)⟩,⟨⟨Z1088,Z7773,Z1088,Z1088⟩,(R u126 Z2386 126),Z3663,Z5759⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z5769,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1125 u82 82),(R Z7793 u55 55),(R Z1125 u82 82),(R Z1125 u82 82)⟩,(R u126 Z2394 126),Z3694⟩,⟨⟨(R u71 Z365 71),Z6144,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1461,(R Z2662 u116 116),Z4947⟩,⟨⟨(R (R Z625 u5 5) u45 45),Z6480,(R (R Z625 u5 5) u45 45),(R (R Z625 u5 5) u45 45)⟩,(R u100 Z1796 100),(R u121 Z2955 121),(R (R Z5237 u32 32) u96 96)⟩,⟨⟨Z877,Z6897,Z877,Z877⟩,Z2166,Z3323,(R (R Z5564 u45 45) u109 109)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5821 u45 45) u109 109),(R u1 Z41 1),(R u1 Z41 1)⟩,Z1220,Z2463,Z3776⟩,⟨⟨(R Z436 u89 89),Z6236,(R Z436 u89 89),(R Z436 u89 89)⟩,(R u126 Z1533 126),(R u53 Z2738 53),Z5002⟩,⟨⟨Z683,(R Z6596 u116 116),Z683,Z683⟩,Z1871,(R u57 Z3020 57),Z5310⟩,⟨⟨(R (R Z968 u67 67) u87 87),Z7050,(R (R Z968 u67 67) u87 87),(R (R Z968 u67 67) u87 87)⟩,Z2212,Z3386,(R (R Z5615 u32 32) u96 96)⟩⟩,⟨⟨⟨Z267,Z5996,Z267,Z267⟩,(R (R (R Z1336 u82 82) u89 89) u92 92),(R u121 Z2535 121),Z3833⟩,⟨⟨(R Z489 u76 76),Z6308,(R Z489 u76 76),(R Z489 u76 76)⟩,Z1659,(R u126 Z2815 126),Z5082⟩,⟨⟨(R u7 Z722 7),(R (R Z6688 u55 55) u104 104),(R u7 Z722 7),(R u7 Z722 7)⟩,(R u7 Z1981 7),(R Z3120 u92 92),(R (R Z5382 u45 45) u109 109)⟩,⟨⟨(R u28 Z987 28),(R Z7432 u116 116),(R u28 Z987 28),(R u28 Z987 28)⟩,Z2242,Z3505,(R (R Z5638 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u71 Z331 71),Z6052,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u28 Z1398 28),Z2613,Z3879⟩,⟨⟨(R u12 Z551 12),(R (R Z6400 u55 55) u82 82),(R u12 Z551 12),(R u12 Z551 12)⟩,(R u100 Z1749 100),(R (R Z2925 u104 104) u116 116),Z5150⟩,⟨⟨(R u12 Z771 12),(R Z6795 u82 82),(R u12 Z771 12),(R u12 Z771 12)⟩,(R Z2053 u36 36),(R u126 Z3204 126),Z5479⟩,⟨⟨(R (R (R Z1072 u69 69) u87 87) u117 117),(R Z7531 u82 82),(R (R (R Z1072 u69 69) u87 87) u117 117),(R (R (R Z1072 u69 69) u87 87) u117 117)⟩,(R u100 Z2279 100),Z3613,Z5733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5781,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u7 Z1132 7),Z7837,(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R Z2423 u45 45),Z3710⟩,⟨⟨Z387,Z6176,Z387,Z387⟩,(R Z1495 u89 89),Z2667,(R (R Z4966 u32 32) u96 96)⟩,⟨⟨(R (R Z650 u69 69) u109 109),Z6500,(R (R Z650 u69 69) u109 109),(R (R Z650 u69 69) u109 109)⟩,Z1808,(R u121 Z2961 121),(R (R Z5244 u32 32) u96 96)⟩,⟨⟨Z917,Z6937,Z917,Z917⟩,Z2183,Z3351,(R (R (R (R Z5600 u32 32) u45 45) u96 96) u109 109)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5894,(R u65 Z63 65),(R u65 Z63 65)⟩,(R (R Z1229 u87 87) u96 96),(R Z2480 u64 64),Z3784⟩,⟨⟨(R u12 Z453 12),Z6252,(R u12 Z453 12),(R u12 Z453 12)⟩,(R u126 Z1545 126),(R u62 (R u53 Z2777 53) 62),Z5010⟩,⟨⟨Z701,(R Z6628 u55 55),Z701,Z701⟩,(R (R (R Z1922 u69 69) u109 109) u117 117),(R u121 Z3046 121),(R (R Z5342 u32 32) u96 96)⟩,⟨⟨Z973,Z7193,Z973,Z973⟩,Z2220,Z3427,(R (R Z5620 u32 32) u96 96)⟩⟩,⟨⟨⟨Z290,Z6016,Z290,Z290⟩,(R u28 Z1346 28),(R u121 Z2548 121),Z3859⟩,⟨⟨(R Z519 u3 3),Z6328,(R Z519 u3 3),(R Z519 u3 3)⟩,(R u65 Z1689 65),(R (R Z2872 u117 117) u127 127),(R (R Z5117 u32 32) u96 96)⟩,⟨⟨(R u71 Z736 71),(R Z6708 u55 55),(R u71 Z736 71),(R u71 Z736 71)⟩,(R u7 Z1992 7),(R u62 Z3191 62),(R (R Z5418 u32 32) u96 96)⟩,⟨⟨Z1002,(R Z7456 u104 104),Z1002,Z1002⟩,Z2248,Z3525,(R (R Z5645 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u7 Z336 7),Z6076,(R u7 Z336 7),(R u7 Z336 7)⟩,(R u28 (R u12 Z1408 12) 28),Z2629,Z3883⟩,⟨⟨(R u12 Z555 12),Z6424,(R u12 Z555 12),(R u12 Z555 12)⟩,(R u100 Z1753 100),(R (R Z2930 u104 104) u116 116),Z5159⟩,⟨⟨(R Z806 u76 76),Z6884,(R Z806 u76 76),(R Z806 u76 76)⟩,(R u57 Z2086 57),(R u126 Z3209 126),(R (R Z5511 u32 32) u96 96)⟩,⟨⟨Z1076,Z7639,Z1076,Z1076⟩,Z2348,Z3642,Z5740⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5793 u45 45) u109 109),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u7 Z1143 7),(R (R Z7851 u55 55) u116 116),(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R Z2449 u109 109),Z3722⟩,⟨⟨(R u1 Z404 1),Z6192,(R u1 Z404 1),(R u1 Z404 1)⟩,Z1500,Z2675,(R (R Z4981 u32 32) u96 96)⟩,⟨⟨Z654,Z6524,Z654,Z654⟩,(R u100 Z1853 100),(R u62 (R u57 Z2971 57) 62),Z5266⟩,⟨⟨(R Z942 u3 3),(R Z6980 u116 116),(R Z942 u3 3),(R Z942 u3 3)⟩,Z2188,Z3372,(R (R Z5605 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5956,(R u65 Z70 65),(R u65 Z70 65)⟩,(R (R Z1233 u87 87) u96 96),(R Z2505 u104 104),Z3803⟩,⟨⟨Z472,Z6272,Z472,Z472⟩,(R u63 Z1568 63),(R u62 Z2786 62),Z5016⟩,⟨⟨Z705,(R Z6648 u116 116),Z705,Z705⟩,Z1926,(R u121 Z3059 121),(R (R Z5346 u32 32) u96 96)⟩,⟨⟨Z977,(R Z7263 u116 116),Z977,Z977⟩,Z2226,Z3445,(R (R (R (R Z5626 u32 32) u45 45) u96 96) u109 109)⟩⟩,⟨⟨⟨(R Z296 u69 69),Z6029,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1384,Z2581,Z3866⟩,⟨⟨(R (R Z540 u67 67) u76 76),(R Z6352 u82 82),(R (R Z540 u67 67) u76 76),(R (R Z540 u67 67) u76 76)⟩,(R u65 Z1698 65),(R (R Z2876 u87 87) u127 127),(R (R Z5121 u32 32) u96 96)⟩,⟨⟨(R u71 Z745 71),Z6719,(R u71 Z745 71),(R u71 Z745 71)⟩,(R u71 Z2019 71),(R u126 Z3195 126),(R (R (R (R Z5435 u32 32) u45 45) u96 96) u109 109)⟩,⟨⟨(R (R (R Z1022 u82 82) u92 92) u116 116),(R Z7460 u55 55),(R (R (R Z1022 u82 82) u92 92) u116 116),(R (R (R Z1022 u82 82) u92 92) u116 116)⟩,(R u12 Z2255 12),Z3551,Z5712⟩⟩,⟨⟨⟨(R u7 Z340 7),Z6104,(R u7 Z340 7),(R u7 Z340 7)⟩,(R (R u28 Z1416 28) u32 32),Z2651,Z4910⟩,⟨⟨(R u28 (R u12 Z560 12) 28),(R Z6444 u116 116),(R u28 (R u12 Z560 12) 28),(R u28 (R u12 Z560 12) 28)⟩,Z1765,(R u57 Z2945 57),Z5193⟩,⟨⟨Z811,Z6888,Z811,Z811⟩,(R u121 Z2123 121),(R (R u63 (R (R Z3233 u55 55) u61 61) 63) u64 64),(R (R Z5515 u32 32) u96 96)⟩,⟨⟨Z1081,(R Z7658 u116 116),Z1081,Z1081⟩,(R u62 Z2365 62),Z3649,Z5750⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5800,(R u1 Z36 1),(R u1 Z36 1)⟩,(R Z1203 u32 32),(R (R Z2453 u109 109) u127 127),Z3760⟩,⟨⟨(R u65 Z422 65),(R Z6216 u104 104),(R u65 Z422 65),(R u65 Z422 65)⟩,(R u62 Z1518 62),Z2684,(R (R Z4985 u32 32) u96 96)⟩,⟨⟨Z663,Z6580,Z663,Z663⟩,(R (R (R u100 Z1867 100) u104 104) u116 116),(R u126 (R u121 Z2997 121) 126),Z5296⟩,⟨⟨Z952,Z7001,Z952,Z952⟩,Z2198,Z3380,(R (R Z5610 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u100 Z180 100),Z5972,(R u100 Z180 100),(R u100 Z180 100)⟩,(R u28 Z1299 28),(R u57 (R u53 Z2512 53) 57),Z3826⟩,⟨⟨Z484,(R Z6292 u55 55),Z484,Z484⟩,(R (R (R Z1601 u87 87) u96 96) u127 127),(R u62 Z2792 62),Z5036⟩,⟨⟨(R u7 Z714 7),(R Z6668 u116 116),(R u7 Z714 7),(R u7 Z714 7)⟩,(R Z1971 u104 104),(R u28 Z3091 28),Z5370⟩,⟨⟨Z983,Z7366,Z983,Z983⟩,Z2236,Z3489,(R (R Z5632 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u7 Z316 7),Z6040,(R u7 Z316 7),(R u7 Z316 7)⟩,(R (R Z1390 u89 89) u92 92),(R (R Z2608 u82 82) u116 116),Z3875⟩,⟨⟨(R Z545 u67 67),(R Z6376 u82 82),(R Z545 u67 67),(R Z545 u67 67)⟩,Z1729,Z2897,Z5138⟩,⟨⟨(R u71 Z751 71),Z6784,(R u71 Z751 71),(R u71 Z751 71)⟩,(R Z2024 u104 104),(R u126 Z3200 126),(R (R Z5440 u32 32) u96 96)⟩,⟨⟨(R u53 Z1038 53),(R (R Z7510 u82 82) u116 116),(R u53 Z1038 53),(R u53 Z1038 53)⟩,(R u100 Z2270 100),Z3589,(R (R Z5725 u45 45) u109 109)⟩⟩,⟨⟨⟨(R u7 Z344 7),(R Z6116 u82 82),(R u7 Z344 7),(R u7 Z344 7)⟩,Z1450,Z2657,Z4919⟩,⟨⟨Z599,Z6464,Z599,Z599⟩,(R (R Z1790 u3 3) u36 36),(R u121 Z2950 121),(R (R Z5209 u32 32) u96 96)⟩,⟨⟨(R u65 Z849 65),Z6893,(R u65 Z849 65),(R u65 Z849 65)⟩,Z2159,(R u126 Z3304 126),(R (R Z5551 u45 45) u109 109)⟩,⟨⟨Z1098,(R Z7787 u104 104),Z1098,Z1098⟩,(R u126 Z2388 126),Z3670,(R (R Z5761 u45 45) u109 109)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20382 ok20382)
