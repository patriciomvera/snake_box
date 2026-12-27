import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1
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
private def s27811 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 102258474024971) (lf 155653) (lf 155653)) (node (lf 11476983971) (lf 14631403560) (lf 11476983971) (lf 11476983971)) (node (lf 15369576643) (lf 8191029983444245594120) (lf 15369576643) (lf 15369576643)) (node (lf 16040911023) (lf 7969930279830390702118) (lf 16040911023) (lf 16040911023))) (node (node (lf 1663115) (lf 1026920779659116598) (lf 1663115) (lf 1663115)) (node (lf 129205167022243) (lf 100061329932340) (lf 129205167022243) (lf 129205167022243)) (node (lf 120410416439491) (lf 828755799320117260) (lf 120410416439491) (lf 120410416439491)) (node (lf 135255903944894) (lf 8781623070961850581072) (lf 135255903944894) (lf 135255903944894))) (node (node (lf 1812111379) (lf 128657491288170) (lf 1812111379) (lf 1812111379)) (node (lf 4362477609) (lf 1035927976699150390) (lf 4362477609) (lf 4362477609)) (node (lf 52232641372183) (lf 8781442895090918227990) (lf 52232641372183) (lf 52232641372183)) (lf 3195179)) (node (node (lf 120407194837147) (lf 1026926278626541632) (lf 120407194837147) (lf 120407194837147)) (node (lf 855786745484361882) (lf 9150620994035402981440) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 61029808136231) (lf 8191210140623480274976) (lf 61029808136231) (lf 61029808136231)) (lf 3309935))) (node (node (node (lf 1597575) (lf 94561490010123) (lf 1597575) (lf 1597575)) (node (lf 88253503491431971867082756) (lf 94563771777068) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 56629748359235) (lf 7674584199774221926408) (lf 56629748359235) (lf 56629748359235)) (node (lf 1859763) (lf 972878686393663536) (lf 1859763) (lf 1859763))) (node (node (lf 7527046280383705464964) (lf 1116994970222805003) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 97318390292621) (lf 109956934729780) (lf 97318390292621) (lf 97318390292621)) (node (lf 15906480269) (lf 1044943974596919308) (lf 15906480269) (lf 15906480269)) (lf 3227913)) (node (node (lf 151734014066692) (lf 1117021359509012586) (lf 151734014066692) (lf 151734014066692)) (node (lf 12550856883) (lf 918844287629197370) (lf 12550856883) (lf 12550856883)) (node (lf 120410684874907) (lf 6272613645666841002010) (lf 120410684874907) (lf 120410684874907)) (lf 3391803)) (node (node (lf 103914654638221) (lf 125354795368534) (lf 103914654638221) (lf 103914654638221)) (node (lf 106115691405495) (lf 1117012567778066504) (lf 106115691405495) (lf 106115691405495)) (node (lf 136904835916005) (lf 7969741127546529169444) (lf 136904835916005) (lf 136904835916005)) (lf 3506553))) (node (node (node (lf 1122437) (lf 1116987273641295883) (lf 1122437) (lf 1122437)) (node (lf 88859811084653856798556166) (lf 9150422824656682041388) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1035941177349128326) (lf 891813890416492552) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 2039929) (lf 1044949474571059248) (lf 2039929) (lf 2039929))) (node (node (lf 1695883) (lf 109960223178824) (lf 1695883) (lf 1695883)) (node (lf 8707709976289488486540) (lf 125358956118068) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 16040730831) (lf 891813891221798932) (lf 16040730831) (lf 16040730831)) (lf 3195157)) (node (node (lf 10805764245) (lf 119858311430188) (lf 10805764245) (lf 10805764245)) (node (lf 105015777091751) (lf 1026940574290968634) (lf 105015777091751) (lf 105015777091751)) (node (lf 729121) (lf 7453277323980437848090) (lf 729121) (lf 729121)) (lf 3260743)) (node (node (lf 6375858207) (lf 119858310512680) (lf 6375858207) (lf 6375858207)) (node (lf 175926222913568) (lf 1117021364139524202) (lf 175926222913568) (lf 175926222913568)) (node (lf 131407546245323) (lf 1071957877390688292) (lf 131407546245323) (lf 131407546245323)) (lf 10469408779))) (node (node (node (lf 1122313) (lf 125351036878859) (lf 1122313) (lf 1122313)) (node (lf 1333091880732491784) (lf 1026932876770050092) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 14027399305) (lf 7674512144379207122956) (lf 14027399305) (lf 14027399305)) (node (lf 1941693) (lf 7674737351848366751806) (lf 1941693) (lf 1941693))) (node (node (lf 3288604689) (lf 125358016593931) (lf 3288604689) (lf 3288604689)) (node (lf 12819243183) (lf 8412580088802280210486) (lf 12819243183) (lf 12819243183)) (node (lf 114912656949392) (lf 6493992586751244533782) (lf 114912656949392) (lf 114912656949392)) (lf 3178785)) (node (node (lf 12416458889) (lf 112162401124406) (lf 12416458889) (lf 12416458889)) (node (lf 136352328261814) (lf 1026932878112227392) (lf 136352328261814) (lf 136352328261814)) (node (lf 15772442787) (lf 7305658338692754096160) (lf 15772442787) (lf 15772442787)) (lf 3514795)) (node (node (lf 10805829789) (lf 1035927976698888232) (lf 10805829789) (lf 10805829789)) (node (lf 9445602264933595545760) (lf 5534653800828964536328) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 15906676909) (lf 8191147093527231856678) (lf 15906676909) (lf 15906676909)) (lf 125354795655268)))) (node (node (node (node (lf 286731) (lf 109960223064104) (lf 286731) (lf 286731)) (node (lf 15235113123) (lf 14630436904) (lf 15235113123) (lf 15235113123)) (node (lf 1679561) (lf 6051252706886319079432) (lf 1679561) (lf 1679561)) (node (lf 24696963120) (lf 8191327237512327004198) (lf 24696963120) (lf 24696963120))) (node (node (lf 9887652990688889487364) (lf 1116992771199516683) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 8633913990596238000266) (lf 900822184887795764) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 8634004080183119200394) (lf 7305703363693911605260) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 3162371)) (node (node (lf 10134659219) (lf 136354072715384) (lf 10134659219) (lf 10134659219)) (node (lf 106114751766673) (lf 1035947773277290550) (lf 106114751766673) (lf 106114751766673)) (node (lf 5973401673) (lf 972878684648833046) (lf 5973401673) (lf 5973401673)) (lf 3440941)) (node (node (lf 120409073868947) (lf 109961632464968) (lf 120409073868947) (lf 120409073868947)) (node (lf 12953559213) (lf 1026932878649098312) (lf 12953559213) (lf 12953559213)) (node (lf 128108608643271) (lf 7674755349754201849888) (lf 128108608643271) (lf 128108608643271)) (lf 3457393))) (node (node (node (lf 1335443) (lf 837764092583575563) (lf 1335443) (lf 1335443)) (node (lf 94569074278532) (lf 1053936877918650412) (lf 94569074278532) (lf 94569074278532)) (node (lf 56630687883331) (lf 828753600028393480) (lf 56630687883331) (lf 56630687883331)) (node (lf 8121147495) (lf 7305766433879904206896) (lf 8121147495) (lf 8121147495))) (node (node (lf 253963) (lf 112163072041024) (lf 253963) (lf 253963)) (node (lf 130303739125925) (lf 1053952271081603124) (lf 130303739125925) (lf 130303739125925)) (node (lf 5436465223) (lf 1044949472155140108) (lf 5436465223) (lf 5436465223)) (lf 3178765)) (node (node (lf 1286293) (lf 102265050841128) (lf 1286293) (lf 1286293)) (node (lf 12550824083) (lf 8486403096093294919738) (lf 12550824083) (lf 12550824083)) (node (lf 120410617757850) (lf 7453223280784909303834) (lf 120410617757850) (lf 120410617757850)) (lf 3277119)) (node (node (lf 846763051944411276) (lf 128657491460202) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12953575599) (lf 14631403606) (lf 12953575599) (lf 12953575599)) (node (lf 1117020816129425608) (lf 1044928583044513828) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3416479))) (node (node (node (lf 11074183301) (lf 102263909990452) (lf 11074183301) (lf 11074183301)) (node (lf 127005875298467) (lf 981890283426283564) (lf 127005875298467) (lf 127005875298467)) (node (lf 48933166964745) (lf 127555697967112) (lf 48933166964745) (lf 48933166964745)) (node (lf 25233924184) (lf 891817192172601406) (lf 25233924184) (lf 25233924184))) (node (node (lf 1433759) (lf 1026930675263766600) (lf 1433759) (lf 1433759)) (node (lf 3288719403) (lf 1035953265466703924) (lf 3288719403) (lf 3288719403)) (node (lf 14966972615) (lf 7969885233938512265236) (lf 14966972615) (lf 14966972615)) (lf 3162391)) (node (node (lf 10805764233) (lf 1116987276057837612) (lf 10805764233) (lf 10805764233)) (node (lf 105015642841239) (lf 9150611983537613340730) (lf 105015642841239) (lf 105015642841239)) (node (lf 1859683) (lf 7969903251635556663322) (lf 1859683) (lf 1859683)) (lf 3457353)) (node (node (lf 12819112095) (lf 1116987273641295912) (lf 12819112095) (lf 12819112095)) (node (lf 106115691389105) (lf 1035953265466703958) (lf 106115691389105) (lf 106115691389105)) (node (lf 131407411962059) (lf 1044943976207532068) (lf 131407411962059) (lf 131407411962059)) (lf 102265051471930))) (node (node (node (lf 9740205152082650513412) (lf 136347495333899) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 58827831861283) (lf 1035922479141011500) (lf 58827831861283) (lf 58827831861283)) (node (lf 128107668971721) (lf 6051225687487578062860) (lf 128107668971721) (lf 128107668971721)) (node (lf 17249001663) (lf 8191291221909447508030) (lf 17249001663) (lf 17249001663))) (node (node (lf 10805715085) (lf 136353133158520) (lf 10805715085) (lf 10805715085)) (node (lf 16040452267) (lf 981894682143948854) (lf 16040452267) (lf 16040452267)) (node (lf 1794259) (lf 1044925283570057238) (lf 1794259) (lf 1794259)) (lf 3195173)) (node (node (lf 828750302433935496) (lf 1035927980323160118) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 1414164371814629402) (lf 119859653034048) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 195719848542244) (lf 7453250305681208459296) (lf 195719848542244) (lf 195719848542244)) (lf 3424613)) (node (node (lf 12953329821) (lf 1053944574500093992) (lf 12953329821) (lf 12953329821)) (node (lf 1597507) (lf 5903624711100845686792) (lf 1597507) (lf 1597507)) (node (lf 7449960551) (lf 891813892429758502) (lf 7449960551) (lf 7449960551)) (lf 126454307012619)))) (node (node (node (node (lf 77978150488493595035746308) (lf 14630838312) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 29140078370853) (lf 126458467762216) (lf 29140078370853) (lf 29140078370853)) (node (lf 15369576581) (lf 7305631303900850290696) (lf 15369576581) (lf 15369576581)) (node (lf 974947) (lf 127555698245674) (lf 974947) (lf 974947))) (node (node (lf 95118293082253) (lf 112162668757003) (lf 95118293082253) (lf 95118293082253)) (node (lf 26941055131661) (lf 900825483422728244) (lf 26941055131661) (lf 26941055131661)) (node (lf 14027432139) (lf 936849886958714892) (lf 14027432139) (lf 14027432139)) (lf 3318163)) (node (node (lf 10403111059) (lf 1053967664244621323) (lf 10403111059) (lf 10403111059)) (node (lf 864788446912544912) (lf 9150611981338590085174) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1549304248486510664) (lf 7674737329858134196246) (lf 1549304248486510664) (lf 1549304248486510664)) (lf 3375413)) (node (node (lf 8043618171440365453450) (lf 1117002669220626504) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1564735) (lf 119860189904968) (lf 1564735) (lf 1564735)) (node (lf 135805324288199) (lf 8191327234213792120864) (lf 135805324288199) (lf 135805324288199)) (lf 3391859))) (node (node (node (lf 872488965) (lf 112161729863724) (lf 872488965) (lf 872488965)) (node (lf 1026915284114751620) (lf 981884785868062764) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 98531217821735768226848774) (lf 1044926382142177288) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 7986798647) (lf 7969885249331675054128) (lf 7986798647) (lf 7986798647))) (node (node (lf 81605370723245044590002182) (lf 119859653435456) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 97318390243469) (lf 125358016593972) (lf 97318390243469) (lf 97318390243469)) (node (lf 6375989323) (lf 7969714097152671875092) (lf 6375989323) (lf 6375989323)) (lf 3293453)) (node (node (lf 10256632915856606773254) (lf 14631010344) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 169328347742228) (lf 119860459159610) (lf 169328347742228) (lf 169328347742228)) (node (lf 14967070927) (lf 7674593216869081333786) (lf 14967070927) (lf 14967070927)) (lf 3440961)) (node (node (lf 2214846487) (lf 1117018062383415396) (lf 2214846487) (lf 2214846487)) (node (lf 12819325087) (lf 125358956970084) (lf 12819325087) (lf 12819325087)) (node (lf 136355080093896) (lf 7674638258362913259556) (lf 136355080093896) (lf 136355080093896)) (lf 109960223064075))) (node (node (node (lf 73735) (lf 109960223064116) (lf 73735) (lf 73735)) (node (lf 1035927981061849222) (lf 918844286689673260) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14027399367) (lf 8191246156226359771144) (lf 14027399367) (lf 14027399367)) (node (lf 141303956185273) (lf 972886383511928902) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1187857) (lf 1035937872303685643) (lf 1187857) (lf 1187857)) (node (lf 3154468903) (lf 1117021358502264884) (lf 3154468903) (lf 3154468903)) (node (lf 1712209) (lf 8191327227616722354196) (lf 1712209) (lf 1712209)) (lf 3293463)) (node (node (lf 14563860617) (lf 13691486260) (lf 14563860617) (lf 14563860617)) (node (lf 9076653869361651925142) (lf 900825484362317888) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15504023779) (lf 6493992592248802672672) (lf 15504023779) (lf 15504023779)) (lf 3244363)) (node (node (lf 14966579355) (lf 5771788328) (lf 14966579355) (lf 14966579355)) (node (lf 141300197744801) (lf 1053967671760863332) (lf 141300197744801) (lf 141300197744801)) (node (lf 1071986469458690218) (lf 8191327236412815376420) (lf 1071986469458690218) (lf 1071986469458690218)) (lf 109961632350219))) (node (node (node (lf 1138699) (lf 864791193073483830) (lf 1138699) (lf 1138699)) (node (lf 96218878664867) (lf 1053962171115716652) (lf 96218878664867) (lf 96218878664867)) (node (lf 1663051) (lf 7674566187574735667212) (lf 1663051) (lf 1663051)) (node (lf 16577847519) (lf 8191291226307494019142) (lf 16577847519) (lf 16577847519))) (node (node (lf 11879456905) (lf 125351037157387) (lf 11879456905) (lf 11879456905)) (node (lf 1450033) (lf 112162400550966) (lf 1450033) (lf 1450033)) (node (lf 14698569875) (lf 7674593214670058078230) (lf 14698569875) (lf 14698569875)) (lf 3211559)) (node (node (lf 972878685320429704) (lf 119859250954298) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 103916399648923) (lf 1116998268757917760) (lf 103916399648923) (lf 103916399648923)) (node (lf 15906676963) (lf 7969786161343779700768) (lf 15906676963) (lf 15906676963)) (lf 3408231)) (node (node (lf 1335331) (lf 1026926274868150312) (lf 1335331) (lf 1335331)) (node (lf 1728707) (lf 7969660047360073564168) (lf 1728707) (lf 1728707)) (node (lf 7449927727) (lf 999900283486847014) (lf 7449927727) (lf 7449927727)) (lf 136349911933048)))) (node (node (node (node (lf 1335429) (lf 126450682626059) (lf 1335429) (lf 1335429)) (node (lf 55528894308389) (lf 1117021358502264872) (lf 55528894308389) (lf 55528894308389)) (node (lf 1876101) (lf 1044923083607244808) (lf 1876101) (lf 1876101)) (node (lf 2023651) (lf 1044953872214982698) (lf 2023651) (lf 2023651))) (node (node (lf 112711552835717) (lf 1035930177937129530) (lf 112711552835717) (lf 112711552835717)) (node (lf 1351106279510458380) (lf 1026926274868150324) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 13758980237) (lf 7453376395475658784780) (lf 13758980237) (lf 13758980237)) (lf 3547567)) (node (node (lf 14161240211) (lf 1053968763756265483) (lf 14161240211) (lf 14161240211)) (node (lf 3691421747) (lf 918839889582620730) (lf 3691421747) (lf 3691421747)) (node (lf 16711885001) (lf 7969930271034297679894) (lf 16711885001) (lf 16711885001)) (lf 3522869)) (node (node (lf 86322065875085) (lf 126457528680550) (lf 86322065875085) (lf 86322065875085)) (node (lf 35738356211759) (lf 1117002666804428872) (lf 35738356211759) (lf 35738356211759)) (node (lf 9076870068535266394310) (lf 6494001601647080685604) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3408249))) (node (node (node (lf 2483134469) (lf 119858311258156) (lf 2483134469) (lf 2483134469)) (node (lf 30239724216359) (lf 918836590108164140) (lf 30239724216359) (lf 30239724216359)) (node (lf 927851487757353094) (lf 7969786148149640167432) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 16712130743) (lf 7674755358550294872112) (lf 16712130743) (lf 16712130743))) (node (node (lf 1433745) (lf 1053947873035026443) (lf 1433745) (lf 1433745)) (node (lf 130303739076749) (lf 125351037157428) (lf 130303739076749) (lf 130303739076749)) (node (lf 7449862223) (lf 828753600833699860) (lf 7449862223) (lf 7449862223)) (lf 3260687)) (node (node (lf 84023517546408279781031942) (lf 94568469397548) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 11437512784544503578646) (lf 1117004870257147962) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 6376071249) (lf 7453250302382673575962) (lf 6376071249) (lf 6376071249)) (lf 3547567)) (node (node (lf 4228112411) (lf 864785690750451752) (lf 4228112411) (lf 4228112411)) (node (lf 1581121) (lf 1053967670821339236) (lf 1581121) (lf 1581121)) (node (lf 1630363545429098570) (lf 891813892295540772) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 94568470077484))) (node (node (node (lf 1122439) (lf 9328836660) (lf 1122439) (lf 1122439)) (node (lf 22542605918217) (lf 8486403088396713525292) (lf 22542605918217) (lf 22542605918217)) (node (lf 128107132035271) (lf 8191291192222633558024) (lf 128107132035271) (lf 128107132035271)) (node (lf 1153058410315055288) (lf 999917876880851032) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 5435957261) (lf 14631403531) (lf 5435957261) (lf 5435957261)) (node (lf 7449468967) (lf 9150422830154240180278) (lf 7449468967) (lf 7449468967)) (node (lf 941365585509941392) (lf 7305631311597431685142) (lf 941365585509941392) (lf 941365585509941392)) (lf 3244315)) (node (node (lf 14563942549) (lf 126454307012660) (lf 14563942549) (lf 14563942549)) (node (lf 12953526455) (lf 8633977051981774651456) (lf 12953526455) (lf 12953526455)) (node (lf 15772475619) (lf 7969732118148251156512) (lf 15772475619) (lf 15772475619)) (lf 3277145)) (node (node (lf 1318945) (lf 128649974415400) (lf 1318945) (lf 1318945)) (node (lf 141300197695665) (lf 1117021365079048298) (lf 141300197695665) (lf 141300197695665)) (node (lf 15906726117) (lf 828759099599880230) (lf 15906726117) (lf 15906726117)) (lf 13691486347))) (node (node (node (lf 614411) (lf 100064618528822) (lf 614411) (lf 614411)) (node (lf 129204227498147) (lf 9150620983040286703660) (lf 129204227498147) (lf 129204227498147)) (node (lf 129206509478091) (lf 828753600296828940) (lf 129206509478091) (lf 129206509478091)) (node (lf 140753999085790) (lf 1044949476315889738) (lf 140753999085790) (lf 140753999085790))) (node (node (lf 14027202705) (lf 125358956404836) (lf 14027202705) (lf 14027202705)) (node (lf 4362477615) (lf 1053954475205410870) (lf 4362477615) (lf 4362477615)) (node (lf 14497235092) (lf 7453277321781414592534) (lf 14497235092) (lf 14497235092)) (lf 3424553)) (node (node (lf 1270031589404983306) (lf 900825489059938368) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 855787295844221098) (lf 1117012567241195584) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 15906676901) (lf 936849888300892192) (lf 15906676901) (lf 15906676901)) (lf 3391851)) (node (node (lf 11208532131) (lf 109956934729768) (lf 11208532131) (lf 11208532131)) (node (lf 15235342531) (lf 6493929528659879837704) (lf 15235342531) (lf 15235342531)) (node (lf 131407411994831) (lf 7674737338654227218470) (lf 131407411994831) (lf 131407411994831)) (lf 9060122664))))) (node (node (node (node (node (lf 286725) (lf 102263909990440) (lf 286725) (lf 286725)) (node (lf 12013854883) (lf 125358016593960) (lf 12013854883) (lf 12013854883)) (node (lf 1679555) (lf 5903651732698609958920) (lf 1679555) (lf 1679555)) (node (lf 1076488969238724782) (lf 8191291208715307974694) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1155085) (lf 1026920777309929483) (lf 1155085) (lf 1155085)) (node (lf 6862972516324592599178) (lf 119858981683252) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 129207314800843) (lf 7453250294686092181516) (lf 129207314800843) (lf 129207314800843)) (node (lf 2105593) (lf 1044957173300052048) (lf 2105593) (lf 2105593))) (node (node (lf 3422724115) (lf 128657491050507) (lf 3422724115) (lf 3422724115)) (node (lf 4362477585) (lf 1053942375477067830) (lf 4362477585) (lf 4362477585)) (node (lf 103367511432038939215151174) (lf 855785094336987158) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3260715)) (node (node (lf 102814874558611) (lf 1035933477881299008) (lf 102814874558611) (lf 102814874558611)) (node (lf 12953559227) (lf 9150639008433912496192) (lf 12953559227) (lf 12953559227)) (node (lf 13208400242012121219142) (lf 7453376406470775062560) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3375473))) (node (node (node (lf 1204363) (lf 819749699241558060) (lf 1204363) (lf 1204363)) (node (lf 88255274378863047984037892) (lf 119858310578220) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 47834058006599) (lf 7969732104954111623176) (lf 47834058006599) (lf 47834058006599)) (node (lf 1728691) (lf 999900284157935664) (lf 1728691) (lf 1728691))) (node (node (lf 253969) (lf 1116994971498381370) (lf 253969) (lf 253969)) (node (lf 130304007577771) (lf 119860189790260) (lf 130304007577771) (lf 130304007577771)) (node (lf 1062963875027697804) (lf 8191264172823892541452) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 3260681)) (node (node (lf 1220755) (lf 94568469332008) (lf 1220755) (lf 1220755)) (node (lf 12282388643) (lf 900822185827434554) (lf 12282388643) (lf 12282388643)) (node (lf 122060489244874) (lf 7453205266386399789082) (lf 122060489244874) (lf 122060489244874)) (lf 3440955)) (node (node (lf 720662262378037388) (lf 126454307012694) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 12953575611) (lf 9150611991234194735176) (lf 12953575611) (lf 12953575611)) (node (lf 128108608659657) (lf 1044926384021225508) (lf 128108608659657) (lf 128108608659657)) (lf 3539321))) (node (node (node (lf 10000375941) (lf 100064618266676) (lf 10000375941) (lf 10000375941)) (node (lf 88859811120682653817520134) (lf 7379562415175108132908) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1646665) (lf 936849886690279432) (lf 1646665) (lf 1646665)) (node (lf 206716307161176) (lf 8781587024572645507120) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1302663) (lf 109960491614280) (lf 1302663) (lf 1302663)) (node (lf 8707709974640019669132) (lf 126458467762228) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 13893198023) (lf 936849887495585812) (lf 13893198023) (lf 13893198023)) (lf 3227925)) (node (node (lf 10134659209) (lf 1026915283510263852) (lf 10134659209) (lf 10134659209)) (node (lf 105015777091735) (lf 1117012566838542394) (lf 105015777091735) (lf 105015777091735)) (node (lf 663585) (lf 909828290133966874) (lf 663585) (lf 663585)) (lf 3293511)) (node (node (lf 86441664369572614550798358) (lf 1026915279751708712) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 106115691421881) (lf 125358956118102) (lf 106115691421881) (lf 106115691421881)) (node (lf 131407546245291) (lf 1044939578160955428) (lf 131407546245291) (lf 131407546245291)) (lf 10470121524))) (node (node (node (lf 9740061023700435124228) (lf 126452897726516) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1400875) (lf 1117004869317623852) (lf 1400875) (lf 1400875)) (node (lf 15638143177) (lf 7305586270103599759372) (lf 15638143177) (lf 15638143177)) (node (lf 17181802684) (lf 7969885257028256448574) (lf 17181802684) (lf 17181802684))) (node (node (lf 5436088337) (lf 126457528238091) (lf 5436088337) (lf 5436088337)) (node (lf 16040468655) (lf 8633941017687197483062) (lf 16040468655) (lf 16040468655)) (node (lf 1728595) (lf 828752501456273430) (lf 1728595) (lf 1728595)) (lf 3244321)) (node (node (lf 14563942537) (lf 100066027814966) (lf 14563942537) (lf 14563942537)) (node (lf 1531963) (lf 1035940077366984768) (lf 1531963) (lf 1531963)) (node (lf 8634112179769926238370) (lf 7674593220167616217120) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3539297)) (node (node (lf 106113677910173) (lf 1116992771199516712) (lf 106113677910173) (lf 106113677910173)) (node (lf 9445602264933595480224) (lf 5903588682303826657288) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 15906480301) (lf 1044931881713664038) (lf 15906480301) (lf 15906480301)) (lf 125354795368459)))) (node (node (node (node (lf 286739) (lf 13691314216) (lf 286739) (lf 286739)) (node (lf 8338730055520019054755) (lf 126450683002920) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15369609417) (lf 6125039683181291503624) (lf 15369609417) (lf 15369609417)) (node (lf 202317522141232) (lf 828759099868315690) (lf 202317522141232) (lf 202317522141232))) (node (node (lf 1206988890464952330) (lf 864793387331960843) (lf 1206988890464952330) (lf 1206988890464952330)) (node (lf 8633913991695749628042) (lf 112162668757044) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 8634058124478226456714) (lf 7453277316283856453644) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 3195139)) (node (node (lf 10403094675) (lf 1035953267681312868) (lf 10403094675) (lf 10403094675)) (node (lf 864788446912544912) (lf 1053962171786805302) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 8120901719) (lf 127555698081814) (lf 8120901719) (lf 8120901719)) (lf 3457325)) (node (node (lf 6862900449933387776138) (lf 119860190478408) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12953559197) (lf 1035940077903855688) (lf 12953559197) (lf 12953559197)) (node (lf 135805726957799) (lf 7969903254934091546656) (lf 135805726957799) (lf 135805726957799)) (lf 3482023))) (node (node (node (lf 1597587) (lf 864785690750451723) (lf 1597587) (lf 1597587)) (node (lf 125355869642914) (lf 1116987273641361452) (lf 125355869642914) (lf 125355869642914)) (node (lf 56630687948871) (lf 7305658325498614562824) (lf 56630687948871) (lf 56630687948871)) (node (lf 8121147479) (lf 7969849220534656024624) (lf 8121147479) (lf 8121147479))) (node (node (lf 385035) (lf 112163071459339) (lf 385035) (lf 385035)) (node (lf 103915460059277) (lf 1117002666804314164) (lf 103915460059277) (lf 103915460059277)) (node (lf 6376005711) (lf 8781587004781436207116) (lf 6376005711) (lf 6376005711)) (lf 3195149)) (node (node (lf 1220741) (lf 109961632350248) (lf 1220741) (lf 1220741)) (node (lf 837769598262853778) (lf 8633977048683239768122) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1826911) (lf 6272640667264605274138) (lf 1826911) (lf 1826911)) (lf 3350935)) (node (node (lf 846764701413179532) (lf 136354072854648) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 12953575583) (lf 125358016594006) (lf 12953575583) (lf 12953575583)) (node (lf 136355080093924) (lf 828759099465662500) (lf 136355080093924) (lf 136355080093924)) (lf 3383707))) (node (node (node (lf 1220741) (lf 105562176487476) (lf 1220741) (lf 1220741)) (node (lf 127005875364007) (lf 8412580083304722071596) (lf 127005875364007) (lf 127005875364007)) (node (lf 48933703852041) (lf 7674701293364533772296) (lf 48933703852041) (lf 48933703852041)) (node (lf 141303956299961) (lf 972881985465417790) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 1695903) (lf 1026930672914726923) (lf 1695903) (lf 1695903)) (node (lf 3288719399) (lf 1053967664244621364) (lf 3288719399) (lf 3288719399)) (node (lf 16040714439) (lf 7674755343157132083220) (lf 16040714439) (lf 16040714439)) (lf 3211543)) (node (node (lf 12416458903) (lf 100066027552820) (lf 12416458903) (lf 12416458903)) (node (lf 135802505322647) (lf 9150620990736868098106) (lf 135802505322647) (lf 135802505322647)) (node (lf 6913040483) (lf 8191264180520473935898) (lf 6913040483) (lf 6913040483)) (lf 3490121)) (node (node (lf 14966595743) (lf 102258474123304) (lf 14966595743) (lf 14966595743)) (node (lf 106115691389089) (lf 1053967664244621398) (lf 106115691389089) (lf 106115691389089)) (node (lf 131407411962027) (lf 7969930278730879074340) (lf 131407411962027) (lf 131407411962027)) (lf 102265050841099))) (node (node (node (lf 9731907717) (lf 837769595309211702) (lf 9731907717) (lf 9731907717)) (node (lf 90067113590792198824411146) (lf 1116987273641639980) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 119311039013001) (lf 6272586616372495335436) (lf 119311039013001) (lf 119311039013001)) (node (lf 17248936159) (lf 8191327250706466537534) (lf 17248936159) (lf 17248936159))) (node (node (lf 11879456909) (lf 136353133035531) (lf 11879456909) (lf 11879456909)) (node (lf 12819226791) (lf 8412616117599299239990) (lf 12819226791) (lf 12819226791)) (node (lf 1728707) (lf 6494001593950499291158) (lf 1728707) (lf 1728707)) (lf 3260709)) (node (node (lf 972865490509791368) (lf 1053942378832674870) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 1414162721943142426) (lf 1026926274868330560) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 195719848542244) (lf 828759099197227040) (lf 195719848542244) (lf 195719848542244)) (lf 3457381)) (node (node (lf 106113677893777) (lf 1116994970222805032) (lf 106113677893777) (lf 106113677893777)) (node (lf 5033746499) (lf 828743704423596040) (lf 5033746499) (lf 5033746499)) (node (lf 7449960527) (lf 909828290939273254) (lf 7449960527) (lf 7449960527)) (lf 128653330538602)))) (node (node (node (node (lf 1106053) (lf 125353386082344) (lf 1106053) (lf 1106053)) (node (lf 24741763391493) (lf 136354072559656) (lf 24741763391493) (lf 24741763391493)) (node (lf 1876173) (lf 7674566185375712411656) (lf 1876173) (lf 1876173)) (node (lf 974899) (lf 7453340383171314171946) (lf 974899) (lf 974899))) (node (node (lf 112710479126669) (lf 102260353220619) (lf 112710479126669) (lf 112710479126669)) (node (lf 24741897609229) (lf 112163071459380) (lf 24741897609229) (lf 24741897609229)) (node (lf 130306155323595) (lf 127555697999884) (lf 130306155323595) (lf 130306155323595)) (lf 3350935)) (node (node (lf 12013723795) (lf 1117018060974129252) (lf 12013723795) (lf 12013723795)) (node (lf 105564995960976) (lf 9150620988537844842550) (lf 105564995960976) (lf 105564995960976)) (node (lf 16711885001) (lf 7969885235038023893014) (lf 16711885001) (lf 16711885001)) (lf 3391797)) (node (node (lf 8043618172539877081226) (lf 13691486294) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 35738356244535) (lf 1026930672914841672) (lf 35738356244535) (lf 35738356244535)) (node (lf 128108608413863) (lf 1044953871543894048) (lf 128108608413863) (lf 128108608413863)) (lf 3506547))) (node (node (node (lf 1409359877) (lf 112161729118219) (lf 1409359877) (lf 1409359877)) (node (lf 125355869642884) (lf 8412535047308448284716) (lf 125355869642884) (lf 125355869642884)) (node (lf 98531217821735768159698950) (lf 828759097586614280) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7986667575) (lf 8191246178216592326704) (lf 7986667575) (lf 7986667575))) (node (node (lf 1187979) (lf 119859653468224) (lf 1187979) (lf 1187979)) (node (lf 130304007577765) (lf 128656551526452) (lf 130304007577765) (lf 130304007577765)) (node (lf 7449731147) (lf 6493992585651732906004) (lf 7449731147) (lf 7449731147)) (lf 3162383)) (node (node (lf 10256777031044682629126) (lf 125354795368488) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1499191) (lf 1026932877709574202) (lf 1499191) (lf 1499191)) (node (lf 14967070879) (lf 6494019610548032061466) (lf 14967070879) (lf 14967070879)) (lf 3473729)) (node (node (lf 4228128799) (lf 1117019161895043174) (lf 4228128799) (lf 4228128799)) (node (lf 12819292335) (lf 126458468597862) (lf 12819292335) (lf 12819292335)) (node (lf 136355080077512) (lf 7969786163542802956324) (lf 136355080077512) (lf 136355080077512)) (lf 9060401163))) (node (node (node (lf 188423) (lf 109960491499572) (lf 188423) (lf 188423)) (node (lf 1035927981531652230) (lf 900814489246040108) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 14564270279) (lf 1044943974328483848) (lf 14564270279) (lf 14564270279)) (node (lf 136904835801273) (lf 127556637884486) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1140957193) (lf 1117002667811340360) (lf 1140957193) (lf 1140957193)) (node (lf 4228243499) (lf 7379535399074901999670) (lf 4228243499) (lf 4228243499)) (node (lf 5436465225) (lf 6272586621870053474326) (lf 5436465225) (lf 5436465225)) (lf 3326231)) (node (node (lf 14564139159) (lf 10469687348) (lf 14564139159) (lf 14564139159)) (node (lf 9076626847213796245654) (lf 981894682815037504) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15772459235) (lf 828752502127362080) (lf 15772459235) (lf 15772459235)) (lf 3359063)) (node (node (lf 12819095703) (lf 14630158376) (lf 12819095703) (lf 12819095703)) (node (lf 106115557171377) (lf 1117018066544164964) (lf 106115557171377) (lf 106115557171377)) (node (lf 1071986469458493610) (lf 1044953871812329508) (lf 1071986469458493610) (lf 1071986469458493610)) (lf 109961632899144))) (node (node (node (lf 106507) (lf 864791188308672523) (lf 106507) (lf 106507)) (node (lf 102816082665643) (lf 1117012565899018284) (lf 102816082665643) (lf 102816082665643)) (node (lf 1486230763019452426) (lf 7010501415318493364236) (lf 1486230763019452426) (lf 1486230763019452426)) (node (lf 16577847487) (lf 1044949476047454278) (lf 16577847487) (lf 16577847487))) (node (node (lf 14026940553) (lf 126452897726550) (lf 14026940553) (lf 14026940553)) (node (lf 26941189365801) (lf 119860459126838) (lf 26941189365801) (lf 26941189365801)) (node (lf 1777875) (lf 8191102048734865047574) (lf 1777875) (lf 1777875)) (lf 3227943)) (node (node (lf 972878685320413320) (lf 1026922980091658298) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 105015911276699) (lf 1026940574693621824) (lf 105015911276699) (lf 105015911276699)) (node (lf 15369789605) (lf 8191147090228696973344) (lf 15369789605) (lf 15369789605)) (lf 3424615)) (node (node (lf 2617548835) (lf 1053947873035026472) (lf 2617548835) (lf 2617548835)) (node (lf 1859779) (lf 1044916486537379848) (lf 1859779) (lf 1859779)) (node (lf 61030076833839) (lf 127555698212902) (lf 61030076833839) (lf 61030076833839)) (lf 136349911810059)))) (node (node (node (node (lf 1597573) (lf 128651921014824) (lf 1597573) (lf 1597573)) (node (lf 55528088969221) (lf 864785690750517292) (lf 55528088969221) (lf 55528088969221)) (node (lf 1026932878649868420) (lf 6493992579054663139336) (lf 1026932878649868420) (lf 1026932878649868420)) (node (lf 2023635) (lf 891813893100847152) (lf 2023635) (lf 2023635))) (node (node (lf 112711552966797) (lf 1035930175722176523) (lf 112711552966797) (lf 112711552966797)) (node (lf 1351104630041640972) (lf 1035933474257109044) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 130305886871693) (lf 7674737324360576057356) (lf 130305886871693) (lf 130305886871693)) (lf 3383707)) (node (node (lf 7748434236364146507923) (lf 1117019160485757030) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3959857203) (lf 981890284365807674) (lf 3959857203) (lf 3959857203)) (node (lf 122610245066955) (lf 8191291199919214952470) (lf 122610245066955) (lf 122610245066955)) (lf 3359031)) (node (node (lf 103914386186389) (lf 128656551936106) (lf 103914386186389) (lf 103914386186389)) (node (lf 35738356211743) (lf 1026940575230492744) (lf 35738356211743) (lf 35738356211743)) (node (lf 9076870068535266394278) (lf 828753601907441700) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3424633))) (node (node (node (lf 2483200005) (lf 1026915279751708683) (lf 2483200005) (lf 2483200005)) (node (lf 56628540153895) (lf 981886984891351084) (lf 56628540153895) (lf 56628540153895)) (node (lf 8486430125394151096454) (lf 8191147077034557440008) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 2023655) (lf 7969903263730184568880) (lf 2023655) (lf 2023655))) (node (node (lf 1695889) (lf 1116998269764829248) (lf 1695889) (lf 1695889)) (node (lf 6936768500368374268044) (lf 126450683002932) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14027448523) (lf 7674593213570546450452) (lf 14027448523) (lf 14027448523)) (lf 3293455)) (node (node (lf 12282159251) (lf 819749700650844204) (lf 12282159251) (lf 12282159251)) (node (lf 11437512780695877238806) (lf 1026922976333447226) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 6376071201) (lf 7674611231267590848538) (lf 6376071201) (lf 6376071201)) (lf 3162439)) (node (node (lf 6375596059) (lf 900814488306286632) (lf 6375596059) (lf 6375596059)) (node (lf 35738356162593) (lf 1117018065604640868) (lf 35738356162593) (lf 35738356162593)) (node (lf 1630363545429098538) (lf 936849888569327652) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 94568469331979))) (node (node (node (lf 1237127) (lf 14630838324) (lf 1237127) (lf 1237127)) (node (lf 26940786663433) (lf 8633977040986658373676) (lf 26940786663433) (lf 26940786663433)) (node (lf 128107668906183) (lf 1044949471886704648) (lf 128107668906183) (lf 128107668906183)) (node (lf 1121531562716496056) (lf 127557845844056) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 2214731785) (lf 14631403659) (lf 2214731785) (lf 2214731785)) (node (lf 7449600047) (lf 7379562420672666271798) (lf 7449600047) (lf 7449600047)) (node (lf 941365585509941392) (lf 7674566193072293806102) (lf 941365585509941392) (lf 941365585509941392)) (lf 3277083)) (node (node (lf 12416360585) (lf 128653330300980) (lf 12416360585) (lf 12416360585)) (node (lf 136902151184567) (lf 9150485886046581620800) (lf 136902151184567) (lf 136902151184567)) (node (lf 15504007363) (lf 8191093047033168429088) (lf 15504007363) (lf 15504007363)) (lf 3342681)) (node (node (lf 4362346527) (lf 136347495333928) (lf 4362346527) (lf 4362346527)) (node (lf 141300197630113) (lf 9150621013826612281444) (lf 141300197630113) (lf 141300197630113)) (node (lf 15906726093) (lf 7305703377987562766374) (lf 15906726093) (lf 15906726093)) (lf 14631010439))) (node (node (node (lf 1155211) (lf 100061329932299) (lf 1155211) (lf 1155211)) (node (lf 129205167038635) (lf 9150638997438796218412) (lf 129205167038635) (lf 129205167038635)) (node (lf 120410282221763) (lf 7305658327697637818380) (lf 120410282221763) (lf 120410282221763)) (node (lf 140753999085758) (lf 8781587038866296668234) (lf 140753999085758) (lf 140753999085758))) (node (node (lf 7674638256168252833928) (lf 125358956118027) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 35737416605737) (lf 1117004869988712502) (lf 35737416605737) (lf 35737416605737)) (node (lf 52232775721031) (lf 7674638250666331865110) (lf 52232775721031) (lf 52232775721031)) (lf 3457321)) (node (node (lf 10404224882845061103626) (lf 112163072213056) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 855787295844221082) (lf 8486529200181396406336) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1062977070778040484) (lf 127555698163744) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3441003)) (node (node (lf 11476967587) (lf 1026930672914726952) (lf 11476967587) (lf 11476967587)) (node (lf 14161633475) (lf 7453160220494521352200) (lf 14161633475) (lf 14161633475)) (node (lf 16040943823) (lf 7969885243834116915238) (lf 16040943823) (lf 16040943823)) (lf 3489988619))))) (node (node (node (node (node (lf 548869) (lf 105562176487464) (lf 548869) (lf 548869)) (node (lf 15235080355) (lf 128656551526440) (lf 15235080355) (lf 15235080355)) (node (lf 15369609411) (lf 6272586614173472079880) (lf 15369609411) (lf 15369609411)) (node (lf 7449747505) (lf 1044949473899970598) (lf 7449747505) (lf 7449747505))) (node (node (lf 9887652990688889487364) (lf 1035927978913873974) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 8633859947400709554314) (lf 1026920777309929524) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 129207314768067) (lf 1044928581433901068) (lf 129207314768067) (lf 129207314768067)) (node (lf 2105537) (lf 1071984268622544976) (lf 2105537) (lf 2105537))) (node (node (lf 5570207763) (lf 136354072682616) (lf 5570207763) (lf 5570207763)) (node (lf 91880723694654925561987088) (lf 1116992771199778870) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 103367511432038939215151126) (lf 891813891356016662) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3309867)) (node (node (lf 120407060603027) (lf 1116998271174115392) (lf 120407060603027) (lf 120407060603027)) (node (lf 12685107373) (lf 112163608510536) (lf 12685107373) (lf 12685107373)) (node (lf 13208400242012121219110) (lf 7674737335355692335136) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3408241))) (node (node (node (lf 1335435) (lf 819749693805658123) (lf 1335435) (lf 1335435)) (node (lf 125905692565667) (lf 1026915279751774252) (lf 125905692565667) (lf 125905692565667)) (node (lf 56630151028807) (lf 1044925282630533128) (lf 56630151028807) (lf 56630151028807)) (node (lf 135255098540210) (lf 127555698294832) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 385041) (lf 900825487650652224) (lf 385041) (lf 385041)) (node (lf 103915460059301) (lf 1026930672914726964) (lf 103915460059301) (lf 103915460059301)) (node (lf 1695823) (lf 8781559983183671934988) (lf 1695823) (lf 1695823)) (lf 3293449)) (node (node (lf 10537312403) (lf 10469408808) (lf 10537312403) (lf 10537312403)) (node (lf 12282388627) (lf 981894682412384314) (lf 12282388627) (lf 12282388627)) (node (lf 122060489244826) (lf 6272631660065350516762) (lf 122060489244826) (lf 122060489244826)) (lf 3473723)) (node (node (lf 846764701413228692) (lf 125358956576868) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 106115691372703) (lf 9150620998433449492552) (lf 106115691372703) (lf 106115691372703)) (node (lf 136904835915977) (lf 828755800930730020) (lf 136904835915977) (lf 136904835915977)) (lf 3187075))) (node (node (node (lf 11074117765) (lf 102263641554996) (lf 11074117765) (lf 11074117765)) (node (lf 88859811120685952352403462) (lf 918839888643096620) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 48933703852103) (lf 972878683709308936) (lf 48933703852103) (lf 48933703852103)) (node (lf 25233924214) (lf 8191327243009885143088) (lf 25233924214) (lf 25233924214))) (node (node (lf 1433735) (lf 119860190306376) (lf 1433735) (lf 1433735)) (node (lf 8707709976289488437388) (lf 128657491050548) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14966972619) (lf 127555698065428) (lf 14966972619) (lf 14966972619)) (lf 3277077)) (node (node (lf 12416376981) (lf 1035922482765021228) (lf 12416376981) (lf 12416376981)) (node (lf 101717107859607) (lf 8486529196882861523002) (lf 101717107859607) (lf 101717107859607)) (node (lf 5973352481) (lf 127555698114586) (lf 5973352481) (lf 5973352481)) (lf 3342663)) (node (node (lf 10805829787) (lf 1035922479140667432) (lf 10805829787) (lf 10805829787)) (node (lf 106115691421873) (lf 126458467762262) (lf 106115691421873) (lf 106115691421873)) (node (lf 130307900334283) (lf 7674737337554715590692) (lf 130307900334283) (lf 130307900334283)) (lf 100066028216374))) (node (node (node (lf 9740205138888510980100) (lf 126450682724363) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 58827831877675) (lf 119858310856748) (lf 58827831877675) (lf 58827831877675)) (node (lf 14564270217) (lf 7453160222693544607756) (lf 14564270217) (lf 14564270217)) (node (lf 17249001711) (lf 8191246185913173721150) (lf 17249001711) (lf 17249001711))) (node (node (lf 5436219409) (lf 128656551764074) (lf 5436219409) (lf 5436219409)) (node (lf 11745452199) (lf 918844287360761910) (lf 11745452199) (lf 11745452199)) (node (lf 5839151171) (lf 7305649325995941199894) (lf 5839151171) (lf 5839151171)) (lf 3277089)) (node (node (lf 14564139169) (lf 119858982518838) (lf 14564139169) (lf 14564139169)) (node (lf 34638576050203) (lf 1053954475876499520) (lf 34638576050203) (lf 34638576050203)) (node (lf 1876069) (lf 8191102054232423186464) (lf 1876069) (lf 1876069)) (lf 3375461)) (node (node (lf 12953329823) (lf 112162668757032) (lf 12953329823) (lf 12953329823)) (node (lf 9445602264933327044768) (lf 6124949611188743929864) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1067481769849749676) (lf 8781442903887011250214) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 125354795688036)))) (node (node (node (node (lf 548883) (lf 9060401192) (lf 548883) (lf 548883)) (node (lf 1351717) (lf 136347495612456) (lf 1351717) (lf 1351717)) (node (lf 1876169) (lf 6493974564656153624584) (lf 1876169) (lf 1876169)) (node (lf 202317522141232) (lf 7453277332776530870314) (lf 202317522141232) (lf 202317522141232))) (node (node (lf 1206988890263601156) (lf 900822189115768890) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 1417261) (lf 1026922976333217844) (lf 1417261) (lf 1417261)) (node (lf 8634058123378647646346) (lf 1044931879968833548) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 3227907)) (node (node (lf 12013707411) (lf 1035953265466703883) (lf 12013707411) (lf 12013707411)) (node (lf 105564995961004) (lf 1117012566570106934) (lf 105564995961004) (lf 105564995961004)) (node (lf 66526426882121) (lf 7305766419586253045782) (lf 66526426882121) (lf 66526426882121)) (lf 3522861)) (node (node (lf 8043492070650799079562) (lf 1026930676673052744) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12684992669) (lf 1053954476413370440) (lf 12684992669) (lf 12684992669)) (node (lf 131407277777095) (lf 7969930276531855818784) (lf 131407277777095) (lf 131407277777095)) (lf 3539313))) (node (node (node (lf 1597603) (lf 900814492534374444) (lf 1597603) (lf 1597603)) (node (lf 1026915284114751620) (lf 7379517379178834346028) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 98530627489893313900199942) (lf 7674593206973476683784) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 8121147447) (lf 1044939578966261808) (lf 8121147447) (lf 8121147447))) (node (node (lf 385055) (lf 105562176667712) (lf 385055) (lf 385055)) (node (lf 130303739125901) (lf 13690912820) (lf 130303739125901) (lf 130303739125901)) (node (lf 7449747535) (lf 1044953870201716748) (lf 7449747535) (lf 7449747535)) (lf 3244301)) (node (node (lf 10537312389) (lf 13691486248) (lf 10537312389) (lf 10537312389)) (node (lf 169328347856932) (lf 9150485882748046737466) (lf 169328347856932) (lf 169328347856932)) (node (lf 6376054863) (lf 828753601236353050) (lf 6376054863) (lf 6376054863)) (lf 3375425)) (node (node (lf 1302559) (lf 1035953269090599012) (lf 1302559) (lf 1302559)) (node (lf 12819325111) (lf 126457528238166) (lf 12819325111) (lf 12819325111)) (node (lf 128108541542600) (lf 7010555471708161441828) (lf 128108541542600) (lf 128108541542600)) (lf 10470088715))) (node (node (node (lf 1351813) (lf 105557411659787) (lf 1351813) (lf 1351813)) (node (lf 819750800901554310) (lf 8633941012189639344172) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1477229061658452038) (lf 7674737322161552801800) (lf 1477229061658452038) (lf 1477229061658452038)) (node (lf 136905775456441) (lf 127556101013566) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1695919) (lf 1026930675532202056) (lf 1695919) (lf 1695919)) (node (lf 4228259887) (lf 1117018059967332404) (lf 4228259887) (lf 4228259887)) (node (lf 16040845519) (lf 7969930269934786052116) (lf 16040845519) (lf 16040845519)) (lf 3227927)) (node (node (lf 14563942551) (lf 105563585773620) (lf 14563942551) (lf 14563942551)) (node (lf 7010591510958326464662) (lf 9150639005135377612858) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 7181475939) (lf 1044946174559731738) (lf 7181475939) (lf 7181475939)) (lf 3162443)) (node (node (lf 10671579287) (lf 105557411659816) (lf 10671579287) (lf 10671579287)) (node (lf 106115691323553) (lf 1117018059967332438) (lf 106115691323553) (lf 106115691323553)) (node (lf 131407411765419) (lf 8191291207615796346916) (lf 131407411765419) (lf 131407411765419)) (lf 105563585773579))) (node (node (node (lf 13490069641) (lf 837769590141796363) (lf 13490069641) (lf 13490069641)) (node (lf 90068884478223274941366282) (lf 1026940573351444524) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 128107132035209) (lf 7453178237092054122508) (lf 128107132035209) (lf 128107132035209)) (node (lf 17248936127) (lf 1044953873557159998) (lf 17248936127) (lf 17248936127))) (node (node (lf 14026940557) (lf 136353133191288) (lf 14026940557) (lf 14026940557)) (node (lf 16040452263) (lf 8486403093894271664182) (lf 16040452263) (lf 16040452263)) (node (lf 1728659) (lf 828753600967917590) (lf 1728659) (lf 1728659)) (lf 3309861)) (node (node (lf 972878685320429716) (lf 900822190525055034) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 11584834533905444192282) (lf 1035933474257289280) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 23891583012) (lf 7305703374689027883040) (lf 23891583012) (lf 23891583012)) (lf 3539301)) (node (node (lf 12953329809) (lf 105558888153128) (lf 12953329809) (lf 12953329809)) (node (lf 1630403) (lf 7305577260705321746440) (lf 1630403) (lf 1630403)) (node (lf 7449960495) (lf 936849888703545382) (lf 7449960495) (lf 7449960495)) (lf 128653330300939)))) (node (node (node (node (lf 1138821) (lf 125351036780555) (lf 1138821) (lf 1138821)) (node (lf 55528357437477) (lf 1035953265466703912) (lf 55528357437477) (lf 55528357437477)) (node (lf 1679493) (lf 7969714090555602108424) (lf 1679493) (lf 1679493)) (node (lf 811059) (lf 7674755355251759988778) (lf 811059) (lf 811059))) (node (node (lf 112711552868493) (lf 1026922978682372154) (lf 112711552868493) (lf 112711552868493)) (node (lf 26941055082509) (lf 105558888153140) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912724082829) (lf 7453340366678639755276) (lf 114912724082829) (lf 114912724082829)) (lf 3449251)) (node (node (lf 14161207443) (lf 1117018059967332363) (lf 14161207443) (lf 14161207443)) (node (lf 105564995944592) (lf 9150639002936354357302) (lf 105564995944592) (lf 105564995944592)) (node (lf 1777865) (lf 1044943975268007958) (lf 1777865) (lf 1777865)) (lf 3424565)) (node (node (lf 88521223397517) (lf 14631403676) (lf 88521223397517) (lf 88521223397517)) (node (lf 35738356244527) (lf 1035937872303800392) (lf 35738356244527) (lf 35738356244527)) (node (lf 135805726941383) (lf 1044957170078826528) (lf 135805726941383) (lf 135805726941383)) (lf 3252619))) (node (node (node (lf 2483101701) (lf 112161729896492) (lf 2483101701) (lf 2483101701)) (node (lf 1368103) (lf 8633895976193365557292) (lf 1368103) (lf 1368103)) (node (lf 127007083520195) (lf 7305703361494888349704) (lf 127007083520195) (lf 127007083520195)) (node (lf 2040055) (lf 1044943977012838448) (lf 2040055) (lf 2040055))) (node (node (lf 1187975) (lf 1026926274868150283) (lf 1187975) (lf 1187975)) (node (lf 130304007577741) (lf 136353133035572) (lf 130304007577741) (lf 130304007577741)) (node (lf 6375989319) (lf 7674584206371291693076) (lf 6375989319) (lf 6375989319)) (lf 3211535)) (node (node (lf 10256777044238822162438) (lf 128653330300968) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 34638307581975) (lf 1035940076964331578) (lf 34638307581975) (lf 34638307581975)) (node (lf 122610177917086) (lf 828755800259641370) (lf 122610177917086) (lf 122610177917086)) (lf 3506497)) (node (node (lf 6375612447) (lf 1117021360918298730) (lf 6375612447) (lf 6375612447)) (node (lf 12819292319) (lf 128657491853418) (lf 12819292319) (lf 12819292319)) (node (lf 1925227) (lf 8191147092427720228900) (lf 1925227) (lf 1925227)) (lf 10470088744))) (node (node (node (lf 319495) (lf 9060401204) (lf 319495) (lf 319495)) (node (lf 8486322024707295297670) (lf 981894681472860204) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15638012103) (lf 7674755336560062316552) (lf 15638012103) (lf 15638012103)) (node (lf 1153058410315186392) (lf 972891881070067792) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 2214731789) (lf 1117002668079775816) (lf 2214731789) (lf 2214731789)) (node (lf 7449468971) (lf 918836590779252790) (lf 7449468971) (lf 7449468971)) (node (lf 663625) (lf 7674539171474529533974) (lf 663625) (lf 663625)) (lf 3162395)) (node (node (lf 10805747849) (lf 14631010356) (lf 10805747849) (lf 10805747849)) (node (lf 9076653869361651826838) (lf 8412616123096857378880) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15369789635) (lf 7305649331493499338784) (lf 15369789635) (lf 15369789635)) (lf 3490135)) (node (node (lf 14966579351) (lf 125351036878888) (lf 14966579351) (lf 14966579351)) (node (lf 106115557105825) (lf 1053968771272491110) (lf 106115557105825) (lf 106115557105825)) (node (lf 1062978719843958954) (lf 828755801064947750) (lf 1062978719843958954) (lf 1062978719843958954)) (lf 13691486343))) (node (node (node (lf 221195) (lf 900819990092513334) (lf 221195) (lf 221195)) (node (lf 129204361732267) (lf 8486529189186280128556) (lf 129204361732267) (lf 129204361732267)) (node (lf 12175328513094792527882) (lf 7674584201973245181964) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16577716415) (lf 8191327255104513048646) (lf 16577716415) (lf 16577716415))) (node (node (lf 11879587985) (lf 126450683002891) (lf 11879587985) (lf 11879587985)) (node (lf 35737416622121) (lf 1026932877441138742) (lf 35737416622121) (lf 35737416622121)) (node (lf 1728661) (lf 1044926383081701398) (lf 1728661) (lf 1728661)) (lf 3309863)) (node (node (lf 1269787) (lf 1035930179346415674) (lf 1269787) (lf 1269787)) (node (lf 105015911211163) (lf 1035947773948379200) (lf 105015911211163) (lf 105015911211163)) (node (lf 15906709733) (lf 1044931881311010848) (lf 15906709733) (lf 15906709733)) (lf 3457383)) (node (node (lf 2885984291) (lf 1116998268757737512) (lf 2885984291) (lf 2885984291)) (node (lf 13624729795) (lf 5903633718300100444168) (lf 13624729795) (lf 13624729795)) (node (lf 13503516619794991923246) (lf 1071957877524906022) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 136349911965816)))) (node (node (node (node (lf 1204359) (lf 136348502523944) (lf 1204359) (lf 1204359)) (node (lf 29140078338053) (lf 900814488306352172) (lf 29140078338053) (lf 29140078338053)) (node (lf 1630279) (lf 828752500516749320) (lf 1630279) (lf 1630279)) (node (lf 2023603) (lf 909828291610361904) (lf 2023603) (lf 2023603))) (node (node (lf 6346382602072256233604) (lf 1053944576446644282) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1351106279510409228) (lf 1053947873035026484) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 14027432077) (lf 7969885229540465754124) (lf 14027432077) (lf 14027432077)) (lf 3178761)) (node (node (lf 1220629) (lf 1117019159478976523) (lf 1220629) (lf 1220629)) (node (lf 3557187603) (lf 8412580091001303466042) (lf 3557187603) (lf 3557187603)) (node (lf 122610245066907) (lf 1044949472826228758) (lf 122610245066907) (lf 122610245066907)) (lf 3522871)) (node (node (lf 103914386186381) (lf 136353133330552) (lf 103914386186381) (lf 103914386186381)) (node (lf 34638576148527) (lf 1035947774485250120) (lf 34638576148527) (lf 34638576148527)) (node (lf 9076843046387410583718) (lf 7305658340891777351716) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3449251))) (node (node (node (lf 9463472261) (lf 1035922479140667403) (lf 9463472261) (lf 9463472261)) (node (lf 30239724199971) (lf 8412553061706957799468) (lf 30239724199971) (lf 30239724199971)) (node (lf 1035937878814244998) (lf 1044931879700398088) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 2023607) (lf 7969930285327948841008) (lf 2023607) (lf 2023607))) (node (node (lf 1302667) (lf 1116998268757737483) (lf 1302667) (lf 1302667)) (node (lf 8707709976289488486564) (lf 128649974693940) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14027448519) (lf 7674638249566820237332) (lf 14027448519) (lf 14027448519)) (lf 3326223)) (node (node (lf 12282224791) (lf 900814493943660588) (lf 12282224791) (lf 12282224791)) (node (lf 105015777091763) (lf 1035930175722405946) (lf 105015777091763) (lf 105015777091763)) (node (lf 6376005665) (lf 8191120065332397817882) (lf 6376005665) (lf 6376005665)) (lf 3211591)) (node (node (lf 4228112407) (lf 112161729118248) (lf 4228112407) (lf 4228112407)) (node (lf 175926223028272) (lf 1053968770332967014) (lf 175926223028272) (lf 175926223028272)) (node (lf 1630363545428901930) (lf 999900283352629284) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 94568470110252))) (node (node (node (lf 1368199) (lf 14630158347) (lf 1368199) (lf 1368199)) (node (lf 26940786647049) (lf 9150485875051465343020) (lf 26940786647049) (lf 26940786647049)) (node (lf 14564335817) (lf 8191327221019652587528) (lf 14564335817) (lf 14564335817)) (node (lf 2105581) (lf 127558248497246) (lf 2105581) (lf 2105581))) (node (node (lf 3288473609) (lf 125358016593927) (lf 3288473609) (lf 3288473609)) (node (lf 11879702699) (lf 918839889314185270) (lf 11879702699) (lf 11879702699)) (node (lf 114912791199888) (lf 6125057705276382412822) (lf 114912791199888) (lf 114912791199888)) (lf 3293467)) (node (node (lf 14563844233) (lf 136349911810100) (lf 14563844233) (lf 14563844233)) (node (lf 16711622839) (lf 112163071639616) (lf 16711622839) (lf 16711622839)) (node (lf 15504007331) (lf 1044925284241145888) (lf 15504007331) (lf 15504007331)) (lf 3318163)) (node (node (lf 4362346513) (lf 837769590141796392) (lf 4362346513) (lf 4362346513)) (node (lf 7121298999747529801888) (lf 9150639028225121796196) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 15906726061) (lf 7674638259462424887334) (lf 15906726061) (lf 15906726061)) (lf 14631010315))) (node (node (node (lf 1269899) (lf 119858982346806) (lf 1269899) (lf 1269899)) (node (lf 129204361715875) (lf 900819985864507444) (lf 129204361715875) (lf 129204361715875)) (node (lf 129206375243971) (lf 7453232280287582666764) (lf 129206375243971) (lf 129206375243971)) (node (lf 140753998954686) (lf 8191327260602071187536) (lf 140753998954686) (lf 140753998954686))) (node (node (lf 1204243) (lf 125358956437604) (lf 1204243) (lf 1204243)) (node (lf 3288703017) (lf 119858981945398) (lf 3288703017) (lf 3288703017)) (node (lf 52232775720983) (lf 7969786155846221561878) (lf 52232775720983) (lf 52232775720983)) (lf 3522857)) (node (node (lf 87421711769747) (lf 105563585953856) (lf 87421711769747) (lf 87421711769747)) (node (lf 855787295844155546) (lf 8634103152771341254720) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 1892455) (lf 7674701306558673305632) (lf 1892455) (lf 1892455)) (lf 3539307)) (node (node (lf 12013838499) (lf 1035937872303685672) (lf 12013838499) (lf 12013838499)) (node (lf 15235375299) (lf 7674521149379438624776) (lf 15235375299) (lf 15235375299)) (node (lf 16040943791) (lf 8191246172719034187814) (lf 16040943791) (lf 16040943791)) (lf 100064618266664))))) (node (node (node (node (node (lf 155659) (lf 105557411561483) (lf 155659) (lf 155659)) (node (lf 12013887651) (lf 136353133035560) (lf 12013887651) (lf 12013887651)) (node (lf 1876163) (lf 7674539163777948139528) (lf 1876163) (lf 1876163)) (node (lf 24696963152) (lf 8781587019075087368230) (lf 24696963152) (lf 24696963152))) (node (node (lf 1206973497100812292) (lf 1116992772206690358) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 8633913991695816810634) (lf 1116992771199516724) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 8043708269824413548682) (lf 828759097855049740) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 17249018049) (lf 1044957173836922968) (lf 17249018049) (lf 17249018049))) (node (node (lf 1812127763) (lf 136354072559627) (lf 1812127763) (lf 1812127763)) (node (lf 106114751783085) (lf 1026940574022533174) (lf 106114751783085) (lf 106114751783085)) (node (lf 1777753) (lf 936849887629803542) (lf 1777753) (lf 1777753)) (lf 3391789)) (node (node (lf 120409073885339) (lf 112163609083976) (lf 120409073885339) (lf 120409073885339)) (node (lf 12685107357) (lf 119860459274312) (lf 12685107357) (lf 12685107357)) (node (lf 131407277777123) (lf 7969885240535582031904) (lf 131407277777123) (lf 131407277777123)) (lf 3441009))) (node (node (node (lf 1597579) (lf 837764097751072812) (lf 1597579) (lf 1597579)) (node (lf 125905692565637) (lf 1035922479140732972) (lf 125905692565637) (lf 125905692565637)) (node (lf 56630687899719) (lf 6494001586253917896712) (lf 56630687899719) (lf 56630687899719)) (node (lf 2023543) (lf 1071957878195994672) (lf 2023543) (lf 2023543))) (node (node (lf 647185) (lf 900825483422728203) (lf 647185) (lf 647185)) (node (lf 95119232770189) (lf 1035937872303685684) (lf 95119232770189) (lf 95119232770189)) (node (lf 5436465227) (lf 8191291194421656813580) (lf 5436465227) (lf 5436465227)) (lf 3326217)) (node (node (lf 10537312389) (lf 100066027552808) (lf 10537312389) (lf 10537312389)) (node (lf 12550824099) (lf 8412616119798322495546) (lf 12550824099) (lf 12550824099)) (node (lf 122060489179290) (lf 6493992588950267789338) (lf 122060489179290) (lf 122060489179290)) (lf 3244351)) (node (node (lf 846764701413228684) (lf 126458468204646) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 12953575607) (lf 9150639012831959007304) (lf 12953575607) (lf 12953575607)) (node (lf 136904835899593) (lf 7010528450110397169700) (lf 136904835899593) (lf 136904835899593)) (lf 3219847))) (node (node (node (lf 1155205) (lf 102258474123275) (lf 1155205) (lf 1155205)) (node (lf 100617059360931) (lf 864785692227010604) (lf 100617059360931) (lf 100617059360931)) (node (lf 44535120453641) (lf 999900281473581064) (lf 44535120453641) (lf 44535120453641)) (node (lf 206716307161176) (lf 1044953872617635888) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1695879) (lf 1026930672914726919) (lf 1695879) (lf 1695879)) (node (lf 1433647) (lf 136354072559668) (lf 1433647) (lf 1433647)) (node (lf 16040714443) (lf 7674737328758622568468) (lf 16040714443) (lf 16040714443)) (lf 3293461)) (node (node (lf 14563860629) (lf 1053936881274535980) (lf 14563860629) (lf 14563860629)) (node (lf 135802102669479) (lf 8634103149472806371386) (lf 135802102669479) (lf 135802102669479)) (node (lf 1585318751787155488) (lf 7453340374375221149722) (lf 1585318751787155488) (lf 1585318751787155488)) (lf 3424585)) (node (node (lf 10805829783) (lf 1053936877918584872) (lf 10805829783) (lf 10805829783)) (node (lf 106115691421857) (lf 128657491050582) (lf 106115691421857) (lf 106115691421857)) (node (lf 130307900137643) (lf 7969885242734605287460) (lf 130307900137643) (lf 130307900137643)) (lf 100066028249142))) (node (node (node (lf 79791760605864921497911300) (lf 136348502523956) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 58827831894059) (lf 1026915279752052780) (lf 58827831894059) (lf 58827831894059)) (node (lf 15638012041) (lf 7674521151578461880332) (lf 15638012041) (lf 15638012041)) (node (lf 17249001695) (lf 7969930293024530235454) (lf 17249001695) (lf 17249001695))) (node (node (lf 9731940489) (lf 128656551526411) (lf 9731940489) (lf 9731940489)) (node (lf 12819226795) (lf 900819986804178998) (lf 12819226795) (lf 12819226795)) (node (lf 5839151123) (lf 7674584207470803320854) (lf 5839151123) (lf 5839151123)) (lf 3178789)) (node (node (lf 14564139145) (lf 1026920781068402742) (lf 14564139145) (lf 14564139145)) (node (lf 1414164371814629418) (lf 1117004870659801152) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 23891583074) (lf 6494019613846566944800) (lf 23891583074) (lf 23891583074)) (lf 3391845)) (node (node (lf 10805813393) (lf 1026922976333217832) (lf 10805813393) (lf 10805813393)) (node (lf 9445602263833815416992) (lf 7674476113383164837896) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1957999) (lf 855785095410728998) (lf 1957999) (lf 1957999)) (lf 126454307283046)))) (node (node (node (node (lf 548899) (lf 5771689995) (lf 548899) (lf 548899)) (node (lf 29139809902627) (lf 125358956118056) (lf 29139809902627) (lf 29139809902627)) (node (lf 1646725) (lf 828750301493461000) (lf 1646725) (lf 1646725)) (node (lf 24696717360) (lf 1044931881982099498) (lf 24696717360) (lf 24696717360))) (node (node (lf 86321394720901) (lf 112162669387834) (lf 86321394720901) (lf 86321394720901)) (node (lf 26941055131685) (lf 1116994970222805044) (lf 26941055131685) (lf 26941055131685)) (node (lf 8634058124478159274122) (lf 909828289194442764) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 3260675)) (node (node (lf 14161191059) (lf 1053967666190827620) (lf 14161191059) (lf 14161191059)) (node (lf 97318457409680) (lf 8634103147273783115830) (lf 97318457409680) (lf 97318457409680)) (node (lf 8120901705) (lf 7674701301061115166742) (lf 8120901705) (lf 8120901705)) (lf 3244337)) (node (node (lf 8043618172539944263818) (lf 1053952274437324872) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 864795044787617948) (lf 1117004871196672072) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 131407277777063) (lf 1044949473497317408) (lf 131407277777063) (lf 131407277777063)) (lf 3359091))) (node (node (node (lf 7158066364012550996100) (lf 900814492802809900) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 125355399856260) (lf 918834391084875820) (lf 125355399856260) (lf 125355399856260)) (node (lf 98531217785703672605851654) (lf 7969741112153366380552) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7986798679) (lf 7674737344151785357360) (lf 7986798679) (lf 7986798679))) (node (node (lf 647215) (lf 105558888153099) (lf 647215) (lf 647215)) (node (lf 103915728511141) (lf 14631403572) (lf 103915728511141) (lf 103915728511141)) (node (lf 5302214727) (lf 7674521155976508391444) (lf 5302214727) (lf 5302214727)) (lf 3260685)) (node (node (lf 47832447049751) (lf 10469687336) (lf 47832447049751) (lf 47832447049751)) (node (lf 169328347856916) (lf 112162668986426) (lf 169328347856916) (lf 169328347856916)) (node (lf 6376054815) (lf 7453232287984164061210) (lf 6376054815) (lf 6376054815)) (lf 3408193)) (node (node (lf 2214846491) (lf 1053967667600113764) (lf 2214846491) (lf 2214846491)) (node (lf 12819325103) (lf 136353133035606) (lf 12819325103) (lf 12819325103)) (node (lf 1117020816129425608) (lf 7305703376888051138596) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 102263641554955))) (node (node (node (lf 1105927) (lf 105562444922932) (lf 1105927) (lf 1105927)) (node (lf 1035923583015338118) (lf 9150449846254446313516) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1477229061658451976) (lf 7969885227341442498568) (lf 1477229061658451976) (lf 1477229061658451976)) (node (lf 141303956185305) (lf 936857586492899398) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 7600842271574581133446) (lf 1035937874518523976) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 7449485359) (lf 1117019159478976564) (lf 7449485359) (lf 7449485359)) (node (lf 8781650092566125297862) (lf 1044949472692011028) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 3277079)) (node (node (lf 12416376969) (lf 109961632350260) (lf 12416376969) (lf 12416376969)) (node (lf 9076653869361651925158) (lf 918844288031850560) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 7181492323) (lf 1044953871141240858) (lf 7181492323) (lf 7181492323)) (lf 3195211)) (node (node (lf 12819095707) (lf 13690634280) (lf 12819095707) (lf 12819095707)) (node (lf 141300197744817) (lf 1035953273251348580) (lf 141300197744817) (lf 141300197744817)) (node (lf 1071986469458690250) (lf 1044949473765752868) (lf 1071986469458690250) (lf 1071986469458690250)) (lf 109961632866376))) (node (node (node (lf 900799099506311300) (lf 837769595577647158) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 90068884532267570048622602) (lf 1035947772606201900) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 8560262142083443769480) (lf 7305631306099873546252) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 17248805055) (lf 7969930297422576746566) (lf 17248805055) (lf 17248805055))) (node (node (lf 10805715081) (lf 125353386082390) (lf 10805715081) (lf 10805715081)) (node (lf 16040583343) (lf 8633977046484216512566) (lf 16040583343) (lf 16040583343)) (node (lf 14698569923) (lf 7305658333195195957270) (lf 14698569923) (lf 14698569923)) (lf 3162407)) (node (node (lf 972878684649324680) (lf 112162669559866) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 105016045559979) (lf 1053947873035206720) (lf 105016045559979) (lf 105016045559979)) (node (lf 15638241507) (lf 7674638256163890004000) (lf 15638241507) (lf 15638241507)) (lf 3359079)) (node (node (lf 864779649745649808) (lf 119859652853800) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 1663171) (lf 7674512142180183867400) (lf 1663171) (lf 1663171)) (node (lf 7449927759) (lf 972878685722574886) (lf 7449927759) (lf 7449927759)) (lf 128653330571370)))) (node (node (node (node (lf 1204357) (lf 126452897726504) (lf 1204357) (lf 1204357)) (node (lf 29139809902597) (lf 1117018059967332392) (lf 29139809902597) (lf 29139809902597)) (node (lf 15369609349) (lf 8191075019440519381000) (lf 15369609349) (lf 15369609349)) (node (lf 1666396739890462770) (lf 7969903260431649685546) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 95118293049477) (lf 1026922976333217803) (lf 95118293049477) (lf 95118293049477)) (node (lf 1351106279510458404) (lf 119859652853812) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 15906480331) (lf 7674701295563557027852) (lf 15906480331) (lf 15906480331)) (lf 3482023)) (node (node (lf 12013756563) (lf 1117018061242564708) (lf 12013756563) (lf 12013756563)) (node (lf 1466419) (lf 7379562422871689527354) (lf 1466419) (lf 1466419)) (node (lf 2040025) (lf 7674755344256643710998) (lf 2040025) (lf 2040025)) (lf 3473717)) (node (node (lf 103914654638235) (lf 125358017052772) (lf 103914654638235) (lf 103914654638235)) (node (lf 35738356244511) (lf 1053952271081717832) (lf 35738356244511) (lf 35738356244511)) (node (lf 131407143297191) (lf 6272640672762163413028) (lf 131407143297191) (lf 131407143297191)) (lf 3375481))) (node (node (node (lf 1409392645) (lf 94563771711499) (lf 1409392645) (lf 1409392645)) (node (lf 30239321546787) (lf 7379535393577343860780) (lf 30239321546787) (lf 30239321546787)) (node (lf 127007486189767) (lf 7674638242969750470664) (lf 127007486189767) (lf 127007486189767)) (node (lf 16712130791) (lf 8781541988576371720240) (lf 16712130791) (lf 16712130791))) (node (node (lf 1302673) (lf 1035933476472012864) (lf 1302673) (lf 1302673)) (node (lf 103915460010125) (lf 14630436916) (lf 103915460010125) (lf 103915460010125)) (node (lf 7449731143) (lf 1044925283435839508) (lf 7449731143) (lf 7449731143)) (lf 3244303)) (node (node (lf 10256777044239291965446) (lf 136349911810088) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 11437512784544503578662) (lf 1053954475473846330) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 778329) (lf 7305676349792728727578) (lf 778329) (lf 778329)) (lf 3522881)) (node (node (lf 2080595991) (lf 94561490010152) (lf 2080595991) (lf 2080595991)) (node (lf 7084410014100092207262) (lf 136354073247864) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 61030076604459) (lf 1044931881579446308) (lf 61030076604459) (lf 61030076604459)) (lf 10470121512))) (node (node (node (lf 581639) (lf 5771788299) (lf 581639) (lf 581639)) (node (lf 26940786663461) (lf 8412616112101741101100) (lf 26940786663461) (lf 26940786663461)) (node (lf 13490512009) (lf 7969930263337716285448) (lf 13490512009) (lf 13490512009)) (node (lf 1153058410315186360) (lf 127557308973136) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 3288473613) (lf 14631403655) (lf 3288473613) (lf 3288473613)) (node (lf 4228243495) (lf 8412553067204515938358) (lf 4228243495) (lf 4228243495)) (node (lf 114912791199944) (lf 6125039690877872898070) (lf 114912791199944) (lf 114912791199944)) (lf 3195163)) (node (node (lf 12416458901) (lf 125354795368500) (lf 12416458901) (lf 12416458901)) (node (lf 9076653868811560468630) (lf 8486403099391829803072) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15369789603) (lf 7674584212968361459744) (lf 15369789603) (lf 15369789603)) (lf 3178841)) (node (node (lf 14966841503) (lf 126450682724392) (lf 14966841503) (lf 14966841503)) (node (lf 106115288670369) (lf 1117019166055792742) (lf 106115288670369) (lf 106115288670369)) (node (lf 1071985919098699946) (lf 7674611237864660615206) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 13691486219))) (node (node (node (lf 352267) (lf 112162400952374) (lf 352267) (lf 352267)) (node (lf 102815948431523) (lf 9150611975841031946284) (lf 102815948431523) (lf 102815948431523)) (node (lf 120410416455883) (lf 1044925282898968588) (lf 120410416455883) (lf 120410416455883)) (node (lf 16040845503) (lf 1044953874094030918) (lf 16040845503) (lf 16040845503))) (node (node (lf 14027071633) (lf 136348502523990) (lf 14027071633) (lf 14027071633)) (node (lf 3288719401) (lf 1035940076695896118) (lf 3288719401) (lf 3288719401)) (node (lf 1777813) (lf 7305703369191469744150) (lf 1777813) (lf 1777813)) (lf 3408169)) (node (node (lf 10404224882845061103626) (lf 1116994972639232058) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 102816351084699) (lf 1053962172457893952) (lf 102816351084699) (lf 102816351084699)) (node (lf 15638241445) (lf 891813892027105312) (lf 15638241445) (lf 15638241445)) (lf 3539303)) (node (node (lf 2886000675) (lf 112163608395816) (lf 2886000675) (lf 2886000675)) (node (lf 14161600707) (lf 6124994647185017716744) (lf 14161600707) (lf 14161600707)) (node (lf 16040943847) (lf 7674701309857208188966) (lf 16040943847) (lf 16040943847)) (lf 94567060045864)))) (node (node (node (node (lf 1335431) (lf 136347495235595) (lf 1335431) (lf 1335431)) (node (lf 55528894341157) (lf 112161729183788) (lf 55528894341157) (lf 55528894341157)) (node (lf 47833655337027) (lf 7305649318299359805448) (lf 47833655337027) (lf 47833655337027)) (node (lf 1859795) (lf 936849889374634032) (lf 1859795) (lf 1859795))) (node (node (lf 7526974222789667537028) (lf 1053944574500093963) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 103915728511147) (lf 112163608395828) (lf 103915728511147) (lf 103915728511147)) (node (lf 130306155323533) (lf 8191246158425383026700) (lf 130306155323533) (lf 130306155323533)) (lf 3211529)) (node (node (lf 1243022085866012676) (lf 1117019160754192486) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 3959873587) (lf 9150449853951027707962) (lf 3959873587) (lf 3959873587)) (node (lf 122610245001371) (lf 1044957169407737878) (lf 122610245001371) (lf 122610245001371)) (lf 3359035)) (node (node (lf 88521223348365) (lf 14631010390) (lf 88521223348365) (lf 88521223348365)) (node (lf 11732412989545260630046) (lf 1053962172994764872) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 9076870067985174806694) (lf 7674593222366639472676) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3473785))) (node (node (node (lf 11074084997) (lf 1053936877918584843) (lf 11074084997) (lf 11074084997)) (node (lf 88858040197222780681601030) (lf 8633913990591875072044) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1035941177416278150) (lf 8781442887394336833544) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 16577781943) (lf 8191291214212866113584) (lf 16577781943) (lf 16577781943))) (node (node (lf 1433739) (lf 112163608911944) (lf 1433739) (lf 1433739)) (node (lf 8707655931444491223180) (lf 136347495612468) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14966989007) (lf 1044931880505704468) (lf 14966989007) (lf 14966989007)) (lf 3178773)) (node (node (lf 819742003734659206) (lf 112161730035756) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 101717107957927) (lf 1116994970223034426) (lf 101717107957927) (lf 101717107957927)) (node (lf 729169) (lf 8781415875692177211418) (lf 729169) (lf 729169)) (lf 3227975)) (node (node (lf 6375596055) (lf 94563771711528) (lf 6375596055) (lf 6375596055)) (node (lf 175926223028256) (lf 1117019165116268646) (lf 175926223028256) (lf 175926223028256)) (node (lf 1630361895557480490) (lf 127555698196516) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 10470088756))) (node (node (node (lf 1630343) (lf 125353386082356) (lf 1630343) (lf 1630343)) (node (lf 1333091880732508196) (lf 119860459044908) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 15638077641) (lf 1044953869933281288) (lf 15638077641) (lf 15638077641)) (node (lf 2105533) (lf 130857454469230) (lf 2105533) (lf 2105533))) (node (node (lf 5435957257) (lf 125358016880740) (lf 5435957257) (lf 5435957257)) (node (lf 11879702695) (lf 981890284097372214) (lf 11879702695) (lf 11879702695)) (node (lf 114912791167120) (lf 6272631657866327261206) (lf 114912791167120) (lf 114912791167120)) (lf 3490079)) (node (node (lf 14564139157) (lf 900819991501799478) (lf 14564139157) (lf 14564139157)) (node (lf 16711688377) (lf 119860459208768) (lf 16711688377) (lf 16711688377)) (node (lf 15772442819) (lf 828753601639006240) (lf 15772442819) (lf 15772442819)) (lf 3490145)) (node (node (lf 1297071879269629968) (lf 119858981683240) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 9445602264933595545776) (lf 9150639029324633423974) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 15906676941) (lf 7969786164642314584102) (lf 15906676941) (lf 15906676941)) (lf 14631010443))) (node (node (node (lf 1400971) (lf 119858982379574) (lf 1400971) (lf 1400971)) (node (lf 129205167055019) (lf 112162400288820) (lf 129205167055019) (lf 129205167055019)) (node (lf 129207314784459) (lf 7674593209172499939340) (lf 129207314784459) (lf 129207314784459)) (node (lf 140753462083774) (lf 1044953874765119568) (lf 140753462083774) (lf 140753462083774))) (node (node (lf 1543675923) (lf 126458467762187) (lf 1543675923) (lf 1543675923)) (node (lf 4362477613) (lf 1026920777310191670) (lf 4362477613) (lf 4362477613)) (node (lf 48934106488855) (lf 1044931880639922198) (lf 48934106488855) (lf 48934106488855)) (lf 3162411)) (node (node (lf 102815008792731) (lf 119859653607488) (lf 102815008792731) (lf 102815008792731)) (node (lf 846779546229620890) (lf 9150611986836148224064) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 61029808365639) (lf 7969849211738563002400) (lf 61029808365639) (lf 61029808365639)) (lf 3285391)) (node (node (lf 15235063971) (lf 1117002666804314152) (lf 15235063971) (lf 15235063971)) (node (lf 1646787) (lf 7969669054559328321544) (lf 1646787) (lf 1646787)) (node (lf 16040911055) (lf 1044943976341749798) (lf 16040911055) (lf 16040911055)) (lf 102263641554984))))))
set_option maxRecDepth 524288 in
private def p27811 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1c6639c87188e1b1ce438646fd8e721bf20e1c76103851d7e3b0875e8eab1d843aa474b8ec21d2a3b5c78b0ee91d263c587488ebb1e2c3b5468f8f561a3a3adc7ab0edd1cae395875a8eb31d743c046ed8eba1bb2374c77f0eb11b963bf86e48d171e9c34546df8f4e1ba230bc7930c2d1a3e3c7861683871b7c0e140118d1e0042346c68d00211a2e34580108d131a240084f2f81b601447974177835e05da784c6371e113b9603f8ee489c301fc2704ee380fe3b8a76fc07f1dbd3e360268eb49f1703dc75c44878102121a050c07b0141093602e824c89130204244448d8102123212ac05d04a9094602e8250849f0174127425380ba094a145c07f05150a0e03f8282850b01fc142428780fe0a1a751c07f1d450a2603f82889d4f01fc753443b80be10ea09fc05b027d027e03d809e813b01ec04e406f80b201ba74dc07d1d35063603e818c831701f40c5419180fa064221ec05f087910fe02f843e9d930fd47644eb7807e3ada75ec0f31d793a4e02e8e928d831a7c3d386c102413e262ef86629e5f3cbc0314f87851a08a20bbc075020205da7c2c55f005d3e0e24e84da9f030a6c7bfc7170e171e2c3854f2581ba3c927bec3891d39110602f84408e4f1b3439343e5870a0df21eec3e50cbe0f7236ac7a50da93dee03980d7052a00e40424f7981fe04c27bbc2c31eeb03ac1894f7384323a827b8c13b02353a9603f8ea49edf016401f806e8d7313242cf40b18d7202c27b6c0f9097e033a362c77f0d893dae1dd81de9ebf1cec34e469380a201e43498f5e9ed31e3439c873707811d3e3d3874e9ecf01fc16e80ce891702042454f1f81623c7c099448f8102123a7b2c0bb019a0c3a352c3350d49022601880889ec702ec1894f5f894e01441f58f5e9ec301447afc447085d1af635e80849ebb01440994f23816e032418746b38d6602c2788cf1104811e463d487910c2d3c5e0288259006a018a387c6a10e1d1bd606d825b05961a9602886a50eba1bd411f800b00063c5a352c0510d4a1b4479147298efe1ca278cc01101623c6434547058eba1c127adc1fb05811d1639587448d7b1af40584f59808a0a9c7abc1fb04511ad635a80b09eab3cfc1e04f5381d60c2a797cf2f03bd3d4602880d3010a01947a7c6a10d5909ae1b2826a9e9b03247a14f4b80ee09aa7a4c25f0df61e7a7a3c2fb07811c863d487208d931b243d286bf02413d1602880db0362077c09886cd0dc53d0e05b83129e8303d4189443980be12f41f684388d631c143ae86b09e7f1e6c3984f3d8e2e1bee3c586fa8e5b16842bd471f8e3e1eac3968f3b86020ef277dcefb0e3d1e6e3ce879a8d771aec0584f3986360cba34dc69b0e3d3cde18d832c9e6b0c6c1b4871f0f561e5c3224f338982033a798c1671e613cb618d8f2c9e63056c27c470184da02c478c87008dff1e9437f46f38f2a1bca797c6e30d431e543504f2580aa096c7924f2d865a3bcc1b44f2b8f561c7a794c32d1e4f3c0c3224f258066018a355c7a70d551bc603b805503ee3c9413686f10f4e1c0235ec6b30f4a1aa2349c74501621a4c35e46b78d6e02c239fc7950e7d3c960fb82409e47018c00081309d7b00fc75e4f219e3e02c210dc21b01611b363ca86cc9e3f1b343ca86b684371ae43678130842f1e9436442138426086c10b8a249e3b014c01a80db1e2b018c787c0b11e1e1a7236dc77f0db51bbe78a86ee9e371e9437746d78f4e1b5a39dc7a50e753c663d386b4831f01f40c74f178262018c3648f158f4a1a72789c7a70d8108ce03f82329d8f020476346918d221bd23bcc7a90ef13c4637a80b10d221aea119c2e7050d08ae115801904653c3e3d286b28f13017417581f904991a5e34b87889e1b017c1f6843c9e17006c01682289d630104758471d81e20c3a0c9c07d03251a6634c871c9de73bcc38f4205840608143124f098a26169432a4f078a92167a782c11d02d53bb6776871e9e071e64389c7a90e251a563cd86950e620ef2780c2f107793bfe27484f89dfb3b2c017469b8d361cb277dc69b0e5a0efa77cc3bf06723bde396871b8f561c6a77ac1e70252069238ac715077e1a543984ef38f561c42778c31904760cda777c6350cf53bb63d587968ea71eac3a94eeb86f60df419382849dcf3b9c3124ee98f3a1c52773c0290056158a772c20905d20a12771c2e705051386172828489af135c05d84e09dc31a0c32b41fd83fa07ec1bf4edf83f60a941414edd87460dea759c3f51d653b6e1c2837e9db302dc76bc0bb0a693b560ea85349da71a14768c3890cc5314e2228c529d9f017c21c46cf8efe1b3a2c4c5890b221892766c0c1018e00ba765c1fd03fe1892764c05f098610e2763c4c5091d3b1626680ce9d8712fc760c1cb0a693afe05a80c303dd3af602c846d00dd3aee31a86589d7312fc26f4eb780b203c40374eb580b2119c037431187aa03d41884eb38102130c2434eaf81020fbc7574eb180b203cc230806e9d5f124425d84869d5b178c755c38d0cc53aa61c586629d4f170c752c2e9050d3a8e10082829d4319142b48e9f8f321d9e3d487669d3b178c3314e9b82320632323c62d0c8d3a6627584ed005d3a5e17f860e9d2b0c7c1c983669d27080417282549d23142c2878b509d1f142c2878ae696e32dc42848b5a9d1b0bfc14b4e8b8476097a744c4270899) (q (ReplayFast.packedGroup 6 0x9943f7509d8fb2176c342866299bf1e64639c7131e6d31a61e183d30f870a3400a8025045202fc126807b00fe1f1c3db87c3042231a466f836518e60a446d6509b8a9a15a284cc28d2109369e3cd86449b2f07a409481a299bf369c66f83351b2d1fd684b87f49a4f020403e8fda9a4b01ec03e81a698d301ec03f807d18d234941488d26a12f0e2c03d807d03d2069a84ac38b00f601fc03e82bb07ae069a849c5e11da5424605e8023027d423e342867c8b0f161c312508d858202fc0598312a1170054012822ea11318b419c86430d331a643d1508789be128a842c0bf01660c3a841c2e50402093a83cc2df20f1420602380a0a0ff081c1048624a0fb197c193907b8c4a08241bf507983f2093a83bc05503e61a2283ac07909621aca839c53b0a8a3162838c0dd01be36c2837c1cf06ea062a836c1c9019d41ae07a90698396033a833c2dd061d41960fd8282a0c70724827506183920b841e683b6a0bf324c01b8cc4a0bb15b482dce9f0c89416682580cf00fa0dfa82bcfff0b75415630490538d2e1e7a7f5cfeb085941462eb85db090d1cae39586a68d630a4404286b11e95413e17083b6a09b034c0188086a09701fc17380cea093045c0c950478d161a7a78fc0531e3d41160268577045d410e026802ea083156c81fc63f0c4940f616481f5051e09b281dc1cd2073044409f50278986409a790c1b11e4204da81bc1cf06ea0b9c1db503586ea3b8a18ac2b501d60282186c31501720c32819cee90e6140c61d0832106f140be04d81aaa05b152c2b4502b8216062a814c0ed09b9409e1fa843aa04b178433150238d2e183a810c0ed0141407e30a8566a03701cc03b889a923b026c48cc187035124363918ee91e7123fe13d8eda91eb154c2e748e388fe148a468c1870a491fa63cc86428efb1fa4391874d0f361df4341891d11c6104c204890d11a2143c32186110acd1fa63f4901b12191fa63be88f50f321de43b387e911fe19ac80089190efa1974471847f0b9e40762a48566a037104c47145558aae155401748f58efa1a0c48e88f5203318ac28586428fd31fa447f500789d2148a3f4c07500ee1fa42748525030e401a80bc187202b13a429250138c36148a2dec07900ee16f2808cf3f077d403e09484f891370bfc14c48658bc620f61c28662903309ec2e8477d8efa01d403980770fd2198c1c6838710ca20f444d831b06d62064392500d82be069240cc70b0536084440c500b8706198a804c27b06f1401e44d8865200b0c6c1b5500383f60a12800c07900ee3fea3bec07900e601dc47185e30bb6177c41e8919121a15342df877d0e1a0a6c10a88189fff1e6c3bd4ffd8cea0dea7fdc54d0b7d002635b8009048112ce03c84b30d653fe603d80e9019d3fde00b82289feb0fb42298ece9fe7011c04f4ff1809208ba7f7c03700a603540428775042e1aa27f6c5590b9d3fae7af80649f9f00ec7e74ca5994a160464c4fe9839a04440c54fe78a3a3a6a7f2c0f11d6b010475a4fe3877606cc7974fe1837a0cd40984fb38bb23eca7efc18b031e04642914fdd81f20c3a7c2c5611f093f6e27485289fb3158c31243f9856a0f521fbc3f907ee18927ebc2e107923f321e7c3cf07ab0f6c1ea8662879f0c4c18a80cd013613721e2c3c5079e198a24fc2b5093d3f561c682c29fa707cc78b86ef047d3f467bf82969f9f084408f4fcd81f20c4a7dec0f51f793f2e1e986629f933d3c0434fc78bb617527e2cef707793f0e2fd86789f830b8c1854fbf85aa1ada7dec3cd06253eee0eb83b69edb0b840eb8f6c9d8b075c7624109821204fa7dcc34b069218927dbc4c908813b161778ec49f6b132421f4fb38aa617527d8c3ed1f5f13247674fad8daa05e25b8c03101a62dc27d5c31b06cd3ea601880629f4f12f47674fa5865a3e8e389872f07793e86765822e802304cc36780109f3f12f426c4f9d81d2137a15cc2b9056e198a7cdc3ed1d9d3e66016841a9e5b3cb408f41398a0204e27cbc7a90d6d3e560eb85349e6b3cd41db4f9387da11027c8c01f04513e3e14680a09ef33b2c1184f61899610fa7aecf251ea300cc3604d838952360a79ac2ef0cf1127e24f80a0857f177415e42bb857e198415d4f1d8bb6198a3aac1df0f521b8a30bc7550c2d1e76042879d0d593c46076849d01413aee360806298a717741604b71810a1ac413647ab8d5a1ea6361812087e70fcc1f886248f4f011415c84a101411e963418eba8f3b1a8403143558ca616c21a6c34d0c3a0d523cac0730d791e4e02a8f108f1f18b479a4693895e1a4a3c5c1b11e3909ae03b826a8f0301cc7a8477f9d222dc23bac1b11ef11dce0d88f5c8deb06c437a476f89523d82044c07301111bc616886f08ed3112c629406780a2019a031c05100c501a6028806880cb0144032423f80aa08fa046c073011909b603b826c82f301d40bc417b80ea05ea217c057085d02160398084885b015c216443380ae10ca218c0570861090e02a8242848b0154122424180aa090209cc053027104ce0298132826b014c09a413780a604da098c053026111ce03c8472810f01cc043408b80e6022a23ac07908e909be03b826e8ec31e743b947478f3a1d1a37cc79d0df11d363ce87688e0f1ea4383468d8f2a1a32361c7950d851ace3d286b28d131e9434447398f4a1d3239bc7390e6d) (ReplayFast.packedGroup 6 0x201631c835d0d061962374c35b09a2017c02c8013003e1ba466b846f0b4e16941178805121622dc10c80b5018a0c4c02f805b1b5e338427f90fc9cfb0c647d24cd78dd20d6c06280b500be0164009801f19ae08bc73e84450896307c12b8313186939f666b88a510a221d446485450632086419687130e5e337618083c099af017c02c88ad0ed221d411d88cf0c6e43a2456c4d51cf91ba61ad84d10c82031405a805f00ba016c02c8013003e335c23785a7045e0c4c6fe86e917ee309c27f88ac8dd337f425487f700ba016c06f90bd19ba13fc28886e9000942f602e805b04ba00d4675806509fe1a8c37485109bfb017c02e8059185633ce6ce825d1bb5335e1ad87f7018e030c02f805d0a8a335c6f48dfd217a358266bc0c70186017402d88c109fe33b46798cd7217b14d40ab8efe8fef017c02e8059088a112c615435b8a2e44041ad863518a21a0c32a835d0fee42f46008013003e18d4341865521c608bc88280c7018a02d418984df21d54416009801f045e031c06280b5062643ac20484dca20708646cc50eb80ba01646168d9f04ba3772871c0c5016a017c02e80591876169c6168df9062611246ee8301114942f631a86830caa1ff43fc83191c6620242d385a5102642e640b854b018e030c29a8eff023a0cbc7ebc86f0acd38ce284880c980338cc7eb85a118013f5e28490fc9c6739f4600c013003e08bc06280b500be016c1898e3304b2096c6d78ce11b6213fc60090fc9cfb16842d390ea9c6702d4062831300b2004c00f822f1c66306c6108c01116f39f411d8301116d39f618088709c67016412b8c371802201410c890b910208ec4854805908608ec43147f7a2020d741ad86350a2e1a0c32a8c51018a02d402c8013003e20142d385a5062608bc73e87f71c6630e612b825918711fde06380b50ffa1fe440b8813063239c426e87f71d0340b4731c86f06591fde3fe8813018a030c02f805b217a1fdc2f18e811a260cd4731883d076d3a062a585810c0e42e43c24e7d80ba117c7004e3380b2308c6e5825b1c6539c602f805b1a3239bc19a85811cce19dc74048058c6a1a0c32a80c7018a030c05a805f00ba016c02c802100260c4c26f8c571a3238047378e3d04b620143fe833505fe399c3fb8677076e3a041c2858121c63a7420d4e65862638f2719c0c50026007c7e68c3b045e36ca6f0c3131bbd36d61898c389a3f0e441ab4c3b818e02d42d384de9803031c05a85a509bd0d6e28b8c3b1cfa0d6c31a868308be19521adc51706b643fc6004c3b8a2e0d6c600805b1876346c87f805b08be347a628c35f220130ee880835f00ba017c1ad84ff1bfa39c428b8c0122020314061835d18761ff419a8e65076e18d4341867921ee38cc40280c7018a02d428488091e12137430182ff0bb620f43fb4c3b80ba017c6fe80c504b63f347194c0180be016c02c8c5d180213fc628435ba202017431a86830cfa0d6c7018fd71bc220341af88ad860222b21adc80d22020d6c1af80c5016a096c12c83130c6a145c34186550026007c71f8db521c2169c117435b8c6a145c34186550cfa440402c8c5921c23f5c2d28c3b101a23cc180823b115a0d6c43c51018a2e1e9287fc05b00be031c05a84df1cfa346c738844909fe230287ec8f310f208ec40650fb877243da87cc257187940be1c6902e873341dc1cc86b2a1ef031405a8312a1eb0e8c1c183e2a1e714d433e50f180ba016c1d6832106ad43be02e805918b6381412c8dcea1db096c12c8daaa1d721d411d88ce87330e6419b50e980be0174873c5510b394396009801f045d438e2d08816a1c3031c05a84dea1bf017402d83a7069900163518741088e10b400280648f270b2c3c94ef9836e06e477c50dd8c3e188c10550db870a0dea86cc50b1341435e0f982d9048110ee265843aa1ab15642eb50d38bf215642cc50d18932433e1f784868e0b18f433d46dd8a3a064a358c205049905ee1b282910dba05ec000800b0d611b7636e86db0e0a1abc1358003010943361c386628d630b2435850cb80a606fc35d50c987fa1892863c0b501660fbc862c04b005d045608a813ea187039c03750c1834e06ac08581928b93131c2e483fd091142fe0ba8368a0630e0c81850bda17a204c108885ea17b087c10a87f8a1771e6485cc7670acd42de31d8678a16b15342b3508f8c7a0e9c84750b38c261912858c1c9209542be774874d203f407c19750ad8bd2153c2dc4411871a178c04d82c088031004208802ea1570bc430450a99baa37ac2db8df4a14f1d343c350a58d0e195a851ce1119260a4471250a1852a320284fc2150ad9425e3439096a13b020403e8526a12f145c32c4d978d0a3e223fac07b00fa365c69387de8f7b1e643898f388f6f1edc3fa90970f79425619790918e321e8c3214f298c12179c33d47f5804a3ca484890951fe21fd2848d0910bc61f6284cc7990c8942461c4807b002a01fc012822f05853ca679483d920470e248124f298712359e03d807f05820aec2f0908a98d315a4437c75d0e2d212618c832e8feb0e243e3c07b00fa06a23dbc35f0fea1edc3e3886e900701ec03e87ef825206a23e3c8030c5a212410887c386323ca23dbd0910f6e425c1e583d70f851ede848835f0fea425c63487ef213201fc3e387b70c5a0bf43228d670f3e150c81147efa13a))) (q (q (ReplayFast.packedGroup 6 0x2fa41e9805f0eaa35dc6648d6d18c2446415a8d8698c3017c02d8cd901fe01746b0803318de034c66586ad010a0a346308d550d823c5a665c05f00b6336407f80330f5133261e9875517d2017c02d8cd901fe01747ae8d608eab443c3aa8be907a6017c02e805b09aa37e46888e2f19863c92660c0ff02411d56660844307a62fa4665844b199203fc87d87549993017c02d8d13199234523aac0db006606c43aa4ccba21e2fa41e9805f00ba016c7278df91a2203fc87b83b9079239847a24cc98ca63942661c0ff1ea133061e9811d197b016c02c81688de7030c05a801d00260674379809c99773d3c7924cb5a236017c6fe8caf84b236ba630c0131f210c2e06280b507b20c2a627c037188303540434bf382421b0c36c4bef806e2fae06a8db497d3110c06380b509be016402f84d518991ece14a8084884b1e7c32443d387a6110c06380b51882109427b87b317d2111c26c8cce97d3016427b8bf28f670f4c22180210026109427b841b18822fac73280c7016a01642bb816509b21ecc5f4853d17dd1ece02e805b088e32bc65d8cb50a021eca212c3d309ee313c62084431cca016c212850121c232ba212cc4f1cca310425a8beb08860f4c02e805b1982330c8708caf197606fc2128c61093212846658d87197a01e40278cc8884b110c8708653084a32f4728cf2f1b0f43dc1ecc3d91f951096069803100ba32ec0278013003e096c16584250f2a32d41468cc78aee08b2661c0c7016a442a660c059018e02d48864c4f882631042238beb00b22fcc1e986532225310602f910f188213546634c4189ee0f4a60ac2651d292fc6061801d03262fb61c3818c8e971d2c2264beba21e0f4c02f805909ee2fac660844719851ece12c880c87a739941e9910f18821ecc5f68bf102ae30525f8cbf100b211140ab8e5097e3017c02c8c4d0a72313a5f6cc4100be016c5f887f71b0e112c6888e2f09fa2fb26c3c05f1cde055c29e8d8697e3017402d8449088e380468c8bf11c7939563228f03065d332606e825b05961acc78f869d0002018a5f8c50117db096c40643d387a6443c3d9c05f0f662fb4664844b198d2fb6224844719991ece02f805917e22fb21e9c7b3221e0f4c6204e518a76304a1e9c3d321ed1ece22180c7016a1ecc26f8c4180be31047288449088e3952728ce510896393a790c0591b1a447c2228c5a8f6739943d983d921ed1ece33181570f6643da6c6c44922391ece22190e100b20f2483987b3182a11141af8f2f2241305602c8c150a7a315a3d9c4b500ba016c0278447089236347008d191cce036c28087b31e4141ce22190e100be41cc73b835f1e5d41ce295805f00b230448398c4ea243112462d511f80b2317a88ec4471cfd3f4e437856c9b3b09647e94c7ba236037402f805d1b3a31ec01a82950f39446e178825b1bf9310602f8059188231142228c428de70e140c54425859607cc14a8795010a109435686f304811e4e12b87929e4f3c9c4245119818a02d418751178bba122288ac18706420dea878c63d21e142468488f389af335e42238d76a227110c2d951118f321c4c4244e61866a39823fbc05f00ba37ec3fb8df89cef39cc2258e76a21f110c87050bd818e02d426d4bf197e211145f74e658886031c05a805909aa399485e910d89be2fba883c23b103942f61ad90bd09aa399422180c7016a016488384df1885441e0af8e65220b016406380b50886135426f8c56a1ff15442bd50f9a1f230c23a5c74b0f413cbe06280b50b6617841874e65a20e39940af91049ccb443488384d50886007c8878449222619243d0875f0a8e44447324e718a96159a352c2d70d49399606d80c7018a02d402e805b21fe137c68c8e011b9606c401a825903e6018c797869d07723c6c732805d1c02016c68c82cb0dea39c41205113a21e1124886910709aa110c1ad80c7016a017400f84df1c0244446e58259103944462bb8ff0a21f0d6c85e84d50886031c05a805f222144368839105221a443a888c4df1cdd443e1ad90bd00be057c73b510d8892441c26a8443018e02d427b84df1cfd441e26a8443018e02d4883910b89be333a884c7130661441e26a844321c2441c1ad85b2a20f017465d84130aee32d412c880aa20b135422180c7016a441426f8cc2a20b13dc26a8443018e02d4882835b2179441626f8e54a1cb15dc87250e388fe173a790c33505ae3c8285ec50f0a1223da85cc3eb08e53e961ca83669dc31e6473ac7130659396610c8f368f7b1ef43244e09866a086a6f0c21f0ad936d63d5808699af1ecc78f4c1980b23062485c6351dc10d6e28b835a915b409411746e98c6a19521adc6e906b6242c3d2863506be0d743418655115a1fe43fe831919ae169c6da4cd79026335c6dac4d51011335e31a86830caa169485c48ad80be0174009801f19ae36d42238dfb115a09641178dc69b6b031405a805d00b2004c00f8c2f115a08bc6da4cd7818a02d402e80590026007c6f0822f19ae30bc6dacc2304ae36d26f0c0c5016a017445685a7114a0c4c1808dde99af031405a805d0026007c1178cd71b4209746f04cd7818a02d412c825b062636ca485c6e906b6017c02e80590026007c62e8e091cea111c48582591cb23744743835d115a08ba374c6e9101a1424485c8090812202a374c6e9116f0d7c3d246e98dd2) (ReplayFast.packedGroup 6 0x128424c8d870cc6345c67d8079095e0b2c792869d0d6606cc0da8d0f0cde346a20fc44301b6111c019805b018e02d402e8021002613646788d1d0836194c2b285771ca2339c67d825903e63c5c34f86ab0dbe1ecc1118f8f18cd090602c800900b6443c26a8bfc84730fe40b2805b00b2002436083d30886031c05a823917ea13545fe84d90dda12445f08bfb006e12bc1f58c41047b1aa439c847284730594330805b00ba00cc223910f1a3a33c48728ce704b2336c06d8f170d3a1a7c35582391b0e33ea11ccf1b00b6017467881f30596090421087b318ce1bcc66a8075020241da11bc1f30f2500261e986c107f21d8c00487a709aa110c0b280590042004c11c841b047a107c8878c5518262f9c250823701c22f8a11bc0ff00b208dc5f1cd87186d08de0d883eb095e01e402782cb046e1d3c239441f80ba016461686ed17c908f607f805d00b200dc11e8beb181508f622180c7016a0164027841f09be304a11cc16501fe017402c804f17c601cc01b8bf118aa30b460984af07d606c406a812104721afc10b8689047a1dd25f8c443082642f220fc03700e603fc0d880d5083e31025f1d10f02ca01646098be717c630dc0098413062a361a5f1c1b100b23154257807900ba30b407f804f01c20b2c185821b0a020cd462c8c4b018e030c05a80130a6a19bc27984130a52028437990248f4f00243b183f902ca0f4c07f86c1023a110c06380b500ba016401080130f4e2f8c24384d5185a304c0d88bf1186e300416580e117ce028404f838d034a147c62c84b50a02335a5f8c013088600845f1841b018e12242ec8bf0980300dc07f8c130362048435f82170daa1fdc0bc8c590a3e301a5f1c3f9092e361c5f1441f8d5a1aac3668237026602bc20f8c6097e3361c1fc4be38932110c3d3800900b22f8c0398c7097c7126422187630f4e00241fc81650d820f4c08e80c300b200746008c13181a2f8c2548c1901ca30240df81b7182e300c28f8bf103560632604c03700b2017460582cb009e1e5414a90e51811300624c84430f4e002402c8c0118e313545f34c638a3e0632600c1b100120f4c07f86c100ba016402780d5189e1aac26a8237185a0b2c61b47a7892242f2363c36f1dbd0c2e0d880e11e3d08de36582370d6908e607f8f96846f108c0994009a21e0022056c07300f231f2004c6c1088e0f4c019876307f20594221805d1802036c05680091c0a194c66180631ca24394875400981b6110c223804f001208dc11c865319863c5c631423981b6111c01980ff0886013c8778dcf00c607cc34e869f0d8e085c24c87731cf2107c03c868a846f013c0048447016a43943d38e4105620c2a004c1b101b603fc792825b05961a7435082171e361dcc2138423001102b622380ad046e43946544237888e017411b90e51c0908de03980db0066013c009801f1986018c11b86cb0d563e1c04242378362036c01980ff0eea1dcc11c8237083e108c78c40ad81b6111c01980ff00ba013c63a8c711c0a02b46e74c7581b6111c02e8c7f18ea096478b869d042e3c6c3fb87731fc2329c2138c9721ae19dc6554c718ca6036c2218447006603fc6388ebb1ca243aa638c65301b6110c223803301fe013c0568cc31e4a318e7288db0815b01cc0564c018886111c01980ff00ba013c6b18d8f180231c403980d321ca355c056c1f3015a3c5c20f9046980330048728d56980301746b18033009e09640f986c7094212646c38d891ade01e41f590471e4902b60f9825900e6034c78b869d042e3c6c83b8133084202b412048bb90aa109c431476387a63004360803301fe318c3608c7b0886300422483d3088e03fc1fc811d00ba016c02c835b02d607642a387630e6e443c7908e01190e22ec7288e3d1e4a1a7410b8fe1077d321e02e8e0107ae38f412d881c98f70f4c60086c1088e00cc22480ff023a016c02c864902d61e840ec875f0a8e318e36487f698031b0402e8059220a111427f910f1e4230b428786c1088a0fe447b835f06ba300471943f987f2016488784d51885318601b807301fe06c462080d50d5a1aa4366868d0d6608f409846ed818e02d47c143f998c2036c06e80d30d82111c22183f91c3e321c6658d6a87f3110c06380b509be017c360844718c2034c64880db07f235e2363c0b50042004c20d80a10242159414686c70dda088a1fcc0c5016a0c4c1fc830e98c31b04223805d18c2443c6f68e571e2e43946dd44db8922136a630d10f07a61b04223805b1986341a5f4c05b02dd1fde0df850102651b06360805f0886438426a8e4e8eab3cfc32446c18eaa2fa41e9844300be318466486c11c62112c7178e3500be332c64480d300ba376c3fb869f1e2e43946d747f781a600cc35580868d833324221875507a62fa40198c6301fe31ec66587f70d823c9263dc05f00ba31ec6508dff1e4a1a7c355904c99373bfc7574c7b98c6037463080330886017c63d87f71e4a1a7c35580871936112c64e4c7b818e02d426d8c7b21ca32d263dc49101ba00cc031869d0d3e1aac8728c7b0596021c7c5805f009e327c64c81bf20e9318e06e803300be110c02e805b0026007c6778d1304b6112c68880631a2a1a7c3558ccb18c602141468295198e3392665c0c71f3933260b2875498df0bfc1e04c6187ae43da352c1bd0d4906860d086628eab)) (q (ReplayFast.packedGroup 6 0x4a4193912d0c4e2edc29bc6430f36297c17f9110891b0e1c3e381ab034a42040c180b5005d08de1c381290f8e0ee42038413091a1064206833321e20c841d6863d20b63464728913506f219742798e9909c2344c0fd8c0d0876052c0a7830d0b6206ac2be908101a208dc4a18537182e15141dd8e3e9287250c73485451b01250e29d85391af908de6578d651ab2362c4a181c1096208dc1dd853d1c7908de11b8d709acb35fc733853d1cd535861938329005d31760f381ab01ce05aa60bcd731ab6359471d8c169287374462e8d9112863912349c2d71b3908de03c82cd046e358c60586931ac138ee1668d9c9b1738ec1dd8d8a9ab335641dd8db29dd70df41bd807f0c3a3baa732ce652261450626a8e96a27f04a41c381a920a23bd489ec019014144ee16e8284a23b074488e4eeb8d0a0e8c775837d22730ba433d505b86420eb431e905b06ad44de32e867aa26b0c8468c83ad0c7a44ce1bc8c970c4944c634283a30cf944be2098c86a25b0c9c2ab8624a257142c2878b84a25307ac1f1512782523d3a892c61b09e619527c7c3a11f1d448e108832ca24316742cd911f89963b3a88ec0c903ae3baa88dc11d2129444e7658228a17b18e41908387217944461c387090e620ef41e0839103b20de40d5826301060a62887c321075a0dea886c26322170c841d68378a20b3b9458550fb84223b9285ec37909c242f287bd0a71d2d1b0601783270d813a2626a8e88a1df0fbc2464f45898e3c0e3418f028f4f0e0c3d386851e8943ae17f821f1cf9439675087990c2a39d2870c6131cc543261c88694a18721bc81650bd86ba303285dc63f212f15743125073843e08644e4505b89c20de281cc61f0c3640e2828c37f06f60b9c142504d843e2702823c50f172540e6124859e9fff18841bc456b8e9a15aa7f3ce9f0c853f8e77f83ef1fc3012c20d4c6998d20cc27e5c51509f13e7607082369f2f18fc3604f919dd23b927c7c35918191a5634a86449f0f0c841c04f71a0b642d278bc2f11e2d3d7617d8e7c9ea3086473e49b9843e08644dc4f4f83d206aa7a2c3a318cd3cfe213850d0c861e7c3b585829e5f152c3148ea09e030e447804f2590de0cc2790c21f1c3f387c3234ee1843e0c6477086429e3313846064f1783b20f02781c6350cf13bce31486449ddf087c772c31906593b7e1fd90c89dbb0e0c19083a106f53aee30d85249d470c647514eaf85e20af2751c20d065939e627881890a4939de10c902c9ccb18746504e6189761222728c3ad0c7a19f2633cc670cf9390676d8379039e0632719c36102d1387e18c8ee09c1318dc2cf4dff9e720cbc18c8ad6978f142c5e34dfd8c2a16fa6c6c1231ee1361e015848e9af30e4c6644d778d0632d26b6c00911a5229600488a49ad705d48024d5587220cda68ec1e1019d34661d68d189a371a1433c4d198c7a1a0268bc63b0aa2167a688c4c705d2344268ac63b0b3d344e10481fb0af53446145802d091d2fae3148beb2159343e07b84de9a0f3b8432447158e2a21223d3c3a30f4d33ce3cc864899cf16842a88ce699df15346044ce78c6e16623aac7550781339681983c099b7006c1174cd98f6605c23d3c6850f4d335e8028ef31e6d3356213858299a3167c2cd85a51d9d333638c832e999744443234cc9a022191a663c00910a1330e16e83128f9f00243e74cbb84020b9414547a78cfe19f431d87a6996b18d433e4cb180a63822657ccb1199a14f4668417b859a05ea655c1d5027d001606f80048d27037c34942cb8bba0b2a48ec03701091e061c3891c84d70b4c135433f80621e02101c203067d318e0e88c6299530d7c84b449f81da127a3bac0530ee9329e069808899430e0c76e4c038d0a300a47ac5d911e91b760e886dc8d8f0b9c36346e98d061ba264fc03d218532760e88fe6992f172c7724c918d063bba644c2e51d45321e1f7848898ff061c2934c7b8a4a188c1bf4c7580ea01dc8024c71899a0ba4067494384ba250a633c61d06f1318610f829a98bf317c41d85d9107d317e2f085dd122131562d086550b3231062648ff4983307e41264c0d86420d3a604c2190ad1301e1d1867a98070e9c3824c01842a40b25ffc2df04a52fee0148017045d0cfe19f825097e307e41284beb9ffe190a5f3c5530bb215ea057c0af08612f9682885d097c7183c8298648928700cc7f147b3821205ca3d3c4c705d21734301479d81e20c4a3b4c79d18b61da462f479d9b1a39da290c0310a411e4e2b690a70c111b7608c86dc88db00f423690c28ec707ec11646f383a240aa376c0d9095a1e52360c62507e6193e2ae802e8877163421d44e184021382152c577009a08b42d982a50552193c331452181a61e72239c1190a42064a210c1cf068640e220fccf304b632ba1fcc5db0abe11f42e743d387a60fe449c821912850fe6108821512ad0f4e4918933043e2492165c27b057909060f4838b0d0a0f8204ec047013908e6314854b21761912004c23900121b0402d82410892110c22390e11a31090602d805917fe11148878bfc8473016c02c800907f21b0411c824102ca2fd2120c443018e02d426f844700b6059466d42398472016c00483f90d820f4c221805d048200cc22382cb21c233c468e8c670ca639446208cbb19f50b2e20f8443018e02d426f80db088e016c02e804f19e2) (ReplayFast.packedGroup 6 0x154c13d85d50ba2131c8674bcb8ce618925e3c5dd1da52f0e31588c096173f4c1964acb830e14a2541c2950a4129c653c821f159d242631586948c6717a466a4537870e0ec40bf837a89c70ebc89c8378846f14dc27182370c662f74538890917a129c62858bca921308dc27185370c662f74565890922f118ce53886330c3a2c2a319ca710a6e45e411b86331cd62c1a319c6330a6e08dc53891790c5a2f0c28586430f321de429b8237070e0e8c54183790c76098c6578bce94e308dc53886330a6e2dcc5368bc3141e142c7aa4a71870e13a453846338a6e138c11b8bd3046e14dc2718913122e45e430e863317752e46316864494cb141c807490986420c5c3118387030e234429484c514ca047484a862b0c5a2c0a29bc5370c3a2424585d16d15071a1458549099506242429b8321178e2a0c48485370642138c8b44b0b870e0e8c7759131226a19ea484c4e30a6e0ca41938a83121224145db8415156f100c0174a838a6e188c1c38a71a02e061c2948531025229960d48499190d250e87085688c9f156c327486f830e0dea212c4250ad114de8bc894310de2994283850b0a1e2e4409484090a6d2996271886f128645e45328e6b22ea2a0c5388ee116152a0e2a68f731d3e2702532cab7158a288c1c38685074639ac1bc8a8304c6191c3cc87670ef2344c2f3867b0c7641445614943a2f621bc8bc894314e229942a6862b1ee627024a1d17b22ee087c1c3910b0252250c13181ab0106318472287090c2a15aa8bdc86f09c645e45118ab7152e3d544e95177a2ee21bc8bc8bc7a2ea2f1c7b88a70978f45d410f8bc70a9a3a825e3d17516162f1c770517790de138c8bc916994462adc54b8a830c8e44463cf87a30d2e1cdc7e8c2ff1d2e150c1e04f5d8e9a3ba48b4486f90de138c8bc8a73070e3d7410f8ca10d0a0e8c7358379161a0c640f48fd090df04a44374f5d89c645e4563486f90de138c7ae8387221d21be271886f1ebb061c5398bd916f2284c8bb854d05f615ac888486f89c60e1c1bd886f07222b1c5398b7914262c348bb8f5ca2f3061c4375177a09a2b1a437c38706f613a480b867510dd45d6315862d15f93f46131837507c60bc47e8832ca2e71c1c397517185f6285a212c75d08493a7e10f86431d3e426a8acc4bf0a6918ce0c384e922b214a420a8632a2db0e1c0c38eeaa2c313a477a515d82fe45428adc76d0ece1cdc3c283bd225e18228a8c683196a457429a514f89923c0a826c21920993e4610f8f90a20b087c8a850f782ea069283dcca90c363bd2828cc0113a53bd6094851709f1391610f8e449a2715342dd4ae9843245b2437d07b20a11d961088a148d1f0d7432c463388f63582271c3871a2608dc77a914f22b6458487b84e316e629b434190cd070e0bfc5cd812909aa12840d581d91ed1138e2718633146229c48b68219138118ce10f82ff0c661354882860e8c672e7c574886f2169138e5bb8adf0a9a0c640948517216a2da427c87650c66138c34750f795822a5c5118aa3158a135487b90b4a2df450c307516d9dca21bc84d51058f0a1d9c389909b220945ae10f8e639cc6426a8b4c32d22cf18542b44f699ed2183a8b2d0a70c1d458e2a78a74a2c318d40c384e9202e349c29484150a5611ec1ad8d6122b1457e2a786310bd208ec2c2515d8d0632442668cb4a2b710248a75159870e41441bf84e920fd455e2628534a2ab131c76f848e9fb7061c7ed4ae995d23bbc52a51538432454618c8e80a29f08dc1c386830bca198a8a6ca49042a27ba8a5c3f70881183617e860ca2930bb435851478a32169c374514589aa2f8a7aac2ff227e19242a18f54a2871a5c3994c558aa2315289fc30117c544d60bf84cd0a6944be2f391258722324288ec3011485414e829860ea17b0bfc17e89eea10f0bf4307505b85fa182282bc2fd17c540fe295835aa01b0c044e04f81808e06a27a2c2ff0c11344e77581871a253c660b2900c9deb0eb485e47838eb61e0a775c3a31dd53b5e26284889d0f0bb41264e7f834a06a407480a09cd740c4270863d1f1d33ce2878cf29cd3154481f4e67a0ae1912722cf81065938ee17e82969ba30c6431683369b3b0bec1de4d9380f6020405980c1210d364631e83609b1739fc6c9853d1d0d36066b083789aff145c3744d7389aa2a7a6b8c1291acb3bd484081a89ab3142c5504ab7958e142c55b4d138c6a0e8c8988c91099a14d405e911c8917122c664c4c51e8932be2a785e90b752a06316862b1501305e0e481a4846f08dc2749017030e14c48978528981b0dec1be807f1ac1242e03e807f06f914de1d1868509f2186c898867b182e12362668ec0846f08dc209812916be0e1c34283a303d206ac1f180eb210108de20c840708260e1c11b86830c6a198c2ba890b0dd2449427b912d02ca123211bc413081a32bc2098bb7080e10641c381290f8e08dc2098c171d82031c6b08c0d0a6e18b45794c17870e06ac0d2908102fe3b5a606c3870642443c4a1817f035614d405d908092870eb431e905b06f2052c78c4237870e04a43e384070826103426b8419046e30346b0913f030640ec017894309f2317430d90810356076460b8cafa2562eda60bc387182e0e441bc868104c6179c5db86490f321de45da85bb0c2214da60bcbb719922bca606c0091189250e27985070826)))) (q (q (q (ReplayFast.packedGroup 6 0x17402d805902d207641e082f1183a2042000c3990c4e0074000804f0632425408e833303b2190402d80591c65013e30d86270012013c31e88268003186c072852b0a4a0e6431386430f321c843d6801d0001013e31e88748003189c32187a30e6e0f0418080010a5a2032000c6430f461cdc1e08303060231bc1df82cd03821e643898009009e02c435a87290d56022c0008f39212a0c641cf4001809e0704359869d0d761a4405886cf0d8a017402d805902720004001803b00663b9410d823f17ed04e60e0805f00ba016c02c806708562fd46088c0b066a03fc09c442b818602d402d805903de06546608be087330394295861b0c7a210c32387990e42216c1cc8393108a23443df43998f7e23444228525063e42fa0e1c05f00b6340c2808e4881cb18f431d86270c861e8441187eb0f2e1d4c38d87990e2600244188cc710ea233c3d883191dca425421481c307321e8c39b87a10ebe07742a380e50781070e0ed812f07363be40e1442981fe139c28243998076002402f805d00b2013c09086bf0d8a1a8c03283990a0630ac2729076873310ac21483989063186c4188fcb0f7d20c6313861b003a209e02d80590a2a403c75f87c502d60c6488d4823803a189c30d805b00b2212c43888a5063214548078ebf1e0a42523f5c63b11891f6e0c3838706f51f2600488c08f73145418c911b1dfd1ebe39088ba804307a40948168803b21448ec80c701861a1447987af0a6a008400e91d70c3a3284313863b0c861e643bc861b0faa14a4238847f1da61f243f387eb234a1ee200ec7af0cea476442888f30186031c29a80210faa198430e861b018a030c00e801f0bb6178c14283790316125c29440218c4e18ec31e86430f321d9c342838b0cc6008444287db104621dc2ef8881043e40b23edc5e310ed00861c586850cc619c4313863b0c861e64389861d0c3600842948acb02ea1f6c41385e3111d209e4138f21112a177c44747db8e42186480282630bae1f6c41c88e504ca20c241cc0090bbe20e47908265121d20e6204882c8fb7189c2f185e111ca3dc446f40218716031c05a8021002611c428f8ca10fb63ce408e81a90936445c05047db907222623d7c62723b2214431d863d11e6190c3cc87210d0a186c3d787db0a4614948eb847102ea218c33f839111762264435883997d622742ee85d9104e3c8444a47db90720e2c3ed48398c7a1a14331887d11ae0c642ed85df0bc6240447c916b1071399606380c50bba180a479c63b0a1623168ed88f28f5f002430d80c3003a39943d7818d118a3f2e0948fca8f5f186c3d385228f5b1eb463a88d10f5d476e00488c1081a08e447748bb86360da2431c0c7018a1704301485f863e0cda428d1d910aa142c02f805d23b621446fd8515198d214631d88bb10a2476431d8863081a217a8edc63d108618ec431823b0ff1476631a88e98012234c20488e8a3af030c00e900b0cc60e2c0c5485f8472217a8eac5011be1474e2808004a3a30c7c1c98336a39f017c02e805b236b18fc8da862106ad40261c290089eab154402f805d1ea93fae40c827b1ffd20662ee88189a23173468842cb870a0b2a48ec0d5123932d63418cb48aaf17842ab42a588be0a9210dc05304353be60d78ef8879f03b41e74c558c6e31523b9c1b12335001600284470d9e1dcc00680011fd533966728f38a39b0c2418380cea13f1d7484f51cb87460f8c1848eea996b18d433c82ef1969472631d86010cf5414e8298644a2df45bc1de51c785e22f8a8e2c0f71e65470e8088644a38311dc29151bf85c641aa8dec3ab0752033a8ddc5d11912167a8dcc0e7014105ee8ce852881af035c0bd51b78c4218641a846d78dae1a7a8dac63f0b39462e6b0918aa36713a42768192a3173a648c5802e8aaf155c112857a821f043c0d451b1838a064a8d7c325032546b60e481a2a35700bc0c18c0c9a3f347c34a51a984ca0a5a819c2112065469e14783bca32f098c8cb50a180fa01fc1bf4e0b8cbe06aa6d2ce0b214236928cec081233946962a782650b7d33560c28cd4a3470b7414351a185ba0b8c2e8436784ca0d9a8cfc1cf03253fde0148ff6a33b0fbc017519b81fe04ca8ccc2e7051546068c08a2a8b6f16dc1364e2187f6121a622cc451c42096c6f751978bce17428cac34f02a60d5a8c9c2eb049d05f60be81a5038e046a819cd9d20663cda8c7c4f1030a463c8c8ced70a51463e291852509120614766518d830214928c5d139024a0e1c8c4c183023605340d251878012307440450ed8c7e45fc31250518066019260ed051183a43b46cd51858422097a8c1c2111e6d4606547826515a145fe191917e9e23011c788517783aa05c2828d17720a145fe192802ea2fb12fc26c517b801220228bcc2ed049d45de12e8257185145b66248e2522d3096c6f951399d3200bc09284f8a26b06ac0d481e10325438604d84a2a19f188c1a750519bb243b46194fd386560fca086c10d021e18927b9c5190ca93d562d086370b393b8627c8165035534760f38d1c82b3069c0ac81a89d3f0d741a74e6b8122069a66ac4f10a4931ee1c98e7c97a30e342a985dd04f617445e8818718f619dc1be4bd199aa2f42722c4d5170d33565e385530bba09ec2ea80810ba20e3404d8417082211f416182e3044a0c4c05a80f5005e060c0d34bd18bba) (ReplayFast.packedGroup 6 0x493e0e89156a35f0c848d75179a2f2174291ac05d246949367bf832ca49717a430352498bce0e62923cbe7107142ae2ee911b057a179c85552458bba09ec2ea5243805e1584140924188fe3f1a91fc5db0bc608da870c5e321c146b63108619069d41b6177906ca0430e2c1f14e619cc2383c1498db69cc30a541488da8892b073c8d6401b892a408400d8e60a47b03ac1509066a47711e491cc5db1fd948de1b0865302d548d60fc904289b712ec22f84daa437111c90d4067848600d40335233840a093a234c0f7098211a221dc3ed087548c62ee82c4a0eb06d483a4f3381f23cca001c06500060912763cec70d01436e14590db050948be86d84e10701172e33985cb0c493e9e22c8fa6a0730c8c81c90baa45b0b8c0678313099a423a35bc4ad05b61ada799c2e31e6548ae06d80648b6f0b542db5229819602dc26f5227a0fe0a2a912c5590b9a166a440c0dd1101488e3698745086111a623484dea1bf146c5f290de83a7074c09f46ef85da132c30140678dde019a910c1b3059a1aca90fc07705a61ada821c3f3208548760168ecea437037c033521988ae480a90bc257051e1bc22c5c90d1175161e2c585868877115421d5215871a02440d5521389f2403c8154d5b8a8a14e46ad4edb870a3b6a375c1b109fe04da362c6c50dd548460db920f8db605e2906c4cb08810036006842ca41736fc6f982591891474e6f68d5f1be233b46f48c290956474a76dcedb039e0de2904c1170315481e4e689b913e148160789203808201ba5f9cbf302f13bb6040807f00fa0e0431185288c8f191c7768e94a40301ec03e8894a3ff01ec03f8c52a3fb01ec03f865d0cbe0b0a8fdc5130dd142861c190a0a1ab020403f90d48b3318743108598a3f301fc03e83211db547de05f80bd0fea0eda7c3c07f00fa0eb47c351f580fe01f48f943e580fe01f41f251f387060df27fec63b0ab23ff28f8c313057547be016802b065547b631d9096999b42d47b8876d0c2633328f5c02b09de47a629488510a45479e04a83850bc60b0c13b8415005d3f9e7f390b4a3cb0e1415082e106fe073c06751e3870a478413b8d80a3c300bc0c48c0c9f67154c015827b065220647d98edb098e062424351df80fe02047d951dd84f60e1416582c301d6027a8b3c4c70a4539d63b391671ce9476e07f8134848707cc12c82428f8718b43e151d98c2a0cb27afcf5f0a05475e24e8ff2a38706f48cd51bf8c5a470a8dcc63f06ad469618d917d84ca0daa88dc5dd0ab2174288bcdf31a160cd47264e678a9e17a47334f3d9e7a46123adc3190c6208ec89185850eb61c42883c55921f317dc2e84eaf87263a541de82631d5d439617586b0a1bf0fec28d848ea19f1e7c32250bf87460f7a379c5290de6148a83bc21f102140a613b8eda9ffb17dc2cc4fd3984211246e24f9980323e627cbc21910213c662fb8c029e0b1a0c7844ef98bc215ea62ac68318aa3c0a75fc4cd237d39ee2fb8f029c9345942b64c7f88fe31fa719c4cd098a3fb26c8c63b0bee166a6c6d17f1f2d217e11d885e9adf35bc87c8c249adf35bc12d82591b6d35be6d1825d1bc530c612b8c309a0b037c06d8d6e98c719840d34c11805a009400f8019070e36025fbc1f91fe10c16440825d06092fd62748321031236325f5cf031eda324201ec03d23712f862ee827b06fa0de4310811718c617524a1c61b219d246e06980669203180c266867c91f30ba414548f38c6208ec8e848e99b7e389412b8df291cb1a148de867c91bf285c4ed821f1391235e10882151599220601a8880918b0acc115434784a6093c1a38204804f009c20d48b1820e04ca44ececb1fe122660838178912b0e2c0d3488fa0fe0a0a443c1cf06ea3f7a387d07f1dc50c163878304910b19042d9488184ba018a21cc451087121de1f584af085d21c6018806490d718b43158ae69087005c42148638056005c2ed85d90835216e18f836890a307440c54231809a00bc2038230909701dc03a8c6a908b15cc11848438056106a396c02d00563f4a172cde9066a3922126c5510e59080610082e504990fd626183f508810d562318354907314a4292883187de3b5a1ccc5d9073117d625c85f4904f11fc294482385da094a408c8110c22250a408d0e50c8908c6026823087fb187c292852907fa3b5a3f8c4c5090d0e960f283a507b91d2e3a586428fd7121429147b9843a3cda3d8c04d23391eb624a90288f4312c425584b91cf51ca62c08e5284ff09fc1398236838b07140c546bb8bc60c32296c20504a11416019810101b605e436b80648a0712bc1f5842c89cf11447d8446b820206bc0bc4209850e0a0c10485ce885711ac079917c8733154c2e8439586b2437a11fc7af0e5d008602d80590041086e3159090838708647404139872a0ef2072c559103100760c3862306f5000631a801d0002141c02d805901ca3afc6c8817081cb000430d8a648117187430d818711a20e1c7fe404f830e0e1c78c40018002013c1ad88e8809f0004027863511ed013e31a80010c7a007431d891b0c360d8444389050a560314061805f00ba016c0278d051bd20cd40e183b711a21fc2027c05d00b614048838cec80030074000884b0c4e22c431e88710f722292000c001073218f431386430f461cdc3cc87130c82007443e83191dca4254106811d06c2)) (q (ReplayFast.packedGroup 6 0x152c8ad85688e2b45d40b742e58a2a0b9402d805902d604a43e242e582de055c0b28eff10f905be0b780c3016a016c02c851517d205c409481ee82df22948808d6d0012017402d816f069a0e4417281d91182404480c42e5997a04a43e7416f801205bc4648413117d05be0048875220235b40b78507198e18b432187990e260c64196821922f505be0048875114a016c02c82e5072205bc0b88cc7023a076438a42e5801223048808d6d00b60b942858d0885cb340c02f805d05ca0cd427f8dee9a07016c6868d0309fe392a6e0cdc11b71343602f805d00b634328c3c05d00b2461a686c2e51a194af63169054a577017402c8c1c9b8316046e052b980be017495bc559115317dc68a48a5914a102445452b584ba30ba735c1eb1cd54ace140837e9f03012c7c052b18bba09ec47f837d0c42198c3368818a55f13a474d4f8f9fd23e3c81d43778c4a0ddc447526587060e8c485926490f318ac3168878a55b14c480a5149a37a339a4f0c6290c5a27822ccc6210c3a188c2ce91490b312fa602c8be8a557173c2ea82e9111d4aa626a8b20a25f44bc1de485f8bee3152347c6390d1d17ae8af87830c11134e2f584d30c0d043608684f511611a661c9885f0d323bca741c70d235136566ca85451d054a7629a8680826f13fc94e81369afb06c40de8d7ca447042c28f8bec98db01cc03c8c6ca35f146c2628e2097db46bc5f681928267488c09952a7896e10c2952c38506f138ae03b807300f2320a714ce2b09fe38a267eccfb0a7233f2951c625254313c4277802ea53f06c409849f593920bfc4fa529d896e488a94dc03f045d4a1e7e680cd250d399e3148e66a53349142638818a52f07dc168826c8daf11ac36b9288a52b17742b082790ba14a4e1c2827b18a52fb65f6838082370624278811a98e301fc6385291839e0dcc904528f81ba014416784b71e294a362af85612189337e66f8642a5170e8c6c7c38306f133d6945928d1b1d0156029805519e94a3629c8d8aa51714ec6c547299cbe1ca46f945c58c3e171429452898066036c031528781f2137a942c68507464082861c27b07312e965558b2d174a27fc72cc21921863962941c20d1e6d49ee10c8b0aa47311fc91c5271a4ba167a927c175047d3f165f3840b0b6123ce1c98fc511e547ae0e8818e9ea30e4c1808f50a3af18b472a40278bee3fb200ac015004d46ae2d190fe847f08fc1df518f898e121a8bac64106c13ea60698fa89cc70e4c42d4cd38636301610c8e6288030c9420046f59a6634846958cd30dea30128b0c4550af5391616b82d31ba9044e08981d2883b017c28a8ecf0992447c30e8d1b0d02458420a85151d923b3c2649007019602ec066843d223e187420e805f1a3642dc32f9161083239128b0c0cb019a03046b0917f076d431609190c49c8b145c28a84f7083601040238e45235e0cf41a4815903de05a2722c507076e0dcc0ac89ab1c8a45d43a58b869b1b04ec6c651298ab249c2871d267250514160d78504a17706c409b50b988f647aa5f0c38517c13f061c59128986309746184ee180523b8206bc1b901ad1bbe25790b88cb70d7432d45978b2e1bba7cfc0f91f8136462ac8d90908b07fc4224d0581ba3412438c0d310e1246e018891a8f5b12ec3d643a586b20e920cfc19f21c5212e039884a9e7f03b48eb42a583f60a9277ec38723553bae3158f3e99a318dc6684ee1802e463a568c1291dc12b161c18eea957b0c8c85d445188a23e7a559c51f249d22c60248efc836f06dc458408985220222554c04707de126420d4a9d85d2173480149d985d6094a4adcabd1566256c26a84091551256e4ad8ad10a16276493d8a9c92b7256c8b08ac4a5074a0c11b468f8a2e1a3a941c5e321994a060ba901493b327646288ad09453188c30d91310a3a32824ecd281157a18ac28586851566256c321838b0f3e198c34b85e31452276426a85151551276630782fd13b14a069408ac4a3971a141c191ca9d7f1e64390885a99cf1a1475f4c198c6e339c87390ff05da3062940c95b09d2403a93fc1750a5149f62748fca822b09241054109822a042427c5055a0aa191287bc11d21ed49ee89f89d89ef313a40268f7882f7188c1908323031605ea740c21f1d0149e623f865d0baa174c30f866b0a4549de29985270a46073c30d8680a4eb149c2918fdf0c36187c8988d190d0240dc2eb52738a6217ec68d52718bee3fb42eb85dd191149be2ac855d05151c0603b8700a4db0a041054f259e4a40b2935c35d220149a61808e249d7f3afc33e52678bb64332932c3a31d7e44c285fc685070642fa73ac21f1ce9498e920861f104d498610c89be834706ac0d1838723650016254800496170c6c585525f8b1e208a75fc68507c20f7c75f867a8323062c0c881d10a45369604182911b4949761fb8ecea4b70bac7dd52598c7619f279acf350cf910b639e869f085a029c0324043834e010c0d25257809201140d45255816602f40f74e41870a09ec7d98bd11c81438e074809f8086027a868c5d50586131c86850698bb6438a634c21918d13d261ba86dc845b00a400b822c9cc3177413d83850585393632283011e91196e28c86390cb535161c681a486cb393470883651a892fb65f68378990b0204262906898ef39846468c77051e3212929c65d0cc20f7a928c38307c1) (ReplayFast.packedGroup 6 0x48764cc7800247822aac0010aa9330e00091e691cb00044724beb80022faa118c001046131fe0008d80988f00048e64c43800246f261dc001238930c60008efc981f000468e4c0d8002462a5f4c00123392f0e000913893f700048bf49218002358248cc00118191b0600086c092270004858490f80023d9a484c00120d52416000904a91f3000482c48f780023fe2477c0011d89234e0008f6c819f0004067402f800200ba467c0011d3120660b78818919309ec93c48c194b217dc8348a54915b3b242cf48a5877a39d4397488d9fbe149a443c5e31da521f61de826305e2104243cc3930c5a0c6c72a878f0d2a46fc08e887582ea0bfc0ec8d4514ad219e52b8393206627ea42ac28b11f20b9c33d482d8ab246ea40ec0c9016e0c3c1d2481b8bb643e240bc3932065204e2ed80268fff1ffc84d480d8bc6026c16147ff9d061db23fecffd1b223acc89447f98c3638848d78fc28fd715642fb85d68fab18ec2fb9137004d1f261c292b08c6709ec7ff92448a3300041c381871fb61214606401d870e007456544f1a3423d4a1f8c3f106ea209a1f8c5db08fe19dc2e9439591c631fc30f839487b70e1c0c3837c87ab1e147a2439588fe4904443852686bf000495087eb005d0d6e1c389188483000420d88270312490a0b7c0011f0903962fb80e4821f0ebc2fe867a818f31bc8a18f44818b098c92440c38bee42da05ac47f0bb6238c2938ea909e2062a02fc3a7048101762ee866280b70e1c1c68a3680b309dc04d83f100020e1c77e802f06ea043a010c5590bee174432e90b6802746c40d5400981ea330a000c16f00261a1c00480210002146432c400980420164009835b018a017c02d8009198e45ec464821919c636e428088c080b30004009835b0a5603140b78059187600848c3917b00ba0f346bb4059802605bc852802180260d7c0b7401f8a9e18ca009c013103a007c01082f1002605bc02d80590ff202d40b88001079a0f6c1ca867b0ffa179c95e40b58026007c010816f00b601641ac83d70ffa05ac3168319023a3952010c013103a008428a917a804305bc1ca800110f2008406187f90ffa203408e83190a164252010c16f17d242fc3fc880d023a1ffc285821a803f14548bd8013802635b400987c9002605bc004801f072a21d200fc01320321e6438980090a16331c87d882d02de0e2434280090026387c10c90251191004e0b7805b00b2004c00f8817016a08bc95d8515004205c41ea91190bc61f5202ec05900ba204a05ac817016a424c0b740c382de1a1406380c300b6016440d4817800205bc06380c300b6016428a86850812205c40dc16b1dfe0f2c879481782521f5202ec05f00ba016c02c881704b2357c06d91d2902f354c6de853d1b75204e6078c470a7a310a062c0c50d0a05ba114cc2d1842095c61b40c58026007c0628228901717742e840c582de0e24009801f115902d606280b500ba0164009801f061e08a460e480985fa414a3f3c5d90cc51f3e2f48f448f7f0e1c88a46fb8bc23aaa19bc5dd1d550b961c991a71d2905be0b782e506ba1bec19b87bf103a204c11c88168f7f007c009816f05ca0cdc11786fb06ba031405a805d00b20c4c2d58d6e8e2b18a43df4337881a0cda37dc33705ca18fc37d85a321d11bee0b782e50df60d7445287151226204c18086950c5623ba38ac8a50e2a0c0438a816f05ca1bec1ae88a50f9e219c10c83bd0e5e1f863b3871323b230223e7c8a50e2a1bec7cb890910a91c560b782e506ba1c5440e46fb85ca0cdc0b7835d0722473c2d186fb103a204c38ac80d0c564ae47b8881a8df72294180805d05ca18fc02f805b072246e4310859f0bce05bc1ae871510ce1bec42a471580ba0b9431f805f00b60e448dc86210b3e179c0b78337239e168c1ae92b90e2a24847cb890e8e2b18243c2876719de244c47786fb8c56415219bc16f05ca0d7400488a500be01746b68809198e0cdc10c88c90df618fc2a8859f0602179c5e190548df705bc172835d1ada00244048cc7066e16c400482191192084441685e1041a229402e805b00b230c477c90ff0c42186446783570c52432219bc16f05ca331c1ae8d6d0012202419b86fb119e3bcc3cc87131e6e43c444646fb801218fc8748f9711910cde452816f05ca331c1ae8d6d001220242d883010c7e0cdc19687190f462f0c322433780ba016c18b86131a3d0b9617280090e2a234c4048875018a02d402e80590df60cdc1898d6e866f002443a8cc706322024009801f041a08bc7728f550e22233c38d863104760cdc1c8903f1aed1bee663800910122294009801f11821f3c106822f1dca3d5438b88cf0df60c0474547cf82de194c0048809114a031405a805f00ba016c18983010f9e08644648f5510fa233a3e7c05d00b6338473e83351b311efe2f490548f6b179c7a242e5881a0b9227ec31923ad0b9627e87e109fa0b940b783611e0a1efc3f391530f6913f64058715120a44643e788f70a32031c05a805f00b6102426e835b19fa140427e8e30920b1c5493e89050186031c93e85351e0a3c0c3418e651d55202e20488a50602202a65ec38d0136178c16248f7997a031405a88f706261ba442a880d00ba004c00f85a50b4e43f4477822f220532f628c88f6917f028c032487d847633ac6ed84ff1bbd1f3e1b0816e8f8b))) (q (q (ReplayFast.packedGroup 6 0x564246c12909190b06160867c89a30e9c8fb8c42891b0e2c3428663071612847a7415980b205641c586850cc61794094838b0d0a198c0f481ab091a18647cc80471552420418a80b920420a0c33985d6891b0e2c0f481a50d0a134427484ed091913461c581e903561f1c34286631f32218c023816f062a189481083a70655004e77f84f909da13ac20d84d1008e004a0acc12902b112368cf86dd0cf90c4633e848d0cf5056602c838b0d0a198c0ac81e91a8a06ac04b82b51552106c1f1802b0cea0b06803919e82b301641c586850cc607a40d58097056a106c1f183a70e59016602c868302b2438c86683870622179428b8ef50dd20b043fc8f991ae216b43f590350fa90c460ac80590d06438c31a83870a2e1ba4160868f1dea04a431184ed09d63e64822853709c604fc20d84d122a23174023837523e10b067f18fda80b301640ac82c1046e086c5cd8ba106222e72160c0591712243c5c7405982b204a402c8b4f0f022d4a02cc159070e04a43e38791247e026c3c0902f0352079c0c18b9b0ffe141c8078415156e016460882c1075e0c4a3ffcba10c921e8c39b8aa310220834576479182b22e1c3a9c1871fb64ab43e48c86843711fc7ed41a39dca21241068179823a2bb20acc1590d061a3c77a812909d213ac0bc81a3162e2d5454889b91615068e551821b03462c9210dcb2710ce2baa0bcc683071a3ab40bc86dd09a1068e585927b043e26ea0bcc6350d0635dc60b8f3482b3056446a88cd1006214c1c69077105d05660d1817902b213a436e821b174113962ee8026843713a409484ed09d6086c188838d13fa13467c0841a843713ac27684e902522e741c689fd226a078604b841a82b304a4807850703c22cb45ad8b8f02b236f452e856d05fe1db43b387ff17421c343c28ba7053a3a5c2ed847f010613442514159871a40bc04d8f8b02b22acc87041e183c218f432487990ece159c2a4862506460c9410d8415156d086e54f8f9713ed078632487990ece42d411c856d0ace08342a481e104362d4c5ab8b59092b11fc409421b841a19243d187370f321c84576821b092a41dc4608a5a892b29f41728a1c84372b4c51b8f211511078632487a30e6e1e64390890f071a2b945c68b21169e17747574179834614ac59388c711962e8c5aa8aa510f218f45c48129172640643cc87970f461c843a9873710ea0e5c0bc84e9173505e6390862b0636105480784030a0e27ec10d8d070c4a00ec2a487910852139409086bf0daa1a240bc81f52009068e0f0863d114a295c52c8129201e3bfc27681a313fa2a9c188cd5920ee142c52941a389d613b431181291f32106c68e8047226a197c1c686790cfa3b8c24a82ef0346303c18885ff0b5231dc5284a5983c218f452b88a50252403c77f84ed09d62e7c0948a570836011c89a838d14b1295e5d18a570a162e4a52bc12914ad22960f0863d0a0e04a452b88a5155613a42768b9f93fa2e845cec6490f322a8c73a8a549557078431e85070252295c4528415080627ec31285491c6204a42018507205e3ccc0ec814d06a20e442b3876d0eba1cdc3cf83bf0c922d6a452c50709e6229252cc90f176d22965558f99071a2294291901519aa1ec40ba8b8f0c9208e43cc879f153e1d9c3908697216a2e2c5c68b21200a098c85548a5825222945ce8a59176d2e761c6863d0bba1564013862515520c9489a4a57964e2e8c5aa8aa50636192468387990f3e1e8c10687210d2e1cdc43a83910d02179c7a28b8914ae2bb68178f1719792aae553890f95da2a7a452cbb704722e720f0c129121e186c27484ed03c213ac4528047083627f424e8aab0b660d8472e85391cad0786762913503c23bf2594c5f71d492bb683b8a50914b21e448784eb09da13a40948aed10f2106c02388a5071a44d2576c8a513fb0e3404d9134921f27f4094863b0e5a403c283887915da243c718862115563b140f08f350cbe056408b832b040a16cc8904aab955212848038aaa921f18ec8078507025240bc0f381e1165232f44069063121e17fc3404b29882a0834765856d156e1d7466a879f0c922e82576c87913fa2bb4094863b0e5a3e6420d80170b663c12576c1290c761cb4807850702ca3ccc7628aa9008e401c20d84a11557009c43c8a59154f2cb45558dbd1615296632487990ece42d45cf49fd90f22e9411c8aa71f2e27f2452ce651b7a08e45948b5715da2964553839305fe22926decdbd15553cce807816502520e348178ad1008e106a732ce6516162044596480d871a2032782c72d065600bc023804119263124718828d067d3bf632f8f3490f32c9c5d18b5515d621e45524ec59c163cd424a867c9d333ddc15e4e8b8a162e52741d1ef24b939965558f2f154d392e30f862324e138c627c86250a0e15242b3876d0eba1c643cf8649165a2aac79b8dbd843e297260bc1cf182d21d645d83bf10ea0ef26ddcc9d031a0ca4899410d8d0a48f4075928b061e1874087400180020432638c00118e136e600091489b1b00049514d8180024a826b6c00124c93586000928c916300044584d538002431268fc0011b191006000840082f700040bd4ce78002339a642c0011909193e000864e9a3b000482147b180021ec2686c0011e653426000922c9a0700048364ab780022ada67ec00123c933be00091e299c7) (ReplayFast.packedGroup 6 0x101c18c87970e3617841c688030832134c59890cd13d2303489682770cd23042269c407081a17b40c392a9227e279219cc7c30c5a19143cc8713109200ec18c87970e361c8466683931cc6191c6e88339020e07d411186c5024104be0978a3f0a0e18b432287990ece04a477f8f710d7e0e6e2048aea825f0c143a584d31342255c79080590c5a19143cb871b0f3e1a5c3a487990e260c643e18849025e00ec58c839a89a71d2c18287e30c5a19143cb871b0f3e1a5c3b587990e4208dc59d87e9081201642698d13003e20ec5128a3d09aa0c643e18d7923a22f8c0978f9c8fc70c143a587e312ae04a45608ab1205e1e040ec8d7915191f8e182874b0c5a19143d187370f2e1c6c3cc87130fc637441c98a61132e102402c8b1989aa44fa530c1a317621d4c59947e3860a1d2c53089970812016431686450f321c4c42487c300760c643cb871b0f3e1a5c3a489a1025e0e6e3f184d517c61134303928f089d04be1cd812f0671298631686450f321c4c3d1873703462ec493e80590c5a19143cc871310921e8c39b81a30f8600ec3cf86970e92238426a875317c61134303844f16664a3c0ed8d788d7f1afc8234a3f947e43623f4cb33199a29823a5c62d1fcd0c16182874b082625ea3a5c3050e963a447b689808e970c14204897a8d7f143402c433b9f5a1afa182c62d060a3a446aa9098860b18b43f4833b08262d3c5af84070bda05d40c3862d0c861e6439087130f3e2a4c7728b19060a469452245ed89d2464480a43058d2e1d2414684d5089e181c30785ed06090cee31687e900b228fc31686430f321c4c54c8ee5109200ec18c88b516d61e5c38d879f0d2e1dac3a48feb09aa113c3a586070c1e220412e928f0d3a04bc78d90d706751fa63f48d558ece42d4204840d16c128fe3168f7093d3233c3118fed04ee08d46aa92a485cb3b941728dd121f628fa172c9c705ca27a24a5c2191dc9249e4a58967124e153410c84249ba318b4772869504ae3742523c2fd148d3ffe65e80091019286e2a18cdc937326e4903821514353ff64b3893b20ee252a7fcc4d52495305604880ce9677299c60a8b3a9fdb233c13b90dc9fd7007c5b5486f9dda21ba52dc38b14b513461d184d09cd70e2473546998c521a62044c0d301113ede2628fb6800b036c0024b2d9a4e2cb2319c3850c653b860158ee098db01d463641138692044a7f1d0d10ba13c560288f14998702cc661417b864a05ea7efc107242133f603d8cfc9833168460c4da585e236927e1c0e124413ede1fd90de80cf09640334f85a366484a663ceed198d3dde2ee91dc860b03741824cef87ca33ba63fc90b18fd007e317801e947f0e4c51f4f6d8c921e647b3c76721693d5630d8e4a95d72ed485a8bb08de71bcc24480cb20562baa6dcc5ff1b713d4e27a86249a2718b4321879f0d2e4502147c28f1a2523e61d883af11f13d460948d449b1b18ec6c6459b8c76166a7a7c65d0cbe0af22cdc6010b353cce34283a324b13c8620489969e2f18ac3168afe9257145449584f89e0b3cdc7728ad69dfb18a477e411b8652046a437c387124221ba77ec62b0c5a2c02732c38d231138c610889f89b7b1bcc77f4dbb83a236ea6c0c2111c3d3336132864698ef101c5e14c5d8aae2e225abc57316ad305e315862915752e9e9068fb70cf12e6e8418b9a974b18f41ac834e8093011402481aa9747303c0d54b9f8aa2439c1f691209713101c5c44b9d9b02148a5cdc24f05be0af25c4c5510832295a0f7c23703dd2d6e841917896af13cc3124b5585be0d1a596c51512563bfa593c3ff17852c961c5912695d7405426286f2956f08242e946f389d21bca555c38b03552a9e82689d2954b011c0d54a5b83d6069252cc4e90c4926464c8802e94af233c6714a37869e053c1ab435382ca05341a9413d827a0d5a4fec9bb09f2100c6a949bb882a233a2adc55d0c3e156c6a984f89323012c27c498f83ae033a4c6d08f099a300a02fc35900bd25b61d0925092570ffc6a947bf875a1efa487c6010bfe033a417c3a7105d23561068cbc919b04ec017413d827a033a465c9fb0c4923261c28fea918f1c6c6e848c1890a173a456c09b034d004e009809b0a6d22962fc90d309863fb243cc8ad1fd921d683f828890cf14cc6bb81cf2029218e29a8f34902711c493f405980b23144409482f8c7a0d6467347d3920219ea02cc05912f220bc02c87d30dd216b44c686830d1e253c4af892b06022ba410c898f1cfa17dc89247d380b21f4c4178991131a253c83b893d130e21944c58eff11920474666898e90a70c044fc47d380b225e402c87d30d061a3c4b6898d129e257c7a8892a8fff233c27c47d380b226443ff80591312142c3e947ff80b226323e9c96d13221f4c4c486490c56261c3cc898b0ece13a485c87ff0c7a10544fd901d0c491ffe4c387ff12bd20be28b881380b226344c8894f1f2e24aa3ffc6490f321c847318175131613a44138fe7131d0fe62fb83f88ff3105401743f987f23b3c7fe47d58cbe19ea3c8c047062905660bf8c46821b07ac0f18ec118e2061c8f9405980b2056434290e300b205641c586850cc61e442f2912703d20434942479182b201641c586850cc61e443ea812903551f560f480588f230e8c15a82ad250a06548f945379dfe13e4276913485831b74160415980b2)) (q (ReplayFast.packedGroup 6 0x420418a8fc107221e3c4f249cb92b6272c18f89b69bf710642038bc3005e13dc0c18d6498ef106463b4dd18aa637ea6c6c263073120264b088091a8a0cec6c69093081a18b432287990e2643ec285850f14a536364b08d45067620248498d81067608dc51c862d08320e2c848811d1aca1a140ba86630f1e0e440f483e3062a2aaa6a2c40d0c822f9c6c685b0949b0e346a28e0b242a06140c080971bbe4a546e8480992c2293419d90930c5a3a8c2068d731012391a751ca1f20ae10346b94a4d8c5a191420684d717ce29346ac8ea29e431a147544ea38f3e1d247518a9e92c310344b04ea389aa113c5f1825d04b6367a4b0c9610bc23b4c7514961925a25444b0850f130d391e2878a1c92c319243cc8713127e43ec4b0450d975214344c54d598a1e35620f2c1e503da391a782c38504f63f8a759cf77008e3982360c6c117cd371e2d885d90aa6371a751c12f1d662f9c6c6ca4d1b1922a62a98ea3115137ee1938dfa9d6704bc757cbe70c82353a74cd083048e3a62751c58d1d6623d2748c3010e2937ee5f38a4d24d92c0e6fd9135008a2c0a527c2791fc527d652789f48043156440d80208ffb02cc05f831323fd10de74886248043156401086248507377c15e80eb058509f603f807b016602fc8f842098c3e17dc3fe80210b66322414184371a2a09f432e8eb304113a4610588ce804300848d787ea9cdb17dc1cc4e47a3be377a615c41f1856095c61a48798ab221e2527c301149d36362a985d90c7617dc6c68878852f0a5c8b98d9c9c333b2c7ec4dd18bba37443314dfba4ae39fa6efc5fd0bf6033a6e8c35f0cd6230218fc31f22f910de31d85f7018619ec21b8f949b8f18ec2fb8bbd004e3acc2cf4855a0fe21526d0c68507524722527c2fd149d2ef62fb820122362ef26c6c39911ea168c1009224886f17dc2ac843695c727a42d94437886e13148948d14886b10d45714d5588fe209c293861f0cd641a26a7c40d0b61344e17e905499b3032c0c54ccd8bee17744604b0f961e2f72119cea5046619ea5dcd19f0dba1a02141c2831dc6032406685fd2539170e2e18bb8995b063c0e781d10cf932ae299918c987317ec2e74c2fa4ee49d2611c035243523064c9807f02de23040174be58c5618a45e44b659a4e2d9257fc54915fd2ef62ac85f70c76322401085d124b644da5b7ce6316de3a525dcc70f0cf52ed618f839321112dbe131817524c52d960b78a58969f0de40e7837e9677409c7b085ce84ab033412a4b379342109c4d641c7838e042258cd17719b12c3e5a4826514ed2c0e89a80a1016e064a277c18709de12142944aff8bb63f1c17485ce95d713545c7447d88fa3f1a571c4370ab22f92545c2bb058a1774913454789aa151a530c2df0d61035e7238d4f1c3239b406b8cac949b080492f839893e727cc6144a3f809a106a51acec9223e175a4f9cde9088e37b24f4cec90b1a23d2174c2e90505264e2e885d3010205ba4b5c96b1872308c12d8db292d7377c95a8da09297308c6e584471b8d0a4e6cd8c790526375249ac935185a111461549358892112c6fc4927985e37ec2238e008b23164492e48d59892395c2238e5290730b8c30142c189da0b023dcc4e910711d4e820864f19c50b9665e880d05ba489a133c2671f4904be172812f12d60cee09782e516060b940978af915c618ac28586430f321e7c3b3869708122bbc26a84130c1e3a5c58782f1146a23542b642e58676104c172433b85ca04bc49a8927025e19243cc8ffd046e1d4c39087131ece2a145198ad71bfe46943dc826502023eac09083970675249e172812f124e24d62048e8e924f249c49a86490f461cdc3cc87130252252c5768f71041a2a1458387811e09252e315812915da2a0457f820d102124d632487990ea71d9c85a8ae085cb04bc172896115e6103420385ed02ea061c7478af10c56190c3cc87210e26258453f8ae515aa40148d28f3704c628bc10685e1071a0af426a91c685cb04bc4b0812915e218ac5798eff0a0e3f9c57a412f926a04bc3a9895b0c5a19143cc87130f461cdc3cb871b0e420b9452690fb13e524d60978753126a08dc209899a926b04bc3a9893512b6252c11b89af128f41dc4a3494b8c5a19143cc87130e421e5c38d87a30e6e0b9249ac12f16fa04bc3a98a4d20ee256a463c07f00f642323a9c8c7082604bc3a9895b0c5a19143cc8713135e252c49a48c78ea604bc4cd4753825e18b446386450f321e8c38987370ea6068c4ad4753918e04bc4c985e10c5a19143d187370f321c841c6895b0f8608347578b370ea62ed24c9c62d0c8a1e643b3812f17722ed4770927d0ea608e42b38f9906562ef42a4863b14b1231e0978b6f025e142c5b2812f0c5a190c3cc871308122d644ad84d520a60bc47518cbc8fd308343e147e383ce48523ecc8c70f2d1d2e2a88d8c8d8b0e4c79d43059a4e236a097c12f082604bc182840d22551b0632085b08673327c7f282c4860b0ce409783050826254431686450f321c842038aaf0bda05d40c38e631515134e0e98cab0cf90ce6182812f0826134c2068987132618b432284130f3e1dac00f89990c76104c2b28339080e1f644b7899509d217b420c81890d81134e09783050c5a19142098565067210343cf869709a608dc51c92a91d2d134e31686450f86083420985650672) (ReplayFast.packedGroup 6 0xa0e286820907460ea4047838b0d0a359c141863b216e14c46218e6b01221b745454283827a14341c5808f0c82359c10483a3072216ac4ec8efd09d209c462192ad02ea0a0c32287990e42279445d89ce850723a46b78167201d09c60488b2484131434047868504a23aac15a8b2483731774790408f827a14342e1813d0a1a023c32085fb0bee17f41048391074613440dc89e1139e15543228e550f3204743908a5b137a05d473a836913cd06e62d581b9079209c2104c5fd0d0a094418780eb1649023e09e850d0b86190409e850d011e175c38e867507460eac34285351eca131410487af1401082610482828f5f16ac4ec8d6f007a2c9238ec50d011e175c34280c31a36189c3d7427193b216ac138871d11d11ebe4ec8641027a16ac500813d0a1a0e2c1c883a30f5e07a455782191b7e0f246b7803d02b606aa3d7cab10f5e05d46b845d78d0a094433f8f231eca14d2047c13d0a1a023c2e1c5e51e410a0e01385c30fd509c62d58270811f04f428685d707460e2c0f4808f0cea0a0a047c3a323ee0ea41c586850186346c66a89d90c36187430c85231d52171c241820b09a20d7c04781271745175e286868504a21a1433d86190cfe07a4094838b1556069491e8ab30bad0a0e93e82828f5f19143cc87af1665236e1c491f9105d202613d8be118cd1436286877f92a23e5c49646c18a1628822aac31906362772286c13d132d0f5e0b28efe8767491494c8486869f0d644b6415984f618cc8f988c9098e056219cc6130f0a1c4c89142eda16a2812141c72d10ea106a138c9d9241506e60f481b911d235bc01e815b155509460f4902083730804128882313b2006401490210cba264a0bdd1ef1dbd04f60bd812505da09f42f091ab0aa206e431f86410832101c4fd83b305062e246718f5300520454124827104c60d3c1c686fb226a024419c8d590efe2cc41eb85ff0cda04f21ebc249005218fc81c8e4b177213247a8868103b20e4477d8faa867306e4092855105da05ec13e8b89022a101c20c8ce30bc246ac4fd863f1ea60d3c1c683b300520a0c89a82a11df20ce427982490d810d3e0dc81250aa2101c20c83b313290a0e2a8840708320d3c14142ed837204942a8840d0aaa202428682ed022a0f5c46d8b888a1b06e409283d70aaa103428648099012266432487990e26250a4ccc1b9024a1544206855510120bb408a8d27171120260dc81250c7e15441908a591cd23e1c1d6817b061a2e242798249146e1b064b58a008aab10345f391df0bee2e244f490388a1b08dc28643d79a4e13a455e8b888767349c2748ce285830e1c885417d97d22e72092c40d101205ec0dc86410d82135c160838d1006106420389fb0c7a258437d838d0bc216c44808ef90aae187c2aa8bc3024a05f431e919506a60ecc337866d242a0f5c06742c18d82202411b81b90c7a19042d889990a0e258487784190252403c30f857b0cba19841608e7e92c3101c20c8d2713f625824ccc6c1101208dc0dc863d0c920c143cc87130832101c4fd894312c33b842aa8a5892872cc45578a5f23062802480ce99173521d60938aa4901321d42838eaf10120f144804809837218f47c3880912033abc0bd897b13362ecc748892c90eb19243cf86971d5e21d44ca83c51336240428a898692033fe44cc4875837218f47c3899510130c845fa8a590de710642aa44cf83121ee221bc14702be46da20fc5cf235e1a021ecc41f1856307a0bdc40d02f50f5e78690ef099d0f166de8eff07de1bca0bdc1b900be05ea00bc017025a44d219dc38b07920f5c44a81ab024a2fb2141c115171105ee0bd833b03720f6414183091fe617841c482c300fe154431f8419080e0d3c4fd8cbb07890a0e1ec855102f60cec0dc8283234604548428b8887b305ec19d81b90d0a0e9c31e8c0305c624021d2c1e907cd0e86767859e869f09dc52b417b837205ec1d38c0307b20f7492990ff0b1e0d344a1814d028213e208ac32302290bb631f84e1050e3a9443a80cd1c950a0e31f8321074240c476e84e11f1e46e20bdc33b037219040bd838b05da178415e828306b216c465d8ef90aae46648d642ed82f60e2c19d81b9046e1a141d3863d18061f4c3318233017e0bb4203841913f610642b8843682f70f6419d81b9074a1a141d3863d1806423c4c687d307ba0bb4760834f083205ea1ecc35903710f161e283d9069d0cee75781b917ce19042068553080e477c20c8ae314ae17dc81c41e7874e18f467341b992c206e419d909303cd0a0e2f0838b1011079e1418af3050606e44b08a7f081a08dc74786490f721e640ba872115aa2be48d28a2e8373258414189cb0372079c57941b9881a2b5453f81b91d1e19220dcc5d91e4210343cc879f15ba1c4c39086971d1e06e413183990bce3d1451749cba3be0e1c5e88dd11bf506e63de8f37200a3eac01d810103722fca404ceab23fa101c20c878f04ee0af41e28c7e8f1f24845e188cf005e13dc73242838f1e2584141909306750a0e4b0878f050610343208bd117ce20246e342838f1e25840f3c4e9071a17848ef8cab03ce0a0c1cc41e789d2101c20c85e11d56477c13a827918ee00bc27b8cd5030a29340f38c850a512026849878f901228044b08d450676202431682370c8a1e6439084190f7205d43428ea913963c9c08e81e91556))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb1409e809b1311072602c88c30642072435cc62504ee295a177c0590aa218ec5cb8aa1051a0bac59183211a32072431284e10d723d52175c21123523dfc8c141c9a2160eb43ea40c198aa0162010c02109d613a430f861b0d0607248a88f090d1e0edc17582ee8043145c4028cdb018200823c4cae31495008628b84e90c46187c34181c90dd244048a88f0902c20ebc5d18f41004217fc61d8c0f0f1221944ca478980b208ac1e981ef92963f4c2258445183d00860e491511a2a3c0c10087891db20aec01081ee949727c417e8a4a99b7030428b824d89d6186c30f91470b42448427686230caa197491a824c990b16846bf40c1818202f4274861b0d0649547608803070e1a3c79a4c77844e0894017495992b2481c54c821114952e6e92f8b9a98c708dc1434c2b898e04ba608c22b02292fd65eb8b0d0476284a0acc3850d0a0e8c0ac880897970e141b48553218609ec20b83cb18fe248447f8edb1d362f2a5f9ce831d9d2fb605c80b7076d2f1e2c68f60974f083455244b586e64122006c2170e76140425a800d0fed07260e481cb1aed0fde1fb8ba69787413c1708f42977309d41614ba585660c325d1c6370b1a453c92e4b9d948e26fc17f89ec948f0c04523429785f60a5a5cdcc9124b63c0a5b7c0cd1ec52d6e1008bff0575121e76f8486965b0b846484aff888a30da33ccfb51ec219e257cc3251dcd049620981248d73133435c46578b42195a571c30105fe270a56ec2770229002616180090589295e20c88ce8adf18f42b78a56954f1a0c756451b8a3614d223fc47f23d12a96209813c950313a4026911294ff1a5c82d465b8b4e196a52dc413140107e60fc8b5a94af106427988cb880e232a527c5ab1b6d29361c2910e946f0c342d98db6940b10245db41e78712079a4f0c95b043227824f4caa7209a085451149e192b6087c4e349dd931a14d484749cb880610545e149b9864240223c1c32113320e1427183ad0fa5007e7fc8783003d266619083ad2011264e6ad8dcc930714c40674975a16a256a4b6c50b137d0e56191863d040a0e524b4c50b133d1eae27487ab082a0c843a949598aca26e24a3c27906bd233631f89fb232a0d4412488cc928b143c745494384ee304249dc8a507f10a9e2ee8129071a49f47e5840f07fe187c27688cf054e293a00bc097002d1f8e03e807f00f6318c16143a182521f8a177c0cd05de0e823d5c4e921722af43fc4537825214da2fdc7130e4217ea085c09b071a176c7ff880d197a40bc0d3827504f23f340858313218e128a335c47f0bb63aac20a90071aaa49e4335818504f22302046c095098e19042b2836112760a341c6809b025210240d4903b0b66342c6498cc520be03fc3d5808c9277159411584c70c820d8409785db012a10246c985b31b7e23a4186904d229a49a44e948e98bb613a410d847f082a209c471818502de41a433892aa904705940af902e86bf33541af481b8bb63c82409c53123811fae6c38192898f131c24680948f8f1324265867e82b3056494944c7812a159402a855d0d0a0ae459242a78bba0ecc89a82a70baa17442638e208f5f00b466d45198722146238ecddf119117ee79c90f7117514660c38f810a311576115805488f311fc6de4099a20e08046c840958efe157409785fb0132025423c46bd880613a420a8240812b18b432290770f861e641068767012a25042ed847f004e39c44a24479813217ec316855d025e16d43bf86450f861e643cb87210e3611e435e89710726474474a8239242e1a5235ec55d12fd11e631686450f321c842ed847f004e11e45b7823912e911e611c8982813315743bf812f12aa176c23f80270472256204ac5db070a09ec7308099012a0f2c03d892118fe2d3c47c8ddf08f2174a2fdc9650efe157409785db08fe009c11c89688baf398416580991241170e2a58eea8abb1dfc44385c320ee1574316893a8b872a042aecf710ab916164098ffa8abb1dfc44385c30aba41dc3bf86850bb6402c4a0847f0b0a009c3ae8efd219d170e3bf895b0bb61a14805877f150219143cc876712aa1616274847f23d200a457f85668abb251c4ad436988fe4914319861f06d115563bf899689a308ec56444c58bde161223ec4e9157a2cb2165d0091e020b2a010c63b004104562ae81148803156440d43f18c3e3eda1e5c55f08f90436266810c87931f1c5d14013871a004a1cac3a717490d7e84e835e86d30fc41ca42b583a2488a138c52b19e908261918400811f03ac67e40558a1a017c342813d0a1a0e2c0478209074609c4830864100aa0ad41e483090cee19cc1d5838b213a34346dc85ab1cba35ec29e8e5684e3082402a808f0a1a0e2c6b383690bfe09c46214369827a023c320820900aa16ac41184c50796082402a813d0a1a023c1d184c507560da2262c67707522f1c30183a5898e401a02ac50d0716023c10483a300aa0e948308685056b3aac15a8283034d0e9609e850d011e08241d1805507560e2c342836907490f2e4748a0086d30f2c5928f51012e467c7c2802b0a2a106a141c1ab0216467a02ac20907460eac047813d0a1a0e2c3428641178e3b8409f82830612418402a90b70a6234946214055a0c20f2414685ab13b21fd402a8d7b1b7e37cc72f8d0b188e3aa416c81b1094a0a8c15a8e11192601dc01c80d50d79) (ReplayFast.packedGroup 6 0xd2c68e83f303fe00020a3c4391bd212dc07c8dd9059e179c0798c2900a203b463c807301ee357c06881470d6a1aac461451d89ee32e20a3c0f71abe03b463c80f91bb203cc05b80b9036a06cc0d781b11be2379c6968ced22b22acc81d851d06963ee40a383ad1fd206ac90a8661111e211455b8da5215230744e348c389ee313c65c48ad8d0618d47818fbb0cf521f634190e2835306a41318d6a90f332f4178875482f30c6c32487bd1a0e05e43d1475590f214fe2a1853f0ea921e65f1886b8a823da2388cf390e223cac18d838d101a32f413182f106d633940ba81d911591c161c987048437086c11b48538c723a7a3dac5dd071a0b1415f8097128d0a7610882fb0f0a1e3438387130e6e0a7489183311e8e0c745f745858e5e1e147e8454d8c6e195228cc12f17062c541c98b4c856b26cc56782b516961ed411b8bd7030e16145ed83870a3215323dac2b51696247c5df8bd70f4f3ab480b84e90806105460681870cce41f2335c1870f91153615a8b4b0a9a2e0453c8a7105fe39f48878b12856b15345c08acf056a26cc3358b1307261c145df466b8cd626ca0bcc20d0e6e05e2335c2b5177e0d8c335863d123e2f5c209840309d2105417289fb1c311c16382811d1e721c443898f2b0e5e21f47d5470581360e3481781a903b2493a335c9b3056a2efc3358bd6856b2b3c2a68b8114f216145ed8a711e6e1c5c389870b0d2e1cbc17f8e8d18de46a414e8c7b077a098c0ec8bdf01062c4c1c889b30f6a18f438286810cba197c70585d3056a069a2c2c413177d11fe274847e8ad718cc5f087a68a9b15341c486851d3a2efa2a6c9b3177e247c5eb88e917ae214c5898bdf046e2d2c2a6859d17b5153653c826509d21534538856b0e461dec2c2831e90a7017c4d94809842238ea402c49109ad1fc67008e3d04b6315a3ecca07156a0844531451f8a3e1fc23eac4bf131d1f4e03b8fbe8eb724d449346578cae237a202c41708091c7e1c18321214220ba32bc65711ae41cc515434f83da0d3a32bca1711ae29da2cec38b1b2d153e31580c0880b101461843d58c6e195a1b7c5e10aa62f4413d8f0524823aca0f3c6830df50306550836f16a20304573863d03ce2c8c1ac8d6c83cf0dbc5a880c115ce0d644fc836f16a203045738c030bce230c0f38a53230629fc38b40c187aa030452943d586de2d4434283d520462e4a271cbd1101103060608b9513f2138617e823b1e7a43ea175c2fb05d50dbe4fc871f06de2e5c0608b950b3a294c17f871517321a0c31a85e90a9e1d6c5738321075a1f4c27084e28e3f1674529836f0fa916762ce89f88b7704bc8868e668b3b0f545c985e106de2e5c0608b9506021c542dd8b9886df0f545c980c1172a0dbc2ce8b990c5219143cc879f0e261a5c7a28a530b622f9c10687c31e6e2b9c4cc8b228b3b214c4fc859d04c60dbc38f8a531c623d143c2871321f63cdc5738b230582262238fc0c1172a1a0c38f8b2311e61a3c573471f87aa2e4c2ec883c8b3b0f545c985d90b3a294c2ddc9890d063aaa2cec36f1c623a34386878d1e890dbe1ea8b930bb203045ca85e70732098c2ce8a5305fe16ec5cc868319220e441de872f0cc61c841b78fab164516ee31491110c8916761ea8b9321862c8c1ea8b930732098c0608b9513f216741c88c91173216c47798be70f320834639459d8e3e3eaa270c38713110f562b2805885df1ebc1d940c1818201620e4ce7507a9030606085e703922a8417789f90b422e6419c8a530b3a1e143c387790f36191430885f7172e16ec13184e116460e1488544e185de16845cc80c10bce27e4550833914a617842708ba71e6d167606085e70c1203042f38aa105de27e42d08b990672294c180909316a1138638b86970c120c047698b508673344c19c905a85df2a840e4863f0aa203042ff85f705de1f6419083ad24ba39a42ce84e1245e442c160865f193a39423ecca53018217dc3eacb97164627e4343c2fd05d50bbe0e488c318b907260e48a5313f20bbc3ea8b990fb22d44550821115ce43ec38b870b1c76098c31b86870caa0bf406085ff0bee2e5c1758b2325163fd42cc47d994a627e417e8ae701822a841088c7b164617dc11b89888fab072452980c10bce21ac68989f885df072452980c10bce16844fc8b9910d6344a0e4cae7039216845cc8b910f321c4c177820d1dca2a82177c1c90b422a945cc41c995ce15440608ef90aae083455087c3173218dc7438b9e818303045cc8aa105de294c0e490771725072655082ef14a607242ec839904c61f5431f887913f208d410882fd1c76461437c87088fab2a841778a5315ce1f543cc871321f627e23eac0c117322e4457342ef83921f5431d82ee8fab072402c929511862e223a6c2191c761c24774874d2246185460442ef8bba446c1008878839327e40e48b51180607245a882ef00b218ec3428d171a3619ec26483a317e50bbe57381c916a22a8411a80590c761a1462a867b17320e443ec8b9083930c041dc805918aa2e6409782ef14a607245cc88c30826295c112813c839301641dc8c55173204bc3ea8aa10c7615440e48b23063626245328d07041a20345c247d58c7601642a883b918aa2e6409781c9197634547cd80590aa218ec1dc8c55173204bc0e48cbb1a2a17840668b6f09920a2c85b81fb0cbe)) (q (ReplayFast.packedGroup 6 0x15c03c80310d660b1c06784cd010d048607e8031240503f62318df280df01bc63c829301b101be1528515006212640378ded09761362037c0310932420402383ef155200e465c806f185200cc15282c91bd2020422380df00ca1a7c789812101fa03fc080802f19da34b42ab81cd0ade04fa037c04700620a94232806e854b0bcc6f8847105490bce1798c79093246bc01c84f886ef116c6f643499bbe206219fc5391bdd0bde018921885e700e464d80d8854b37bc6f582930a7237b2149c03109b637ca148cf5f00c9020e1468d9b052a3764041829305ba00c418740f797d2173a06cc2a5009a0bcc61480f71bb203648b68521051a0bda06cc0f71bb20bcc61482a5009a00e465c80d9020234b407f8ced0aee0d2419f828d0522237a1a4cc29009a01f46f6844313e6112c1f68def087a40ec2798d1e81ef0bcc1a4828d01ee110c4f983ed1eca3b3a07bc2f3185200e465c803701ed0bce15280311f1a37ca152cdf3054a00c475a42a5854a0bcc1a4cc29007232e406c80ff19da04046968ded01060cfc22189f308960fb46f7843d1d9e40ec0a6863f1eca2dbc7c7838d03550bde1488f571ba90bce146808300620a94833829281b337b406c8039197200dc6da42c988a63b22152cc291b36376460e8a82838300e465c803719da03fc3d481c0847b33b401c843902da37a421591d4838300e465c86ad189d06ee6278c78833f03847b5409f8932027a0aaceb11851050622b8fb081ef21c40698fc881d31334067403981ee37a41f680391bda13dc6f780e90a723ebc6f840f789ee37bc01c8ded088a03a407b80c081d337cc22184f71bde00e46f68031081213d41ff846708aa30a46f480e918f23f2c04f40e981d203de27f8ced028208f2074c8710d3a085c0568deb0a8a14e46af8df10282147c0aa8cec807300e401880e909761372074c0e908c230a401c803108a237a427b8def1bd603dc6f88143897e137207bc4fb0a7602b46af819f18f103a626b8039807237a42018fa71be500e627b8def0812104c01c814301d102b622480ec807312446f584af093a02b463c80f700ae13dc6f78ced09fe37cc6af8ced036203540188123025205c47c68fe51b36376401c8f7b052a1ab435487950d9a3f0c16481b71bce247c6ea4155836e34b207bc4f71bde12742488c791bd605540a08c2919da112427f80ed9ebe21c2074cc2908920162068c4391bd1021e2f88df48063021c6f683771be212ac07680d101d231e417b8d5f01de03d46148dd90a7237bc07b814d19da00c444c81bb1a5900c6018805100e61b6436d86a10d5e02c448d82f3010906ee07a82a481ef0ddc6f880f7037606fc0e08d2d19da379c1a4903a895314f46f640e9810e37b41bb8df101d214f46af4113836606c46f3811319d9001627f800486ef0ddc17b8d5e86ef02cc05d80b91212376405b88f718f203bc28e42a59bb203bc61480ed067e03dc310861d0c4602e4146829106ee375211ec5451abd051e22a8df281ef03dc6f7814718f203a41524147816602ec0a380b9047a357c4848dd90952147661480ed067e0a3414a82911b36375402687630aee37ca11ec0f7047a37ba254c0871bda03bc6af80f708b715146f742a59abe08f604385451bd903de0a3823d1bd20a9463c845b010e37b40788dd9100a015c0438ded09521ecc0778d5f01e237640398fc30d5203da22dc2a518f230a407680d110e200c47e442f7810e150c6f642a581da03440738c29054a0194019851c854b1a740a3823d01d2357c0758dd9010e37b46f484a900ae03b43028df51be6118c3d9839107763f0c1ee88a6847b051c05d8df308b616447da4147810e37b405d8df10a7237bc0a38de91be6116c5e3843f1eaa16220a3cdf1047a37ac05b80b90176021c6f6853d1abe23dc63c80f51bb2051c14682950522366c6ea8a9d1009051e05b80b90176021c6f6853d1abe23dc63c80ef185200c402880f51bb214e46f784ab01da034465386ad0e7e1a840a3891b054a0bdc3ca852f086215f42bb84630b5908f60438ded0a7a357c07a8dd9016e02e405d88f718f203bc61484ab07d6220411e8ca6910303b405c828d052a0a446cd8dd5200616d423a87510d420bf448d48458d4221c2402c6051be90a966148c1d1846366a0a3d169123503b60438ded0176110c0768def088a3e6c6f440ed81da02ec7fa40f98c0a3762076c0871bda03444f98de901e2039c07780570952376463c8d5f00e603dc35580ed1bea0b3c35a81b102a233b207bcc4f02ba32e2076c0e718f201cc0778d5f01e237640438ded0952015c0ae8151197233b407f88c30d5a1aa43668fc30fee2112043c0d101f203b407b80f31bb231e46af8c2900e600c402881471bea021c44080651f52366c22188d7087645a462289271bd2230c15286ab1baa20141648deb095e1ad2493c1471bea03e46ec80f3185203b463c80871f5245a401880d100ca110c5e3491fa0de34b246fc7631ba910ee2248df3087637a246bc1b5036621166f887b38cee379a043c69f0d5603cc61480ed18f200c40688086828f03e46ec82cf01e630a402880ed18f200c403980f71abe034421c8de9096e051c6f7844924561a7434f8fc30d661aac6f381af036234b467687b31ef6366a3d9c0f301ee05cc08880f301ee02dc05987b30226) (ReplayFast.packedGroup 6 0x432c3ac85f4806337d400684c91be233b40df8011185200e465c803300a2002c6af80311bce0b6c7b2923d051a1bb463c4031819a3ef2008c2f7001b002c6af800d0292002c6af800d1bd230a40088449029a37ba008c039197200cc0188037002201bc6f58de907d6015c0058d5f00f203b4281842d18f21d1478981950d4e34b4034905102020374345811f1bb2083c1e78d9b008a127a018c0310016357c006814913e500c60058d5f1bda003404180df0061020e0378deb002237a428187450d4e002c6af800d007232e48288030806f00440068de90016357c0378deb007232e401b8ded029230a44f9803301be0a4201bc0110016357c006806f1bd637a40a48c29029a37bc0568f3f18f100460058d5f1bd200e40088def09f637c401b8ded1dfe3b0a01bcde9002237bc006800b1abe05246148449007232e401980df00ca1a7439c8de900de1bbc6f54031829230a2008c00b1abe0534006cde90016357c676800d002213fc0b18dee802301bc6f58de90022021c365401180de37ac6f48ced006e140c22183eb095e003401c8cb901fe015c0058d5f00f200c48cd91db0fee06dc8e181ad066637c46968de71ede366c01d801108ea1d4434681f103ea37547a4903712260b9c1ba9035079a0f1c1e885310cea063c54582ad03410046018807d11de002c6af806f0b6a004201bc039197203fc0378deb07d612bc0058d5f00621cf43a0874f0d9e11d48ed87f7036e470c2da83331be234b46f3807d11de00468548f49206e0dd41e8867510a900366768de900de37ac01c8cb9185200cc01b8011001a140a008c037007232e4614803319da03fc0378deb1bd20fac25780570016357c03c844313e611246f78df308d237d40828df1037e1fdc00886cb0da607c43a7874508ea10cc2da90a90be63c7c06e80d31bb231e4150913a806f30a46768de90016357c2808df1006e110c7c589f2806f00e465c803300de37ac6f480371bda037c032869d0e721bba01bcde900de37ac01b849d0dde31e44228750806f00c40a1400d8e821d1436786a7117e466a005c00b0952002c0da80391972020c67680850ee61b3436786e30d46003416380a503be0ee47588c29006e4a22006c00b010633b40428039197203fc006844300de37ac25881b500f23c7c18580db1bb2481461440858a020342041c4391bd23ac40418d2d03b202140378deb1d6230a406d8051001612c40da80790d6a021e3a786ee810b04440e6807d007200c416380cf098237d416782db05aa37646f38dd51f9a41bc1c5923d0355020e61480db007232e4028806f1bd6002c25881b500f21b5c23586db0daa02c437082c703be0ee401bc2f51f9a3762006c0371bde020c696807d001a07340428151185102160378deb001612c401c8cb90062014401980db00ca1a7439d873920ea0b1c06784c1097a37d46f483eb10ee17cc23a400d801600e465c8ced010a30a401980db00ca1a7400680d0810b00dc6f7845d03b2070463c849d047a0302041c0371bde002c01c8cb9020214142358c290db21b340a88ced0fee034201bc53b001701bc6f58df1001612bc2538de909ce37b2005c0871be2002c01b81031bd900de01b8df5010e37bc005843b02a9002e01b8df50016379c0d980871bde01bc6f58079007232e40428c290066036c91580890d3e1a8c1668e450d561b946ec808318f215141508f111bd9021601b8df50016379c0438df103b200e401880d501c2021472280d918e103866f88057028237a206acdf1010e076401c80e301aa03846f68c791bb201ec68680d983aa05b2042c0371bea002c6f380871bde06cc0378deb00f21ad435586b30dc2020c63c85451bda11b46f94083836600e465c80d9123a067c0ef828d1bb20ee47cf40378016379c0d9806f1bd601e401c8cb905b6021463c803701aa03640418155011301440444083810e37bc6f88443010630a422480fc8107021463c80d9007232e406a800b1bce0b6c0d98df100de37ac03c84e71bd2015c35a8df30d563af4041891c810b021c6f88031010a110c0818ded097e3e0a042c00b1bce0b6c0d9806f1bd601e401c8cb9010a30a4028803301b60226787922a810b021c6f78df1006215146f684bf093a118426c400b8226055408980871bde002c22480d08017036c01c8cb9006637c40eb8031022612fc4828dd524561a7c355800b18f20214044828d1bb20b847ee400b8d3e3c4c34e86ff0d42036c01c8cb9006601440eb8031097e24146ea839100de37ac03d8f1111de1f54469828d1bea42a41638dd90b6e1f4c137903d001606bc7964113810e0dda081cdef0886111407ecfb11bd1021e6f88c4101fa021c08980d9020627ca089cdf101fa04160188eb88207327c63c40879be203f401c8cb900620484614803301b6019434f86ab010e12fc26c849d0375021e01c8cb91be20484614803301b6019434e86d5042e01bc6f58c411bd212bc02b807901b231e40818ced01fe06c409886b3010e07440eb8d2d1bce0e740bb41039be2036463c804700f603f40608c411bd201bc6f584af07d600e465c8121185200cc06d80650d3a1cec217862f00ae141c03c803103aa021c0d78113036634b46f38111207623bc1a58df507e615fc01781f10d12040c08286170851021e03d806f1bd612bc1f5873b085e))) (q (q (ReplayFast.packedGroup 6 0x176c0568c7e82e3087c3e2416d999212220b1c62d1b4d058620483c482ab3004853905a829f3ba43cd90b30659052e2138e6e82930e1c2748fdb11a2061c0a483ef1dae1f246b240098cba002470541498f02086a0a3c3210c7a0eb48ca83f3246a08143fc850c826704cc1fc4057a3be015a0a1c5dd177105065f88b5a802f0e3400b4137871a1f8a09ac1cf096904ce2fc923a825736ec8f541218c36107a08fd09d02f9044e4548d9082231774782410593ee040e209805882032fec0c640fd8a2e3bfa058c5f7220e039405840f98d0618d43c140eda2be1d843c3905a81c719143cc879f0e0e038634b80459d1a03147a240318bee18ec018804481bf2a0455240d9809a08ba06ac3830746242c31d867b1e6617dc56281d1069e243a02bc05706dd034e576811d203d034610c830104c21f8437b40c78fd22a92061ca5910863e6419540b184ea22b2057c531074902b633685d0814f0e2402e40a58e5a3f82051c68521e902262d0854c810f1c7c2634085a3423dd2041c04d0af501be15a8a0d084e27fa033c3710cc5018e2018990808b1a142fb8da1018618ec0224061881604f202bc553248a08941138fb3090a00ba029c23b001501162a885d91cda20b47198c89111e41948b08f5480730e3404d81a9101900ce2258e48801f177461c40058bd20c042f54003861a08ac00780330072001483b803d1b560d841998a37088636dc797856d20ba1e4c724876d08aa119c31584ad0dfa36bc60d89d10862037c12f87430e8a0b6434886a7000500f617f82fd139900ce0078005007200cc01e84250c22417201ecf970d8100ce40889b6801f2564007830105fe001401c89bf12da27a431582ff060226f411c8fe7006627142fb89e0806708e47f389c524722782007c033000a00e4007907724c100ce01c862b20a614fc4ac400f93a208545104005807208ac1868789008a00f42d585b30afa001402983610666003c6a88157029605846598ce11836142c07f80330886476c36786a300ca028c0539071026611646d7400f8072011401e85b3000a1e2400740538f1208ac1868dab001f25641e0872f0e621c4c3cd86450c2618ac007811d065e2ae2007c50708123bfc5d84005807a16cc22185ab0afa01143c4803904560c34029805700c20d840318c1b000a48ac34e873b1e36019c6708345068636646d682d7048a003c22f84551b621dbc6d74067888648ac34e82170dd611546d74005806632cc22f8455028a36c46d7800519c1018e4ac80630426270c10e89d480c7110c03081d90afa141c031816b068a01bc06d80670a8a117c6ee406f88be01ba031c1dd088601840a2857d00c6020c0428bf9187e30d42c786eb09fe309c36886d303e61a443a280af048902162be922b00ce1a7410b80850b1e38dc3758d00810b33ac3758dda810715f42c68593187e019c6f24063888601840a2857d00c62fe40d88137186a1164037c545186d018e221922b0d3a1a8410b857d0886019c02881450a0e117c22a80631bb638bc67b8341036242ec94f8e29000e1ada031c2170e76179c2be88770dd633e404083ef2072354a030c1d90afa141c1158dab02e205cc619803501b648ac033869d00161cec2c785931c4e386c95384b7085e21dc27d83e91c3a388c040812b163213d468f405783b2141c11583330c5a0d843228dab02e630cc3cf87a312b20474028803501b648ac34b873709fa1a841de89d5144a21840d98d130d6e3a5a029c03d08ce16ca01ec0450f1200e4115830d1b6e38944ac8361066600f4029805700c633fc037815b00c232fa037c22b1c4a018c0ec85071ade05ac12481290a1a1f944fe4063868a053c6b740618426018202bc3331c4a08ac6db85071386275410e8057187a056c0a78cbf19fe018607f86c90ee9015e0ec83331c4a018406d805700c605ac67f869d023a06c410b90bb026218ac18e8e5480a70c343c48e2506c20ccc1158db712b200e41e08d750e621ccc0ab814b02c21e6c34b8cbf19fe30f4322803b01fe18ac09a86cf0d46014c4e1806301be3a5a029c30d0f1238946ba814b19fe0d8401c8045045636dc4ac803d0afa0ccc0b08c3d07821cc43cd86450c56055c65f80ff026a1b4434882431bc60d0471681bd0d9a014c399869714ce08440638e9710c2037c35b403d845636dc01e83c10e621e6c322862914ea1d94564403d866601bc01e8a150c521514829403d9c4a30f40ad8cbf029e33fc3ba86cb1e2603fc1158db71f9e3fbc6468c9f081200f2037c1d91c4a08ac6db850700c2014401a80db00ae05ac67f811d036201bc11a8341210638b4707807705a6020c0428ac90c52415482985ef08960222042c1f5042229d43148ef30e2a39543cf87010c2a1dac2624083942a1e2c31485ef20a901be0308d6f1bc6285435286290d29015e19983450686378c3498e2c808b1e2401c86490f461cdc02289590782150c5f140458f1208ac1868a370a2a36ca01cc30d045627d432b8dab146e0d84527847d140900de129863b0d6100c63428c06802309c46ca8d8a801b381474285811ce5002e00581470019002e00683ed08723b3c6f684c91be20cfc00683ed1d9e447c786800b1abe053400684c91be210e46f68df5094a15f46768011006203e2008c0111852037c6fa806f1bd601e46ea90a905aa) (ReplayFast.packedGroup 6 0x39c69e80a117da340c690884b00ea01dc3d6853d1a7502861da80a081cf173411940a180e2033c199807500ee212c69a88f701ce03ac1a183410de9006e0b6813502321a0c31a807500ee064c00d8c9102f602841ae8d3482f701dc03a884b0b8206843d68d210a8634ea050c17b1096126476b401b80ea01dc0b68119026a064c42580a1003634ec33b8d3f03ae332431a80710a6a065c1fe8093019e0b843028d32832f0fc403a80770c4a065c19e8d34832f01dc03a8d3f23de496c6958cd10efa0fd42c08d36814304d408c816d032619dc1f8807700ea34fc0eb884b199218d40388535104e12140cb85d10c4a19847c080a113f62fb20cbc07500ee15642b0877d07ea34dc2c091931a55064e66486830c6a08cc2e68c9103ae146c387416d826a1a0c31a811902da08cc2e68f0319223d24387416d82da04d40c986830c6a198c0cd819715660a44762416d826a064c5598cc90c6a01c403980771aee3c0c65a81cf0b820edc23987eb030a320419e8edf02da10543a9860283273324341819d0cc6126c64385c115663c0a09ac193026a073c8d98ef4826b064c08c81350d0618d403a807900ee34e41198ee30e1e0b9c00c81991e062adc2ed80a109d23b620ccc07900ea01dc69c811903261a0c09a86771d4e352c0d08d231a86066429d8d48833301d403c86531a99064e08c81350d0618d403a807900ee32440c98d391a8e322411982e91d4e325c69781fb034213c46948d231a82095c1dd8806832735dc36e8ef4826b1a0c31a807900e601dc6418c6d046604d46bb8c910dba3a9c64b92aa826b1a0c31a807300f201dc641823318da3b8c38782071e92328c73d8c8f07ee108464c830d18ca14046458a47101d046603c807300ee0664138828f0326093c6418c6d1aee3c0c65a919f026a00a408c85cb0515093e664819304e20664127884b0c6a2a9c6bb8135090d093e0c9828f04e234447814193851e09c40cc807500e601dc0c981d103ae31b46358d111921064e138828f0332455c31a8c6d0326412436e80290c4a14d4039807900ee320c06684cd099249bc127877c851f21f4147429180e601dc1ae8c80851f09c40cc828f0c6a3324245848704f60a441b9884a852339845e888c90b920bba147c19900e609c403c8077190631b41ba915c849f32941278c7c84e306641c6807100ea01cc03b8271030e0d6c3358c6d034e31ac13b827310fa3b84607812709023b32138caa703320e34138412d825a2302138c4e900e601dc31a868310ce017442a884b1c562acc0b6867d1e6a3b7c19e8c8083330e3403a807900ee026c0cc86830cc601741568d391992321a137c8ff04f60ca41be83b1069109064458c751099066634181950332026c1c683370df6198c15682411552135c03c80771ad2150c70a42418a260ab41208eff21dd090603c80771ad2150470b41af8e16226a0a1cc611f221c22045c08b18a2241a086d0fb103d041e4868c74811731443f988690116228463a87250e1601cc03b8107122a3184420888711d5041e2ce88ea81171a141c183a314521fcc0c38acb01162344655837d0cf631c408685cd239503a604a80e9098e023461585b5028609245288a2f0c5a19143cc87210f2e1c6c0838387106a159452f84e909de061c7c08240820f143c3168a451472191c8e88e631af22ed494b81af020e483c3814143812a09240468c2b0aca0cdc4218f9904de050c02c426f84de2aa43d88e6084df09ec2ee86330cda174a0a1c09518560e34401826f012e04b400b804d028606ac60784830a62401a137c0950492131c046856518560e34401850f1f32210c2ee8be902de173c2ea85e704c609bc2e18271051e2cd43238af6851f139461542718bee2d8a137cb5d165e191c57842618c3e13b427484eb047a0ecc00b802e849302540468c2b0492131c12ac5650c82000a124c38d10060a9a122ce9523a21b1437841bb8f6a09d40488533130501261c687b500920d7a0b9cf81124103a683b81730c921e643cf87a30ece1a5c39b81bb1fa203a4146884f15262a5c4748974837705cc32487a30e6e1e7c34b80e91fa225320b9c50b0376254a074c4c720ee03a480c805f12a503a626390771806179c3cc879f0ece1de434b905b0c1205cc78c80e91e5e275a074c20d098e300c2f390770f321d9c3bc879f0d2e18240b985fd010e159430384d500b20bc41d3908f0d0a03a44aa850d0a2a11e2074c38b20423f0478e830501d105ce4ad828f02e507be0f7875b04ae09644b58aff07b1090e7ad82c4847b00b42ee8561047901fe03f821c845f177411781ff047b09e410e4239805e2484814421d8ba2463c2ea421b985a15146054215928608da109c1e32041072e02087fe81d3072c074420f8a76264a0f8c4551f5d077e1008bff05790756749820313b24a920e6cf0d0ed1008e0118842838310f421f802d04a906fe24491e8837b27645ff83de82c3141c0dd850f0a1625a406084e91dfe349c20483ff081a05844cd850d099e265c45886271ee106ee287850b0182102493e8ba8836f0c044c041b58b1a3ebc78141ad85c62cb20d4c8f92549067e5f58f4d1a19063e08282fd2239063631a868310c505f60be84a71b0505f66c284af1b1105de42892911aed05ce84d895a804700a401189fc815b060c1e5926702de)) (q (ReplayFast.packedGroup 6 0x1c611b8c63051202e489e402787460e2c342815904f6319c464809106fa07446ef401b823a00e2003c01b010e01cc39787850f32192400380270782151474b4027810e0bfc003c01b00e61e64322862b004e20dc00d80730f320284322862b000e01d403b89991126203c478810710ad009e04580070bb2006c039879901421914314877d0ab2189c0388e6d004e09e405485a30412102c04188a50e96121a054c01b00e61e64322854f003601cc679408b803601cc3cc808a814301cc3cc80a080e702a400380e7133201cc050c01b01421912073c0730e42006c322862b10ae31d444940a980e61c1c00d80a901171914315883680e701cc073808b000e1f04335885c81cf022c423801b011601d403b8721010e0dac30987a30e6e1fec1808cdd0a86414a039c08b0e0e021c039807711362082045c0fd01ce1c84080841301150406073810d0e4231d4080410d8e4231d400d8713065a185430981351d42022a07ec0e70e4231d400d8713000e01c407e8829021a0cb4772831710da20440458553027a106411288cf0c7a1892086c72118ea039c00d820d027a022c080c219100103f63908707003601cc03b8c6102322e9c04540e78e0e01cc03b80e701fa0404106829b1065040607e80e700361c1c0398077027a2384630883281fb039c043801b07721904209800281cf021c3d187370e26001c038827b01fa0f2c2eb8007070a0da404380e704f60834198832d023a0c5c47f9009169e0e441df81d9205e040207ec0070e26006c1c285dd00e203f433586630a1a0834026832d062e23fc0c48b650cca206207ec0870f461cdc00380fd041a0b2c310811081fb001c389801b01ce0cb430a86131d422382073c36f041a0cb418b80ab8826015c72040a9a036021a003c0070036021c1dc812f015619243cc872112061fb43df810c800f001c00d80a9200102ae0b0801a81531dec3cd80e6800f02a4003877d003601dc733841311cd02a6003877d003601dc733891080f30c8488582c10702197c64e9258809f154431e80cd0c02092c2cd8d150b464972003c0fd0f321de439087070036021c1dc812f00e2058400383ad0116050c7348aa509da01e2003c1430036021c1dc812f02c203f43cc87790e0e01c4003813b009e23ec7348aa500f313ac1068c770036021c03c807300ee226c410883f1bfa341a027c0fd0f321de400d8087077204bc31e807900ee13a452c8e690a9216fc48840078036021c1dc812f01fa1e64390863d00e20d448dc824b000e13a452c8e690ab610dc045804f0236051a003c01b010e0ee4097863d06a2001c76f91551d8d001e00d8161010e0ee403c8077000e385c7158e1302ca3dd46b483bb1c19001e00d8087077204bc1998007015202ac03c807319760d8c0b18c9518ca0e7c393813082c7006c7ac8aa511f5050e00d816101fa1e643908087077204bc03a8077062e0c840458aa5041a341c1b588468143050c00d40878036028404381438c5a18ac43d40878036021c32240a18036021c05080e71e321914314877c820f086466b408b90c231d444b40878f32028400d8087098e022c0838685051a317c768413588262242083c77900f201dc2df8caf0b7a18543be85e70036131c390807500ee1a1431d867b07220e8c1b688970df61f2a045c01b098e1e643bc872100ea01dc0458caf0b7a1df42f38107110620ec18f86850c76301c44b410780362e9c38987070232041c412411980e601dc14d408b8036131c3cc870700e601dc0458911023220fa045c01b098e022c41d8825154a1e64389820d020f3b94410408b8036131c3cc870700e601dc14c829b05fa083440a80311d5d021e00d87990e0e02840398077020e021c83b808b0ff5021e3cc80a1020e1c8404381350e3e1e643908779020e40040dc810c826b02843cc81070e421c7c3e0801b18ea3e5c400410d92b631d444f40878036021c4148c751041041e3cc81070e0e01cc03b810d0ff6424c0458820821b1e64083872118ea1e7c34b871f1806179c400905b212620a2083c72110c231d438f889681432134083882b00e601dc08687990e0e028414d41078f9a04343cc87790e420e34083801b00e209041908999058222e42dd827720021df445a8a571cd1043600d86450c5622ba083c84d10e6006c0398077021a20ac08388b502c61c2408ccba705350436439801b025e01c408c88b5021a058c3918241179622aa086c01b00ea01dc5e884131116043409e411980360234455410780e601dc0a140fd8036039e0b0864881170bf414c401b8036022c3e680e70f7601cc03b87d708121f4444d870d0f1a4502073c01b0fba03f4073801b0f961a0c1c28e9d0fad03f600d87c1020e047407e80e6821b083466b40e78fe6006e00d89070036039c444810d0f7e2282086c08b003622f4434810d108201d403b8c75020e335c390811d041a1cbc57688ea821b006c483801b00ea01dc434810d1142335c108881e821b006c07387bf1111039e00d8869003601c40738841021a228447587a7120d043600d808b117a1c1447540e78036022c45e807300ee04340d787168037022c00d80e710fa2362073c01b030e046411b84ef070e01c431a86830cc617140b98a5881430844403401b823201c403a80770c6a1a0c09a8cc902da006c6bb8f03196a) (ReplayFast.packedGroup 6 0xc841d681211cd104463228649022218a408c8be5081a251208cc64902c2141c3208f190bee435408c811b080227f413c800282370444322862b1755046632481610bee39b486a8aa503f62e22088c56502221914315864902c218a455d8f190bee1904001929510b2141c4fe8aac8223159432481610c82044408c8f1901ca000a08ccf970c92058408885f721aa41dc28386450c56184c30889bf252a3f5c197811d0ffe13e477f89bb002e24b2088c6450c5218ac086cf971415041e11384170279037e115850c81a30ce40a785e70e120342030c63d051a018428784d5020219243cf86970c0e179c60180df01510406287914480c30a34552863d00c100f61468003007a18f414681010c922f8c3d185430e6e31bc2098a928203143c55280619502018207fcf2313b9001e0038f1481fb001c35940f98166480a068c0d1073103d65f881de81e7422c09b40ed9a1e0f72019c5650116110c28b86e90b5a00cc07680f301ea135450082190602392207ac5170dd218d465486830d1e022c2218e9d1d5a178c43284031b2602c45cd81b50ab638242ff818d091e02dc9148f4d0946480c15b81ef126103ce31a8ca900661a0c0798ead12fd03ce31a8ca916bd03c673a81c90e5e44ba019c0ed0d0618d43478ca9061a00cc4f78adf14923bbc84f8716806727a431a8ca90152145c2b2822b1b66022c019915b1bc22702076c63519522a5c4e9830101da27a48ad856c81db18d46548a9713a60c04045868309aa183c4aa8785066e1d9c4ba408b8116104c2068b8681433cdc598408b80c2022c02c80a108122ec2050c059049203c407680a110220834079899902c219243cc8767073503ce58d8b3110f225c2078c0a101da3e5c4f780f101de2802078c50b141103be7cb8179126103b6050909307121a14077820d071203b2077c7c3102223f44178b0681db3a7402a40278746009c2b5408b811628145d0403980721a6c57640e7a49a3a32068c26310110186030808b01a2035e206800281a3022c5d08a5516a60bfc3aa40618142022c030898b00b216745c3406181a2035c07380ef0b3a01840768211126103be02a820d0f862bca076c7c312c9018651887c3041a0182073c81d13b9035e2058bb681a303445398a1317a60bf43a682631cea1bdc8c2823501ae2c345fa8ae917b217dc21a92b681af1d34131903116860c6c34381c317b23c6415a40d181a227a440840d1941e29b410883390f86179c6018b0681432a8c2048aae8117022c02c8413170d022e04586831e122b0c8a38ac10a26274c45b8a970602456c738408b8a2622dc3418f09228e022c05480d106022dd45b981c306360c6405040a9a17a4034524408b8a2622dc3418f09228e02a404580d716ea2924270868f15bd035e8a386831e12144c45b80a90116456c06b8a6f179e08442b640d78a26456c8a386831e1222dc054808b1cee29b4270868f160d022e04589c0815302a4068ca010d063ab449840a98a2622dc3418f09228e02a45e78b750432456c84d8bd5066e269a054c513116e1a0c784914701522dcc9358b0711e62d041c28e9d176102a60e18e7706360c648ad80a1963603e456f408b941e28440b889ee80670c0410c803301a101ce248848880d7480c07980ef1cae01ac0ae808b1af501ae901806b01de35ec07880f3193e324c82f8cc500e6247435686c30142330468540a19cae0544045c5451cb501ce7128c93051a0a548518f571b7d00ae121929a803f1a1400f80a7003e00ac31d87f50d0a186c04380730d0a0c1c1848603019e14cc33f40878a62459c33f4075803e221c02a863500561a1431d861d0cc6424c02e82b905520acc2d58bfb02c2363c12883e302ca071406b401f8d0a007c31a802b00ea058404380551f12186c313863b0b56022c050825107a5028631386450f3e1a5c178860f09aa102402c408b800e19143cf86971b86374c0b2815302be059c1f18d5d19d232dc61282f116aa06cc07f80db20aa183c6d182db095a32c2043c685045615e433140758d0a3c7402a87e70455007e0158685003e3c7431a86850c3626743318ad10f22094200fc63b0c6a0ad431e8685010e01d44f189db141a272450c8319003e0414740840d142d01d603a808b150e03b4515408b811629ac00f8a6308122972045c4e102aa2c447c48afa810f0ad404385e900e9021e2f48a1880eb2c544ad84e114f501ce1f1815707ad00ae03a80730d0a18ec31e81bd07c20f7c07a86350c3a186c8498663061e3d9479182dd05c6363c0f485df0bb201dc02a80870056062c6a79246810f0ad42ef800b08821f646e040779e163fdc0df407580ea1a1431d863d037a0f8431a85ab222e05340e340758d0a0f840f486850c7618f41ef863500ea2c444f18a870432198c2d588c51b7d01d631e84c712cd01ce342863b0c7a06f400583df05e218d431380730a5619fc2f3905517e901ce31a80730c7a1a1431d81bd17ea002a039c68507c218ec31e81bd00e601d403b800b098e021c11d8b071f122bca043c63d098e1a145078f89140101de31e863b16122b0c508863b0c6a0ad42858d8114dd01d60de8bc515fa014c50440738c7a01d42638685212618ec0398bce80eb1a1431a863b056a424c039c6350c7616ac0398e5d0f8e3b02039c6350c7616ac72e86710e51)))) (q (q (q (ReplayFast.packedGroup 6 0x1cdc66e80cb01ab150c74b40cb8192041405e8b910f461cdc3628aa5041a1f0c50e80cb1511032605e80c901aa031c54840d5802202f2065cbd1129d03260088ada817b040c5c740b58c623cec77b8ef08163177405840af802219044cc8002809f17642a986411d5e16c402740ad864e4aca053c38700ea16d40088641051a17745e8866b04f603940519293058641e42d58361118e1ebc5fd8e111926002c16881f716e2312401f822f015a08e2051c38700f6024404b826f030605fc1a44087871a0afc0dd923080ef059c0354075802204ba00fcb0514d644145e6400d856a2bac26b85b10019004600f9093003e104c0088995002201d400f813d1fee0e2c0948b0280eb1a1403a8077046e043c1d191310022094476c830e80ef007c09e80750d0a0e8c33d913123ea0e0c008812b194207f4194823080eb18ec00f80110d0a049420985791d52265200fc0110d0a007c1c58075098e01dc06480cb0756078c04380a30c763c740b08603014e19fc08e81d10349028e03a84c7003e01dc0f18685010e00441c580cb016e02f447281d1034a047478e80ae810f1a1400f80770756084c2ae8087164901de03b855d003e07a400f8011071601dc05182372182128479040af82c2029e5838ccb1581028e00f838b0d0a3c742ae8077803e07a403b801f07161a14900902107c2311c049861b1d5a021c56840938cfa133433d407780ee07a400f407787460e4403a84c7003e0e2c008868500ee026c19b8f1702c2190c3cc8ac10bf62cca043c2b100a901de00f83a300220e2c141889480eb300c1d3863d003e00443428f2100ea01dc38f8ea70622300c1d3838b0d0a34948108f231a1203ac19d4077a11e0e9c31e838b00221a1475689dd062201540e882b9034d01d600f83a70c7a0e2c008868506220f8200fc011003e0126221808a803f007c28687af147d007e4438011003e131c4d2401f8092007c1d3898d06b203b200fc98d003e221421f805906b2013603588d48093004407f401f803e131c00889a4803f0e9c6018f19003e01242cb83590699012631d8685002222140248cad003e3c641d391b519760d641b2897080931a1446d80d4803f423c4c68ed500231a1403a83891d3a01d4024801f009a0044342850d17f61ebc42880a70bd901d600880490aba01d4263895708121afc4b383d31c3d01d6024804d0022157485c863d074e300c69384e9072a01d41ac89fd082a00bc4668af880eb13a431e84950bfa11fc919813b064a0d5a024c01f0a6614c400881e9009201d4246855c80eb03cc62340498d0a007c008805f03d20e2c298804d20420f9c3db8c43074215740498b24803f01343428075003e021c05b80b5002201d400f8077010e15740f580b7213a0e2c2ee8c470122090c024408780ee42743428c4311ca19fc30d8cab1bbd01de241901324e5007e008868500ea013400f867d075602d42868f790d0a029c03a401f80ee021c1c4801e810f01d4008861b11c6037a03bc0750c36238c2868619009a00441d5867300ee3aec40580a280ef1a1403a8673185e186c471850d0d8e171c3314075a50201dc02680750022423c26380af0c36189c31d81610c861e643bc8721110e1a142918471023222ec1c88087190d02be03b8075110e423c26380110d0a19f468d8997015e42741c884c7009a004462181eb242a04742c58b3280ef01d4443908f098e0044558407580221a1403a80770bca3aa203bc48d00eb004406f804d211e131c00884e90a4a05d4291847100ee179c03a8da11dfa0584321879912ce26bc4b987210ef20c7c8b185b880ef423c2638011009a1a1433f8f1702c20e4432189671d7e25ca03ac04d09d21fd434280750756223423b860300ee033a051c22d031501de02683ab111a14947f49209205607b403b83c30b0e05a4036806a80ef1a1424b866280eb496433e86030c36021a026c3a30d0a0e0c03a867b0bce0044776882f098e3c5c02680a305e24152026c38307463bb40268a2902ca055c27c404d80ea339a008caa5009a15dc008404d8d0a15e48054011a126104c3428aa5023600442748f0b1fee01dc66c85ec80231a14552811b08261034849804d09ae083427491131eae18f41cc867103ca004428386490f321c4c4a88ee51e6e2b5208dc5791d5104665a290ad168d04363898f3712a103c673c811e81c72a941068c1701c501e65d6807908262f2203cc079056a043455d4079a4d62eb407482b500f22a9c4d1407980f22aea073ce750b0901e60738bc914d201e45b69077056a0bfc07840e794d2039c08c82b481cf29a44d1811b160201e45b68a0b05f62aec10883191cfa31ec0738391167a098c1ed8bc4823729a403c8b6d1416196c0608abb053a450203ccc5100f1020e203878e80f3020c5e482b50d0a2aec03c8a691efa2eb208cc0791575020e15a8abb01d204443cc87131416086479b871f167901e606380611601013e0418f56807b00f42a8863f0642189402791f90236295a027c03d154a104c2a8863f0642189408c83ad009e400c03c411b844a2b7201ec03d0aa218fc08887990e262a94106832d062e296420980a182221e64389820d014100f620681110f3e1a5c01e8c030bce181c6b984d50b3a253a01ec413154a190401e8a1f12a20e341128803171104662fb85d90aa2) (ReplayFast.packedGroup 6 0x140a480491d122dea024c559092a18ec0614045808a2a1402c80491466143c17f91448093143c4b380a715ae05e457a4045802204bc2da862d008a01241c986bf0c86191c5da87990f2e1c8438d885b23a24a5c7ef87028093011400880950d7e04a431686430f461cdc3cc8713012a012451e8a8d03462cca024c1490009011600880bc80670da402b40058116022402280331166012402c80050a2e3bd45b48413049a3c3428484d709aa052c5ba4033811602240198b728117011483d8004811302240198ac108260224557403380660112044c045006600140228ef50a2e02840448afd016a21fc8a38413049a016426a84d716123c34284814a8113022c2218045000a022450780a910fa2ec2054c0050252011428b80131682205c5364089808a145c3748683000a0ee4209808903ce15d405490cd1662296c4798bb2816b0284583405b8432016a050d26b008b031c05a80050142104c09e80c9071a17844638045025e15cc06540c7818e02d40648045025e04443cc876712b642d456040c7816a032402280c716e62ddc5b4862b1ee1031e05a808b018e04041808a0e818f02d405080050192011409781110f461cdc3cc87130ece20447cb820d01a62802050c0c9011602a408080b4808b02d402280a101a2277c06389d281a302d405080450192037c56f8b910f321c4c06480b5000a2a5c87d8a4908262f4409e820d01a1037e05a80a1008a2a9410680df0c5a1f0c72682350476104c0898ac281bf104c57940a1816a011407480450192283c0018b07016a2e443d187370f2e1c6c3cc87210c5a03245b985b5051a02845a086990489028600280a70169011600280c9008a03ac05a81110f461cdc3cc871301422dcc5078ac106020ef41c889b916823cdc106803917610286002804517a20282068c0c9152e3cdc58d40a188262abc05a80a10279011605a81110f461cdc3cc8713019202a4001804514920ef41c88a5f01be001451191df065a3cdc18b8a3b070e0de41408404808b032400180b502221e7c34b87990e0e0344076813d041a0112076c0b5019203b4068c0c9000602d454b80d113dd03b600181110f3e1a5c3cc8707008a037e10680de81d703242b280030aca012402c80eb041a0324002810b071a177405a8111047a1ff43cf869709aa02bc3038843002e179c0b780f681d702d408887990ece15b2064c011016b2edc04580c9016a1a145bc84d501d61e14076860e81d7104c5e98ac701c2284a064cac7168600142098bd3019229cc4438b790072083402d8a12807300e438840c988262f4c5638b4306360014073916b16f2206c5ec40b5a1c60016064897f12aa02d44b8831b0116135400289ab0a1e1924683879f041a1a5c2868e970826250407789a4800b022c26a8931060200cc4d280b512e203cc42f80eb000903ce49886830c6a110c3ef80c9134e23cc4b2835d133e19e42138e1b033e393a076c301142503ae341835d07a902d607580c912aa259405a89ab018e025205ac0eb12ca24c40028955019225fc0198683134a217c4d384e1016a25041c8838509c50016064897f126225944d48005134e00cc64289a481d703ac93589aa81d70324075899912fe058404584d5227e24c2075c08b02221e7c34b80c912fe45044a040e184321f8206fc03d1f890326628801113550256064857d0c8216ac19980951342037c20480df0c820ccc06484030afa016421e842706c2394a06fc50d041a0ccc04a87c3156103261998095019226b4199812f0f86083428685db0c8218ec20485b312750326199809512ad02f632080bc8157104c19080ab07fa062437940c1870a0c8431e86b9221502f61468002810709d48d08c5280b3030402c405b86021f8439787851436183a01cc11d0071016604180590c6a02f402d8c1918aa217c2d08597173d016e02c805b08262e2a060d26b0105016e0418c5100b6020c02c86830df603fa02dc05b00b2104c528405b80b203ac02d805901061a0c08280bd0cc603040648b17070e25e2064c0bd0d0e460c5ac87170aa61c2c34b8809232e416a060c083020a18e406480df0f0a030438983172245037e10880830d06016482d87cf0bce19ec1c89033052e363459540c98106041419083ad018232442f3905a8183084417d87870f1a1be439b8d9d0722030202dc0bd0106041402d8a2d14fa2b6c02c86830422198c4af838715a61a1c8c18aef0e2e1c2c070405b820a02f404186830cc6063c06484e1148623cc02d893c8193020c05e86830cc62a444798a89070e253a060c08304be08d442940bd80b2177c54f80bd0cc201642ef865d204a17644c38b8d046e2c843438104817b01642ef86610cba4094528408380b203ac02c80df019202f40768413083204f418280c102c20834112862b19be020c59040ed81fe016206fc0c900b202f406f81110f321c4c07680f301ff104c4c340f3846e104c09e9283164103b602c80eb88262a7a06fc0c900ea02f2064c059017a032406f81110f3e1a5c3cc8707154a083408280c5a0b6031471d40d18422034206fc0eb0aa6032406f80bd02221e64389863d154a0834196831714b22952075c0bd0192154c8ef80ca81bf02f4064855323be2874065c1070c7a2a9411288cf11950326064841315c9032605e80c9020a2e443cf87a30d2e)) (q (ReplayFast.packedGroup 6 0x12004c01b0c820044004800f0c7a005c00185d90aa62a942098f0b1eae2a0410e40178012004432084190005003e3208011007e035c004c0430022006c1c687fd001200fc02482a68013010c1c6801b0bba00443fe8eab009e014c0078d610abe158406c810b03c20022007c043071a006c2ee803d008a00cc0938097002e020c00783c8807b010c027801b00220e343fe8053008a04a400940338036010c008838d0ffa013c029803d0c8216c431e85dd1d5600cc03b812900aa3e840fc862300fe0d4c8174055871a177402a89011ade0a8400440538aa6032a027c043071a006c00887fd08120a9a022c043003601144cc80a6808b0114008864101ad011600d8043002200f4320808b007e000c02782c08087014c00d80430aa6477c02280cb007d014e20680438c8200f42aa84090b5e010c01980111e1a102402c81b7166e135471a92871ce500ae64f8eb70055011601e801b0c8200440018eaf041a00cc022814f0f0e1c240628413127d01163208011000600f400d80451536038c51340458c8200f4008800300363abc10680331de61e643cf87070d2e031449c403d80ea022400d85dd007a010c0298045002202640728bbd08aa4ada029c075010a0c941918321062e04443cc8721007a006c2ac8043132e2ec4599805301b202241c6805504c633341b581751f01022601e86410aba000a042c01b0ab218fc0434075881200f400d864100c316cc099403d807a103401f4049881200fa00dc0750092006c209813d041a018404280750c7a2584002408580ea04443cc810d12dd01867c380948037012403a81110f321c8438980110066010c3208061010a2a645be808d163a006c044408d81422d82042c07502c204443d1873719ba150c89f40618022010c4c081b70ea901260088641000601d431e8413027a2a040024033811a00cc0428237009201d40308922811b012404285530156023401f40ab881a0122046c3210c7a021e52c800480670124042808700660012045c999007d021e042804900ea022c00240498086280c04286410022102402480af0142000a042c043011a280c0468043002227c4042808713ce190420480590a1e05e40014085810a02362068413027a0834043803f02221e643898f3713c9021e0438413139d021e02189d4810b010c499407f89d213ac30f85dd00fe098202ac5dd057a021416140438022010a029c0d900a9010e029877f01d204443cc8767008625d408887990ece014c07082ec80870014055838d0bba200c19b8043064a0c8c31081110f3e1a5c2b280d9010e0bc48d08f750c1200242f3812c801f120c007404382221e643b3863d00860012029c08d00a6001205ad08b04f9014e31e81110f321d9c02940ab80220952054c5230009024617c813880a7349c201841513f6010e05a8566803b00144d88091003a2d240608b7f159a02ac0218393162218f434085e7018629dc05e805305fe2f7480a8c6f02ea02a48d240c3815600745a480c116fe010c1c98b110c7a3354566891709d2401c5dd8039082a11ec765802e81572eec055801d169203045bf8acd1d5a00e433384e9082a3e82055c01d169203045bf8acd14ee02ac05ecbbb122e23a2055cbdd05d6285a048cacd003a2d2418d80c116fe245c1c880430cde2eec75688e914ee2f741b387210e5e45c41de4043803a2d240608b7f159a2eec2049015200e05d4554823f0b16076408e80aa803b405c00e80bd0cde3ab45dd401d8086245c1c380bd030e1f6c00e821506fa188c194827f11a232ac29880cf0122431c1ad40c1891a2eea05ec043046d02d62a48a5881572aac0d5838d000502a639286970a86182a029c0050e661a5c06a8acd0e6a1d7c39787210e262d24146831b1e72047427484f91776141c20480590a8e14ac80a88e302ea2c3c1b54043959a014c53b80a916fe001427787bf1622010c3978713109204740a4404385fe061c1c38c6f077a07641c8804310dd014e48b80e5014626640ac82b502822c441b08053142d02a638f8b11159a02ac31d80a881571a1438f8b1107462b3433d85f701530ad42708a168127028c7304089975616d431e828d15622eec46e8b33022200440b0862b0f7a0c6c3cc8b6119be04742aa8bb10eaa1c84133820d00763bfc178830106061ee40ba90051176098c1348391072e0eec7a782bb0446024c0ca80910dce13746438ff5011102861c2863d149a0eb48858277000a47e419087db031229643d584030ac502562b980c0811747e405580c0811305f407e406b80d6016426a808916d62a545ae89ed01c21e1430782f1148e25f42088cbd03f60362044c41316b9006e79b8f39041a006a035c40916b9015e33186690c4901369458da10509007e00f8abe807f015c044803f00ea013402491df119e3cc42bb806a81130124209801109ae012402b8577080e190402c812f011602840548089012902a6024812f0c82135c02b85770ae615e402c8b3b012902863208577080e2d5c20e809586c22352045c049025e135c02b8577080e15cc2bc80590ed22cec04488a51f3502267678595098623d2026c04900ae15dc203808909ae01d42a9864100b207ec51a804d00220d82044c4130091015e552804981d20116008804516d600440228ae10c5a016428786430f3e1d2404a812f0252) (ReplayFast.packedGroup 6 0x2732029c04f0c1e42bc3c3404f808a1024027825b025224b2027c045009e000c8a3803917ee3fc40ff87af211638143268000809f03740228049009a13d401ec003007205142d2864d0a2614b422a8d9f1c0237e4678803509fe00f2026d26b000501268fd8002808b000c01c8ccf0ca603ba021c01700d500fe01c825902b6316a01ec0650e56025a01dc03500d100e6880800280631e94001402f802e000c1c2805d1d3a13e431184eb09da3e6420d81cb008e00840d5816b004e40ec0e9827321b5007e016892104ee4a92004cfb10011007600f892a8037039c1ec401798a2000a009c003228e135a003c0030caa18dc06740038006001a008c07d0039000e209800280133b2407640059e7242bc38b87870eba181c2b385e71e0d000e0048007081200bc06480030022001406f8016800b00140178007081216a40018f0d1ca6013404d838d104614da008c007081200bc0018f0d0b520324002809501be18bc00480750022022c2a58e530026083400d85830ee21ddc3b387130e6e034c026401b800e179c2f4801b252a012402688231395004e0038409005e0324002809501be16a40018f0d1ca6002403a8f25009a04744118012802f01340038011011a01ac00b8038805f18ec0038409009a000c0178061003500be2da8007000a003c02782e4804f188c5a792af06fd000e0018011800e221c0178413002208dc0264011802218ec0178685000e221c119801b081208ac06385b31b5200f4017801b000e221c06380090812426c3b387850eda1c64008863b0d0a08cc11585b31b520314669804500a60e9c01380e10c1900be00388870812004409980310b65007e20788ce80230044209800680230324004854b0b56001c2048887018e08ac2b487670f0a007c008803f01c2421a00fc0c7045601bc7868dc880230324004854b000e221c2b4876d0e32102479b8403087a372406f801f0e3e0252006c00f1d95001e0038685009a0e2c790805f03d204a45929201034a003c06880cb1f9621d418a8251075200dc01d908101763e6c0088579080e17642b88575005e01c410585990c060032008c0070d0a01345928129071607a40d280d1001e3f2c7908875062a09441d480110077003c37d800b15520304054402b83220352003c0d7000e022403f802b0726010c055916e800f035c02a80830086036405584d700fe021404c802b000e032478680df1cde393c1aa8e72800f03643078f690f0a1e1c3c681dd03b61c4c3a38737001e3ce4075805901222af401d80e91712001c02d800880ab010c055808500563cdc38b869701ae183a021c08500fe1034004805b0085009e2f385e9004e19ea015c055000b001402640278c76032200ec08101a9004605585b309ae031c1158dce800b001411b8387100602f400780d5015a3e040618c0c800b02f4002838701361fba002c01d017a00142da800f0021002e03d8c14800b00141468387003617740728093133209ec05180f50b56422c94980271e9a0d840058e1119260b440fb8b71189200ac3ce806d075e015a06bc07f0602010a002cbd108260e1c05e9025000a19bc1bd8623002320c406a4005817a0e1c06b8011000a02041fd8f810471035e05e80d681e302a406a811710a1019e03380d481df003c27c40ed801e02a2034c44300d101962218064812f110c04b4059889a0162075c44f00b103a6211805881cf111402c40e388920162070c4d500b1037e213805881b3142402c40058a4a001206bc52700090356294800481a3060400240c3890a0012060c531000902f60c38004815f16940da40a783b2083a039c4bb00e5028608b817680ef0fb40f8405787ca1c72026c04d0012104c03b404d809a032406080a100ee029c02b80bd1cb2030a02bc4030bc613a4409883d070a035400c8029064e09dc67781a900ae07fc66140a78aca013406480c100ee102402c80a11a4e02bc10f8e75205a1e143b687191e6e02f435e8ff90035013606080770142125400d80d1015e104c004804d22d60c6c05e404d81a202bc03b80a1092a006c06084e9043e3d74398878722d60c5c8f6804d1fa2029a068c0770142035c06880bc81af100c2f1863b09d220f41c280d5064e425a06ac41501e219bc66340d180ee0284060831b092a006c0618413180a0022067c1cd00b1013e76580d8808b2ba479b804e807b00f4132804481970614002401da02e0012004c0090039007e004801e801b0024006406f801201ba064c0090569031e0048656818b00248c040c3801224da060c00912b902f60048976815f00244a440ab80122baa053c0091309028600489aa8133002447640978012144204ac009167d02360048abe8117002458f408980122bea042c0091569020e0048bae80ff00245b340778012267203ac009151d01560048b3880a70024520404f80122b62024c0091145011600489ea80870024503403f801228aa01ec0091391006e004801b136900ce2f0883c8037002401f8b83007a256c0218a7b003600cc58a851921d60072021c009007e2e0c01e8b4d12b6006c58a8705178100fe0048bc100121a1401e8b4d12b61674756801d14f6087c585403d800a04a40a4401b803600ce00484131781006e0048b4d12b618f400e8005178213a40738a7b05ca005e1068b0a80233354002400f89d2))) (q (q (ReplayFast.packedGroup 6 0x60018005002e002c02680950b5a003c024855b012200c4034872d00460284016859f02d617fc01e8001000d002e02480530396002c9014031809a01a4018872d006a010420d8025240500d602680690e5a00d4007803100de01240028023012a024404c8017005a02842ad816b0b3e0004052812909ea180401288550b0e017c15d809b013e035201ac0950b5a00c6026806900de0194204808908ce001400b801d005200b4004816b023a04a4496803104322c2c4b74031809a37fc03087130e5e1c5c34b806906023cec1c88f288057075401c402180da00e200ac0510071003e01c8157007200ac02b805900423e6400a805109f2003c3ff4021809a00e4015805100b201c40ab800509f2219474e8017004226ec15c82ab01224372015c03902ca01f2007c0470041001e26f8006800b003c0158005081a2544040899700b624b2002c02b0092135c0708005023a03ba015c02508120384018811d000a3ae401584de806300e420480252406003c04e80490826008c01d84f90c36025401685ad004205aa012c40900920092016c06f09a5003e024800f201d00ae2608082804b02cc00589fc8007000c02f400b801603bc0ad8030801701f4026800b004a104c26b4025816e00c40148009006a004608e801a801716b4016800b00fa01ac32e804f00560c8c3118025007e022c02c8009016e00a409f80d50126124c008402d804a02dc7c2402b801600fc2f1807d00b208ac005803f0bb6178c05c8025050e01f408a802a804b002c01f80370cc2009401480190c9e01ac01689211232189491f8c9d00fd00de01b803f80fa01647cc403780d6002c03e8059004a00a400c864f005a178c2ed80371242021a01bc0b7017201741438c108017002c016802500520064327806b13f6021a005c00f001500d609f8092805701641158025005200643278091011e2ca4105400b804a006401691ed124201bc0058663010a01d2008c009005203ec55481290055002e018800900fa00a405b813f01260474037806b005a47b400880b9006e4adc765907f001600fc039801b81c20012005c0bb016e02e40058fd4802302ec90e4007800e006c4b540098062055c07740078fe20f640718228800b004401a8039008a056c0af806f000e00e4036804502ae00d40ad84f5001200146108d57014e038c7d88dc4800b011427a803501b2010c01c806d000a055c01d815b00aa018c071825d009638bc2c981c080c7304c61b8257077630b48728c4a80ab011427a803501b2010c094803900da00140ab81450076056c1788a6100962ff410d896312a6212419a8fa28097038c12c8d631bf214ec03b8e02802300e401a804502b6057c037800700da001401d8c5709ea00246e5825d04b238f45308e00801315dc44e4005807201140af803502b601bc003806d007a048c094800f00220024496841300c624cc2d691ed040a0c9c0028928807f019c078403d8252249201ac0450072056c01a8045007a00fc5fe403d806a00f4022806518ae023460981290a763164037807b00f2313427f892e807b00d4022804b00aa00f203cc4c91f2500f601f8bfd011a00f4609403f828a00e201ec065185a01e401e8f930992132c041403d985a103401c805700f600fc32e865f007a308203ccc57189a11bc27f8057012e01e43ab823b042e1baa046c15700710156022805382b600e2025c039008a056c0228035081a00e45fb805318b601b402b80550072080c8418035186e019462b8409008a0d145fe808d017e02e406682472296313427f804b01462c9c7f982ba811b00e402284f5068d014e206803917ee00ec16f8bff040201ec32e865f00a602341614003835a000a00bc0170169028e00b8b9c814302bc001409b8142000a04cc003002e02c204acd7f0005024e00b92368043000c00b80208123000c00b8b9a811f005c4568002811b005c7ba408b802e1aea044cf730005021677a800281073c0c0014081802e25ea03fcd77000501f6374800280f73c240014075802e0e3a038c651000501be341800280db1934001406b8c6e000a034c63500050196289800280c3005c5b0405f802e0c4a02ec017076d01662d0800280af16940014053802e0c32028c6530005013e32c80028093145c001403d80063fc43d7908b03fe198c3258000806b00d4024403b86ba000a01ac003009e011401c803b06ba000c2d285a700721944326814502ae015c6788d6301b606c401a889d007900d600b8ddd061a00d45d282af0cc500d600b86231bba0c3414680db16de3d340288053006a019434e86a10dfe01746eb805903ea2f0c04783631cc23d2c41c82d51c0d0176151829f0cc501666fb8623051a375c95281f505a6487c135826d1a6216d436e847310721e847014057800616942d380390c9a01445ff8bf72106497c29689d904a636c467d8d051c860b1c01a8d7d00ca1a7407e84b3097238e41f88e3e80ab13d429640539b3e2ffc6d8403b809e00ec029800304b216942d3804d1c92134454240538076096402780548077000c2d285a7009e00ec0298055a2121e14307405393ae27548b2902c8077014c36f869f0075014e00b800303e600d42d380390ca6013c029822313e20a341868f690a8238f2029c003002e07cc01a80390ca6013c0298221051a0c3471e801710d6) (ReplayFast.packedGroup 2 0x265a003c015000601342d68005002e0004037802f023a219426b801a8007000403780330009000604a8001081a104c0098011002a03ba000c04d00d201bc018800100ca10240448467000a005c004801d005200b40b5812912a1000602680690092001404a80170b5a003c0058001016e009408480a502d5)) (q (ReplayFast.packedGroup 1 0x7c0e9800d025200240b5400d8002005400380030042001400b801d009a09dc193806f070a01ec0158409001a009c10584f90a9204744a8892d18d2) (ReplayFast.packedGroup 0 0x254000846701f2002a000c015000601340008007000a005c00e80190052))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27811 : (runProg 6 (evenMask 217) (s27811,get4 s27811 0) p27811).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1.H2 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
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
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3919 := (m.poolC true [28] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4198 := (m.poolC true [21, 28] [2] 1 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 37] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4522 := (m.poolC true [37, 44] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4529 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4538 := (m.poolC true [37, 52] [2] 1 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h28 h30 h46 h48 h52 h54 h56 h64 h76 h84 h90 h98 h106 h107 h110 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u34 := (R u98 Z1712 98)
  have u42 := (R u106 Z2136 106)
  have u112 := (R u48 Z2454 48)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u63 := (R u127 Z3211 127)
  have u45 := (R u62 (R u48 (R u46 Z2351 46) 48) 62)
  have u38 := (R u62 (R u48 (R u46 Z2362 46) 48) 62)
  have u14 := (R u62 (R u48 (R u46 Z2364 46) 48) 62)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s27811 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4135 u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z849 65),(R (R (R Z5140 u38 38) u45 45) u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u98 Z1741 98),Z6761,(R u98 Z1741 98),(R u98 Z1741 98)⟩,⟨(R u127 Z2869 127),Z7623,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4346,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1067,(R (R Z5318 u90 90) u107 107),Z1067,Z1067⟩,⟨Z1908,(R Z6972 u28 28),Z1908,Z1908⟩,⟨(R u127 (R Z3263 u125 125) 127),Z7845,(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4634 u45 45),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u56 Z1200 56),(R Z5476 u107 107),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨Z2207,Z7247,Z2207,Z2207⟩,Z3519⟩,⟨⟨Z629,(R Z4985 u14 14),Z629,Z629⟩,⟨(R Z1499 u125 125),Z5645,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2632,Z7458,Z2632,Z2632⟩,Z3824⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4191 u90 90),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z885,(R (R Z5199 u90 90) u107 107),Z885,Z885⟩,⟨Z1768,Z6801,Z1768,Z1768⟩,⟨(R u121 Z2962 121),(R Z7693 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z296,Z4415,Z296,Z296⟩,⟨Z1105,(R (R Z5354 u90 90) u107 107),Z1105,Z1105⟩,⟨(R u98 Z1969 98),(R Z7020 u52 52),(R u98 Z1969 98),(R u98 Z1969 98)⟩,Z3353⟩,⟨⟨(R (R (R Z462 u12 12) u14 14) u42 42),Z4714,(R (R (R Z462 u12 12) u14 14) u42 42),(R (R (R Z462 u12 12) u14 14) u42 42)⟩,⟨(R u121 Z1274 121),(R Z5521 u38 38),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2339,Z7295,Z2339,Z2339⟩,Z3591⟩,⟨⟨Z692,(R (R Z5023 u14 14) u107 107),Z692,Z692⟩,⟨Z1580,(R Z5685 u45 45),Z1580,Z1580⟩,⟨Z2694,Z7497,Z2694,Z2694⟩,Z3863⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z4247,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨Z940,Z5233,Z940,Z940⟩,⟨(R Z1817 u107 107),(R Z6841 u28 28),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z3071,(R Z7725 u52 52),Z3071,Z3071⟩⟩,⟨⟨(R u71 Z326 71),(R Z4478 u107 107),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1126,(R (R Z5391 u45 45) u90 90),Z1126,Z1126⟩,⟨(R u71 Z2013 71),(R Z7130 u28 28),(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3413⟩,⟨⟨(R u76 Z573 76),(R (R Z4929 u14 14) u45 45),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1372,(R Z5560 u45 45),Z1372,Z1372⟩,⟨(R u48 (R u46 Z2467 46) 48),Z7347,(R u48 (R u46 Z2467 46) 48),(R u48 (R u46 Z2467 46) 48)⟩,Z3647⟩,⟨⟨(R u7 Z725 7),(R (R Z5065 u45 45) u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5748 u38 38),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2748,(R Z7530 u28 28),Z2748,Z2748⟩,(R (R Z4059 u14 14) u90 90)⟩⟩,⟨⟨⟨Z141,(R Z4291 u90 90),Z141,Z141⟩,⟨(R (R Z996 u28 28) u52 52),(R Z5262 u38 38),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u98 Z1857 98),Z6896,(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R u126 Z3208 126),Z7777,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4531 u38 38),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1163 71),Z5437,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z2082 u112 112) u120 120),Z7204,(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,Z3469⟩,⟨⟨(R u76 Z589 76),(R (R Z4955 u14 14) u38 38),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5602 u38 38),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u121 Z2551 121),Z7416,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3763⟩,⟨⟨(R u76 Z785 76),(R Z5097 u84 84),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1655,Z6714,Z1655,Z1655⟩,⟨(R u126 Z2816 126),Z7585,(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R Z4098 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4142 u84 84),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z856 65),(R (R (R Z5157 u45 45) u84 84) u107 107),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u106 (R u98 Z1749 98) 106),Z6779,(R u106 (R u98 Z1749 98) 106),(R u106 (R u98 Z1749 98) 106)⟩,⟨(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),Z7627,(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨(R Z270 u38 38),Z4363,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1074,(R Z5328 u90 90),Z1074,Z1074⟩,⟨Z1920,Z6985,Z1920,Z1920⟩,Z3317⟩,⟨⟨(R u65 Z415 65),(R Z4644 u45 45),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1222,(R Z5483 u45 45),Z1222,Z1222⟩,⟨(R u48 Z2247 48),(R Z7253 u28 28),(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3530⟩,⟨⟨Z644,(R (R Z4993 u14 14) u107 107),Z644,Z644⟩,⟨(R u126 Z1541 126),(R Z5657 u38 38),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2642,Z7474,Z2642,Z2642⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4199,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5204 u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1779,(R Z6808 u28 28),Z1779,Z1779⟩,⟨(R u57 Z3020 57),Z7698,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4426 u38 38),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1109,(R Z5359 u90 90),Z1109,Z1109⟩,⟨(R u7 Z1984 7),(R Z7029 u52 52),(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3372⟩,⟨⟨(R u106 (R u76 Z479 76) 106),(R (R Z4907 u14 14) u84 84),(R u106 (R u76 Z479 76) 106),(R u106 (R u76 Z479 76) 106)⟩,⟨(R u121 Z1280 121),Z5527,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2346 u110 110) u125 125),Z7314,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3610⟩,⟨⟨(R Z703 u110 110),(R (R Z5032 u14 14) u45 45),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R u127 Z1588 127),(R (R (R Z5717 u38 38) u45 45) u107 107),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R Z2713 u120 120),(R Z7510 u52 52),(R Z2713 u120 120),(R Z2713 u120 120)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4260 u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z958,(R Z5239 u45 45),Z958,Z958⟩,⟨Z1827,(R (R Z6846 u28 28) u52 52),Z1827,Z1827⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z7734 u28 28),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z330 71),Z4490,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1132 7),(R Z5403 u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2021 71),Z7154,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3422⟩,⟨⟨(R u76 Z577 76),(R Z4935 u14 14),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1379,Z5575,Z1379,Z1379⟩,⟨Z2507,Z7384,Z2507,Z2507⟩,Z3656⟩,⟨⟨(R u71 Z739 71),(R Z5071 u84 84),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1637,(R Z5802 u107 107),Z1637,Z1637⟩,⟨Z2757,(R Z7550 u52 52),Z2757,Z2757⟩,(R Z4066 u14 14)⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z4307 u90 90),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1041,(R Z5280 u107 107),Z1041,Z1041⟩,⟨Z1861,Z6918,Z1861,Z1861⟩,⟨(R u127 Z3244 127),Z7788,(R u127 Z3244 127),(R u127 Z3244 127)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4546 u38 38),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1171 71),(R Z5446 u45 45),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z7213 u52 52),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,Z3489⟩,⟨⟨(R u76 Z593 76),(R Z4961 u14 14),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5617 u45 45) u107 107),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z7428,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3778⟩,⟨⟨(R u76 Z796 76),(R Z5111 u84 84),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1659,Z6733,Z1659,Z1659⟩,⟨(R u56 Z2826 56),(R Z7590 u28 28),(R u56 Z2826 56),(R u56 Z2826 56)⟩,(R Z4103 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4158 u45 45) u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z875,(R (R Z5167 u45 45) u84 84),Z875,Z875⟩,⟨(R u98 Z1754 98),Z6786,(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨(R u57 Z2939 57),(R (R Z7650 u28 28) u52 52),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z287,(R Z4379 u38 38),Z287,Z287⟩,⟨Z1079,(R Z5340 u90 90),Z1079,Z1079⟩,⟨(R u98 Z1951 98),(R Z6996 u28 28),(R u98 Z1951 98),(R u98 Z1951 98)⟩,Z3326⟩,⟨⟨(R u65 Z424 65),Z4679,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1232 u120 120),Z5497,(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R (R Z2266 u12 12) u42 42),Z7273,(R (R Z2266 u12 12) u42 42),(R (R Z2266 u12 12) u42 42)⟩,Z3563⟩,⟨⟨Z650,(R Z5000 u14 14),Z650,Z650⟩,⟨Z1553,(R (R Z5672 u45 45) u107 107),Z1553,Z1553⟩,⟨Z2647,Z7483,Z2647,Z2647⟩,Z3835⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4210 u38 38),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z915 u90 90),(R Z5214 u45 45),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1790,(R Z6816 u52 52),Z1790,Z1790⟩,⟨(R u57 Z3033 57),Z7714,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4438 u45 45),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1114,(R (R Z5367 u38 38) u90 90),Z1114,Z1114⟩,⟨(R u7 Z1992 7),Z7078,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3378⟩,⟨⟨(R Z514 u12 12),(R (R (R Z4913 u14 14) u45 45) u84 84),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z5534 u38 38) u45 45),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u127 Z2441 127),Z7327,(R u127 Z2441 127),(R u127 Z2441 127)⟩,Z3616⟩,⟨⟨(R u7 Z710 7),(R Z5045 u14 14),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u127 Z1595 127),(R (R Z5726 u38 38) u45 45),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R (R Z2717 u84 84) u120 120),Z7517,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,Z3927⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4266 u90 90),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z967 u84 84),(R Z5247 u38 38),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u98 Z1845 98),Z6866,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨Z3115,(R Z7750 u28 28),Z3115,Z3115⟩⟩,⟨⟨Z334,Z4495,Z334,Z334⟩,⟨(R u7 Z1141 7),(R Z5413 u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2030,Z7167,Z2030,Z2030⟩,Z3428⟩,⟨⟨(R u76 Z581 76),(R (R (R Z4941 u14 14) u38 38) u90 90),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1390,(R Z5589 u107 107),Z1390,Z1390⟩,⟨(R u121 Z2535 121),Z7400,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3665⟩,⟨⟨(R u71 Z746 71),(R (R (R Z5079 u84 84) u90 90) u107 107),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1642,(R Z5824 u45 45),Z1642,Z1642⟩,⟨(R Z2767 u125 125),Z7561,(R Z2767 u125 125),(R Z2767 u125 125)⟩,(R Z4075 u14 14)⟩⟩,⟨⟨⟨Z194,Z4318,Z194,Z194⟩,⟨Z1050,(R Z5288 u45 45),Z1050,Z1050⟩,⟨Z1871,Z6941,Z1871,Z1871⟩,⟨(R u127 Z3254 127),Z7824,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4599 u107 107),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1182,(R (R Z5455 u38 38) u107 107),Z1182,Z1182⟩,⟨(R u121 Z2128 121),Z7222,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3500⟩,⟨⟨(R u76 Z597 76),(R (R Z4971 u14 14) u45 45),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨Z1479,(R Z5623 u107 107),Z1479,Z1479⟩,⟨(R u98 Z2592 98),Z7440,(R u98 Z2592 98),(R u98 Z2592 98)⟩,Z3786⟩,⟨⟨Z811,(R Z5121 u84 84),Z811,Z811⟩,⟨(R u98 (R u65 Z1694 65) 98),Z6744,(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩,⟨(R u56 Z2832 56),(R Z7594 u28 28),(R u56 Z2832 56),(R u56 Z2832 56)⟩,(R Z4114 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4171 u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z879,(R Z5188 u84 84),Z879,Z879⟩,⟨(R u106 (R u98 Z1758 98) 106),(R Z6791 u52 52),(R u106 (R u98 Z1758 98) 106),(R u106 (R u98 Z1758 98) 106)⟩,⟨(R u121 Z2955 121),(R Z7683 u52 52),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z292,Z4402,Z292,Z292⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5346 u90 90),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u98 Z1957 98),Z7016,(R u98 Z1957 98),(R u98 Z1957 98)⟩,Z3339⟩,⟨⟨(R u65 Z431 65),Z4695,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u57 Z1239 57),(R Z5510 u38 38),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u76 Z2288 76),Z7283,(R u76 Z2288 76),(R u76 Z2288 76)⟩,Z3570⟩,⟨⟨Z683,(R (R Z5007 u14 14) u38 38),Z683,Z683⟩,⟨Z1558,(R Z5678 u107 107),Z1558,Z1558⟩,⟨Z2660,Z7490,Z2660,Z2660⟩,Z3859⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4222 u45 45),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z922,(R Z5224 u38 38),Z922,Z922⟩,⟨(R Z1813 u107 107),Z6835,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u121 Z3048 121),Z7718,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z321 71),Z4455,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1121,(R (R Z5384 u90 90) u107 107),Z1121,Z1121⟩,⟨(R u7 Z1997 7),(R Z7097 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3386⟩,⟨⟨Z519,(R (R Z4921 u14 14) u90 90),Z519,Z519⟩,⟨(R Z1364 u28 28),(R Z5540 u38 38),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u48 Z2459 48),Z7337,(R u48 Z2459 48),(R u48 Z2459 48)⟩,Z3620⟩,⟨⟨(R u7 Z719 7),(R Z5060 u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1606,(R Z5739 u38 38),Z1606,Z1606⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7524 u28 28),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,(R Z4054 u14 14)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4280 u90 90) u107 107),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z973,Z5253,Z973,Z973⟩,⟨Z1850,Z6875,Z1850,Z1850⟩,⟨(R Z3120 u122 122),(R Z7763 u28 28),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4523 u38 38) u45 45),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1148 7),Z5429,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2078 u112 112),Z7195,(R Z2078 u112 112),(R Z2078 u112 112)⟩,Z3445⟩,⟨⟨(R u76 Z585 76),(R (R Z4947 u14 14) u90 90),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u76 Z1426 76),Z5594,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u121 Z2544 121),Z7407,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3729⟩,⟨⟨Z758,(R (R Z5084 u84 84) u90 90),Z758,Z758⟩,⟨Z1650,(R Z5833 u45 45),Z1650,Z1650⟩,⟨(R u126 Z2803 126),(R Z7578 u28 28),(R u126 Z2803 126),(R u126 Z2803 126)⟩,(R (R Z4080 u14 14) u38 38)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4334 u107 107),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1056,Z5305,Z1056,Z1056⟩,⟨Z1900,(R Z6961 u28 28),Z1900,Z1900⟩,⟨(R u127 (R Z3258 u125 125) 127),(R Z7835 u52 52),(R u127 (R Z3258 u125 125) 127),(R u127 (R Z3258 u125 125) 127)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4626 u45 45),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u56 Z1191 56),(R Z5460 u38 38),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R (R (R u106 Z2185 106) u110 110) u122 122),Z7242,(R (R (R u106 Z2185 106) u110 110) u122 122),(R (R (R u106 Z2185 106) u110 110) u122 122)⟩,Z3510⟩,⟨⟨(R (R Z621 u14 14) u45 45),(R Z4979 u14 14),(R (R Z621 u14 14) u45 45),(R (R Z621 u14 14) u45 45)⟩,⟨(R Z1495 u125 125),(R Z5630 u45 45),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u98 Z2605 98),(R Z7448 u28 28),(R u98 Z2605 98),(R u98 Z2605 98)⟩,Z3803⟩,⟨⟨(R u65 Z840 65),(R (R Z5129 u84 84) u107 107),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1701 65),Z6753,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2863,Z7613,Z2863,Z2863⟩,(R (R Z4126 u84 84) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4136 u84 84),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z851 65),(R (R Z5142 u38 38) u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u106 (R u98 Z1743 98) 106),Z6764,(R u106 (R u98 Z1743 98) 106),(R u106 (R u98 Z1743 98) 106)⟩,⟨(R Z2874 u120 120),Z7624,(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨Z247,Z4347,Z247,Z247⟩,⟨Z1070,(R (R Z5319 u45 45) u90 90),Z1070,Z1070⟩,⟨Z1911,Z6976,Z1911,Z1911⟩,⟨(R u127 (R u126 Z3291 126) 127),(R Z7846 u52 52),(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩,⟨⟨(R u1 Z395 1),(R Z4635 u45 45),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u56 Z1202 56),(R Z5477 u107 107),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨Z2210,(R Z7248 u28 28),Z2210,Z2210⟩,Z3522⟩,⟨⟨Z631,(R Z4986 u14 14),Z631,Z631⟩,⟨(R u126 Z1530 126),Z5648,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R Z2634 u52 52),Z7468,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3826⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4194,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z887,(R (R Z5200 u45 45) u90 90),Z887,Z887⟩,⟨Z1770,Z6802,Z1770,Z1770⟩,⟨(R u121 Z2963 121),(R Z7694 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z304 7),Z4416,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1106,(R (R Z5355 u45 45) u90 90),Z1106,Z1106⟩,⟨(R Z1974 u110 110),Z7024,(R Z1974 u110 110),(R Z1974 u110 110)⟩,Z3355⟩,⟨⟨(R u106 (R u76 Z470 76) 106),(R (R Z4904 u14 14) u84 84),(R u106 (R u76 Z470 76) 106),(R u106 (R u76 Z470 76) 106)⟩,⟨(R u121 Z1276 121),(R Z5523 u107 107),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2342 u110 110) u125 125),Z7301,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3593⟩,⟨⟨(R Z700 u110 110),(R (R Z5024 u14 14) u107 107),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u127 Z1583 127),Z5696,(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨Z2695,(R Z7499 u52 52),Z2695,Z2695⟩,Z3864⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4254 u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z941,Z5235,Z941,Z941⟩,⟨Z1818,(R Z6843 u28 28),Z1818,Z1818⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z7726,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4480 u107 107),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1127,(R (R Z5392 u45 45) u90 90),Z1127,Z1127⟩,⟨(R u71 Z2016 71),(R Z7132 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3415⟩,⟨⟨(R u76 Z574 76),(R Z4931 u14 14),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1373,(R Z5564 u45 45),Z1373,Z1373⟩,⟨(R u48 (R u46 Z2469 46) 48),(R Z7356 u28 28),(R u48 (R u46 Z2469 46) 48),(R u48 (R u46 Z2469 46) 48)⟩,Z3649⟩,⟨⟨Z728,(R Z5067 u84 84),Z728,Z728⟩,⟨Z1633,(R (R Z5790 u45 45) u107 107),Z1633,Z1633⟩,⟨Z2749,(R Z7537 u52 52),Z2749,Z2749⟩,(R (R Z4060 u14 14) u90 90)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4294 u90 90),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1023,(R Z5266 u38 38),Z1023,Z1023⟩,⟨(R u98 Z1858 98),Z6910,(R u98 Z1858 98),(R u98 Z1858 98)⟩,⟨(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),Z7778,(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4535 u38 38),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1165 71),Z5439,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2083,(R Z7205 u28 28),Z2083,Z2083⟩,Z3471⟩,⟨⟨(R u76 Z590 76),(R (R Z4957 u14 14) u107 107),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1447,(R Z5603 u38 38),Z1447,Z1447⟩,⟨Z2556,Z7418,Z2556,Z2556⟩,Z3764⟩,⟨⟨Z787,(R Z5100 u84 84),Z787,Z787⟩,⟨Z1656,Z6716,Z1656,Z1656⟩,⟨(R u126 Z2818 126),(R Z7586 u52 52),(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R Z4099 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4146 u38 38) u84 84),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z859,(R (R Z5160 u84 84) u107 107),Z859,Z859⟩,⟨(R u98 Z1750 98),Z6780,(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨(R (R u56 (R Z2902 u54 54) 56) u64 64),(R Z7633 u28 28),(R (R u56 (R Z2902 u54 54) 56) u64 64),(R (R u56 (R Z2902 u54 54) 56) u64 64)⟩⟩,⟨⟨(R (R Z271 u14 14) u38 38),Z4371,(R (R Z271 u14 14) u38 38),(R (R Z271 u14 14) u38 38)⟩,⟨Z1075,(R (R Z5329 u38 38) u90 90),Z1075,Z1075⟩,⟨Z1921,Z6986,Z1921,Z1921⟩,Z3319⟩,⟨⟨(R u65 Z418 65),Z4674,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1229 u84 84),(R Z5484 u45 45),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u48 Z2248 48),(R (R Z7255 u28 28) u52 52),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3531⟩,⟨⟨Z646,(R (R Z4994 u14 14) u45 45),Z646,Z646⟩,⟨(R u126 Z1542 126),(R Z5658 u38 38),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2644,Z7475,Z2644,Z2644⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4203,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z5206 u90 90),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1782,Z6811,Z1782,Z1782⟩,⟨(R u57 Z3021 57),Z7701,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4427 u38 38),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1110,(R Z5361 u90 90),Z1110,Z1110⟩,⟨(R u7 Z1986 7),Z7030,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3373⟩,⟨⟨(R u106 (R u76 Z481 76) 106),(R (R Z4909 u14 14) u84 84),(R u106 (R u76 Z481 76) 106),(R u106 (R u76 Z481 76) 106)⟩,⟨(R Z1282 u90 90),Z5528,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2401,Z7320,Z2401,Z2401⟩,Z3613⟩,⟨⟨(R Z704 u110 110),(R (R Z5034 u14 14) u45 45),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R u127 Z1589 127),(R (R Z5719 u38 38) u107 107),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z7512 u28 28),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,Z3881⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),(R Z4262 u90 90),(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨Z961,Z5241,Z961,Z961⟩,⟨Z1836,Z6851,Z1836,Z1836⟩,⟨Z3104,(R Z7737 u28 28),Z3104,Z3104⟩⟩,⟨⟨(R u71 Z331 71),Z4491,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1135 7),(R Z5404 u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2022 71),Z7158,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3424⟩,⟨⟨(R u76 Z578 76),(R (R Z4937 u14 14) u90 90),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1386,Z5579,Z1386,Z1386⟩,⟨(R u57 Z2509 57),Z7385,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3658⟩,⟨⟨(R u71 Z740 71),(R (R Z5074 u84 84) u90 90),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1638,(R Z5803 u107 107),Z1638,Z1638⟩,⟨Z2758,Z7557,Z2758,Z2758⟩,(R Z4067 u14 14)⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4314,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1044,(R Z5283 u107 107),Z1044,Z1044⟩,⟨Z1862,Z6920,Z1862,Z1862⟩,⟨(R u127 Z3245 127),Z7791,(R u127 Z3245 127),(R u127 Z3245 127)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4547 u38 38),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1172 71),Z5448,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z7216,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,Z3493⟩,⟨⟨(R u76 Z594 76),(R Z4962 u14 14),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5619 u107 107),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R (R Z2585 u34 34) u54 54) u58 58),(R Z7434 u28 28),(R (R (R Z2585 u34 34) u54 54) u58 58),(R (R (R Z2585 u34 34) u54 54) u58 58)⟩,Z3780⟩,⟨⟨Z798,(R Z5113 u84 84),Z798,Z798⟩,⟨(R u1 Z1672 1),(R Z6738 u28 28),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u56 Z2828 56),(R Z7591 u28 28),(R u56 Z2828 56),(R u56 Z2828 56)⟩,(R Z4106 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4166 u84 84),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z876,(R (R Z5170 u45 45) u84 84),Z876,Z876⟩,⟨(R u106 (R u98 Z1755 98) 106),Z6788,(R u106 (R u98 Z1755 98) 106),(R u106 (R u98 Z1755 98) 106)⟩,⟨(R u57 Z2941 57),Z7654,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z288,(R Z4387 u107 107),Z288,Z288⟩,⟨Z1082,(R (R Z5341 u38 38) u90 90),Z1082,Z1082⟩,⟨Z1953,(R (R Z6999 u28 28) u52 52),Z1953,Z1953⟩,Z3328⟩,⟨⟨(R u65 Z427 65),Z4686,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1233 u84 84) u120 120),Z5501,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u106 Z2282 106),Z7274,(R u106 Z2282 106),(R u106 Z2282 106)⟩,Z3564⟩,⟨⟨Z651,(R (R (R Z5003 u14 14) u38 38) u107 107),Z651,Z651⟩,⟨Z1554,(R Z5674 u107 107),Z1554,Z1554⟩,⟨Z2649,(R Z7484 u52 52),Z2649,Z2649⟩,Z3840⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4211 u38 38),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z916 u84 84) u90 90),Z5216,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1791,(R Z6829 u28 28),Z1791,Z1791⟩,⟨(R u57 Z3034 57),Z7715,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4440 u45 45),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1115,(R (R Z5369 u38 38) u90 90),Z1115,Z1115⟩,⟨(R u7 Z1993 7),Z7084,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3382⟩,⟨⟨(R Z515 u12 12),(R (R Z4915 u14 14) u84 84),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1341,(R Z5536 u38 38),Z1341,Z1341⟩,⟨(R u127 Z2443 127),Z7332,(R u127 Z2443 127),(R u127 Z2443 127)⟩,Z3617⟩,⟨⟨(R u7 Z713 7),(R Z5049 u14 14),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u127 Z1597 127),(R (R Z5727 u38 38) u45 45),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R (R Z2718 u84 84) u120 120),Z7518,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,(R Z3939 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4268 u90 90),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z968 u84 84),(R Z5249 u107 107),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u98 Z1846 98),(R Z6867 u52 52),(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨Z3117,(R (R Z7752 u28 28) u52 52),Z3117,Z3117⟩⟩,⟨⟨(R u7 Z335 7),Z4506,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1143 7),Z5419,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u56 Z2036 56),Z7176,(R u56 Z2036 56),(R u56 Z2036 56)⟩,Z3430⟩,⟨⟨(R u76 Z582 76),(R (R (R Z4943 u14 14) u90 90) u107 107),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1391,(R Z5590 u45 45),Z1391,Z1391⟩,⟨(R u121 Z2538 121),(R Z7401 u28 28),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3716⟩,⟨⟨(R u71 Z748 71),(R (R (R Z5080 u45 45) u84 84) u90 90),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1643,(R Z5826 u45 45),Z1643,Z1643⟩,⟨(R Z2769 u125 125),(R Z7562 u52 52),(R Z2769 u125 125),(R Z2769 u125 125)⟩,(R Z4076 u14 14)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4319,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1051,(R Z5290 u45 45),Z1051,Z1051⟩,⟨(R (R Z1893 u38 38) u45 45),Z6950,(R (R Z1893 u38 38) u45 45),(R (R Z1893 u38 38) u45 45)⟩,⟨(R u127 Z3255 127),(R Z7825 u52 52),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4602 u107 107),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1183,(R (R Z5456 u38 38) u45 45),Z1183,Z1183⟩,⟨(R u106 (R u98 Z2164 98) 106),Z7224,(R u106 (R u98 Z2164 98) 106),(R u106 (R u98 Z2164 98) 106)⟩,Z3501⟩,⟨⟨(R u76 Z598 76),(R Z4973 u14 14),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨Z1485,(R Z5626 u45 45),Z1485,Z1485⟩,⟨(R u98 Z2596 98),Z7441,(R u98 Z2596 98),(R u98 Z2596 98)⟩,Z3787⟩,⟨⟨(R u1 Z814 1),(R Z5123 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u98 (R u65 Z1695 65) 98),(R Z6746 u52 52),(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩,⟨Z2838,(R (R Z7595 u28 28) u52 52),Z2838,Z2838⟩,(R Z4115 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4174 u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z880,(R Z5195 u90 90),Z880,Z880⟩,⟨(R u98 Z1761 98),Z6795,(R u98 Z1761 98),(R u98 Z1761 98)⟩,⟨(R u121 Z2956 121),(R Z7690 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z293,Z4403,Z293,Z293⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5347 u90 90),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1960,Z7017,Z1960,Z1960⟩,Z3341⟩,⟨⟨Z436,Z4702,Z436,Z436⟩,⟨(R u57 Z1242 57),(R Z5513 u45 45),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2332,Z7284,Z2332,Z2332⟩,Z3572⟩,⟨⟨Z684,(R (R Z5008 u14 14) u38 38),Z684,Z684⟩,⟨Z1559,(R Z5681 u45 45),Z1559,Z1559⟩,⟨Z2661,(R Z7491 u28 28),Z2661,Z2661⟩,Z3860⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4231,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z926,(R Z5227 u45 45),Z926,Z926⟩,⟨Z1814,Z6836,Z1814,Z1814⟩,⟨(R u127 (R u121 Z3055 121) 127),Z7719,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨(R u71 Z322 71),Z4462,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1123,(R (R Z5385 u90 90) u107 107),Z1123,Z1123⟩,⟨(R u71 Z2007 71),Z7102,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3388⟩,⟨⟨(R u76 Z522 76),(R Z4922 u14 14),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R Z1365 u28 28),(R Z5553 u107 107),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u48 Z2461 48),Z7338,(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3642⟩,⟨⟨(R u7 Z720 7),(R Z5061 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1614,(R Z5741 u38 38),Z1614,Z1614⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7526 u28 28),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,(R Z4055 u14 14)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4282 u45 45) u90 90),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z976,Z5254,Z976,Z976⟩,⟨Z1852,(R Z6876 u52 52),Z1852,Z1852⟩,⟨(R Z3121 u122 122),(R (R Z7764 u28 28) u52 52),(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4524 u38 38) u45 45),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1149 7),Z5431,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2079 u120 120),Z7197,(R Z2079 u120 120),(R Z2079 u120 120)⟩,Z3446⟩,⟨⟨(R u76 Z586 76),(R (R Z4948 u14 14) u90 90),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1427,Z5596,Z1427,Z1427⟩,⟨(R u121 Z2547 121),Z7408,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3732⟩,⟨⟨(R u48 Z768 48),(R (R Z5086 u84 84) u90 90),(R u48 Z768 48),(R u48 Z768 48)⟩,⟨Z1652,Z5855,Z1652,Z1652⟩,⟨(R u126 Z2806 126),Z7581,(R u126 Z2806 126),(R u126 Z2806 126)⟩,(R (R Z4090 u14 14) u45 45)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4335 u107 107),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1058,Z5308,Z1058,Z1058⟩,⟨Z1902,Z6964,Z1902,Z1902⟩,⟨(R u127 (R Z3259 u125 125) 127),Z7836,(R u127 (R Z3259 u125 125) 127),(R u127 (R Z3259 u125 125) 127)⟩⟩,⟨⟨Z386,(R Z4627 u45 45),Z386,Z386⟩,⟨Z1193,(R Z5462 u38 38),Z1193,Z1193⟩,⟨Z2194,Z7243,Z2194,Z2194⟩,Z3512⟩,⟨⟨(R Z625 u45 45),(R (R Z4980 u14 14) u38 38),(R Z625 u45 45),(R Z625 u45 45)⟩,⟨(R Z1496 u125 125),Z5638,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R Z2608 u122 122),(R (R Z7451 u28 28) u52 52),(R Z2608 u122 122),(R Z2608 u122 122)⟩,Z3805⟩,⟨⟨(R u65 Z843 65),(R Z5132 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1703 65),Z6758,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u127 Z2865 127),Z7614,(R u127 Z2865 127),(R u127 Z2865 127)⟩,(R (R Z4127 u84 84) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4138 u84 84),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z853 65),(R (R Z5144 u38 38) u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u98 Z1744 98),Z6767,(R u98 Z1744 98),(R u98 Z1744 98)⟩,⟨(R u56 Z2888 56),(R Z7625 u52 52),(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨(R Z268 u14 14),Z4350,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1072,(R Z5321 u90 90),Z1072,Z1072⟩,⟨Z1914,(R Z6980 u52 52),Z1914,Z1914⟩,⟨(R u127 (R u126 Z3294 126) 127),(R Z7848 u52 52),(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4642 u45 45),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1203,(R Z5479 u107 107),Z1203,Z1203⟩,⟨Z2212,(R Z7250 u28 28),Z2212,Z2212⟩,Z3524⟩,⟨⟨Z632,(R Z4989 u14 14),Z632,Z632⟩,⟨(R u126 Z1535 126),(R (R Z5654 u38 38) u107 107),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R Z2635 u52 52),Z7469,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3827⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4195,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z897,(R Z5202 u90 90),Z897,Z897⟩,⟨Z1771,(R Z6804 u52 52),Z1771,Z1771⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R Z7695 u28 28) u52 52),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u7 Z305 7),Z4422,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1107,(R Z5357 u90 90),Z1107,Z1107⟩,⟨Z1977,Z7026,Z1977,Z1977⟩,Z3357⟩,⟨⟨(R u106 Z473 106),(R (R (R Z4905 u14 14) u84 84) u90 90),(R u106 Z473 106),(R u106 Z473 106)⟩,⟨(R u121 Z1277 121),(R Z5524 u45 45),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2344 u110 110) u125 125),Z7308,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3594⟩,⟨⟨(R Z701 u110 110),(R (R Z5030 u14 14) u45 45),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨Z1585,Z5700,Z1585,Z1585⟩,⟨Z2700,(R Z7502 u28 28),Z2700,Z2700⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4258 u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z943,(R Z5236 u38 38),Z943,Z943⟩,⟨Z1823,(R Z6844 u28 28),Z1823,Z1823⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z7727,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4482 u45 45),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1128,(R (R Z5393 u45 45) u90 90),Z1128,Z1128⟩,⟨(R u71 Z2018 71),(R (R Z7135 u28 28) u52 52),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3417⟩,⟨⟨(R u76 Z575 76),(R Z4932 u14 14),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1375,Z5572,Z1375,Z1375⟩,⟨(R u48 Z2472 48),(R (R Z7360 u28 28) u52 52),(R u48 Z2472 48),(R u48 Z2472 48)⟩,Z3651⟩,⟨⟨(R u71 Z733 71),(R Z5068 u84 84),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1634,(R (R Z5791 u45 45) u107 107),Z1634,Z1634⟩,⟨Z2751,Z7547,Z2751,Z2751⟩,(R Z4062 u14 14)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4295 u90 90),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1032,(R (R Z5277 u45 45) u107 107),Z1032,Z1032⟩,⟨(R u98 Z1859 98),Z6911,(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨(R u127 Z3242 127),Z7779,(R u127 Z3242 127),(R u127 Z3242 127)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4538 u38 38),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1167 71),(R Z5443 u38 38),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u57 Z2097 57),Z7208,(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3472⟩,⟨⟨(R u76 Z591 76),(R (R Z4958 u14 14) u45 45),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1461,(R Z5604 u38 38),Z1461,Z1461⟩,⟨Z2560,Z7420,Z2560,Z2560⟩,Z3775⟩,⟨⟨(R u76 Z790 76),(R (R Z5104 u38 38) u84 84),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1657,Z6718,Z1657,Z1657⟩,⟨(R Z2821 u120 120),Z7587,(R Z2821 u120 120),(R Z2821 u120 120)⟩,(R Z4100 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4154 u84 84) u107 107),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z864,(R (R Z5163 u84 84) u107 107),Z864,Z864⟩,⟨(R u106 (R u98 Z1752 98) 106),Z6782,(R u106 (R u98 Z1752 98) 106),(R u106 (R u98 Z1752 98) 106)⟩,⟨(R (R u56 (R Z2903 u52 52) 56) u64 64),Z7637,(R (R u56 (R Z2903 u52 52) 56) u64 64),(R (R u56 (R Z2903 u52 52) 56) u64 64)⟩⟩,⟨⟨(R (R Z272 u14 14) u38 38),Z4374,(R (R Z272 u14 14) u38 38),(R (R Z272 u14 14) u38 38)⟩,⟨Z1076,(R Z5334 u90 90),Z1076,Z1076⟩,⟨Z1922,(R Z6990 u52 52),Z1922,Z1922⟩,Z3321⟩,⟨⟨(R u65 Z421 65),Z4675,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5486 u45 45),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2250,Z7258,Z2250,Z2250⟩,Z3534⟩,⟨⟨Z647,(R Z4996 u14 14),Z647,Z647⟩,⟨(R u126 Z1546 126),(R Z5659 u38 38),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2645,Z7479,Z2645,Z2645⟩,Z3832⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4206,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z913 u84 84),Z5210,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1787,Z6813,Z1787,Z1787⟩,⟨(R u57 Z3022 57),(R Z7703 u52 52),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4434 u107 107),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1112,(R (R (R Z5364 u38 38) u90 90) u107 107),Z1112,Z1112⟩,⟨(R u7 Z1987 7),(R Z7032 u52 52),(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3375⟩,⟨⟨(R u106 Z484 106),(R (R (R Z4910 u14 14) u38 38) u84 84),(R u106 Z484 106),(R u106 Z484 106)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5530,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u48 Z2406 48),(R Z7322 u28 28),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3614⟩,⟨⟨Z705,(R Z5042 u14 14),Z705,Z705⟩,⟨(R u127 Z1592 127),(R (R Z5720 u38 38) u107 107),(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R (R Z2715 u84 84) u120 120),Z7513,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,(R Z3899 u14 14)⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),(R Z4263 u90 90),(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨(R Z964 u84 84),Z5243,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R (R Z1839 u34 34) u52 52),Z6864,(R (R Z1839 u34 34) u52 52),(R (R Z1839 u34 34) u52 52)⟩,⟨Z3106,(R (R Z7739 u28 28) u52 52),Z3106,Z3106⟩⟩,⟨⟨(R u71 Z332 71),Z4492,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1137 7),(R Z5406 u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2023 71),Z7163,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3425⟩,⟨⟨(R u76 Z579 76),(R (R Z4939 u14 14) u90 90),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1388,Z5582,Z1388,Z1388⟩,⟨(R u57 Z2512 57),(R Z7386 u52 52),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3661⟩,⟨⟨(R u71 Z742 71),(R (R Z5075 u84 84) u90 90),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1640,(R Z5805 u107 107),Z1640,Z1640⟩,⟨Z2761,Z7558,Z2761,Z2761⟩,(R Z4071 u14 14)⟩⟩,⟨⟨⟨(R u76 Z185 76),Z4315,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1046,(R Z5286 u45 45),Z1046,Z1046⟩,⟨Z1863,Z6926,Z1863,Z1863⟩,⟨(R u127 Z3246 127),(R Z7792 u52 52),(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4548 u38 38),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1174 71),Z5449,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z7217 u28 28),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,Z3495⟩,⟨⟨(R u76 Z595 76),(R Z4967 u14 14),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R Z1473 u61 61),(R Z5620 u107 107),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R (R (R (R Z2586 u34 34) u52 52) u54 54) u58 58),Z7437,(R (R (R (R Z2586 u34 34) u52 52) u54 54) u58 58),(R (R (R (R Z2586 u34 34) u52 52) u54 54) u58 58)⟩,Z3783⟩,⟨⟨(R u76 Z801 76),(R (R Z5118 u84 84) u107 107),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R u98 (R u65 Z1689 65) 98),Z6741,(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩,⟨(R u56 Z2829 56),(R Z7592 u28 28),(R u56 Z2829 56),(R u56 Z2829 56)⟩,(R Z4107 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4167 u84 84),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z877,(R Z5178 u84 84),Z877,Z877⟩,⟨(R u106 (R u98 Z1756 98) 106),Z6789,(R u106 (R u98 Z1756 98) 106),(R u106 (R u98 Z1756 98) 106)⟩,⟨(R u57 Z2946 57),Z7673,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z289,Z4398,Z289,Z289⟩,⟨Z1088,(R (R Z5343 u90 90) u107 107),Z1088,Z1088⟩,⟨Z1954,Z7003,Z1954,Z1954⟩,Z3333⟩,⟨⟨(R u65 Z428 65),Z4687,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1234 u84 84) u120 120),Z5504,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u106 (R u76 Z2283 76) 106),(R Z7276 u52 52),(R u106 (R u76 Z2283 76) 106),(R u106 (R u76 Z2283 76) 106)⟩,Z3566⟩,⟨⟨Z680,(R (R (R Z5004 u14 14) u38 38) u45 45),Z680,Z680⟩,⟨Z1555,(R Z5675 u107 107),Z1555,Z1555⟩,⟨Z2656,(R Z7486 u52 52),Z2656,Z2656⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4212 u38 38),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z917,Z5218,Z917,Z917⟩,⟨Z1794,Z6832,Z1794,Z1794⟩,⟨(R u127 (R u121 Z3045 121) 127),(R Z7716 u52 52),(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨(R u71 Z319 71),Z4447,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1118,(R (R Z5371 u38 38) u90 90),Z1118,Z1118⟩,⟨(R u7 Z1995 7),Z7090,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3384⟩,⟨⟨(R Z517 u12 12),(R (R Z4917 u14 14) u84 84),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1358,(R Z5537 u38 38),Z1358,Z1358⟩,⟨(R (R Z2449 u107 107) u112 112),(R Z7333 u28 28),(R (R Z2449 u107 107) u112 112),(R (R Z2449 u107 107) u112 112)⟩,Z3618⟩,⟨⟨(R u7 Z714 7),(R Z5052 u14 14),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u127 Z1598 127),(R (R Z5728 u38 38) u45 45),(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨Z2719,Z7519,Z2719,Z2719⟩,(R (R Z4050 u14 14) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4278 u90 90) u107 107),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z969,(R Z5250 u45 45),Z969,Z969⟩,⟨(R u98 Z1847 98),Z6869,(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨(R Z3118 u122 122),(R Z7759 u28 28),(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨(R u7 Z336 7),Z4508,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1145 7),(R Z5420 u38 38),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u56 (R u48 Z2047 48) 56),Z7183,(R u56 (R u48 Z2047 48) 56),(R u56 (R u48 Z2047 48) 56)⟩,Z3441⟩,⟨⟨(R u76 Z583 76),(R (R (R Z4944 u14 14) u45 45) u90 90),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1392,Z5592,Z1392,Z1392⟩,⟨(R u121 Z2541 121),Z7404,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3722⟩,⟨⟨(R u71 Z749 71),(R (R Z5082 u84 84) u90 90),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1646,(R Z5828 u45 45),Z1646,Z1646⟩,⟨(R Z2770 u125 125),(R Z7568 u28 28),(R Z2770 u125 125),(R Z2770 u125 125)⟩,(R (R Z4078 u14 14) u38 38)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4322,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1053,Z5298,Z1053,Z1053⟩,⟨(R Z1897 u45 45),Z6954,(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨(R u127 Z3256 127),Z7827,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4603 u107 107),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1187,(R Z5458 u38 38),Z1187,Z1187⟩,⟨(R u106 (R u98 Z2171 98) 106),(R Z7225 u52 52),(R u106 (R u98 Z2171 98) 106),(R u106 (R u98 Z2171 98) 106)⟩,Z3505⟩,⟨⟨Z599,(R Z4974 u14 14),Z599,Z599⟩,⟨Z1487,(R Z5627 u45 45),Z1487,Z1487⟩,⟨(R u98 Z2598 98),(R Z7442 u52 52),(R u98 Z2598 98),(R u98 Z2598 98)⟩,Z3789⟩,⟨⟨(R u1 Z817 1),(R Z5125 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1698 65),Z6749,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2851 u63 63),(R Z7596 u28 28),(R Z2851 u63 63),(R Z2851 u63 63)⟩,(R Z4116 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4182 u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z881,(R Z5196 u90 90),Z881,Z881⟩,⟨Z1765,(R Z6796 u28 28),Z1765,Z1765⟩,⟨(R u121 Z2957 121),(R Z7691 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z294,Z4406,Z294,Z294⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5348 u90 90),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u98 Z1963 98),Z7018,(R u98 Z1963 98),(R u98 Z1963 98)⟩,Z3351⟩,⟨⟨Z440,Z4703,Z440,Z440⟩,⟨(R u57 Z1245 57),Z5515,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2334,(R Z7285 u52 52),Z2334,Z2334⟩,Z3579⟩,⟨⟨Z686,(R (R Z5010 u14 14) u38 38),Z686,Z686⟩,⟨Z1564,(R Z5682 u45 45),Z1564,Z1564⟩,⟨Z2663,Z7494,Z2663,Z2663⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4235,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z928,Z5229,Z928,Z928⟩,⟨(R Z1815 u107 107),(R Z6837 u52 52),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u127 (R u121 Z3057 121) 127),Z7723,(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨(R u71 Z324 71),Z4463,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1124,(R (R Z5386 u90 90) u107 107),Z1124,Z1124⟩,⟨(R u71 Z2010 71),Z7123,(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3390⟩,⟨⟨(R u76 Z525 76),(R Z4925 u14 14),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1368,(R Z5554 u107 107),Z1368,Z1368⟩,⟨(R u48 Z2463 48),Z7340,(R u48 Z2463 48),(R u48 Z2463 48)⟩,Z3644⟩,⟨⟨(R u7 Z722 7),(R (R Z5062 u38 38) u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5743 u38 38),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z7528 u28 28),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,(R Z4056 u14 14)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4283 u45 45) u90 90),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z982,Z5256,Z982,Z982⟩,⟨(R u98 Z1855 98),Z6878,(R u98 Z1855 98),(R u98 Z1855 98)⟩,⟨(R u126 Z3201 126),(R (R Z7766 u28 28) u52 52),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4529 u38 38),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1158 71),(R Z5432 u38 38),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z2080 u112 112) u120 120),Z7202,(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,Z3447⟩,⟨⟨(R u76 Z587 76),(R (R Z4950 u14 14) u90 90),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u76 Z1430 76),(R (R Z5599 u38 38) u107 107),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u121 Z2548 121),(R Z7409 u52 52),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3756⟩,⟨⟨(R u48 Z778 48),(R Z5088 u84 84),(R u48 Z778 48),(R u48 Z778 48)⟩,⟨Z1653,Z5858,Z1653,Z1653⟩,⟨(R u126 Z2807 126),Z7583,(R u126 Z2807 126),(R u126 Z2807 126)⟩,(R (R Z4091 u14 14) u45 45)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4338 u45 45),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1062,(R Z5315 u90 90),Z1062,Z1062⟩,⟨Z1903,Z6965,Z1903,Z1903⟩,⟨(R u127 (R Z3260 u125 125) 127),Z7843,(R u127 (R Z3260 u125 125) 127),(R u127 (R Z3260 u125 125) 127)⟩⟩,⟨⟨Z387,(R Z4628 u45 45),Z387,Z387⟩,⟨(R u56 Z1195 56),(R (R Z5473 u45 45) u107 107),(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨Z2196,Z7244,Z2196,Z2196⟩,Z3515⟩,⟨⟨Z626,(R (R Z4982 u14 14) u107 107),Z626,Z626⟩,⟨(R Z1497 u125 125),Z5639,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2613,Z7456,Z2613,Z2613⟩,Z3809⟩,⟨⟨(R u65 Z845 65),(R Z5133 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1704 65),Z6759,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u127 Z2866 127),Z7615,(R u127 Z2866 127),(R u127 Z2866 127)⟩,(R Z4130 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4139 u84 84),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z854 65),(R (R Z5146 u38 38) u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u106 (R u98 Z1746 98) 106),Z6774,(R u106 (R u98 Z1746 98) 106),(R u106 (R u98 Z1746 98) 106)⟩,⟨(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),Z7626,(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨(R (R Z269 u14 14) u38 38),Z4362,(R (R Z269 u14 14) u38 38),(R (R Z269 u14 14) u38 38)⟩,⟨Z1073,(R Z5325 u90 90),Z1073,Z1073⟩,⟨Z1919,(R Z6982 u28 28),Z1919,Z1919⟩,⟨(R u126 Z3303 126),(R Z7849 u52 52),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4643 u45 45),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1210,(R Z5482 u45 45),Z1210,Z1210⟩,⟨Z2242,(R Z7252 u28 28),Z2242,Z2242⟩,Z3528⟩,⟨⟨Z635,(R (R Z4991 u14 14) u38 38),Z635,Z635⟩,⟨(R u126 Z1536 126),(R (R Z5655 u38 38) u45 45),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2640,Z7470,Z2640,Z2640⟩,Z3828⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4198,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z909,(R Z5203 u90 90),Z909,Z909⟩,⟨Z1773,Z6807,Z1773,Z1773⟩,⟨Z3018,(R Z7696 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R u7 Z306 7),Z4423,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1108,(R Z5358 u90 90),Z1108,Z1108⟩,⟨(R u7 Z1981 7),Z7028,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3359⟩,⟨⟨(R u76 Z477 76),(R (R Z4906 u14 14) u84 84),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u121 Z1279 121),Z5526,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2345 u110 110) u125 125),Z7309,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3609⟩,⟨⟨(R Z702 u110 110),(R (R Z5031 u14 14) u45 45),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R u127 Z1586 127),Z5703,(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨Z2706,Z7503,Z2706,Z2706⟩,Z3868⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),(R Z4259 u90 90),(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨Z954,(R Z5238 u107 107),Z954,Z954⟩,⟨Z1825,(R Z6845 u28 28),Z1825,Z1825⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z7728 u52 52),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z329 71),Z4489,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1129,(R (R Z5395 u45 45) u90 90),Z1129,Z1129⟩,⟨(R u71 Z2019 71),Z7153,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3418⟩,⟨⟨(R u76 Z576 76),(R Z4933 u14 14),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1376,Z5573,Z1376,Z1376⟩,⟨(R (R u48 Z2479 48) u64 64),Z7364,(R (R u48 Z2479 48) u64 64),(R (R u48 Z2479 48) u64 64)⟩,Z3654⟩,⟨⟨(R u71 Z736 71),(R Z5069 u84 84),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1635,(R (R Z5792 u45 45) u107 107),Z1635,Z1635⟩,⟨Z2755,Z7548,Z2755,Z2755⟩,(R Z4064 u14 14)⟩⟩,⟨⟨⟨Z164,(R Z4306 u90 90),Z164,Z164⟩,⟨Z1038,(R Z5279 u107 107),Z1038,Z1038⟩,⟨(R u98 Z1860 98),Z6912,(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨(R u127 Z3243 127),Z7787,(R u127 Z3243 127),(R u127 Z3243 127)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4539 u38 38),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1169 71),(R Z5445 u107 107),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u57 Z2099 57),Z7210,(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3488⟩,⟨⟨(R u76 Z592 76),(R Z4960 u14 14),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5606 u38 38),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R (R (R Z2581 u34 34) u52 52) u54 54) u58 58),Z7423,(R (R (R (R Z2581 u34 34) u52 52) u54 54) u58 58),(R (R (R (R Z2581 u34 34) u52 52) u54 54) u58 58)⟩,Z3776⟩,⟨⟨(R u76 Z795 76),(R Z5109 u84 84),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1658,Z6726,Z1658,Z1658⟩,⟨Z2825,(R Z7588 u28 28),Z2825,Z2825⟩,(R Z4102 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4155 u84 84) u107 107),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z866,(R (R Z5166 u45 45) u84 84),Z866,Z866⟩,⟨(R u106 (R u98 Z1753 98) 106),(R Z6783 u28 28),(R u106 (R u98 Z1753 98) 106),(R u106 (R u98 Z1753 98) 106)⟩,⟨(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64),(R Z7641 u52 52),(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨Z284,(R Z4378 u38 38),Z284,Z284⟩,⟨Z1077,(R Z5338 u90 90),Z1077,Z1077⟩,⟨Z1923,(R Z6995 u28 28),Z1923,Z1923⟩,Z3323⟩,⟨⟨(R u65 Z422 65),Z4678,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1231 u84 84) u120 120),Z5495,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u48 Z2259 48),Z7260,(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3547⟩,⟨⟨Z649,(R Z4998 u14 14),Z649,Z649⟩,⟨(R Z1547 u90 90),(R Z5661 u38 38),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2646,(R Z7481 u52 52),Z2646,Z2646⟩,Z3833⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4208,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z5211 u38 38),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1788,Z6814,Z1788,Z1788⟩,⟨(R u57 Z3032 57),Z7713,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4435 u107 107),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1113,(R (R (R Z5365 u38 38) u45 45) u90 90),Z1113,Z1113⟩,⟨(R u7 Z1990 7),Z7048,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3376⟩,⟨⟨Z512,(R (R (R Z4912 u14 14) u84 84) u107 107),Z512,Z512⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z5533 u38 38) u107 107),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u48 Z2408 48),Z7326,(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3615⟩,⟨⟨(R u7 Z707 7),(R Z5043 u14 14),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u127 Z1594 127),(R (R Z5723 u38 38) u107 107),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R Z2716 u84 84),Z7515,(R Z2716 u84 84),(R Z2716 u84 84)⟩,Z3919⟩⟩,⟨⟨⟨Z88,(R Z4264 u90 90),Z88,Z88⟩,⟨(R Z966 u84 84),Z5245,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R (R Z1844 u34 34) u52 52),Z6865,(R (R Z1844 u34 34) u52 52),(R (R Z1844 u34 34) u52 52)⟩,⟨Z3114,(R Z7749 u28 28),Z3114,Z3114⟩⟩,⟨⟨(R u71 Z333 71),Z4494,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u7 Z1139 7),(R Z5410 u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2024,(R Z7165 u52 52),Z2024,Z2024⟩,Z3427⟩,⟨⟨(R u76 Z580 76),(R (R Z4940 u14 14) u90 90),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1389,(R Z5587 u38 38),Z1389,Z1389⟩,⟨(R u57 Z2518 57),(R Z7393 u52 52),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3663⟩,⟨⟨(R u71 Z745 71),(R (R (R Z5077 u38 38) u84 84) u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1641,(R Z5823 u45 45),Z1641,Z1641⟩,⟨(R Z2766 u125 125),(R Z7559 u52 52),(R Z2766 u125 125),(R Z2766 u125 125)⟩,(R Z4074 u14 14)⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4316,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1047,(R Z5287 u45 45),Z1047,Z1047⟩,⟨Z1869,Z6939,Z1869,Z1869⟩,⟨(R u127 Z3247 127),Z7823,(R u127 Z3247 127),(R u127 Z3247 127)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4598 u107 107),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1175 71),Z5450,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2126 121),Z7220,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3498⟩,⟨⟨(R u76 Z596 76),(R (R Z4968 u14 14) u38 38),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1475,(R Z5621 u107 107),Z1475,Z1475⟩,⟨(R u98 Z2589 98),Z7439,(R u98 Z2589 98),(R u98 Z2589 98)⟩,Z3784⟩,⟨⟨(R Z808 u112 112),(R (R Z5119 u45 45) u84 84),(R Z808 u112 112),(R Z808 u112 112)⟩,⟨(R u98 (R u65 Z1692 65) 98),Z6743,(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,⟨(R u56 Z2831 56),(R Z7593 u28 28),(R u56 Z2831 56),(R u56 Z2831 56)⟩,(R Z4108 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4170 u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z878,(R Z5181 u84 84),Z878,Z878⟩,⟨(R u98 Z1757 98),Z6790,(R u98 Z1757 98),(R u98 Z1757 98)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7674,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z290,Z4399,Z290,Z290⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z5344 u45 45) u90 90),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u98 Z1956 98),Z7004,(R u98 Z1956 98),(R u98 Z1956 98)⟩,Z3335⟩,⟨⟨(R u65 Z430 65),Z4688,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1235,Z5509,Z1235,Z1235⟩,⟨(R u106 (R u76 Z2284 76) 106),Z7278,(R u106 (R u76 Z2284 76) 106),(R u106 (R u76 Z2284 76) 106)⟩,Z3568⟩,⟨⟨Z681,(R (R Z5006 u14 14) u38 38),Z681,Z681⟩,⟨Z1556,(R Z5676 u107 107),Z1556,Z1556⟩,⟨Z2658,Z7489,Z2658,Z2658⟩,Z3858⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4219 u107 107),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z919,Z5223,Z919,Z919⟩,⟨Z1797,Z6834,Z1797,Z1797⟩,⟨(R u121 Z3046 121),Z7717,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z320 71),Z4450,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1119,(R (R (R Z5382 u45 45) u90 90) u107 107),Z1119,Z1119⟩,⟨(R u7 Z1996 7),(R Z7093 u52 52),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3385⟩,⟨⟨(R Z518 u12 12),(R (R Z4919 u14 14) u84 84),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R Z1363 u28 28),(R Z5538 u38 38),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u48 (R u46 Z2455 46) 48),Z7336,(R u48 (R u46 Z2455 46) 48),(R u48 (R u46 Z2455 46) 48)⟩,Z3619⟩,⟨⟨(R u7 Z716 7),(R (R Z5057 u84 84) u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1600,(R (R Z5730 u38 38) u45 45),Z1600,Z1600⟩,⟨Z2735,(R Z7520 u52 52),Z2735,Z2735⟩,(R (R Z4052 u14 14) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4279 u90 90) u107 107),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z971,Z5252,Z971,Z971⟩,⟨(R u98 Z1848 98),Z6874,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R Z3119 u122 122),(R (R Z7761 u28 28) u52 52),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4522 u38 38) u45 45),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1146 7),Z5425,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2077 u112 112) u120 120),Z7189,(R (R Z2077 u112 112) u120 120),(R (R Z2077 u112 112) u120 120)⟩,Z3443⟩,⟨⟨(R u76 Z584 76),(R (R Z4946 u14 14) u90 90),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1393,Z5593,Z1393,Z1393⟩,⟨(R u121 Z2542 121),Z7406,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3725⟩,⟨⟨(R u71 Z751 71),(R (R Z5083 u84 84) u90 90),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1649,(R Z5830 u45 45),Z1649,Z1649⟩,⟨(R Z2771 u125 125),Z7573,(R Z2771 u125 125),(R Z2771 u125 125)⟩,(R (R Z4079 u14 14) u38 38)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4326 u38 38),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1054,Z5301,Z1054,Z1054⟩,⟨Z1899,(R Z6957 u52 52),Z1899,Z1899⟩,⟨(R u127 Z3257 127),(R Z7828 u52 52),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4614 u107 107),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u56 Z1189 56),(R Z5459 u38 38),(R u56 Z1189 56),(R u56 Z1189 56)⟩,⟨(R u106 (R u98 Z2177 98) 106),Z7241,(R u106 (R u98 Z2177 98) 106),(R u106 (R u98 Z2177 98) 106)⟩,Z3509⟩,⟨⟨(R Z620 u14 14),(R Z4977 u14 14),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1490,(R Z5628 u45 45),Z1490,Z1490⟩,⟨(R u98 Z2602 98),(R Z7446 u28 28),(R u98 Z2602 98),(R u98 Z2602 98)⟩,Z3792⟩,⟨⟨(R u1 Z823 1),(R (R Z5127 u38 38) u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1700 65),Z6751,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u127 Z2862 127),Z7600,(R u127 Z2862 127),(R u127 Z2862 127)⟩,(R Z4122 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4183 u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z882,(R (R Z5197 u38 38) u90 90),Z882,Z882⟩,⟨Z1767,Z6799,Z1767,Z1767⟩,⟨(R u121 Z2961 121),(R Z7692 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z295,Z4407,Z295,Z295⟩,⟨Z1104,(R (R Z5352 u38 38) u90 90),Z1104,Z1104⟩,⟨Z1966,Z7019,Z1966,Z1966⟩,Z3352⟩,⟨⟨(R (R Z461 u12 12) u14 14),Z4704,(R (R Z461 u12 12) u14 14),(R (R Z461 u12 12) u14 14)⟩,⟨(R u57 Z1248 57),Z5519,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2336,(R Z7290 u52 52),Z2336,Z2336⟩,Z3589⟩,⟨⟨Z689,(R (R (R Z5021 u14 14) u45 45) u107 107),Z689,Z689⟩,⟨(R Z1579 u63 63),(R Z5683 u45 45),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2665,Z7496,Z2665,Z2665⟩,Z3862⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4239,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z938,Z5231,Z938,Z938⟩,⟨(R Z1816 u107 107),Z6838,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u121 Z3059 121),Z7724,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4470 u38 38),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1125,(R (R Z5388 u90 90) u107 107),Z1125,Z1125⟩,⟨(R u71 Z2012 71),(R Z7126 u52 52),(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3412⟩,⟨⟨(R Z545 u107 107),(R (R Z4926 u14 14) u38 38),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1369,(R Z5557 u107 107),Z1369,Z1369⟩,⟨(R u48 (R u46 Z2465 46) 48),Z7342,(R u48 (R u46 Z2465 46) 48),(R u48 (R u46 Z2465 46) 48)⟩,Z3645⟩,⟨⟨(R u7 Z723 7),(R (R Z5064 u84 84) u107 107),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5745 u38 38),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2744 u54 54) u61 61),(R (R Z7529 u28 28) u52 52),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,(R (R Z4058 u14 14) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4290 u90 90),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z992 u28 28) u52 52),(R (R Z5260 u38 38) u45 45),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u98 Z1856 98),(R Z6879 u52 52),(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨(R u126 Z3203 126),(R (R Z7768 u28 28) u52 52),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4530 u38 38),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1161 71),(R Z5435 u45 45),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z2081 u112 112) u120 120),Z7203,(R (R Z2081 u112 112) u120 120),(R (R Z2081 u112 112) u120 120)⟩,Z3465⟩,⟨⟨(R u76 Z588 76),(R Z4954 u14 14),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u76 Z1439 76),(R (R Z5600 u38 38) u45 45),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u121 Z2550 121),(R Z7413 u28 28),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3762⟩,⟨⟨(R (R Z779 u12 12) u14 14),(R (R Z5094 u45 45) u84 84),(R (R Z779 u12 12) u14 14),(R (R Z779 u12 12) u14 14)⟩,⟨Z1654,Z5864,Z1654,Z1654⟩,⟨(R u126 Z2815 126),Z7584,(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R (R Z4092 u14 14) u45 45)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4340 u45 45),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1064,(R (R Z5316 u38 38) u90 90),Z1064,Z1064⟩,⟨Z1905,Z6966,Z1905,Z1905⟩,⟨(R u127 (R Z3261 u125 125) 127),(R Z7844 u52 52),(R u127 (R Z3261 u125 125) 127),(R u127 (R Z3261 u125 125) 127)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4631 u45 45),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u56 Z1197 56),(R Z5475 u107 107),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨Z2198,(R Z7246 u52 52),Z2198,Z2198⟩,Z3517⟩,⟨⟨Z628,(R (R Z4983 u14 14) u45 45),Z628,Z628⟩,⟨(R Z1498 u125 125),Z5641,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2625,Z7457,Z2625,Z2625⟩,Z3823⟩,⟨⟨(R u65 Z847 65),(R Z5136 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u106 (R u98 Z1740 98) 106),Z6760,(R u106 (R u98 Z1740 98) 106),(R u106 (R u98 Z1740 98) 106)⟩,⟨(R u127 Z2868 127),(R Z7616 u52 52),(R u127 Z2868 127),(R u127 Z2868 127)⟩,(R Z4134 u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27811 ok27811)
