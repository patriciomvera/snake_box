import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1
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
private def s15068 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 122055723565076) (lf 155653) (lf 155653)) (lf 792728653582860428) (lf 15504007331) (lf 16107044875)) (node (node (lf 10537279629) (lf 122060286967896) (lf 10537279629) (lf 10537279629)) (lf 13624729795) (lf 811059) (lf 442420)) (node (lf 14429708439) (lf 7449747535) (lf 3244303) (lf 14630715482)) (node (lf 15100813469) (lf 14564384969) (lf 3539297) (lf 7969624018563054534664))) (node (node (node (lf 1597603) (lf 972881983452151834) (lf 1597603) (lf 1597603)) (lf 16040583343) (lf 1108016365720846502) (lf 85765531271196)) (node (lf 1433735) (lf 98530627489893313900199942) (lf 8121147495) (lf 1026940568519524404)) (node (lf 6107144219) (lf 1712209) (lf 3211553) (lf 1008926171352268890)) (node (lf 10773132750418740527108) (lf 1826911) (lf 3375481) (lf 12751798280))) (node (node (node (lf 13221798021) (lf 972881984123240484) (lf 13221798021) (lf 13221798021)) (lf 3691421747) (lf 7584211051) (lf 125354795368476)) (node (lf 11879456909) (lf 48933166964745) (lf 2105589) (lf 117655797940278)) (node (lf 2214830101) (lf 8855446076609906933904) (lf 3424565) (lf 1103512759985618956)) (node (lf 1368229) (lf 1008928926440472734) (lf 123154362793995) (lf 7969687071156861091852))) (node (node (node (lf 1122437) (lf 13960200272) (lf 1122437) (lf 1122437)) (lf 12684992669) (lf 1076488969238724782) (lf 1035922479140749356)) (node (lf 14161240211) (lf 15772278987) (lf 3318163) (lf 981902372551442496)) (node (lf 10805829787) (lf 122609976533143) (lf 3547567) (lf 2056382)) (node (lf 1053937981860438154) (lf 123709622460577) (lf 117656804573238) (lf 7969714097152671875092)))) (node (node (node (node (lf 1106053) (lf 7969732112650693017622) (lf 1106053) (lf 1106053)) (lf 3288719403) (lf 195719848542276) (lf 1008923973335646294)) (node (lf 6346382602072256233604) (lf 1613893) (lf 2007251) (lf 119852807749684)) (node (lf 1319063) (lf 6375989319) (lf 3277077) (lf 15033368672)) (node (lf 2885984291) (lf 6376087579) (lf 3457383) (lf 7969669054559328321544))) (node (node (node (lf 2483101701) (lf 93469226123296) (lf 2483101701) (lf 2483101701)) (lf 35737416605713) (lf 1925227) (lf 1080949679992504348)) (node (lf 1695919) (lf 127008023044291) (lf 974935) (lf 119852807749686)) (node (lf 120407060603027) (lf 12396644407632502259728) (lf 3227941) (lf 1103469878763061256)) (node (lf 125905692565667) (lf 6376087639) (lf 3473785) (lf 7969885227341442498568))) (node (node (node (lf 188423) (lf 108862791794726) (lf 188423) (lf 188423)) (lf 29140480991253) (lf 7449960551) (lf 8043744272225569259548)) (node (lf 14027071633) (lf 48933703852041) (lf 210014640652382) (lf 963880277192015936)) (node (lf 720662262378037388) (lf 5839151123) (lf 3424567) (lf 1103469879971020826)) (node (lf 11879620745) (lf 6510338081) (lf 10469212171) (lf 87970325725196))) (node (node (node (lf 221195) (lf 108864805060676) (lf 221195) (lf 221195)) (lf 1564830) (lf 202317723713584) (lf 981879282807078956)) (node (lf 1243008891726479364) (lf 129207314800843) (lf 3547567) (lf 125357748158536)) (node (lf 12819095707) (lf 9076770979996205891734) (lf 3162439) (lf 1103492972668338246)) (node (lf 26941055131685) (lf 1153045214564909216) (lf 123154362794048) (lf 7969759133148945661972)))) (node (node (node (node (lf 1204359) (lf 12751912982) (lf 1204359) (lf 1204359)) (lf 7449468967) (lf 134155788370116) (lf 1035951068658057312)) (node (lf 1187975) (lf 15369543875) (lf 2056419) (lf 14630469684)) (node (lf 1220745) (lf 14966989007) (lf 3277079) (lf 128658296356966)) (node (lf 15235063971) (lf 1126021967331868874) (lf 3539307) (lf 7969714090555602108424))) (node (node (node (lf 4630683653) (lf 12751994912) (lf 4630683653) (lf 4630683653)) (lf 11879702701) (lf 1630361895557480490) (lf 85769960472604)) (node (lf 2214731789) (lf 8486466157489772093574) (lf 16577781975) (lf 14362001462)) (node (lf 981871590588432522) (lf 16174948559) (lf 3309863) (lf 16442785800)) (node (lf 125905692565637) (lf 123710025195679) (lf 3416479) (lf 114358336749576))) (node (node (node (lf 1237127) (lf 972881984525893674) (lf 1237127) (lf 1237127)) (lf 30239992635415) (lf 132507192090831) (lf 11543150636)) (node (lf 1543675923) (lf 936859236700815496) (lf 17248944352) (lf 14362001472)) (node (lf 846764701413179532) (lf 14698569923) (lf 3440955) (lf 1103496268653133856)) (node (lf 1400875) (lf 6510288977) (lf 109960223064116) (lf 972881982512627724))) (node (node (node (lf 1269899) (lf 111063962566726) (lf 1269899) (lf 1269899)) (lf 21475368992) (lf 141303419117745) (lf 117659287601196)) (node (lf 85771907383428) (lf 13624713357) (lf 3227913) (lf 1008916275747618888)) (node (lf 8191210140627843104918) (lf 53332287348809) (lf 3244369) (lf 16443293766)) (node (lf 1351106279510458404) (lf 6913040483) (lf 1008916276754251848) (lf 972881983049498644)))) (node (node (node (node (lf 1335435) (lf 7969903249436533407766) (lf 1335435) (lf 1335435)) (lf 11745452199) (lf 61029808136231) (lf 774704901438930972)) (node (lf 1302667) (lf 1026930679425286276) (lf 9224480056518695862450) (lf 15704342580)) (node (lf 1777801) (lf 16040714443) (lf 3195163) (lf 15704457322)) (node (lf 1351717) (lf 794715) (lf 3482023) (lf 7969759126551875895304))) (node (node (node (lf 10000375941) (lf 7969903254934091546656) (lf 10000375941) (lf 10000375941)) (lf 16174686381) (lf 1126030764498567338) (lf 109961632350236)) (node (lf 5435957257) (lf 48933166964805) (lf 25233924184) (lf 15435874358)) (node (lf 2214830107) (lf 16175079633) (lf 3391789) (lf 1103492968776024076)) (node (lf 15503515811) (lf 122610245099679) (lf 3441023) (lf 7969660049559096819724))) (node (node (node (lf 1188959098322862084) (lf 972885284402954308) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 21072592938) (lf 1080995317913796814) (lf 11543167020)) (node (lf 5570224147) (lf 1663051) (lf 3219847) (lf 15435874368)) (node (lf 6375612447) (lf 52232775720983) (lf 3375425) (lf 16443015204)) (node (lf 129204361732267) (lf 12986944728738332016672) (lf 117656804573236) (lf 7969669061156398088212))) (node (node (node (lf 80999653353768227677749252) (lf 122059079008326) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (lf 5570601027) (lf 1153054011731607728) (lf 126455380754476)) (node (lf 10256777031044682629126) (lf 13557596300) (lf 3195149) (lf 14362280022)) (node (lf 10805829789) (lf 1549291054346977352) (lf 3277145) (lf 16443375696)) (node (lf 97318390243469) (lf 15772459235) (lf 14630871130) (lf 7969903248337021779988))))) (node (node (node (node (node (lf 286725) (lf 130851816718356) (lf 286725) (lf 286725)) (lf 846773498580123788) (lf 15772442819) (lf 1106040)) (node (node (lf 11611021453) (lf 130856380121176) (lf 11611021453) (lf 11611021453)) (lf 15235342531) (lf 1666396739890462770) (lf 119852807667764)) (node (lf 963857191810515078) (lf 5302214727) (lf 3293455) (lf 125359358771296)) (node (lf 15100813457) (lf 15101272265) (lf 3391845) (lf 7969660047360073564168))) (node (node (node (lf 7158066364012550996100) (lf 7969732118148251156512) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 8781505959783715651750) (lf 1071983720075411622) (lf 85766202359836)) (node (lf 1695879) (lf 98531217821735768159698950) (lf 8121147479) (lf 119854821228596)) (node (lf 85232590831888008332066826) (lf 53331750412361) (lf 3244321) (lf 1053962167626055770)) (node (lf 10773348923200854310916) (lf 53332690034775) (lf 3408249) (lf 7969876220142187741192))) (node (node (node (lf 7231862348606289805445) (lf 108862657576996) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 434227) (lf 7584211047) (lf 126454307012636)) (node (lf 14026940557) (lf 48933703852101) (lf 2105533) (lf 119854821228598)) (node (lf 88521223397517) (lf 1728595) (lf 3473717) (lf 16442884116)) (node (lf 1450151) (lf 1004422578034032798) (lf 774704900767711243) (lf 6493974566855176880140))) (node (node (node (lf 1187977) (lf 999917877283504216) (lf 1187977) (lf 1187977)) (lf 12684984476) (lf 1974385) (lf 900814488306450476)) (node (lf 7748434236364146507923) (lf 14698504387) (lf 3326211) (lf 117661166649416)) (node (lf 10805829783) (lf 9076798002144061571270) (lf 3178821) (lf 1103490773510832196)) (node (lf 1053936882281627786) (lf 141302345375905) (lf 109960223064128) (lf 87970862596116)))) (node (node (node (node (lf 1138821) (lf 7969741119849947774998) (lf 1138821) (lf 1138821)) (lf 3288719399) (lf 195719848542244) (lf 1035945571099918422)) (node (lf 385055) (lf 55530236715013) (lf 2023651) (lf 13422362676)) (node (lf 1237129) (lf 7449862223) (lf 3162391) (lf 128658162139236)) (node (lf 2886000675) (lf 6107586587) (lf 3391851) (lf 82472499068936))) (node (node (node (lf 1409392645) (lf 7969786161343779700768) (lf 1409392645) (lf 1409392645)) (lf 62126769446957) (lf 1630363545429098570) (lf 85769960456220)) (node (lf 7600842271574581133446) (lf 7896134315035445444742) (lf 974903) (lf 123151745286198)) (node (lf 711654513434574986) (lf 12396716465226540187664) (lf 3260709) (lf 1103489669972656136)) (node (lf 11611185285) (lf 105784551419033653416149022) (lf 3539321) (lf 108860778528776))) (node (node (node (lf 319495) (lf 8191327237512327004198) (lf 319495) (lf 319495)) (lf 169328347856932) (lf 7449960527) (lf 981870488727535644)) (node (lf 14027202705) (lf 114912455614661) (lf 25636552814) (lf 981894675969933376)) (node (lf 846764701413228692) (lf 12470404365078690807826) (lf 3522871) (lf 16442933274)) (node (lf 1351817) (lf 53332690018385) (lf 10470121500) (lf 7969732107153134878732))) (node (node (node (lf 352267) (lf 114362363281476) (lf 352267) (lf 352267)) (lf 12819218590) (lf 202317723467824) (lf 1035922479140831276)) (node (lf 1243022085866012676) (lf 8634058124478159274122) (lf 3383707) (lf 128656283091016)) (node (lf 14966579355) (lf 9076798002144061472918) (lf 3211591) (lf 1103496271203270726)) (node (lf 26941055131661) (lf 1153045214564843680) (lf 9060679744) (lf 93468420816916)))) (node (node (node (node (lf 1335431) (lf 7969876227838769135638) (lf 1335431) (lf 1335431)) (lf 11879702699) (lf 134155788370084) (lf 123154362990688)) (node (lf 1302673) (lf 15369576645) (lf 1859795) (lf 15033172020)) (node (lf 1777813) (lf 16040730831) (lf 3293463) (lf 131956831289446)) (node (lf 11476983971) (lf 1126021967331868826) (lf 3285391) (lf 87970057289736))) (node (node (node (lf 4630814725) (lf 7969876233336327274528) (lf 4630814725) (lf 4630814725)) (lf 132503030849709) (lf 131407411765419) (lf 10469507100)) (node (lf 3288473613) (lf 8486466157489704943750) (lf 206716307161176) (lf 14630469686)) (node (lf 1286173) (lf 132505178595529) (lf 3195179) (lf 1103466580496564236)) (node (lf 1026915284114751620) (lf 123710025162959) (lf 3359103) (lf 118756383326216))) (node (node (node (lf 1368199) (lf 972881984928546864) (lf 1368199) (lf 1368199)) (lf 65424633159703) (lf 132507192090799) (lf 1080958476085526572)) (node (lf 1812111379) (lf 972888033719779464) (lf 3162371) (lf 14630469696)) (node (lf 1302559) (lf 14698569875) (lf 3473723) (lf 1103500666699710496)) (node (lf 3154485291) (lf 6510288929) (lf 1105972) (lf 108861046964236))) (node (node (node (lf 1400971) (lf 114362497499206) (lf 1400971) (lf 1400971)) (lf 175926222913568) (lf 140753663541456) (lf 119858310889516)) (node (lf 1237015) (lf 14027366541) (lf 3260681) (lf 123159664394326)) (node (lf 1318945) (lf 66526963769431) (lf 3342673) (lf 1103496271471706186)) (node (lf 103915728511147) (lf 7181475939) (lf 109960223457352) (lf 7969876226739257507860)))) (node (node (node (node (lf 1597579) (lf 114359276273686) (lf 1597579) (lf 1597579)) (lf 12819226795) (lf 13208400242012121219142) (lf 94568469331996)) (node (lf 1433739) (lf 47833655337027) (lf 2007269) (lf 16107044916)) (node (lf 972865490509791368) (lf 14966972615) (lf 3244315) (lf 16107110512)) (node (lf 55528894275619) (lf 745501) (lf 3359091) (lf 7969786148149640167432))) (node (node (node (lf 11074117765) (lf 118757993938976) (lf 11074117765) (lf 11074117765)) (lf 132503030833297) (lf 1126029114627145898) (lf 117658213859356)) (node (lf 3288604689) (lf 40136939708425) (lf 2056427) (lf 15704342582)) (node (lf 15944730714125) (lf 15101206673) (lf 3309873) (lf 1103496267310956556)) (node (lf 15503581351) (lf 1008928926708973774) (lf 3473791) (lf 81373255860236))) (node (node (node (lf 9740205138888510980100) (lf 972886383914582086) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 21072592922) (lf 1080995317913796782) (lf 963864884029079596)) (node (lf 10403094675) (lf 12175256455500754599946) (lf 3227907) (lf 15704342592)) (node (lf 2080595991) (lf 48934106488855) (lf 3408193) (lf 16443031590)) (node (lf 129204227498147) (lf 123710025179345) (lf 9329115188) (lf 82473304375316))) (node (node (node (lf 9887580933094851559428) (lf 130855172161606) (lf 9887580933094851559428) (lf 9887580933094851559428)) (lf 5033746499) (lf 140753663295664) (lf 131952938975276)) (node (lf 10256777044238822162438) (lf 13960249484) (lf 3244301) (lf 123159932829786)) (node (lf 123705863954589) (lf 1549304248486510664) (lf 3178845) (lf 1103503968992739416)) (node (lf 103915728511117) (lf 15369789635) (lf 15033491552) (lf 111060607123476))))) (node (node (node (node (node (lf 286739) (lf 7969714098252183502870) (lf 286739) (lf 286739)) (lf 846771849111306380) (lf 15772442787) (lf 983051)) (node (node (lf 10537246853) (lf 130856782774366) (lf 10537246853) (lf 10537246853)) (lf 14161633475) (lf 2023669) (lf 131948911968308)) (node (lf 1237141) (lf 6375989323) (lf 3178773) (lf 126458870415456)) (node (lf 1008894837821505680) (lf 123159866687688) (lf 3457381) (lf 81372987424776))) (node (node (node (lf 872488965) (lf 90170691190816) (lf 872488965) (lf 872488965)) (lf 1450033) (lf 1108012517094375590) (lf 10469408796)) (node (lf 1433759) (lf 118211393167559) (lf 8121147447) (lf 1080990361923141684)) (node (lf 87421711769747) (lf 62128917192777) (lf 3277089) (lf 1035951067651424352)) (node (lf 11611185315) (lf 6510338139) (lf 3424633) (lf 107761266884616))) (node (node (node (lf 1105927) (lf 118758262374436) (lf 1105927) (lf 1105927)) (lf 3557187603) (lf 7584211023) (lf 131951865233436)) (node (lf 14026940553) (lf 44535120437257) (lf 2007229) (lf 126451891093558)) (node (lf 103914386186381) (lf 6107619411) (lf 3522869) (lf 1103490770423824406)) (node (lf 1368201) (lf 1843297) (lf 85765531074567) (lf 7969714092754625363980))) (node (node (node (lf 1646729) (lf 14497071192) (lf 1646729) (lf 1646729)) (lf 12819218590) (lf 62129856716849) (lf 11543248940)) (node (lf 1220629) (lf 15772246211) (lf 3449251) (lf 119860189937736)) (node (lf 14966595743) (lf 8191327264458147414166) (lf 3195205) (lf 1103496271069052996)) (node (lf 1053937981793255562) (lf 1153045214564909264) (lf 1105984) (lf 7969732111551181389844)))) (node (node (node (node (lf 1335429) (lf 7969786155846221561878) (lf 1335429) (lf 1335429)) (lf 3154468903) (lf 195719848296484) (lf 117656804851798)) (node (lf 81605370723245044590002182) (lf 1459205866317692932) (lf 2023635) (lf 1008916274136809524)) (node (lf 1777815) (lf 14027448523) (lf 3211543) (lf 131956697071716)) (node (lf 11476967587) (lf 52232909840411) (lf 3441003) (lf 84671522357256))) (node (node (node (lf 2483134469) (lf 96767761055776) (lf 2483134469) (lf 2483134469)) (lf 62126769446929) (lf 1630363545429098538) (lf 10469425180)) (node (lf 1187857) (lf 8486430125394151096454) (lf 7986798679) (lf 8053588022)) (node (lf 8043492070650799079562) (lf 12396716473473078722576) (lf 3162407) (lf 1103490769484300296)) (node (lf 15369347237) (lf 123710025195735) (lf 3187075) (lf 7969903241739952013320))) (node (node (node (lf 581639) (lf 118758396592166) (lf 581639) (lf 581639)) (lf 169328347856916) (lf 7449960495) (lf 8855464061865049227292)) (node (lf 7674638256168252833928) (lf 114912455614601) (lf 25636552798) (lf 1008916274136809536)) (node (lf 846764701413228684) (lf 14698602707) (lf 3359035) (lf 1103490771094913056)) (node (lf 1450121) (lf 53332690018337) (lf 963856091224653852) (lf 7969759128750899150860))) (node (node (node (lf 614411) (lf 118760409858116) (lf 614411) (lf 614411)) (lf 12819218590) (lf 141303419363537) (lf 1080958476085624876)) (node (lf 10537312403) (lf 14027415749) (lf 3178761) (lf 131954818023496)) (node (lf 14966579351) (lf 9076798001593970114710) (lf 3227975) (lf 1103500669249847366)) (node (lf 24741897609229) (lf 1153045214162190496) (lf 13422878792) (lf 7969786154746709934100)))) (node (node (node (node (lf 1597575) (lf 107762206408726) (lf 1597575) (lf 1597575)) (lf 12819243183) (lf 134155788124324) (lf 128652189565034)) (node (lf 1433745) (lf 13490495621) (lf 1859763) (lf 15301640244)) (node (lf 1319049) (lf 13893198023) (lf 3326231) (lf 15436021862)) (node (lf 15235113123) (lf 1126021967331803290) (lf 3408241) (lf 7969732104954111623176))) (node (node (node (lf 9463472261) (lf 107762877497376) (lf 9463472261) (lf 9463472261)) (lf 16174686383) (lf 1126030764498763978) (lf 1035913683047809052)) (node (lf 2214731785) (lf 1646665) (lf 25233924214) (lf 15033172022)) (node (lf 18143888236565) (lf 15101206729) (lf 3244331) (lf 1103469879031496716)) (node (lf 10846928735012479320070) (lf 123710025162911) (lf 3383707) (lf 8781623031379431981064))) (node (node (node (lf 1630343) (lf 108863462883376) (lf 1630343) (lf 1630343)) (lf 1396180759362289702) (lf 131407411994831) (lf 94562295398444)) (node (lf 5570207763) (lf 972891882211819656) (lf 3187075) (lf 15033172032)) (node (lf 2214846491) (lf 1761367) (lf 3522875) (lf 1103503965234642976)) (node (lf 7181017131) (lf 6510223393) (lf 425995) (lf 118756651761676))) (node (node (node (lf 1663115) (lf 118760544075846) (lf 1663115) (lf 1663115)) (lf 4765294659) (lf 140753663541424) (lf 123156845821996)) (node (lf 47832447049751) (lf 13960298692) (lf 3293449) (lf 125358687682646)) (node (lf 53330676293661) (lf 66526426882121) (lf 3277139) (lf 16443326538)) (node (lf 103915460059277) (lf 7181492323) (lf 14362402902) (lf 107762072190996)))) (node (node (node (node (lf 1335443) (lf 118757322850326) (lf 1335443) (lf 1335443)) (lf 16040452267) (lf 131407143297191) (lf 8264916049926136627228)) (node (lf 1695883) (lf 56629748359235) (lf 2023543) (lf 983092)) (node (lf 1269787) (lf 16040714439) (lf 3277083) (lf 981902374564741206)) (node (lf 55528894341157) (lf 794653) (lf 3391859) (lf 891817188951375880))) (node (node (node (lf 13221601413) (lf 7969759141945038684196) (lf 13221601413) (lf 13221601413)) (lf 16174686353) (lf 1957999) (lf 119857237147676)) (node (lf 9731940489) (lf 48933703852103) (lf 2056411) (lf 16107044918)) (node (lf 1946378261) (lf 16174948497) (lf 3375413) (lf 1103503963892465676)) (node (lf 1035923583015338118) (lf 1008928926708973726) (lf 3539327) (lf 7969669056758351577100))) (node (node (node (lf 1188989884648439812) (lf 13289111622) (lf 1188989884648439812) (lf 1188989884648439812)) (lf 21072527386) (lf 1080995317913600174) (lf 981879282806997036)) (node (lf 10403111059) (lf 12175328513094792527882) (lf 3252619) (lf 16107044928)) (node (lf 6375596059) (lf 52232641372183) (lf 3440961) (lf 16443113520)) (node (lf 783720904639398026) (lf 141302345490641) (lf 109960223064118) (lf 7969687075554907602964))) (node (node (node (lf 9887652990688889487364) (lf 118760812511306) (lf 9887652990688889487364) (lf 9887652990688889487364)) (lf 13356277955) (lf 974947) (lf 11543707692)) (node (lf 10671546515) (lf 5436465227) (lf 3162383) (lf 125358956118106)) (node (lf 15100813471) (lf 123709622509769) (lf 3318163) (lf 16443441240)) (node (lf 103915460010125) (lf 15369789603) (lf 15033524320) (lf 114359142055956))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 87970996813846) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 846773498580074636) (lf 1876069) (lf 981902375571374166)) (node (lf 11611119757) (lf 15235375299) (lf 2007267) (lf 524340)) (node (lf 10805764233) (lf 7449731147) (lf 3195157) (lf 131956428636256)) (node (lf 2617548835) (lf 1794139) (lf 3424615) (lf 7305586267904576503816))) (node (node (node (lf 1409359877) (lf 91270202834976) (lf 1409359877) (lf 1409359877)) (lf 62126769446959) (lf 1108016365720617126) (lf 1026906483658752028)) (node (lf 1695903) (lf 127008023060679) (lf 974951) (lf 524342)) (node (lf 120407194837147) (lf 53331750363153) (lf 3195173) (lf 1053965466160939104)) (node (lf 15369281699) (lf 6510338135) (lf 3449251) (lf 7674737322161552801800))) (node (node (node (lf 73735) (lf 7969759143044550311974) (lf 73735) (lf 73735)) (lf 450611) (lf 7584210991) (lf 10469965852)) (node (lf 11879587985) (lf 48933166948361) (lf 140754267570364) (lf 13422362688)) (node (lf 103914654638221) (lf 5839151171) (lf 3359031) (lf 16442900502)) (node (lf 1450149) (lf 6510338137) (lf 10470088732) (lf 8191075021639542636556))) (node (node (node (lf 106507) (lf 15973466222) (lf 106507) (lf 106507)) (lf 1564846) (lf 202317723713616) (lf 963864884029161516)) (node (lf 29139004465171) (lf 15772377291) (lf 3482023) (lf 123158724870216)) (node (lf 10671579287) (lf 9076798002144061571222) (lf 3342661) (lf 16443277380)) (node (lf 1417261) (lf 1013431976446263456) (lf 117656804573248) (lf 91269397528596)))) (node (node (node (node (lf 1597573) (lf 972881983183716374) (lf 1597573) (lf 1597573)) (lf 7449468971) (lf 125909316706469) (lf 1008926172627337306)) (node (lf 1187979) (lf 13490495683) (lf 2023603) (lf 14362001460)) (node (lf 1319061) (lf 14027448519) (lf 3227927) (lf 15301804132)) (node (lf 12013838499) (lf 122610245001371) (lf 3457387) (lf 7305631303900850290696))) (node (node (node (lf 2483200005) (lf 972881983854805024) (lf 2483200005) (lf 2483200005)) (lf 11216124826914795126800) (lf 1630363545428901930) (lf 1080949679992520732)) (node (lf 1140957193) (lf 8486466154191170060422) (lf 7986798647) (lf 13422362678)) (node (lf 981871590655615114) (lf 15101206735) (lf 3211559) (lf 1103500665089097736)) (node (lf 15369281669) (lf 123710025195727) (lf 3219847) (lf 111059801817096))) (node (node (node (lf 1122439) (lf 7969786166841337839658) (lf 1122439) (lf 1122439)) (lf 169328347742228) (lf 132507192090855) (lf 94561624293420)) (node (lf 1204243) (lf 7969930299079227113608) (lf 17248952545) (lf 1035937872303685696)) (node (lf 846763051944411276) (lf 14430134419) (lf 3391803) (lf 1103492970118201376)) (node (lf 96768164659336) (lf 53332689952801) (lf 94567329103916) (lf 7969786150348663422988))) (node (node (node (lf 1155211) (lf 122058944790596) (lf 1155211) (lf 1155211)) (lf 21475369008) (lf 132507191877809) (lf 109962706092076)) (node (lf 10537312389) (lf 14027415693) (lf 3211529) (lf 13422755912)) (node (lf 14966841503) (lf 1777753) (lf 3195211) (lf 1103503967784779846)) (node (lf 26941055082509) (lf 1859683) (lf 963880280480464968) (lf 96766955749396)))) (node (node (node (node (lf 1204363) (lf 108861718052886) (lf 1204363) (lf 1204363)) (lf 16040468655) (lf 1892455) (lf 774704901304713244)) (node (lf 1695889) (lf 15369543813) (lf 1728691) (lf 15435874356)) (node (lf 1777825) (lf 14966972619) (lf 3162395) (lf 131957099724906)) (node (lf 8338730055520019054755) (lf 1126020317460381850) (lf 3457393) (lf 7969741112153366380552))) (node (node (node (lf 13221568645) (lf 108862389141536) (lf 13221568645) (lf 13221568645)) (lf 11879686289) (lf 1126030764498763946) (lf 1080949679992602652)) (node (lf 3288473609) (lf 44535120453701) (lf 206716307161176) (lf 15301640246)) (node (lf 18143888236557) (lf 16174948553) (lf 3260715) (lf 1103490769752735756)) (node (lf 10847144907794593103878) (lf 122610245099727) (lf 3408255) (lf 122054918258696))) (node (node (node (lf 1122313) (lf 118759067680816) (lf 1122313) (lf 1122313)) (lf 1396180759362289686) (lf 131407411994799) (lf 900814488306368556)) (node (lf 1812127763) (lf 972891882211803272) (lf 3195139) (lf 15301640256)) (node (lf 2214846487) (lf 52232775721031) (lf 3350935) (lf 16442982432)) (node (lf 90068884478223274941366282) (lf 53332287299617) (lf 1138740) (lf 122055186694156))) (node (node (node (lf 1155085) (lf 8781623065464292442182) (lf 1155085) (lf 1155085)) (lf 5033730115) (lf 132507124760752) (lf 125355869110316)) (node (lf 10256632915856606773254) (lf 13960298636) (lf 3326217) (lf 131955757547606)) (node (lf 10625756950164884652048) (lf 66526963769417) (lf 3359063) (lf 1103503968455868496)) (node (lf 103915728511141) (lf 15504023779) (lf 14362435670) (lf 108861583835156)))) (node (node (node (node (lf 1597587) (lf 7969714100451206758426) (lf 1597587) (lf 1597587)) (lf 16040452263) (lf 1108016365720846534) (lf 8855211860285916020764)) (node (lf 1302663) (lf 56630687899719) (lf 991351) (lf 981902372551442484)) (node (lf 2080612379) (lf 16040845519) (lf 3178785) (lf 1008923972329013334)) (node (lf 55528894275589) (lf 191321466421276) (lf 3252619) (lf 972881982244192264))) (node (node (node (lf 13221666949) (lf 7969786163542802956324) (lf 13221666949) (lf 13221666949)) (lf 1080961229026328720) (lf 62129856929895) (lf 123155772080156)) (node (lf 10805715085) (lf 44535120453641) (lf 2056381) (lf 983094)) (node (lf 18143888187405) (lf 132506252353737) (lf 3391797) (lf 16442818572)) (node (lf 11879637157) (lf 1008928926708908190) (lf 117656804573195) (lf 82472767504396))) (node (node (node (lf 1188989885118226438) (lf 972888582937837642) (lf 1188989885118226438) (lf 1188989885118226438)) (lf 172626681348122) (lf 1080995317645164718) (lf 1026915279751790636)) (node (lf 12013756563) (lf 14698537163) (lf 3260675) (lf 983104)) (node (lf 6375596055) (lf 103367511432038939215151174) (lf 3522881) (lf 2007230)) (node (lf 8633859947400709554314) (lf 123710025113761) (lf 1105974) (lf 84672327663636))) (node (node (node (lf 9731940485) (lf 118761215164496) (lf 9731940485) (lf 9731940485)) (lf 13624713411) (lf 974899) (lf 4295409716)) (node (lf 14429642899) (lf 5436465223) (lf 3211535) (lf 131956025983066)) (node (lf 10805813393) (lf 15101272279) (lf 3342687) (lf 16443490398)) (node (lf 846773498580123812) (lf 15772475619) (lf 15436144742) (lf 118757188632596))))))
set_option maxRecDepth 524288 in
private def p15068 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x2496036806b124924a62d2858c924f169425b492587e610c2471c8e305d5248e1ff8434876f0edc1a683909243059c06e812a8a4301e42908176923f0d341d68390923b09f41b088da81c304ac09780e10721246e043814c921710144854919861e0ab248bc31b056515fe012857e88e311c42634915815e009402c489d82de2272294c18903ae14a40d1491388be1174488c3ff0875243e22880aa921b05dc03d852189f2148244ec221113924261fc843a91d323a40bb48db86360aaa2bfc57f00b122be1218258914f0c3c15545b5849616c629f855b04dd16be28884de81270254049826a89ab13f426a451b81f2146c09145ad81d2169e28484de8b3f13c402d4301816e0b24180459b8442117a2ccc3351211164e19b847a8b1f13c402c458991b60162195c55f04e10c0623283010655161e110826c8b0b151c29e45298a5214d22bfc4ef09f201ea1d1c15d0745140e0258502817b129405e452d82ae14b21b2c36506cd14c60ab85308afb019c2be452f841a14ba16ec2c9114d0166023805880bb011c02e405b808e016a03ec06700f9075e03581d6824701a4091407980ce01e2150c06d05b9013602682a08547013415140f9809203e207dc04901f50b6e03682da80f7019c03d45618b4e161a2a4c5a70a9114e62d8853889b7167c26d45298b3e14a227ec5ad09f9134e2d684d28abf15842af45558ac215522a2c5610a8915ee2cc858e8af316642c445758b321612241c5b50905155e2ab857e8ae7155c2b945678aae159a1a5c593069515962c985788a4b164c29244d78b5e135a293c5af0ac9138e2d785268907166c241439f8af60e7a1a5c5750695001e271800689bf137c00344db89b6001a26bc4d7000d134e2698006859b01cc45740c5818a0b3244cc0c91131104e24d8412886f12ec21b41bd80a606f20f2c07303c9077603981dc83bf01cc0ef41e180e607820c9c0730325078e03981e2872712f41c9443b897610ea1cac4bd07290e5e25e8396872312f41c842ad80aa0ab2081c0510205022603780888823126c20844158936105221cc4bb087110d625d8434825b01c4096412b80e204aa157c055055d0ac602a82b08557015415548a38502228a443c053110d242e2018022919702dc4654909899e11ea159c055056514761df83c1069a0e5a0fcc1f90a39145e2d68516920f019c05981ef005a01e2482c27d053106de02581b692070e0c1f64901846a02aa284c5930a1123fe2b5856f8b5e15ba46ec073042602aa29dc23b01550236046853b01f10bae03a82ea8b3b0ce423d457d804a01f2061c0c3040d14c602380f889fb13f404645038a0606da0dac5b10b3a120a07bc04701ed017e023805e81ef00a402c4003808e03dc2be8531036a001400188dc81ef011c27a851301ed146e287851a91fb085c23048fb842e11ca47cc55d04e523de27884fa8a9f16dc29bc5b10a9d07e62c98536807701bc06081f9007515762d2855c9183127c25a454d918215322d2c5a70b4923d6121824c91e7099c3b048c584de23142a648f19192092a477c33908f123b625483a7099923ae121824a91cf091c12d45b38b6a16cc46640bd8486096c2a685b50b4212d201ac0bd006914ce12188e689b3075c04684d90a6523a629184f18b3e13c2465c04b1195239e12588b904b523962da854c91c709fc17d48e180ce07bc03e48df919212d2465c02700b1165e46584b489f316bc27c403b80760222297c06b0096062c2cb81d70a5e16bc299403580de00d404445018a0202322b6c59f0ad9165e0c581b681ef016400080f68ad301d418680aa8a1f167c287453b8a1e167c28044e189c214ea285c5ad0a150e8e02483a28a5b012401480b50a330164046859709d913fe2d6852c89bb16b42b444d98b5e13fa10ac21504d5135628f8176825f01c409743a381ae023427e84ff0a02135426c84dd0a3e1464287817702460e8c07c48dd81ee016446dc50b0b5a13b246cc5210a0f16bc28348a180ea228246bc4e10a6123562db858b8b62162a281c531011a1384281413180e2037409845978b5a13f2273c4e70b2d234e24f84eb0995224603881308a97127c4484269866a11ca133c269014a099a274c4e90a9522e645c854c91a3230c275c4eb0b65233e04082fa919b127c26648b5916a1532465c24d1193168c29fc5b10a7d13962d284e50aba09ba275c4eb0b4212da1afc4ad053e0d7a463c49f096d23162758558918712ac26648c189d6156413848bf84e2095c2ac85478b6a151a45ec17504e115062a0827109ca157245dc5b3117316d429e48b78482093245ac5b50b4122ce272854904ad15de2da85769163169c2a048af843607722b1c28d000e158c2d684d2915b0b9c17a48ab89560952454c075062a0a0417548a7857a1eaa452c055055a12c415545118b2614420c8c09d0146008a0c7c18f032212621b2c4b106ca015418a82ac9147015418a82aa91430c5c175489f88e611ec10b889d863e02aa44dc48b09260d9a44cc3df06220d021b5c36b091a0d921eec3dd098d0ef61878055059609f415643bb877a029c1dd42cd861e0b341a0489784c2131a0c9c19303b9225625a840b1127168c2c1c5b10b05224625a84cb0b42223e2da85b2911b1c1c1b986f69117129425b4889848e0962443c193043206f20f8c22b03e1) (q (ReplayFast.packedGroup 6 0x1eec036827b03be0c1c401846f00021fba0efc0af00da014c3f380a1008a004c2b5856d0ade13e428082a10afa083421481e703be1faa20cc357009e0afc3c2435780aa1fdc089800284a70754444425180aa0144249848b06d908462218968802b02d44dc400380a2084400182c1103a0a8c00a821100060b0412883a112b60d5c42b425180a62132001c05500a6212402a8051102e005402a88550416084405b82a302be0e844ad800304a609444d883590c1a165c2ec4357861201140af835d0b7e000605b820b09fa0234276800100b1084602787b305460e844ad85e10f39005602780150f0a005421182c10ffd005615180150f4e0d5c26183a112b60ad4051809100aa014c02881c7021e0fa41a0846f064e0844160884d103a220c1ae84190c15084602a872b05da0154029805110f6210c4248817106e21c418582110a590d5e26183a112b60ad4051809100aa0144027810f07d20d0423783570f521e1c3c78359079a18221abc05300aa0c9c1d0895b00a2013c1ab87890f2e269c1ae860a86af013c1ab8609079a1e4a00ac0150f4d0f8e0278519137d005600a84c111e60ad405180a1012211c41a081c7047e0f8c0f387d311ee270416082f3107621143b687d491ef0a8c1d0895b009e1ecc2f0c2a306ae183446085a30a7e176445b85e08fa7015402787ab00aa1cac1798055106e210c3e9876d816a00a407b88f700f91cae43482c710e9005615a8055138a005439589c10eda0b1c3b149c185760b044364519858214623d3c055009e271c16e89c913821e9a4e4c2c10f61271e47f89c10a330afc43f42a3854609944e182c10a31271647984c693870154136885c9383015419149bf8f66013c15e87b08e5f16cc460472d8f560ae43d2472b80aa013c397872d05721caa4dec011001203c2132c0a1013e099402787a08b3f014c027859e93771294400c8df116d005600a800909360a62151c113054517062d184278a7e22da191c873059221d2151c42306460ad4051809100a601444d582bf05760b043ff87fd0fea1f9c3ed880107b617041a082ed05e61fec3dd83030546009405786110832109c40149b9826e15fa4dbc4b309061682191c3c5064626ac1e2887902260c8c47fc04f0f6521f61fb84128f6f013c0e7452d80da14b22ffc2bb058221b443f888105da0a8c43e4323864617fc43c88fe8bff0b0419181130a3309b4432432386460ad4051809100a6108c15d82c10ffa1f9c40087f506820bb417987fb0f7601b41818025015e0a8c28c85ff100514663ff80510fb6014c3f3842788de1fbc1058427022e1f8a213c04502ae146216dc53f049d0a8e13d83030146027c20b83c1077e0d541c382db0545108e02a87f6864f109c245842286471edc19382b506460e1416489b180aa21d2193c7b706460c9c4d8835505920154028881710ea1fdc08b802701a220dc2c48530936b127c26449b385ce10d24d8c7b705920c8c47fc055022621d243cc3770c051ede191879c8f5f0d541c2479d809e0154050809f04d61e723c6c08705f5140e0c3850286470c8c051809f0f6e23fc1aa83bf057e013c15e87b302261e144d487b70f1a045c43c478d82ae0e1c068851b01f21e34286838f0ade26c43d748ff809e0afc15e87b3056a0e122ffc4190bfd0b6e47f82da936309ec16d426d8142027c13649af8a7e092a4d6c54111e926ae027878493530144027878a90f3013c3c947b780aa013c43c82bf0f6d16d612085b4934f015402787b508321ea24d2c0a3013e015402883c1077e0d341b4488590f2106444249a391862686137899f8abe16f24aac26112a922fe0cc859f844a073a281c20b0a0515c60ad88be86530ca42cf8570933b0644156499b863a0ab24ccc097012a11824cbc2870931265616f83b68a37056c06b81350a35264e49784b881b709840a6815101b622424c8c08105ed263e267833907d926361f9840893170b9c17c498987ee10424c3c43f07ea10aa4c2c261010e080a488c07500e624424c0c07500e20e52307c3a9074e183a00dc07500e62424037801b001626024c1c43d0995260617c82f7066a0a624bfc06f00e2053a4bac09d013201d4038897507820e524bec5a30a7e23aa4bdc07500de0ce417b496d87e6102a2a9c57b0aa5040e4b6810292f312944bc41038132005c08189750bf122ce45985b892f3095c25b84e90b5525de1a082f692db25b41cd85ca92eb01d40388973869a0e5a4b8c33507d925be2528247117d25b60378071021204140a4496b82761f12269c04b030e134a183c30704f610641514969894e132a4b3c0c702ca02aa4b2c18d03b916ce2d985a092c7224c25a495b80a2256a494c92908592586234895f89ce16a24aec92f1115256e02a836a8b1f10740de44fb8b1e13ea03cc8f700f100c601880e8843701cc10d80aa89af135c277408d809202324acc16701ba040a4abc31b0561252e18a894a92ab021c0a8495387e2102a4a8c34d0725253e22084ca929b10241f7843492970a041564949810e081a4a3c2e7123d25162d188c09287133c2634941899e0cfc1f6493f8482095a49ec2e7072d24ee0c083e6885f1104217493987f210d249bc2e7072124d61fe80229267130c239493180ca0b5a29dc2330a7524be2ae8270925b044c0a5492b87f2104a12fc24304bd) (ReplayFast.packedGroup 6 0x1a7434983770d151bc61bb86c68d231bc4393871f0e4a0a7c22488768a6301bc03a808f013a25da1ccc69307321a4222ec3f5087e1e3a1b8c45d0a620dc234fc3990dfd1176379870906ea1b9a20fc2ab064d0dc637c83710ddd06ee212841f03761172128c3a7074a1a7a04fc09f077e0942186c30d05f11fde115826e8feb03a446c81768fdf11044da46e1874e1b823f5c9a109951f9e1fe83f713391f8e4b088c08fbf109421087db863a0aaa3ebc19d0b1b127c2c647d384561ea22c6c8c1112a168c24089ae8ac30ea41d2871e883716342b0841a8f93224c25941a787fa069c20947c7863211da3e0c0bb0a050f1e3e083d3078e1f0e138899f11851f06445895d0b420f2444788c28f7f0e6c34845f3889217cc46a89688f6f1acc1cc86b48df719cc1cc86748c7f1bec1cc839b0c7d1bee37d839d0c79139627284b48f5f10f411284788f5306742da47a792c62632352c2250d4917362e686d28dfb1bf41cc87028f3b09044db4797866e1e323c7c29f06ea1e3a3c9c1c708f51e3e25b85a90af2106a241c241095e120a3c5c39d0e111e1e20a8413052e24d23c2c39d0d251dee47d847a8edb26842d2475591fa11ea3a9c44d08961cae068807c8bc7178c445472386720faa352c17304e5184e19c83e48c230ce4239460b847a2402304c19d0c0f09041254285850a265a2ffc19910f917ce1fa8449085517c611281fe8bd704744a845e9863211822f3c0010be1178e12088f08a43148425b430d85d60c3417d45e1893e249a2ecc0010be5174600085e28b9b0e6436a45c191f212da2dfc4cf07c916ee0b989548b6708e410345a58956132a2cbc17901551656072811d029d163e45c88ae8b13230445a88ae8b0323d446488c0850f0a1c13f84108aff06540c6841289c313842dc457d85262622096c0dd025915be19a83e48adb162c2ca84668ad71c5c22187108abb110422487128a630dcc1bb86e28a5b14b4139452185b6168a28cc0ff06d913fe39383a50e45028626783ea8027004c05081e489fb16cc25b44fb853e106a27ac44111a513ae2e0888a885f10bc220857b0b76132a270c5a51181135e0b080aa899300042e84471835a105222dc1ad0825116600085ec88470c94235441980ca046a11bc237040d0f3e220854a87970f3c1e583d70ea90f8e22486a487b3110c2a543cf8ea60f3c3bd432981720ca21c7c4ab11a10d760588520800702c4001435b816a05da063c0c7030909961908264860f034c183402d805a23821abc9c10e55022e0b5808a864700ac2114219843e163a0c9c21903250b760e6847684bf01a4035825e859b0e84397429d87020daa14dc46b12be12e2136c35b12d6207a132c2bf09f908be11787b105ba1eca117c519064501e60128078811b127c04640f784fa229a03cc0af00f2016205bc40305ca10d2051c2611285024622c80a908b5011601e8088802b17ec1b985f4800301444e18045000226a4160881c800301144e18051009e000415d878a800301144e180010122014415f881b00a2045c00a880700a20bcc01380b508e21efa048c051009e01143c5408d89d61322001c02b0005022e1c7812c808b0114132407d82ae02ec04640678142024411f404586ae045c4e182bb011603dc02282f31069011607b8357022e014c41380f713860004013835701a201f408b80450f9202bc03381c7104901f607b808b06ae045c4e1800100fa02bc05b87c280fb0ad408b80d10146024441688cb09da142c298807d045e1f1c23183db068101f646584ef09f2009c136807c845f232c10584f509c208bc3e4826d83ce004c0f58831059a20a207bc08b13860aec000835701ee02d40138589056a034427d40f782ae02d401380d1078a0f6c136800301ee14c43eb426d816a0bcc2c4853110dd03de05a8588811709b44e1406780ce061c04580f70536135a045c18700ce02bc07b84ed0a1613fc26980f9053a022c0db426d857e09b4430435793860f8c00083570ab90d6e09f81350f810d5e1ad83df12b605cc4e18357058210641ae83d91326179a20cc9c3058222021ecc35d0c190d6e4e1835b07b20e841ae895b0c190f664e1835b0c260d5c1608001057e0394028804f023605cc1ec85810abe05cc13885ea86b7270c1ad8419009e0004072805106ae046c0b982c1057e17fc30884a1096616ac2af82710bd110661d0835d12b618221adc7a713860d5c16089c105e61f54057839d0afd0d5e4e183e3000223fc4e1835b0aba0d5c1ef818112b6173420c839b0c0d15760728051009e046a298c15f06ba03e2296c55d09711406115827289fb21a4162887289f71ebc29842a382ae02d4151447189f6108a237c0530f6d108e09f80b100f510661b7805500a217d41b583ad06af21e42fd4307805604ec0744003827e2432000c001060e000a184c2b70f490c1e02781130f0900060008356854723a402c42a18b5212e2000c00300020aec08987f483bf0eac2ab8514802b014440a40018006044c15183570612000c1d080a1013e024402980450832077c150815f06ba26ac3fe87e705da0bcc19c83e10ff61eec3f1806d002a00043ef87ef047e255407042a180a21f6a0efc357054601440ef835d0fb5077e20c82a306ae0ad44d58309014602440298051008a1ff43f387db05da0bcc1a0815f0ff6))) (q (ReplayFast.packedGroup 6 0x14744c0409f802e10441fd84950926069c26481af061a01bc040802301da07ac04f80e301fe03f41c283bb04ce10441fd830d00de10540d381e30752127c46385a1111e050c17a8331015608d44c181c10445050e28c8414813f03b420883fb061a10540d7812501ba050c04f83851101027e1fd848b092626240f682f5066224641df809e802f06bc0d38291049e124c24a8017037a07bc0118071072d06f607688d50252038c1cb80ff01fa0b7c1e04017849e0a440d781bd002e026404d809d0fce09ac1df809f070a0dc404c809d077e218c30785f6837b093c20782910f0e07ac0de41ed915222841b641eb81da122c24a849306de0dc407f881f024a038a0dec24f081e0a443c383f7034e13240f181af037a0bcc198833d077a0d7c05583bf046a027c1c281eb0df506f6127840f05221e1c0768495092606f407180ff104e24cc21e83bb070a099c21241bd849e103c148878707ee122c24a84910926132408e80dd037a0bdc0a1826701da07b41c283bb02360b7421e8385084907b60f6822508ee23f4346836c83db07b436f86fb069e09ba0f6c49f096e168c2d585370abe09bc39788e70d5106f606e80ed052213240d3849b05e207b445488a1052e0a14112823506da05441c28173037a09441398559111e14b4360871d0d2109461c286cf039a08ba127c4c908260944038806f00ea026417b8929097e130c0cc85cf08da039427f86ff0bf2093c299853d111e0e2446644ff8bae127c290446d80de01c40cc814902e611b424f88c70b42223c0e3898308e912fe04c807100ea24a4037801711ee043c0a6446d8dfe1bc4121854087530ea4431434f8ab6156429b888f0d8a09740ea84fe84a306bc0d382910046104c264849b04a2130c1a7835302520e5c17882ed05be1dec30a434f89860d3c1dd8371070a071c1338475087a1096431854b07510d3e14b84c3033210941a782f30f250d3e07680ff0dc20d3c1af8149022e207a212c34f097e130c0a2812501be0bdc24c8331067a127405588a5046a177423a843d11a6221214bc2ed05d60c644994251835e069c148802301da09441a98129084a0e5a128c1af034e0a4401184130992078c24d8297070a0dc428c80ed04ce1d84263846d029e0bcc13383bb0332071c0e5847710c610f43ed822f04a20ea2370c48d091e038a236c0ed01ba071c0e081cb0dc211b228cc1c703d90a5e0d781a70522008c20984c909360a5c01181e304ce1d8426380ed0332071c0e081cb08da0bcc23b843d0a3203fc1a780ed028605e408b80e3091e207a28cc0ff01da052c08d811d06de234c299869c88db0bdc0a8833108da088c2cb429781fe03b414884c905e207b445488a106be054411a851904d6249a0d7c297035d13260d383f90822104c14b819911fe0bc417682e10bb6132430ac07503de0d7c0558597047a240a2edc23508a611da2e7c5db0b9e212c30a45e787420fa22eec6ff0e4220b42c283a101e614621dbc391072e0edc0b580aa899313242e885d9000217742f3882d0482178c1e685409207018c066472192061afa1fec3fd0352104a0b0c1611121158609480ed029d0ea62b083a90e4124364cc847891930814103823303c9213e1d68950907b113c21b47c783d222ba143c193119107be03a890c813f124c24583fd06da040c04f41ed850e0bac19887c683d707ac42787cf03da20fa0f5c1eb03d207bc3e641eb8f9607ac41e492992e60e5418883c08d9f1b3c36648c9864e23244514927822e219246ac12911a9107e464841e8427084c10b8436921b09fc01148ed81a203e238ec4cd11da158438e49038d6a0ddc35745418a82092a362c4cd11861b12442c8850cf92406255893e8a330dbc1b58370813f122c2498519013d23fe1fc89390876063447c46a98d520e94355409f8322027c01148fd9232266c23b48fb81ae01f22c2c6070b0a24fa1c9c1270725221638c869d109707542c74251811a231c4be82508dc3050c08d46cf8dc21b3c442884a8aff0fe421d857f11f310ec22981dc8d1b23e418f816b02520efa128c2510d1923e618f851d014a11821d4c3a70e390d7e09280ed02f205221a2c34507520d7a47bc151029e05e444848f3874213820b8c17902e123c604382f68de31bc436f46c5894e1b12474c49f0d81165e0bf859691c705ac0a6458f8b1e23aa470c3f908b523664be88c091ab0d4c1c944e189c226d2438c87105ed234633883750cdd232e36383750da1232625884208863074416c8430917309f4157489387e610aa440c1cb023521e61c1894086fb0df44b844fb887e13ea43bc33500ca0e0c16b46c1895212ac3604871862e238a437c99f0995215619a8902909b0cec19780aa8bc30dcc37a442585e2053a200c401084913f624f84fc85430a8420545b991da17842dc484986e619c2150c57505411e76252879c908b12cc449896c908711043b64837810a054241ac11d029520b646188bb0c0d1b861d286e090530fcc2164827820a04240a5428586320a14175482588f60724168481f86ce0da418d83be88bb128c22e481b88821f8a40bc2d905120bd240ac4410b49201e11584689007045c49644258372109201bc037039d06be0d784148ffb08ac27247fb925212d2393c4a509421ae2392c29308211c7e12084a504a91bc637886d48dff) (q (ReplayFast.packedGroup 6 0x1d92006c0050e62000c00682c70ecd0036006830f000a1cc400a80bf0936131402e84f30aca1bbc34586e906f20f142c687d70682066433780cb018500360028731000602fc006805d09de149c3b382750ee100361b783568007005405f836f090a12241448003001a042444c836701ee02bc04984ed0582142c3a281e10edd00361798289001a0b0402680af0e9a1cdc27784f90645013626282f301ca05441b7811b05da1304244830f01ee24740b283e907220d0409680ad0276016427784f309f2149403d873501ba1cf2006c4c505e603940a8836f02360bb4244805d09da13bc26e84f9009a03dc48e8165072204b4006404d809a0c8c063404d8e6e013439c400380061de4164809301160bc40b681628117022c17b409386de1214244810906d21b8a045c36f01ca121426284c10912046c1f6815106e20d8c045800d827618e2001c36f012602fc07284c10a9a0034005803d00820bdc451894b01d6046c1f6891d01f61b9c16487510e761ddc0ac800281d70dbc242848902120d9c3bc82c900ba13bc27b84f90ae61d6409281c3043203ac3ae4125890e12140e78125084103ae01683010e8102be02e805905920b04057876b0ec60bcc39b40bf804e1cc2002c005017e03aa07dc36f079603ec3a8416d804e017427684dd02da01343b583d705fa0ca20b6c7690ee60f5c11141638e9a1ca4013805d09da137402682f10e9d054e3eb867481f70f341eb8776817f0194072836f023612243ab80bf026604d43a5816712b204b40a9836107220bbc17882d6817f0ad40328731004e0174279852506de039408d80bf01f60d840a9c2d305e60b5207dc0e506de11b431d40eb80ca001415a8731004e017427784f90eae0c8c39f40c78e9a01343a740bf8efe03743ab400586de12142448163000a04241b4400584d6009c1358163054e00540b982b50936017427784f30a0e138c2b2837b0e4e12d42d185ab0b06157c05f86970d361a1c075869512a6140400281a0817f0194072836f02c605b41b082a7056a09ac02e84f30aca0dec3938153096a16ac2af85a10a8e168c29f84ef0a0e13b42858173044205943a380d101f6090424d84c504ae03440748133117a0614063824b0dae02fc0cc819d040e1992135c0650e61088635a870902021b520b6c16306de1214244810906cd058e36886f902e604043584153878a019415a8731004e0174279856506f1040e0be83b507d100563af80150982040c11a822111dd040e1b7826b098205f40b783e88127000429685ee802b00540494101894a050a049c37101260dbc07284c5091204044bf809f0c7d04060b6852d090a130424481030ada040423a8367113a1d7a081c52d0ae20c44055401581260dbc15a806506661cc4013805d09da13bc2858507020605b40a9801500e201bc3a583070e7d00561b780ab054a0054306415382a6058c476874682db13041ac410380ca0dbc199809301ca130408d8051020605b40558359846a11d4110875e82db1d5c1b780e5023604040b6877f079a1bca049c0930ebd0c46296848509120c441ac4571898211cc3bd852d090a122444f80ab063a0d8a2b6c1cd02c9153624d89048623029c2608311113d0a9629682a501550596242848902020d9c0b2811a8a5b1214244805100aa0da2199c4c1066611cc18e82d488db11b44ac811a8a43049423942a5890a13042448097054a0ccc44f83628a3b0ffc21b451987ea10fc3fd44ff911209bc0e885f083db08940f64125863e049226dc065039d132618f8317124512fe33582110cd9127625e84c6892f03440ab87f4892b0ffc41e448f86720bd2245c44f124511b6262814a88b308740f242b1861e0ac209fc8c5111103261f280c907d104ee09d8749027e1cca09dc13b026a1cd2215c7b90fba04dc3f040f981ae03e2165c2cb01ed04ae0b5812a862b0c5414082b284ab012c12a44258a1e136c1a388ec881f0dcc2dc417b80ca05ea1dfc3a113450ef624b848f06cd0eee1c1893a83db0fcc2ba857b03da102a1d4c56d08550e9e02081ee874712ac2c2436d895622cc4614359861e0d8a13dc2770066137a0f0c15f06b223b2026c30304f601320cac1e103ba065421a40dd879a05641ad408b81ba022a13ac27505720a321afc3f9086d0a5e14b855a83d717ec2fa81eb074e13f4301434f8a9a239a17fc2ff0c0600542f282ff06de256c1d085df0ba6014c02789a3117e20b2186c8bb11e90bfe30185e50bf613f41e4849d125e12da14bc537050b090c12d4251857621aa127c951023a239a11ec46912be12d2111c2ff0651085e123825483db20a40cc81d103fd07ae1aa80150c0502ce04382f8805b02cc01641bf82aa15c20dec069074506460ab88ec82f70a9c1c082d4828724bc25a4125842e259a07ec75508e500fe01e803f0291005e00b80a184c2021c0d685b2802f005c267833908f611cc112843d01fa02842e885d9093e1faa07ec4cf06721dec239898908220bd41fc85e88143005c19c897b035e069c1488023099e11ec11e81430ef611cc0c080ed06fe028444f831f024a0d7c07e82f10dc215fc230887d07ee06fc3ef4143899e0f941f6817b113d038e037807505f1027e0388075072d02661ab87b2802f11640d781a7002e10442498491092a0fec04f81bd0046064403880750132) (ReplayFast.packedGroup 6 0x5cc2d083e9111e0e8446640ad835a08e420a847507fa24ac23d82f3040101de0138261003e009405683a100d201dc186863107361b0a03bc0690c5a01dc35f813506f502b6261836f07d205cc034862d00ef1acc090802c80d31a0c1cd862080b7130c23d405782421c02023c6a3073618aa01cc4571245009e00f86d304c20e6c3194025804a007c13084c3004e099c1bf83ed07ca0e84097817300721f0c1bf84fd0c621b0c0908820807300e427e86ac80730e3c36f402586fe007c1308027025e00941338820804f0dfc081402584ce130c1bf802501c6256c1f480c9078a007c1aa886302ba0424407836b113603e4013851510be155c1c68305075500ae0d281ab0045009e2618569050222a418881d9086e115c48c402586fe009401382670fa1009e1ef802b00ae0dfc01283c5004e016c08d835504c20bbc0fa81fd00720bcc0678267008e01a4407885f10a2210442c80f904ee062401485ae80b7041413387f0804f015c072802702360d84133882f016a01dc29184f100b61f4442d82f30576216203bc155026a0d6a015c02507be0dfc1e2835500ee0314056851101f200aa062c3c506fe0f7c012807701a601a41aa85230a3e143c07c80c50216099c3cf40c58f121ef417781fd05e62064404881304ee00bc26981c5101502b61e2837f07be009403b80ad005703140aa813502ee02ec015810b0f7a07ec40640c58f22042c40240ad81a6039401283df076a01a41bf83c50092056c05680c505de07f40fd82f304ce0e4c0798839104609ec41940f382ee02ec42940c5823a1f14062817701761f3c10a87d0815b056c072811d078a02b43e280c502ee02ec3e781f303ee1f340c487ca815b0394079811b02b60f140fa81fd03f607141338393015a208c1ae883e815b06240c3884680ef0d540e580f90a1e14442918077015a04443c081f503fa1e640c48794815b1eec0fa81fd0fd206243f2407780ee072c0ad80d7009201a409b81110fc202b41aec0bb02ed04de3c082ef03fa0bcc3d6879504f61e8a056c069023a031417781fd05e61fe43f2827b0fe501de01581110f7607ec3f6402b8f0207ec3cd402586fe0f141aa81e700ee04dc0aa80ad06ba148c01580250a1e03e40e5c1cb020a04443c441cb8fb2042c3c1407787be0d541e2837f00ee04740e580f9100a042c0828791018a01e20e5c077023a14341db84f9022207340e580c51056241c41143b78a1e144429184f3015a24543c84393826a20ba19fc41d055a0cfc22f42a582e6179a13fc39b0e01007e13f837f098609fc130801e84ff0984152827e870f239c33f42a587260e7409282a50c6509fe349838706aa1b5438486b504fe0e844a8811d01790e4e1ce862486f723342a7828486f31e143124367869a0d9a07bc30b01ed09fe13f86b486cf0d9c1c8427f848e09fc461401f803e247c1d683e5066a0d9a1b4c3ad06810d9e1a6895112420d92186c30d11990b8e0cc853282cf04d413840ad82aa02b200fc2e3003d04c60b3813086c70d341db41df89461e3a07bc1df11d902c645180f705ed02b605880ac81f3056c07c4359866a0a4c17a4341899e184a199c225064211aa195c33505e90ca6072883486470a4c238431b893e050a188c3830add0c3e473813512b90c2610b852f11110c1e2678722807b0a6401e82f686070b8c14882f881c303841ca42e9876e0ba4055830187720e4a100c45904010bf61fc8725002d0bee21d8435043a117a16bc52108f501ae03584d885ab110c3f14005833a160c29f800508150b4e1f7847d130610da160c12b0567124c49e42a5893e0a9426684fd0b7a0f4c195427f86da16dc2de853f0a6e157c13f88f4854b0e841e48951052f0474016427f84e2146c12d427592fa231a136c293082909ae216855304b1092e2678218848b10ec178820484471f242064221804207740f1821d016d086625d84c683f3181c45d85a483c3114c48741038986040a0e1c2390b3906de19a82fa834304741cb82d90be5061621f846682db10f41af41659112239c0eb816383f2048a09dc2890f2d04b6258848d127a24dc09384c9078104ae173843a824b1e2c3234115835a21f207dc3730da103ae18e82b281cf14242954039807203c200cc0190409038e0be83e881bb0afc18440d1830221e2065c19d1095031e44588b511110316136842a8187172c1ce897b0bf900660058019047206ca05fc5310526038a057c07500e610ea056c13702ed024e19b84c305260bec20a803b0b25004e10282070026237200fc01f06a20e5c0958390811718dc108863480f71b541ce863280db1f244c6405d873a190202cc86f04e1013612280e7049900b614b8270802b0b64449400d894a237c30340058902092a001c003000a0184006854d09360a6413f81cd022a071408587710eea1d743ab875b0e8e01b4181820b0e550036001806100c6001400a836f098201340e68115038a072c08587670eba1d5c3ad87590e8e0ae4161820b030e03440c887710ef2143428980c509f2141c46b83e9005a00c40db873f0266105c044800d12ad0136001800506de126c37186ef0d161ba42c687d7033219bc006c063009e12142628489039a042c0ff836906ce0c6c3af816f0435000e00280bf0e62000c006804d00ba13cc2b2877907a20de2026c2c70592)))) (q (q (ReplayFast.packedGroup 6 0x86e0c08383083225640a584c310a907b625280fb81ca2004343401d8daa086c07d84a50966168c0f685a909ce14dc29f86c70d0e181c0cc801d066622ba00ec01d01e21b7411284228437086c07d826d0332178c343421b81f61b5c25284b30b46162c29f8231061907b607284eb0d0d00c625282810969001e25284b50b4614fc45b800d005e16842a3824104aa162c1f989250f4e066c01881b5009a0e6c13c84df000e0d2c2b38375051900c601784b50b46162c1f989250f4e066c0da80d504f2169c0184121896a168c2c583f30f4e048444a41878f1a061c478408383da03c2009c7b7010e2654041821b00250d6e2d5855f0b42223c18843518332181c34342b7856e16921a7c4f50db90cce0ea866484f713d413d4311899e0ce40fe430d8dae19943048686860b00cc49283f3094a090445b819b0f3a095413c80d509be0d2c1c588e683bf0fd40ef43018d5e1ac435c845d0d7908de34086b70fae19620efc44903bd01461fa8051087e19bc3c78670846321141f9812100d9081e36c86dd00ce1b1a0aac1211319032606481550021005600a8478803b098400e40d981b210920f0c34d03c10816102867c80cf12b403341218512066409084310165081633783770ce9020e041823683cb081c102823103c9042646081090b510a56133886480870a54042804285ff223435e871704d219ea174c6b3073618b216bc8150d310ade1f18698854b094c33d42a38d6a0dcc358416982d2161a07fc0ff08310a7635b870b04a619da148c93100ca0e041264025804a0e1a140c5a30a6e199412986da846708cc382427b8d3209a4329427787420c8449d42758d6a0e74316427386ea1bd2134c1d5018d099645a825284b70fec148841084a3065c0a8424f852621da126c2d1062a0bd2075c0eb08e503ee07d86d48387133c0e1423b918e16ac2af85a30a6e09d43e3826e84670e74321421b869a0c020cac19508710856227847280ff1784381400185ee0e4403f80008083133c3084037808200da107c707073a1912100c5b111d5017602e870283fb16943d7826e82bb06640fc40bd83fa02f40ae82010de20c6c31c81750dcd0806363836f063605cc4c7415d8d5e231c2d1853711ce1b1c4ae813902b907f635784a503fa080437886cd071e12dc20783a1074a168c36486cb0a6e093a100c1330dce103c0ae86e304020f4c3e1420187420f341d2834f0bd61b920fec0bd0d5e1ba436384cf078a091c099868b030205741b783e907420db44d187c3061a20b405d819f092d0576123888b071e234c4c989790b4616ac18585370abe222412d826f041205720b2c36b06ca0aa44a5415d817606f205ec6ef02ba1abc31c868b017a04f42c0415d82661ba435786ed0d16230405e858d0fae16042a5872f0b4605741c4819b01a6111c220853702c907ee42783ad123e0d9c490828106d50426220810883eb16dc4a741f38262052a0f7c45508ae02aa014c029054507b6199878c83d7181c45b819901ca255435280f08243098409040e38372008a000c00101c500ae000802a83c3000417441d780020b5a0e5c0010c15071600081e0835700041d341978002165a0c8c00106c5061e00081ee82ef0004426416d8002086a0b0c0010a7502ae00080aa804700040114137826e1b9a0adc26f02ab07441128984826f0e7431c4123848e239c4bc81bf04e2035c09c81230a2e0e7a00ac43d0029003e02b8089001e228209ac1d1086d04be0c089548243021c102410989ce07b4234403d807a22b2066c2250199040e000890a80e307440b6401d8002021c0788233047625540a78071066223c417082df119200740b0408d899e09a2033c3f509f5014e0cc892a80a310fc403404f87420232008c4a100210026267859c8003000400485ec802310fc11e4009801206642ef8603001a174a004c0670022177c0298051009e073c11289bd02360dbc2e380090c05019e0b985df0c0612942f28053096a16ac2af8273044a136a008c06701a20042033c6030b3e177c03384a50ba612d42f285a30b5614fc2af88b704e603942dd406780ce11ba078c26112910156089895480230bfc02a805103d60e044d2829c801317942528051009e004400485c102e605d42fd838301e2046a07cc9b3092624da06ec0dd0f62094443940dd84ca03743d540f7909219d2038c07109ad03ce4368875056e21fa071c35306a2008a067c3f9007300e417d40c98942146205ac18b041a075a03bc4cf067211ec17b80c100af0bdc02282f4808f130c43e81f708f500b60cc88ea804f076c0cb40258d120484311401f804a007c130863e804b007c1aa8261078a00941b7802700ee02d40168057018a14dc47380470c7a0dbc062853711ce034c29f8607005e091c06483890f8503261b784c302e60fa407483a10a0a0db4285819080af0dbc1e280c50a6e239c3128047848e12940df8121026a01643e180f712dd00b6261836f06aa011c064802d0f86015c1c4864a8193091c1e2817307d20e8446189a306da16dc05d8157032214dc28788e70a46015c0bb40b580ee009c123801f06aa098405a8047049a14f429f888f0a8e23942ad888911ce097c25589ad0996230c480826f0616083c47d40b580ee009c261802506de02d2062c4c30ab616dc13882a5119902d62528101096a) (q (ReplayFast.packedGroup 6 0x1c073836905d100660038019006a00c4009801101860066003801300220064127811506010066003803105d212f4009849b00220ce44a18093008e0062018c011000e00c401980358d4e1ac435e8659094608ac220823c806700440738012806306044aa80e5093e12d42d1853f11ea1a0200cc6b10d72077c35740138026001c35b40158476197a009c007002200541bf801305d20da411b801f02121af2009c013046d00560038237000e005425186b0802b001c00884b50f4e168c2d082890b16223c00a894f0d79004e24f81208023004c003801904ea1c84353857d01f61ae435e80c9002208ac32c4019800e004c00c84b90b4614dc32c86810486075412c40198f6e09d40508261010e02fc1818019036206a42b08022803309d405086bd097216ac2af85a909ce03c4041822505260a6c357832504de1aaa009c013000e08da009c007003209d435b8681054609842c681990025006625c85a30b16160c13a86b707e605541504007894a001c25a85a30b5614dc2af801d094a12d42d5855f0b42151c44785a30a6e091c473888904e2152c461826f04ae082405d800f861606f2003c6db094a12d42d0888f001e001c40a84a5096a168c29b82a4800f00c4003800f0032129425a85a1111e0d5401a8815094a12d42d5855f0b42151c44785a30a7e180434d826f06361694480844d009a112c03e40318032003c25284b50b56157c2d1853f03d616844478206803b239c09c8270801f129400c84b50b56157c003801d0062003c019861b117a19d2019c4a504ca12d2018c0c70061007600c8031000e007c05084a5096a16ac2af8355006609c40b98175003a0dfc4c7401d894a12d42d5855f0b4614dc349801d001900ce25284b50b56157c2d08547111e168c29f85c90c4a22dc137831b0b4a1d4c4804031803200c403684a5096a168c29b88e704a600cc080406d800e014400c8031094a12d42d18537078e01b2018c4a5003212d42d5855f0b42223c1888007003200c400f84a5096a16ac2af85a30a6e160c02e801d12d900c625284b50b56157c2d1853f03d6048434a40198032129425a85a1111e253c36e400f86fe263c19c83690682060c0078870803300c400c80ad0032031c03d4019800e007c00c807306fe263c2678339068205f41d083b302c211e421e84e080e7001c03d84a500a212d42d186d70b16160c118898d02761bc2028c37f00a10066039806f0032080a06bc27708cd01b61298674806b205432240338272186a00ec19909fd001e25284b50b42223c0038033003a01fc13981ed006a019e34583750d1d00d62be8067006900760198007094a12d42d185370a7e22dc00e806d049e04f431d83750c7101b6006819901d10076252801d096a168c29f88b701ca00340cc8033000e16ac2af80d703d603a410d806c81d309b41b8406d81d201b446840e98dee0dd437640518302263a019c00700a203a401981ed025d019e25284b50b5215e4347869b0d2e019c191868a8067001c019801c806b0e0c2be829306b20cd40db8315006a0b3a019c407094a12d42d1853f116e14dc187803281d3014400380e901ce09ec003805101d2039c08a84a5096a168444782d7056d04be27a869a81cf034400b406d894a1ff2028c06d06f201b40738007094a007425a85a9001a066409782ff09ce09b443e8051046504be25284b50b52139c2bc820f022a0c8c1198137030a019c19286f280db039c00380e900da1a6c06481150d2d03a60998007080e00ca073c00701ae03ec1bc825b070a00340cc887d055e21d409b8233053e039c1ce86f281cf18ec321829f0c71035e00380c781f6005a019c00d094a12d42d1853f116e00bc12085a10a8e14dc13488e7018e095c06b81890346039c0744007803a00cc00384a5096a01fc2d5855f0b42223c34783750d160cd4103812f00fd09ce34783750d1601fc0688207902a1a6a03fc68f06e61a4a003c4a5096a168c29f8007116e01fc07281230436129425a85a30a7e22dc29b8641027b04f4473412f899e07f2091c2730dd100ce00e8207025e00cc1e284a5096a16ac2af85a30a6e048c3124033878a00cc13c84f50e1909e625282788067129425a85a30b56157c29b8123006509e61ad84b4840f04bc1bc812f003a017425284b50b4616ac2af853700660e74091c39b024504be0978695003a04bc25284b50b56157c2d185370a7e07ac14e412f826600cc25284b50b46162c118806d84d21942019c4a5108a01b401984b50b46162c49283f30b42151c29b853f048222dc0cd879d04aa0c141a383490b5903d607a825681ab072c23c401d803a035409784a5096a168c29f824f040e0d4443e4207894a12d42d48579040e1b4200ec0d5025e00740f6c0ad0187030c12d80770082002418c81cb05d605f41d88306815b133c05640d5825e1b5c0f680d5119612943d384b50b460a242c5834f002b133c11c848f067200520f6c4a504f212d206ac2b5094a12d42d181ed0d0e12943d384b50b46160c4b680330b1624941f985a10a8e09040cd8255036a1b4406a83470ac507b62138686825f007403d40fb866e15f41498290803b007409786d1094a03ec3438017119612cc2d485e30af2066443e820681f7129407d821a825f00740f6821b119612940f6812f096609e62d1853f0619) (ReplayFast.packedGroup 6 0x740898149023a0972005c02506fe101c02180bd003a001c0148181006a130c1f5807309920f0c052816b007e002c14c4035804a0dfc20380bd007e007403f8024805300a424f84b30b4601ac34d4029880e010c05e8025003a06041e28007026612e42d185a90b06139c014883b006a0c84197829b08ce02ec21e80b7055a013414480fa809b011c436810b02220a2c40e84970ffd00d60c083ed07ce130c069804d039a00d418f859b10c900a62038043017a127c012801d03020f14099837f00c20ac4133883110ba04643d0810d05762044014822280c300941bf8407008602f4003803f117201cc133829900c202fa03fc18101a601fa01fc2f5114600fa03fc007080e01b603982988087009400e8181000e0cd442a83bb0986006c069804305ce0ebc1d882f7010202ac01c8493020604a449e4043804a007419a83bb0706001c021817b09920f0c0b788648087009400e818110aa12e42d185830986001c19a83bb00ca0e0c06b806d076a01fc448814d000e009400e83350776060442a84c301a6006c1c180d700ca12e42d1858300da01fc081804305e224c203fc0ed01fd01b648b82cf051210241f7804305c20bc447183c2808704ec21a4025804a00741308007093e010c2688184808712d400e87b7073216ac2af85a30a7e07ac2e64025804a001c00e88c10246168c03280f50a7e0b9c02a804307fe0a9c096840100d9010e00e849f01ea23042d1853f00aa001c1738973025225d44b1812302ea03cc0cc80430205015603f82a30c1203da012c007097600742688025112e01543be402581ea0094003404381de010a03cc08703ce04cc03c8055822e015207ac6fb0fae0e6204cc099086d03560898864816b02d434d40d381de20da05ac7d70cf5022e09a87b680ef0b9c0938394809714fc29b804a80d7001433d406980521d1a025c8f506520a12024c1a50279009646980d509f9007e08489b30aaa10f40be401d80ee001c00e81e7004a012c00f84a5096a168c2d08547137600340cd819f0a6e097c12084a5085204d444488e70e3e095c1f780b5023e06d40248534803f129425a85ab0abe16842a385a30a6e00340cc89bb0482079c00384290e3e01a4084888911ce13fc297801f07e2120c1c580d280d3129425a85a1111e064c045404b804a00740f38077128a230435385ab0abe060c29b853f0d4e001c214862f0b8a09c4137872f0a9622bc47580bb044e0564222819b00d5009600e81e700ee001c214849f096a168c2d085ab0a6e223c2a3855f00d2009444488e7042e091c0df827104de012c0c5820d017601ac09c8629088a1692012c007070e009409a811d056501a624f84b50b42223c00388cd0a960e8421e80f900d1007603b8007093e12d42d185a10b5614fc29b888f0a8e157c00e87d701ea26ec0d182710282170c30f82110201068e25f819387fe04d207ac6190022195200ec077093e12d42d5855f0b4614dc00380f502c6009400e86290ffa185a0b1c537021103d633f86850fee193a069c6491112239c10b80f5016a034c0b1407780ee18fc03b849f096a1684447800704ea054e2d280d5118501de267833900ee08e40c4847880f716ac2af85a1111e1a1c0fe868080ef01dc0c9807b04ea054c1e3861c83271f5c1bc40d98326036432b419383460dd40c941a38cce07f432d4193832607f4334866b068a199a0c9c65d0cc20d1432d407780ee001a06cc1fd0cc501de06c82e700ed054e1ce815306f1062621e854a830b12742448487136624dc21e88f2826b23042d185370a96222421e813481b3036400c41838b4616ac29f85370abe00420bec5bd0b49057e21e851c826f1a1c3eb866482030034120854b120209bc46188ab088a057c3e0810081b31f5c09b40cf843e033a024c04901b1023e4bf82508003023c00040cf863a0cfa054c0a9019d05d64a986970fae19e2091c6ff0fae081206ec12311a21f5c033403f82320372005c00b032e00fa0b3c0711111058617389b305f60c7c05380e0812f0b9c4d982fb012e0c4c02b4155899e127209ec1db048901e63d980790fa902be37c8715053e1bba04fc09f015d04ee18f82fa8027119c1908012826f186c1cd8672813f124c04f410991ce0424444412f8d3e1c1a090c2e713220782084c1d1023a0b0207dc2ed129903ce4ca82e705f503a6048886681ab0e8421e80f881270ffc21b81930841009e1ff81b9004d01f60e280d48043252c049802100f9039e109823e81af0a3c172832a806700cc38c40c98aba15aa063c38510c901ce201822100e5025e04a809708bd01f6201807c818703cc061886b057a21a2061c2c3057221ca05fc7a110c20afc42e40a188821c6a046c083089e023204cc193064d01b621d806d0869024e156899b129602a40ca4083892a0ffc245844f050d01f647c843480e70b9421d404d80e6013414c4047808e0262039c07300fa0b1c16187b080fb1e94164886a80e721b443f82c50f6501b610e81dc809b09f4117404786ae1cb201ac88310ae119443f403383aa19f2018c27f0c8d00663df86248027160c2c5898d102e224a008c28502ce23d2003c0070d76001c008801906fe004c01881fb05d100c60088019000e00c41bf88c10b521684273888f0d7a110406b87ee8027004c12780108063004400c837f0026))) (q (q (ReplayFast.packedGroup 6 0x201a010c00f00130ce402084cf0012005c015805d06fa00841364009801221f419c8039099e00ec01a80ad035e022201dc0090082133c19c8307007221f417b831701f90026267803b0012010c131403b80820c1c19c80390936133c0aa8871007611ea021c1f700850106267804707c211ec0e38040808f133c1a083df12f6075a020c0410672045c2df4041867221f401c84cf0082075c04d809d08c100e624d84cf0432002411c82fd04c500d6060890c804311ec0e48411104a0a0c01a401f87ea11240ea824704d5003e00f800f000e1a7200fc00f000e1c6400f8021001e001c01c82530aa222c4304870e803f011c0078039003e04bc38b884b00a2066443e8712803f007c01c800f0042001c38c82530aa222c4475819904da005a023c00f00aa00841238039001e016c36d400f8042013400786fd0732008425585cd0072011c0e8835f087a07e40f487ea808f014c2c7400f804200e40f3801f0266101c02785cd048e018444488e703a60e64023819d0a8208a441683a3001e07e2030c0210072154445886090731013e010804d85ce013421e80f908720e840e888c30a9e2222010c04f0d0200e4010884b0d75013e340804f0d7200e40cc819d10fa1ada027c6810f6e014435d80218f6e25d400f804f00421adc00186be80ab00e4115826f0ab2223c10880610d3207544a7847f00a90186137855b0a6e00e410088af033206740ea870b10fa1c42014c0291255017e25784430fd500a61738028801b17fc006405b83aa0156220825904d6155423e85bd129d00e602d803900a9016e02a8003003e00fc36b803d0d2900e636f801f04c200e434e40558cfa199402d8055063501762be801680b71cbc33e4055879219d2028c243094e11241fa89690b6e14dc0da828506860682027c12906a624f200fc01f00ba0074092404d8956132c0b185b6803f09d431f8125000e0fe400f4049845616d2023c6fb0dfa17341cc87a90f6d010e24d84c70922116a01fc8e1010e09840d683fd03c900f601e80e511ea14f429f88e50ab6056c457403d810e09844aa814f02e60a5a01cc0870072156c29f853711ea1654142403984e209bc0b98225123603c408e82e28023157c2a28555002100de24c818f01be06aa01ac0eb05a100ae1498016805324240548964804f04541fc812b13660b9c0b081d911e20c4c22f4025862a0ac445c82f480470fe404b4021834e06bc12d802280370fe44d94013875e0b7c070400b914602c417c40058882004a001c01d000a021c1308003000e08e4078898503320764133800b06720cdc19888c10b46023c07282db0dfe0352005c005000600740038239130a23c42198476800b000c00283370672048c0038003000a0cdc0418339067a0074005809f05ce006c229819104ce031a00dc2e7013e26cc0ca8439092608d444383970252040c04280371315002e0018005067203d2002c00b0006001c046800b000600740c0898f06de001c267849f096616ac2af85a10aee223c2d1805101a2101c039802900f6001406c400b800e002c001801d1182176c2d1853f00aa03d404f8120801700740038003003605e40bf80210bb6043c4bf800a8043130c0a382f700ea0b8403e400b832e0b84005401b8042000c00e801b039a044416e805b029605a443240218232006e00380030036101c01284c3042a008413380bf01790096003801d080e034c0368007115a03d200dc00308c60ad4032801b0f6621fc41d80b900be13dc2b983d50659006e00d8007000624cc228843d00b60434013806f004a072a013c00705ee0b9c07a4025803a099c0a2804f02e1006e00180070702176c00e80650226200c0a8801b07fe113c4d9808a80370074040897f000e000c12682f10016049c07a400b838a0652001c025000e006c00e8003010e0984005836f080e06040698955029a03940768103006a0cd405e83750072251c06d813102d60ef41b5890501660b944a5802b004e008a01cc06713761ac2001c025003a0604005836f0006130c16683e88007101c012801d0302001c0698003036606342028189086d000e00e80250302034c003801b0016101c01e8335017a0dd419d836f078a12ec099800307ba037401c815101da0444082810306d6039c48281cf05f20b94071894a8073001c25d8133078a06041ba800307ba006c1b782ef0072042c44d8189086900e617982ef128e0604069833b065e00e4023810301ce0bec21a81cf0552033a001c0030eb21d5c3a18111020a01a4398403d803a0094005836f059a24ea01cc0ed03e6046a005c01d001600940c08955022201e201ac2610f1a01240c3400b800e010c0058073004a101c003801d052a00a4197801b05ce0f6c49b8077092600e40bb402985ce00f2005c007005212e42d484e7016a002c1908467087a00d42588092806b002c0038043005202d425c85a909ce0c84233843d016e0ffc45380988017002c2038043003a001c0128029016a127c1ff818107da0f9c26184c901a600d41da803f016e10dc14c88cf02da219201fc911087a07bc11e808100c6033201ac01d004a060400583ed0986034c014800707ce132402180730556001c20380bd00e60a64061400b803a001c0128029016a12e42d484e707fe0604005832108ce10f4491843705de074425c85a30a6e) (ReplayFast.packedGroup 5 0x4004c015009a00e2000c02d0002000c065803a8003003c01880090032001443e83f70026104400d88e900020b6400a8033085d0006018800f0012006400281a707ee000443e8013001606ec24681e30afa096c25e83910046025402b82630039008e48981c1083d004e00480288017029c009400187ee15f408a841110fa096c0d3801b1146002c16588db0002011200dc3ad00690016007803108c6011c01b801b004600540488005004e009443d402787ea247c16c84a70836261a002c04707ea0014018800f0086247c1d6834d06fe059416c83a906420af415f83e7020e1ed2011c0270045006e21e801b019100d625e834d12a212c401a83908007000c387401f8006007a023c0030e29010e00180ae8067000c0194031800600c201fc0030df100ee001869c8073000c35f402d800619f2015c0030c8d0066001871a802b000c38c4007808e000e46085a30a7e000c01680148007000c34a802b000e0454010803907f2058400c40398d3223042d0888f093e003c004894f0d35001e00383f90056006400d812b043a259400a402b80721a6c01d803f0ca2003411582d50d2e21f40cc802a8077000c34a40398006003c0048694806f093c0074035808600da00ec04307b9005600a892b000d00560018015003a1ada00ac00d0d2a010c01d8133000e00541b7800f0d6e19dc0c080350ab603143fb824b0e1900d629f8537009623ac44484c303d20efc1f44015918e168c2d085ab0a7e151c2af88eb11ea092400a827104de02ec25280350e3e09540ab820b078e234c27e830b007100ee00384bb0852010c00780a300761c32027c2250b3100ee0278588803f10f4221803a803b007436b8007003a129402884b50b4216ac447801f0c4e0e6c0a986a080a3003c1ec84a50e5e050c1d08173060e0074326869b028226ea027c49f0a96160446c84e5088e00bc0f48528808f028438c404384ce1d7a002c68b0dde010c00780470dd21f5c46085a909ce168c33786eb000a070c37640478dde010c00786eb00120f3c37640438dde02f437786af094a12d42d0888f0b4614dc35781670b490106255804b03e9007e2d288c3061609042af854509d209bc1388607115602ec0ac8040801b013c0238665001a1b6435380430dba007c10886db0b6e0fe429f8413005a1a1a023c0430dba003436c844304ce2384074400d8dbe011c34386df001a1a9a027c6df008f000c36b4043801e070c00486df026e1b5a015c49f045600ac40d8698807300e426a40418072140a01dc51d0e2900e601c85d50b4614dc12f40399182181201ac4a5127d00ae25a85a30b5214e427381f100e2)) (q (ReplayFast.packedGroup 3 0x3c1e2800304c200140058225045a004c0e88011002a001c020817300b1004e12c858f0aa214dc01785490ab6240424b8270802307fc00f815c8017210c09f805f0eda00540e8815f008d000e016804904561f4c0014005895609840f388f5135a14f40b9888f0a8e239402082110611000e001819900be0012004c00d000200ec01e802d0012005c001819d11d6163c2a1853d03a200cc2ba888f05a6102a004c02100060674100804f001d001643e8046800300c400480110016006400081150009004600580190882003c018803b0006003401580110b2216f444984cb05b212a448f803e8017003c0e180018062) (ReplayFast.packedGroup 0 0x200ec09980090486006400680390956)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15068 : (runProg 6 (evenMask 217) (s15068,get4 s15068 0) p15068).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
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
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4061 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h29 h30 h31 h42 h46 h52 h63 h64 h76 h84 h92 h93 h102 h106 h116 h118 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u91 := (R u92 (R u84 (R u76 Z1428 76) 84) 92)
  have u90 := (R u92 (R u84 (R u76 Z1434 76) 84) 92)
  have u96 := (R u92 (R u84 (R u76 Z1437 76) 84) 92)
  have u124 := (R u92 (R u84 (R u76 Z1440 76) 84) 92)
  have u38 := (R u102 Z1924 102)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have good : Claims4 f s15068 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z7170 u52 52) u116 116),(R u1 Z5 1),(R u1 Z5 1)⟩,(R Z1125 u118 118),(R u121 Z2548 121),(R (R Z4579 u42 42) u106 106)⟩,⟨⟨(R u102 Z288 102),(R (R Z7849 u52 52) u116 116),(R u102 Z288 102),(R u102 Z288 102)⟩,(R u65 Z1698 65),(R u57 Z2946 57),(R (R (R (R Z5317 u42 42) u90 90) u91 91) u106 106)⟩,⟨(R u76 Z526 76),(R u7 Z1987 7),Z3385,(R (R (R Z5766 u42 42) u106 106) u124 124)⟩,⟨(R u76 Z797 76),(R u76 Z2277 76),Z3764,Z6727⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z7366 u31 31),(R u65 Z33 65),(R u65 Z33 65)⟩,(R u71 Z1175 71),(R Z2661 u116 116),(R (R Z4937 u90 90) u91 91)⟩,⟨(R u71 Z328 71),Z1787,(R u57 Z3020 57),(R Z5391 u90 90)⟩,⟨(R u29 Z609 29),Z2030,Z3470,(R Z5821 u124 124)⟩,⟨(R Z885 u20 20),Z2401,Z3858,(R (R (R Z6854 u31 31) u52 52) u116 116)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z7535 u31 31),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u57 Z1239 57),(R u63 Z2827 63),(R (R Z5015 u42 42) u106 106)⟩,⟨(R u71 Z363 71),Z1827,(R u126 Z3200 126),(R (R Z5479 u91 91) u124 124)⟩,⟨(R u46 Z665 46),Z2081,Z3566,Z6098⟩,⟨(R u92 (R u84 Z998 84) 92),(R Z2452 u127 127),Z3947,Z6928⟩⟩,⟨⟨⟨(R u84 (R u76 Z181 76) 84),(R (R (R Z7789 u31 31) u52 52) u116 116),(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,(R u126 Z1546 126),(R Z2877 u127 127),(R Z5217 u91 91)⟩,⟨(R u65 Z431 65),(R u102 Z1900 102),Z3326,(R Z5617 u96 96)⟩,⟨(R u71 Z733 71),Z2233,Z3620,(R (R (R Z6596 u31 31) u52 52) u116 116)⟩,⟨(R Z1073 u93 93),Z2498,(R Z4334 u91 91),Z7078⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z7211,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u7 Z1132 7),(R (R (R Z2581 u52 52) u54 54) u58 58),Z4594⟩,⟨Z294,Z1712,(R u121 Z2952 121),(R (R Z5344 u90 90) u96 96)⟩,⟨(R u92 (R u76 Z578 76) 92),(R u7 Z1995 7),Z3417,(R (R (R Z5772 u42 42) u106 106) u124 124)⟩,⟨(R u1 Z817 1),(R u46 Z2299 46),Z3789,Z6760⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z7432 u52 52) u116 116),(R u1 Z38 1),(R u1 Z38 1)⟩,Z1196,Z2719,(R Z4949 u90 90)⟩,⟨(R u71 Z332 71),Z1805,(R u63 (R u57 Z3030 57) 63),(R (R Z5435 u91 91) u96 96)⟩,⟨Z632,(R Z2052 u38 38),Z3491,Z5970⟩,⟨Z897,(R u63 Z2413 63),Z3862,Z6865⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z7616 u52 52) u116 116),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1296,(R u63 Z2836 63),Z5021⟩,⟨(R u71 Z369 71),Z1836,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z5589 u96 96)⟩,⟨(R Z700 u110 110),(R u57 Z2099 57),Z3575,Z6234⟩,⟨(R u84 Z1008 84),(R u46 Z2458 46),(R (R Z4083 u42 42) u106 106),(R (R Z6944 u52 52) u116 116)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z7801 u52 52) u116 116),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R (R (R (R Z1602 u91 91) u93 93) u96 96) u127 127),(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z5239 u96 96)⟩,⟨(R (R Z462 u12 12) u42 42),Z1911,Z3339,(R (R Z5666 u42 42) u106 106)⟩,⟨(R u71 Z745 71),Z2239,Z3642,Z6630⟩,⟨Z1077,(R Z2503 u110 110),(R Z4442 u96 96),Z7114⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z7263 u31 31) u52 52) u116 116),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u7 Z1148 7),(R (R Z2607 u116 116) u118 118),Z4654⟩,⟨(R u71 Z319 71),(R u102 Z1744 102),(R u121 Z2958 121),(R (R (R Z5374 u42 42) u90 90) u106 106)⟩,⟨(R u92 (R u76 Z586 76) 92),(R u71 Z2012 71),Z3427,(R (R Z5779 u42 42) u106 106)⟩,⟨(R u65 Z847 65),(R Z2342 u110 110),Z3809,Z6789⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z7459 u31 31) u52 52) u116 116),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u84 Z1209 84),(R (R Z2744 u54 54) u61 61),(R (R Z4964 u91 91) u124 124)⟩,⟨(R u7 Z336 7),Z1816,(R u121 Z3058 121),(R (R (R Z5464 u42 42) u91 91) u106 106)⟩,⟨(R Z651 u93 93),(R u102 Z2059 102),Z3505,(R (R Z6022 u52 52) u116 116)⟩,⟨Z909,Z2431,Z3875,(R (R Z6876 u52 52) u116 116)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z7656 u31 31),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1355,Z2854,(R (R (R Z5198 u42 42) u90 90) u106 106)⟩,⟨(R u1 Z389 1),(R Z1867 u116 116),(R (R (R Z3315 u96 96) u124 124) u127 127),(R (R (R Z5608 u42 42) u96 96) u106 106)⟩,⟨(R Z704 u110 110),(R u121 Z2126 121),Z3593,Z6330⟩,⟨Z1023,(R u46 Z2465 46),(R Z4266 u90 90),(R Z7005 u31 31)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z7821 u52 52) u116 116),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),Z2924,(R (R Z5268 u42 42) u106 106)⟩,⟨(R (R Z491 u90 90) u106 106),(R u102 Z1957 102),Z3353,(R Z5691 u124 124)⟩,⟨Z754,Z2247,Z3691,(R (R Z6646 u52 52) u116 116)⟩,⟨(R (R Z1098 u30 30) u54 54),(R u57 Z2509 57),Z4486,(R Z7141 u31 31)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z7279,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u71 Z1167 71),Z2632,(R Z4922 u91 91)⟩,⟨(R u71 Z324 71),(R Z1762 u106 106),(R u121 Z2964 121),(R (R (R Z5378 u42 42) u90 90) u106 106)⟩,⟨(R u92 (R u76 Z592 76) 92),(R u71 Z2019 71),Z3443,(R (R (R Z5784 u42 42) u106 106) u124 124)⟩,⟨Z864,(R u62 (R u46 Z2351 46) 62),Z3830,Z6825⟩⟩,⟨⟨⟨(R u65 Z66 65),Z7475,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u84 Z1221 84),(R Z2769 u118 118),(R (R Z4992 u42 42) u106 106)⟩,⟨(R u7 Z341 7),Z1820,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R Z5468 u42 42) u91 91) u106 106)⟩,⟨(R u46 Z656 46),(R u102 Z2070 102),Z3528,Z6078⟩,⟨(R u84 Z947 84),Z2440,Z3883,Z6897⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R Z7772 u31 31),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,(R (R (R (R u29 Z1469 29) u30 30) u31 31) u61 61),(R Z2872 u127 127),(R (R (R Z5212 u42 42) u91 91) u106 106)⟩,⟨(R u1 Z402 1),Z1871,Z3320,(R (R (R Z5612 u42 42) u96 96) u106 106)⟩,⟨(R u7 Z714 7),Z2196,Z3614,(R (R Z6394 u52 52) u116 116)⟩,⟨Z1053,(R Z2479 u64 64),(R Z4278 u90 90),Z7049⟩⟩,⟨⟨⟨Z268,(R (R Z7830 u52 52) u116 116),Z268,Z268⟩,(R u1 Z1668 1),(R Z2928 u118 118),(R (R Z5272 u42 42) u106 106)⟩,⟨(R Z515 u12 12),(R (R (R u102 Z1975 102) u110 110) u118 118),Z3373,(R (R (R Z5759 u42 42) u106 106) u124 124)⟩,⟨(R u76 Z785 76),(R (R Z2264 u12 12) u42 42),Z3729,(R (R Z6682 u52 52) u116 116)⟩,⟨Z1114,(R u121 Z2538 121),(R (R Z4560 u42 42) u106 106),Z7159⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z7172 u52 52) u116 116),(R u1 Z6 1),(R u1 Z6 1)⟩,(R Z1126 u118 118),(R u121 Z2550 121),(R (R (R Z4582 u42 42) u106 106) u124 124)⟩,⟨⟨(R u102 Z289 102),(R (R Z7851 u52 52) u116 116),(R u102 Z289 102),(R u102 Z289 102)⟩,(R u65 Z1701 65),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z5319 u90 90) u91 91)⟩,⟨(R Z545 u91 91),(R u7 Z1990 7),Z3388,(R (R Z5768 u42 42) u106 106)⟩,⟨(R u76 Z802 76),(R u76 Z2286 76),Z3776,Z6744⟩⟩,⟨⟨⟨(R u65 Z34 65),Z7407,(R u65 Z34 65),(R u65 Z34 65)⟩,Z1177,(R Z2662 u116 116),(R (R Z4939 u90 90) u96 96)⟩,⟨(R u71 Z329 71),Z1791,(R u57 Z3021 57),(R (R Z5395 u90 90) u124 124)⟩,⟨Z621,Z2035,Z3471,(R Z5833 u124 124)⟩,⟨(R Z887 u20 20),Z2402,Z3859,Z6859⟩⟩,⟨⟨⟨Z87,(R (R Z7550 u52 52) u116 116),Z87,Z87⟩,(R u57 (R u29 Z1242 29) 57),(R u63 Z2830 63),(R (R Z5016 u42 42) u106 106)⟩,⟨(R u71 Z364 71),Z1829,(R u126 Z3203 126),(R (R Z5486 u91 91) u124 124)⟩,⟨Z680,Z2083,Z3568,(R (R Z6162 u52 52) u116 116)⟩,⟨(R u92 (R u84 Z1001 84) 92),(R Z2453 u127 127),Z4055,Z6935⟩⟩,⟨⟨⟨(R u84 (R u76 Z184 76) 84),(R Z7791 u31 31),(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,(R (R (R Z1547 u90 90) u93 93) u96 96),Z2878,(R Z5235 u96 96)⟩,⟨Z436,(R u102 Z1902 102),Z3327,(R (R Z5663 u42 42) u106 106)⟩,⟨(R u71 Z736 71),Z2236,Z3632,Z6602⟩,⟨(R Z1074 u93 93),Z2500,(R Z4422 u96 96),(R (R Z7080 u52 52) u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z7223,(R u65 Z20 65),(R u65 Z20 65)⟩,(R u7 Z1135 7),(R (R (R Z2582 u52 52) u54 54) u58 58),Z4602⟩,⟨(R u7 Z314 7),Z1728,(R u121 Z2955 121),(R (R (R Z5353 u42 42) u90 90) u106 106)⟩,⟨(R u92 (R u76 Z580 76) 92),(R u7 Z1997 7),Z3422,(R (R Z5775 u42 42) u106 106)⟩,⟨(R u1 Z823 1),(R u46 Z2302 46),Z3803,(R (R Z6762 u52 52) u116 116)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z7440,(R u1 Z40 1),(R u1 Z40 1)⟩,Z1197,(R (R Z2740 u54 54) u61 61),(R (R Z4950 u90 90) u124 124)⟩,⟨(R u71 Z333 71),Z1813,(R u63 (R u57 Z3031 57) 63),(R (R Z5436 u91 91) u96 96)⟩,⟨(R Z646 u93 93),(R Z2053 u38 38),Z3493,Z5998⟩,⟨(R u84 Z902 84),Z2423,Z3864,(R (R Z6867 u52 52) u116 116)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z7627,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),(R u63 Z2839 63),(R Z5034 u124 124)⟩,⟨(R u71 Z370 71),Z1845,(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R Z5590 u96 96)⟩,⟨(R Z701 u110 110),(R Z2105 u42 42),Z3579,(R (R Z6286 u52 52) u116 116)⟩,⟨(R u92 (R u84 Z1010 84) 92),Z2459,(R (R Z4084 u42 42) u106 106),Z6955⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z7810 u52 52) u116 116),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R (R (R Z1603 u93 93) u96 96) u127 127),(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z5242 u96 96)⟩,⟨(R (R Z464 u12 12) u42 42),Z1923,Z3341,(R (R Z5668 u42 42) u106 106)⟩,⟨(R u71 Z746 71),Z2240,Z3644,Z6634⟩,⟨Z1079,(R Z2504 u110 110),(R (R Z4462 u96 96) u124 124),(R (R Z7116 u52 52) u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z7268,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u71 Z1158 71),(R (R Z2608 u116 116) u118 118),(R Z4666 u124 124)⟩,⟨(R u71 Z320 71),(R u102 Z1750 102),(R u121 Z2961 121),(R (R (R Z5375 u42 42) u90 90) u106 106)⟩,⟨(R u92 (R u76 Z588 76) 92),(R u71 Z2013 71),Z3428,(R (R Z5780 u42 42) u106 106)⟩,⟨(R u65 Z849 65),(R Z2344 u110 110),Z3823,(R (R Z6791 u52 52) u116 116)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z7464,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1212,Z2761,(R (R (R Z4981 u42 42) u96 96) u106 106)⟩,⟨(R u7 Z337 7),Z1817,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z5465 u42 42) u91 91) u106 106)⟩,⟨Z652,Z2062,Z3519,Z6038⟩,⟨(R Z915 u90 90),Z2432,Z3880,(R (R Z6879 u52 52) u116 116)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z7701 u31 31),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1361,Z2855,(R Z5205 u90 90)⟩,⟨(R u1 Z392 1),(R Z1868 u116 116),Z3317,(R (R (R Z5609 u42 42) u96 96) u106 106)⟩,⟨Z705,(R u121 Z2128 121),Z3594,Z6334⟩,⟨(R u29 Z1025 29),(R u46 Z2467 46),(R (R (R Z4274 u42 42) u90 90) u106 106),(R (R Z7020 u52 52) u116 116)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z7825 u52 52) u116 116),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z2925 u116 116) u118 118),(R (R Z5269 u42 42) u106 106)⟩,⟨Z493,(R u102 Z1963 102),Z3355,(R (R Z5754 u42 42) u106 106)⟩,⟨Z758,Z2248,Z3696,Z6654⟩,⟨Z1104,(R u57 Z2512 57),(R Z4506 u124 124),Z7148⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z7285 u52 52) u116 116),(R u65 Z30 65),(R u65 Z30 65)⟩,(R u71 Z1169 71),(R Z2634 u52 52),(R (R Z4927 u42 42) u106 106)⟩,⟨(R u71 Z325 71),Z1767,(R u126 (R u121 Z2996 121) 126),(R (R (R Z5379 u42 42) u90 90) u106 106)⟩,⟨(R u76 Z594 76),(R u71 Z2021 71),Z3445,(R (R (R Z5786 u42 42) u106 106) u124 124)⟩,⟨Z873,(R u62 (R u46 Z2358 46) 62),Z3833,Z6835⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z7484 u52 52) u116 116),(R u65 Z67 65),(R u65 Z67 65)⟩,Z1224,(R Z2770 u118 118),(R (R Z5012 u42 42) u106 106)⟩,⟨(R u7 Z342 7),Z1822,(R u126 (R u121 Z3155 121) 126),(R (R (R Z5469 u42 42) u91 91) u106 106)⟩,⟨Z657,(R u102 Z2071 102),Z3550,Z6082⟩,⟨(R u84 Z950 84),(R Z2448 u127 127),Z3884,(R (R Z6899 u52 52) u116 116)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z7778 u31 31),(R Z163 u12 12),(R Z163 u12 12)⟩,(R (R (R (R u29 Z1470 29) u30 30) u31 31) u61 61),(R Z2873 u127 127),(R Z5213 u91 91)⟩,⟨(R u65 Z418 65),(R Z1893 u38 38),Z3321,(R (R (R Z5613 u42 42) u96 96) u106 106)⟩,⟨(R u7 Z716 7),Z2198,Z3615,(R (R Z6442 u52 52) u116 116)⟩,⟨Z1056,Z2485,(R (R Z4308 u90 90) u124 124),(R (R Z7051 u52 52) u116 116)⟩⟩,⟨⟨⟨(R Z269 u38 38),(R (R Z7832 u52 52) u116 116),(R Z269 u38 38),(R Z269 u38 38)⟩,(R u1 Z1672 1),(R (R Z2930 u116 116) u118 118),(R (R Z5274 u42 42) u106 106)⟩,⟨(R Z517 u12 12),(R (R (R u102 Z1976 102) u110 110) u118 118),Z3375,(R (R Z5761 u42 42) u106 106)⟩,⟨Z788,(R (R Z2266 u12 12) u42 42),Z3742,Z6690⟩,⟨Z1116,(R u121 Z2541 121),(R (R Z4562 u42 42) u106 106),(R (R Z7161 u52 52) u116 116)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z7198,(R u1 Z15 1),(R u1 Z15 1)⟩,(R Z1127 u118 118),(R u121 Z2551 121),(R (R (R Z4583 u42 42) u106 106) u124 124)⟩,⟨⟨(R u102 Z291 102),(R (R Z7852 u52 52) u116 116),(R u102 Z291 102),(R u102 Z291 102)⟩,(R u65 Z1703 65),(R u121 Z2949 121),(R (R Z5324 u90 90) u91 91)⟩,⟨(R u92 (R u76 Z575 76) 92),(R u7 Z1992 7),Z3412,(R (R Z5769 u42 42) u106 106)⟩,⟨(R Z808 u96 96),(R (R Z2289 u106 106) u124 124),Z3780,(R (R Z6746 u52 52) u116 116)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z7409 u52 52) u116 116),(R u1 Z36 1),(R u1 Z36 1)⟩,Z1182,(R Z2663 u116 116),(R (R (R Z4942 u42 42) u90 90) u106 106)⟩,⟨(R u71 Z330 71),Z1796,(R u57 Z3022 57),(R Z5409 u90 90)⟩,⟨Z626,Z2047,Z3472,(R Z5845 u124 124)⟩,⟨(R u84 Z891 84),(R u63 Z2404 63),Z3860,(R (R Z6861 u52 52) u116 116)⟩⟩,⟨⟨⟨Z88,(R (R Z7562 u52 52) u116 116),Z88,Z88⟩,(R u57 Z1245 57),(R u63 Z2833 63),(R (R Z5018 u42 42) u106 106)⟩,⟨(R u71 Z367 71),Z1831,(R u126 Z3206 126),(R (R Z5501 u91 91) u124 124)⟩,⟨Z686,(R u57 Z2095 57),Z3570,Z6206⟩,⟨(R u92 (R u84 Z1004 84) 92),Z2454,(R Z4061 u91 91),Z6942⟩⟩,⟨⟨⟨(R u84 (R u76 Z187 76) 84),(R (R (R Z7792 u31 31) u52 52) u116 116),(R u84 (R u76 Z187 76) 84),(R u84 (R u76 Z187 76) 84)⟩,(R (R (R Z1600 u91 91) u93 93) u96 96),Z2888,(R (R (R Z5237 u42 42) u96 96) u106 106)⟩,⟨Z440,(R u102 Z1903 102),Z3333,(R (R Z5664 u42 42) u106 106)⟩,⟨(R u71 Z740 71),Z2237,Z3633,Z6610⟩,⟨(R Z1075 u93 93),(R Z2501 u110 110),(R (R (R Z4430 u42 42) u96 96) u106 106),Z7091⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z7244,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u7 Z1141 7),(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z4614 u124 124)⟩,⟨(R u7 Z317 7),(R (R Z1734 u38 38) u42 42),(R u121 Z2956 121),(R Z5356 u90 90)⟩,⟨(R u92 (R u76 Z582 76) 92),(R u71 Z2007 71),Z3424,(R (R Z5776 u42 42) u106 106)⟩,⟨(R u65 Z843 65),Z2310,Z3805,(R (R Z6777 u52 52) u116 116)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z7442 u52 52) u116 116),(R u1 Z41 1),(R u1 Z41 1)⟩,Z1202,(R (R Z2741 u54 54) u61 61),(R (R (R Z4956 u42 42) u91 91) u106 106)⟩,⟨Z334,Z1814,(R u57 Z3032 57),(R (R (R Z5441 u91 91) u96 96) u124 124)⟩,⟨Z647,(R Z2056 u38 38),Z3498,Z6002⟩,⟨(R u84 Z903 84),Z2428,Z3866,Z6870⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z7628 u52 52) u116 116),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),(R u63 Z2840 63),Z5044⟩,⟨Z386,Z1851,(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R Z5591 u96 96)⟩,⟨(R Z702 u110 110),(R u121 Z2121 121),Z3589,Z6322⟩,⟨(R u92 (R u84 Z1013 84) 92),Z2461,Z4086,Z6978⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z7813 u52 52) u116 116),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R (R (R Z1604 u91 91) u96 96) u127 127),Z2912,(R Z5244 u96 96)⟩,⟨(R u76 Z467 76),(R u102 Z1951 102),Z3351,(R (R Z5669 u42 42) u106 106)⟩,⟨(R u71 Z749 71),Z2241,Z3645,Z6638⟩,⟨Z1082,(R Z2506 u110 110),(R (R Z4474 u42 42) u106 106),Z7124⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z7270 u52 52) u116 116),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u71 Z1163 71),(R (R Z2612 u116 116) u118 118),(R Z4716 u124 124)⟩,⟨(R u71 Z321 71),(R u102 Z1751 102),(R u121 Z2962 121),(R (R (R Z5376 u42 42) u90 90) u106 106)⟩,⟨(R u92 (R u76 Z589 76) 92),(R u71 Z2016 71),Z3430,(R (R (R Z5781 u42 42) u106 106) u124 124)⟩,⟨(R u65 Z856 65),(R Z2345 u110 110),Z3827,Z6802⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z7466 u52 52) u116 116),(R u65 Z62 65),(R u65 Z62 65)⟩,(R u84 Z1215 84),(R Z2766 u118 118),(R Z4986 u96 96)⟩,⟨(R u7 Z339 7),Z1818,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R Z5466 u42 42) u91 91) u106 106)⟩,⟨Z653,(R u102 Z2067 102),Z3521,Z6042⟩,⟨(R Z938 u20 20),Z2434,Z3881,Z6880⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z7716 u52 52) u116 116),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R (R Z1363 u28 28) u31 31),Z2863,(R (R Z5209 u91 91) u96 96)⟩,⟨(R u1 Z396 1),(R Z1869 u116 116),Z3318,(R (R (R Z5610 u42 42) u96 96) u106 106)⟩,⟨(R u7 Z707 7),Z2189,Z3596,Z6338⟩,⟨(R u29 Z1032 29),(R u46 Z2469 46),(R (R (R Z4275 u42 42) u90 90) u106 106),(R (R Z7032 u52 52) u116 116)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z7828 u52 52) u116 116),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,(R u1 Z1663 1),(R (R Z2926 u116 116) u118 118),(R (R Z5270 u42 42) u106 106)⟩,⟨Z512,(R (R (R u102 Z1971 102) u110 110) u118 118),Z3357,(R (R Z5755 u42 42) u106 106)⟩,⟨Z774,Z2250,Z3703,(R (R Z6666 u52 52) u116 116)⟩,⟨Z1110,(R u57 Z2518 57),(R (R Z4554 u42 42) u106 106),(R (R Z7150 u52 52) u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z7288 u52 52) u116 116),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u71 Z1171 71),Z2658,Z4930⟩,⟨(R u71 Z326 71),Z1768,Z3018,(R (R (R (R Z5380 u42 42) u90 90) u106 106) u124 124)⟩,⟨Z599,(R u71 Z2022 71),Z3446,(R Z5794 u124 124)⟩,⟨Z882,(R u62 (R u46 Z2364 46) 62),Z3835,(R Z6849 u31 31)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z7508,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u84 Z1227 84),Z2825,(R (R Z5013 u42 42) u106 106)⟩,⟨(R u71 Z361 71),Z1823,(R u126 (R u121 Z3156 121) 126),(R (R (R Z5470 u42 42) u91 91) u106 106)⟩,⟨(R u46 Z659 46),(R u102 Z2072 102),Z3563,Z6090⟩,⟨(R Z969 u91 91),(R Z2450 u127 127),Z3886,Z6913⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),(R (R (R Z7780 u31 31) u52 52) u116 116),(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,(R (R (R (R u29 Z1471 29) u30 30) u31 31) u61 61),(R Z2875 u127 127),(R Z5214 u91 91)⟩,⟨(R u65 Z424 65),(R Z1894 u38 38),Z3322,(R (R (R Z5614 u42 42) u96 96) u106 106)⟩,⟨(R u7 Z720 7),Z2207,Z3616,(R (R Z6526 u52 52) u116 116)⟩,⟨(R Z1070 u93 93),Z2488,(R Z4322 u91 91),Z7064⟩⟩,⟨⟨⟨(R Z270 u38 38),(R (R Z7838 u52 52) u116 116),(R Z270 u38 38),(R Z270 u38 38)⟩,(R u65 Z1689 65),(R u57 Z2939 57),(R (R (R Z5275 u42 42) u106 106) u124 124)⟩,⟨(R u76 Z520 76),(R u7 Z1981 7),Z3382,(R (R Z5762 u42 42) u106 106)⟩,⟨(R u76 Z791 76),Z2273,Z3756,(R (R Z6694 u52 52) u116 116)⟩,⟨Z1119,(R u121 Z2542 121),(R (R Z4564 u42 42) u106 106),(R (R Z7165 u52 52) u116 116)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z7200 u52 52) u116 116),(R u1 Z18 1),(R u1 Z18 1)⟩,(R Z1128 u118 118),Z2560,Z4590⟩,⟨(R u102 Z293 102),(R u65 Z1704 65),(R u121 Z2951 121),(R (R (R (R Z5342 u42 42) u90 90) u96 96) u106 106)⟩,⟨(R u76 Z577 76),(R u7 Z1993 7),Z3413,(R (R Z5771 u42 42) u106 106)⟩,⟨(R u1 Z814 1),Z2295,Z3787,Z6757⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z7421 u52 52) u116 116),(R u1 Z37 1),(R u1 Z37 1)⟩,Z1191,(R Z2664 u116 116),(R Z4946 u90 90)⟩,⟨(R u71 Z331 71),Z1799,(R u63 (R u57 Z3029 57) 63),(R (R (R (R Z5433 u42 42) u91 91) u96 96) u106 106)⟩,⟨Z629,Z2048,Z3489,(R Z5848 u124 124)⟩,⟨(R u84 Z894 84),(R u63 Z2407 63),Z3861,Z6864⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z7574,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u57 (R u29 Z1248 29) 57),(R u63 Z2834 63),(R (R (R Z5019 u42 42) u106 106) u124 124)⟩,⟨(R u71 Z368 71),Z1833,(R u126 (R (R Z3210 u110 110) u118 118) 126),(R (R (R Z5588 u42 42) u96 96) u106 106)⟩,⟨Z692,(R u57 Z2097 57),Z3572,(R (R Z6226 u52 52) u116 116)⟩,⟨(R u92 (R u84 Z1007 84) 92),(R u46 Z2455 46),(R (R Z4082 u42 42) u106 106),Z6943⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z7796 u31 31) u52 52) u116 116),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,(R (R (R (R Z1601 u91 91) u93 93) u96 96) u127 127),(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z5238 u96 96)⟩,⟨Z446,(R u102 Z1905 102),Z3335,(R (R Z5665 u42 42) u106 106)⟩,⟨(R u71 Z742 71),Z2238,Z3641,(R (R Z6622 u52 52) u116 116)⟩,⟨Z1076,(R Z2502 u110 110),(R Z4434 u96 96),(R (R Z7105 u52 52) u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z7261 u31 31),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u7 Z1145 7),Z2596,Z4624⟩,⟨(R u71 Z318 71),(R u102 Z1739 102),(R u121 Z2957 121),(R (R (R Z5373 u42 42) u90 90) u106 106)⟩,⟨(R u92 (R u76 Z584 76) 92),(R u71 Z2010 71),Z3425,(R (R (R Z5777 u42 42) u106 106) u124 124)⟩,⟨(R u65 Z845 65),Z2336,Z3806,Z6786⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z7457 u31 31),(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z1205 u20 20),(R (R Z2743 u54 54) u61 61),(R Z4963 u91 91)⟩,⟨(R u7 Z335 7),Z1815,(R u57 Z3033 57),(R (R (R Z5444 u42 42) u91 91) u106 106)⟩,⟨(R Z649 u93 93),(R u102 Z2058 102),Z3500,Z6014⟩,⟨(R u84 Z906 84),Z2429,Z3868,(R (R Z6872 u52 52) u116 116)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z7639,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),Z2852,(R (R Z5193 u90 90) u91 91)⟩,⟨Z387,Z1866,(R u126 Z3304 126),(R Z5593 u96 96)⟩,⟨(R Z703 u110 110),(R u121 Z2125 121),Z3591,Z6326⟩,⟨(R (R u84 Z1019 84) u116 116),Z2463,(R Z4248 u124 124),Z6988⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z7815 u52 52) u116 116),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),Z2914,(R (R Z5248 u42 42) u106 106)⟩,⟨(R u76 Z477 76),(R u102 Z1954 102),Z3352,(R (R (R Z5670 u42 42) u106 106) u124 124)⟩,⟨(R u71 Z751 71),Z2242,Z3663,Z6642⟩,⟨Z1088,Z2507,Z4478,(R (R Z7126 u52 52) u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z7276 u52 52) u116 116),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u71 Z1165 71),Z2613,(R Z4921 u90 90)⟩,⟨(R u71 Z322 71),(R u102 Z1757 102),(R u121 Z2963 121),(R (R (R Z5377 u42 42) u90 90) u106 106)⟩,⟨(R u92 (R u76 Z591 76) 92),(R u71 Z2018 71),Z3441,(R (R Z5783 u42 42) u106 106)⟩,⟨Z859,(R Z2346 u110 110),Z3829,Z6814⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z7472 u52 52) u116 116),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u84 Z1220 84),(R Z2767 u118 118),(R Z4988 u96 96)⟩,⟨(R u7 Z340 7),Z1819,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z5467 u42 42) u91 91) u106 106)⟩,⟨Z654,(R u102 Z2068 102),Z3522,Z6074⟩,⟨(R Z940 u20 20),Z2438,Z3882,(R (R Z6881 u52 52) u116 116)⟩⟩,⟨⟨⟨Z141,(R (R Z7728 u52 52) u116 116),Z141,Z141⟩,(R (R Z1364 u28 28) u31 31),Z2864,(R Z5210 u91 91)⟩,⟨(R u1 Z398 1),(R Z1870 u116 116),Z3319,(R (R (R Z5611 u42 42) u96 96) u106 106)⟩,⟨(R u7 Z710 7),Z2194,Z3613,(R (R Z6342 u52 52) u116 116)⟩,⟨Z1046,Z2472,(R (R (R Z4276 u42 42) u90 90) u106 106),(R (R Z7034 u52 52) u116 116)⟩⟩,⟨⟨⟨Z247,Z7829,Z247,Z247⟩,(R u1 Z1666 1),(R (R Z2927 u116 116) u118 118),(R (R Z5271 u42 42) u106 106)⟩,⟨(R Z514 u12 12),(R (R (R u102 Z1974 102) u110 110) u118 118),Z3359,(R (R Z5758 u42 42) u106 106)⟩,⟨(R Z780 u12 12),Z2259,Z3716,Z6678⟩,⟨Z1113,(R u121 Z2535 121),(R (R Z4556 u42 42) u106 106),(R (R Z7156 u52 52) u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z7303,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u71 Z1174 71),(R Z2660 u116 116),Z4934⟩,⟨(R u71 Z327 71),Z1773,(R u63 (R u57 Z3019 57) 63),(R Z5382 u90 90)⟩,⟨(R u29 Z602 29),(R u71 Z2023 71),Z3469,(R Z5800 u124 124)⟩,⟨Z884,(R u46 (R (R Z2370 u38 38) u42 42) 46),Z3854,(R Z6852 u31 31)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z7518,(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z1232 u96 96),Z2826,(R (R Z5014 u42 42) u106 106)⟩,⟨(R u71 Z362 71),Z1825,(R u126 Z3199 126),(R (R (R (R Z5471 u42 42) u91 91) u106 106) u124 124)⟩,⟨Z663,Z2073,Z3564,(R (R Z6094 u52 52) u116 116)⟩,⟨(R u84 Z997 84),(R Z2451 u127 127),Z3939,(R (R Z6915 u52 52) u116 116)⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),(R Z7783 u31 31),(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,(R (R (R u29 Z1472 29) u30 30) u61 61),(R Z2876 u127 127),(R Z5216 u91 91)⟩,⟨(R u65 Z430 65),(R u102 Z1899 102),Z3323,(R (R (R (R Z5615 u42 42) u96 96) u106 106) u124 124)⟩,⟨(R u7 Z723 7),Z2210,Z3619,(R (R (R Z6594 u31 31) u52 52) u116 116)⟩,⟨Z1072,Z2489,(R (R (R Z4330 u42 42) u91 91) u106 106),(R (R Z7066 u52 52) u116 116)⟩⟩,⟨⟨⟨(R u102 Z286 102),(R (R Z7844 u52 52) u116 116),(R u102 Z286 102),(R u102 Z286 102)⟩,(R u65 Z1692 65),(R u57 Z2941 57),(R (R (R Z5314 u90 90) u91 91) u96 96)⟩,⟨(R u76 Z523 76),(R u7 Z1984 7),Z3384,(R (R Z5765 u42 42) u106 106)⟩,⟨(R u76 Z795 76),(R u76 Z2275 76),Z3757,(R (R Z6702 u52 52) u116 116)⟩,⟨(R Z1124 u118 118),(R u121 Z2544 121),(R (R Z4570 u42 42) u106 106),(R (R Z7168 u52 52) u116 116)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15068 ok15068)
