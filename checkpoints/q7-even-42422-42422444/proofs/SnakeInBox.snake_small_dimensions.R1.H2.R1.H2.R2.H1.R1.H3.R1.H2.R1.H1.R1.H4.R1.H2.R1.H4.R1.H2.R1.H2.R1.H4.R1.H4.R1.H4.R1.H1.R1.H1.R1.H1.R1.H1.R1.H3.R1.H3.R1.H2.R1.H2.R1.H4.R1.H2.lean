import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1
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
private def s38383 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277151) (lf 57349) (lf 57349)) (node (lf 1333091880531165192) (lf 1053952271081603096) (lf 1333091880531165192) (lf 1333091880531165192)) (node (lf 128106595131529) (lf 1103486371437723656) (lf 128106595131529) (lf 128106595131529)) (node (lf 16712016073) (lf 122055723565136) (lf 16712016073) (lf 16712016073))) (node (node (lf 109960357789828) (lf 116553869885451) (lf 109960357789828) (lf 109960357789828)) (node (lf 1450033) (lf 9371900847131911159852) (lf 1450033) (lf 1450033)) (node (lf 1744981) (lf 7453115184498247565320) (lf 1744981) (lf 1744981)) (node (lf 2007251) (lf 828753601907441700) (lf 2007251) (lf 2007251))) (node (node (lf 14161207443) (lf 1053947874981527616) (lf 14161207443) (lf 14161207443)) (node (lf 12819194011) (lf 8043681241621995257920) (lf 12819194011) (lf 12819194011)) (node (lf 122610379350171) (lf 7305703361494888349704) (lf 122610379350171) (lf 122610379350171)) (node (lf 3187075) (lf 972886377069412422) (lf 3187075) (lf 3187075))) (node (node (lf 14966841503) (lf 1117012562409111563) (lf 14966841503) (lf 14966841503)) (node (lf 14161633475) (lf 1026937269984608340) (lf 14161633475) (lf 14161633475)) (node (lf 6778806339) (lf 82473304850454) (lf 6778806339) (lf 6778806339)) (lf 3506477))) (node (node (node (lf 1335429) (lf 3457387) (lf 1335429) (lf 1335429)) (node (lf 1417261) (lf 1008926169741606936) (lf 1417261) (lf 1417261)) (node (lf 15772246211) (lf 134701181468708) (lf 15772246211) (lf 15772246211)) (node (lf 129207851638955) (lf 8560027923010472411158) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 11611021453) (lf 139646432641035) (lf 11611021453) (lf 11611021453)) (node (lf 417811) (lf 8634103141776224976940) (lf 417811) (lf 417811)) (node (lf 52232775721031) (lf 999880490264281096) (lf 52232775721031) (lf 52232775721031)) (node (lf 8523800663) (lf 972867685371740196) (lf 8523800663) (lf 8523800663))) (node (node (lf 84023517546408279848181766) (lf 1008916277022687304) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 11732417495893667069982) (lf 1053947873035206720) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 761941) (lf 7969876220142187741192) (lf 761941) (lf 761941)) (lf 3326221)) (node (node (lf 1008911880453079184) (lf 1144037459715145824) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 15369576645) (lf 9150639019429028773972) (lf 15369576645) (lf 15369576645)) (node (lf 13134568226422340206628) (lf 891800697082265632) (lf 13134568226422340206628) (lf 13134568226422340206628)) (lf 3350935))) (node (node (node (lf 4630585349) (lf 3424633) (lf 4630585349) (lf 4630585349)) (node (lf 95119232770189) (lf 7379517379178834346028) (lf 95119232770189) (lf 95119232770189)) (node (lf 6376005711) (lf 1103503965234642976) (lf 6376005711) (lf 6376005711)) (node (lf 17114718443) (lf 6494019610548032061466) (lf 17114718443) (lf 17114718443))) (node (node (lf 1695883) (lf 864791193073483830) (lf 1695883) (lf 1695883)) (node (lf 101717107957927) (lf 8412616117599299239990) (lf 101717107957927) (lf 101717107957927)) (node (lf 66526426882121) (lf 6272586614173472079880) (lf 66526426882121) (lf 66526426882121)) (node (lf 136905775325369) (lf 1071957877524906022) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 10404368998033136959498) (lf 1026937272333533268) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 9371810785588483047582) (lf 9371999937318829768768) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 105785658228184424664121374) (lf 8560262102494514708488) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3490073)) (node (node (lf 12013887651) (lf 954857684640038936) (lf 12013887651) (lf 12013887651)) (node (lf 13893181639) (lf 1144042956669141078) (lf 13893181639) (lf 13893181639)) (node (lf 16040927399) (lf 1071946881200668708) (lf 16040927399) (lf 16040927399)) (lf 3293511))) (node (node (node (lf 188423) (lf 3408255) (lf 188423) (lf 188423)) (node (lf 3154468903) (lf 9150449846254446313516) (lf 3154468903) (lf 3154468903)) (node (lf 1513254010252492816) (lf 134701986218032) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 1949872) (lf 6494001599448057430048) (lf 1949872) (lf 1949872))) (node (node (lf 5436088337) (lf 1144014369970962486) (lf 5436088337) (lf 5436088337)) (node (lf 9076653868811560468630) (lf 1144014369366655030) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 136903762026697) (lf 8560009900915381501960) (lf 136903762026697) (lf 136903762026697)) (node (lf 16376365244) (lf 107764488208452) (lf 16376365244) (lf 16376365244))) (node (node (lf 6375612447) (lf 123154631229526) (lf 6375612447) (lf 6375612447)) (node (lf 869299194305118384) (lf 8412697192288196706376) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 53332689952801) (lf 972858892768444428) (lf 53332689952801) (lf 53332689952801)) (lf 3227943)) (node (node (lf 1026915284114751620) (lf 1116992771199516696) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 57730333745221) (lf 9371999954911015813216) (lf 57730333745221) (lf 57730333745221)) (node (lf 1108016365385072806) (lf 118759605043288) (lf 1108016365385072806) (lf 1108016365385072806)) (lf 3391829)))) (node (node (node (node (lf 548869) (lf 3440993) (lf 548869) (lf 548869)) (node (lf 58827026571307) (lf 981901273039798296) (lf 58827026571307) (lf 58827026571307)) (node (lf 1044945627757707400) (lf 1103509461182251016) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 59930564976683) (lf 1044957169273602142) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 106507) (lf 119855827861528) (lf 106507) (lf 106507)) (node (lf 11215908654132681342992) (lf 1053936877918928940) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1531274456545771588) (lf 720657313366802440) (lf 1531274456545771588) (lf 1531274456545771588)) (node (lf 2023603) (lf 891813892295540772) (lf 2023603) (lf 2023603))) (node (node (lf 10000416900) (lf 1116998270033264704) (lf 10000416900) (lf 10000416900)) (node (lf 104466222497946) (lf 9150485886046581620800) (lf 104466222497946) (lf 104466222497946)) (node (lf 122610245001371) (lf 891813890416492552) (lf 122610245001371) (lf 122610245001371)) (node (lf 3449251) (lf 8560289158177139441734) (lf 3449251) (lf 3449251))) (node (node (lf 4362346521) (lf 1144034160575987723) (lf 4362346521) (lf 4362346521)) (node (lf 55531042054213) (lf 8265123246295321624660) (lf 55531042054213) (lf 55531042054213)) (node (lf 15369789603) (lf 738675011216506906) (lf 15369789603) (lf 15369789603)) (lf 3375413))) (node (node (node (lf 1335431) (lf 3342701) (lf 1335431) (lf 1335431)) (node (lf 59926403964941) (lf 1144034160575987736) (lf 59926403964941) (lf 59926403964941)) (node (lf 14832722117) (lf 16443179156) (lf 14832722117) (lf 14832722117)) (node (lf 129207784521898) (lf 8560036930209727168534) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 385035) (lf 954857688062918700) (lf 385035) (lf 385035)) (node (lf 1466531) (lf 9371999926323713490988) (lf 1466531) (lf 1466531)) (node (lf 52232641372183) (lf 5903633718300100444168) (lf 52232641372183) (lf 52232641372183)) (node (lf 2040055) (lf 8560289139485441769508) (lf 2040055) (lf 2040055))) (node (node (lf 100065692762246) (lf 1053952271081603079) (lf 100065692762246) (lf 100065692762246)) (node (lf 12953575583) (lf 8412697187890150195264) (lf 12953575583) (lf 12953575583)) (node (lf 15101305045) (lf 891787498379329544) (lf 15101305045) (lf 15101305045)) (lf 3260687)) (node (node (lf 2617548835) (lf 1117018059967332363) (lf 2617548835) (lf 2617548835)) (node (lf 15369674949) (lf 1026940568519524438) (lf 15369674949) (lf 15369674949)) (node (lf 128108474425541) (lf 999887088139354144) (lf 128108474425541) (lf 128108474425541)) (lf 3473729))) (node (node (node (lf 9463472261) (lf 3539321) (lf 9463472261) (lf 9463472261)) (node (lf 103915728511117) (lf 8264961094718503436332) (lf 103915728511117) (lf 103915728511117)) (node (lf 7449731147) (lf 101166076616740) (lf 7449731147) (lf 7449731147)) (node (lf 1958095) (lf 8191210137324945391642) (lf 1958095) (lf 1958095))) (node (node (lf 1433759) (lf 954863182198259723) (lf 1433759) (lf 1433759)) (node (lf 135802102669479) (lf 954863182332723254) (lf 135802102669479) (lf 135802102669479)) (node (lf 66526963769429) (lf 7453178234893030866952) (lf 66526963769429) (lf 66526963769429)) (node (lf 1121531563521802424) (lf 8560199070791429079082) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 981871590588432522) (lf 1053958868151468043) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 175926223028256) (lf 8265096218100487585864) (lf 175926223028256) (lf 175926223028256)) (node (lf 140202833862863) (lf 693635715870965772) (lf 140202833862863) (lf 140202833862863)) (lf 3244315)) (node (node (lf 6778298403) (lf 1026915279751708696) (lf 6778298403) (lf 6778298403)) (node (lf 48933166964805) (lf 9150593986731289870426) (lf 48933166964805) (lf 48933166964805)) (node (lf 16040878279) (lf 91269397872678) (lf 16040878279) (lf 16040878279)) (lf 3195211))) (node (node (node (lf 1237127) (lf 9060401163) (lf 1237127) (lf 1237127)) (node (lf 7449468967) (lf 8043681230626878980140) (lf 7449468967) (lf 7449468967)) (node (lf 1728595) (lf 1103509465208782916) (lf 1728595) (lf 1728595)) (node (lf 974947) (lf 8191102054232423186464) (lf 974947) (lf 974947))) (node (node (lf 11879456909) (lf 900825487919087680) (lf 11879456909) (lf 11879456909)) (node (lf 136352328261814) (lf 9150566945342316298294) (lf 136352328261814) (lf 136352328261814)) (node (lf 136354476007636) (lf 738665111048454152) (lf 136354476007636) (lf 136354476007636)) (node (lf 14093884496544902529086) (lf 118759604551760) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 4228112407) (lf 128652189450326) (lf 4228112407) (lf 4228112407)) (node (lf 4765294659) (lf 8412724213885960978504) (lf 4765294659) (lf 4765294659)) (node (lf 12986944728738600452128) (lf 6272586616372495335436) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3408169)) (node (node (lf 12282290339) (lf 105558888153112) (lf 12282290339) (lf 12282290339)) (node (lf 48933703852041) (lf 9372063007504822370404) (lf 48933703852041) (lf 48933703852041)) (node (lf 7047258185) (lf 107762072289348) (lf 7047258185) (lf 7047258185)) (lf 3539285)))) (node (node (node (node (lf 548875) (lf 3391845) (lf 548875) (lf 548875)) (node (lf 10994736874783047434250) (lf 1117009263874179096) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 12175256455500754599946) (lf 1103472078054785036) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 109412288176133265261609034) (lf 828750302432985110) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 1155211) (lf 125353386082328) (lf 1155211) (lf 1155211)) (node (lf 106114751766673) (lf 8412697176895033917484) (lf 106114751766673) (lf 106114751766673)) (node (lf 119311307530389) (lf 792714907404861448) (lf 119311307530389) (lf 119311307530389)) (node (lf 1108019663920054450) (lf 1044936279626416164) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 116558232961156) (lf 954873081225707592) (lf 116558232961156) (lf 116558232961156)) (node (lf 1548461) (lf 8265096213702441074752) (lf 1548461) (lf 1548461)) (node (lf 990912328639266970) (lf 999900281473581064) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3178761) (lf 8560289168072744091736) (lf 3178761) (lf 3178761))) (node (node (lf 53330676293657) (lf 1026943869671735392) (lf 53330676293657) (lf 53330676293657)) (node (lf 11953940565910847266820) (lf 9371927890719907987540) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 15772442819) (lf 909811797056897050) (lf 15772442819) (lf 15772442819)) (lf 3506485))) (node (node (node (lf 1597579) (lf 3309935) (lf 1597579) (lf 1597579)) (node (lf 59926403915789) (lf 1144037459110920216) (lf 59926403915789) (lf 59926403915789)) (node (lf 14765605060) (lf 134704671129688) (lf 14765605060) (lf 14765605060)) (node (lf 1639370194860933164) (lf 1044936278686892054) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 81605370723245044590002182) (lf 981879282806915083) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 20669939748) (lf 864791189785149494) (lf 20669939748) (lf 20669939748)) (node (lf 1777753) (lf 828744803935240200) (lf 1777753) (lf 1777753)) (node (lf 2023607) (lf 855785095410728998) (lf 2023607) (lf 2023607))) (node (node (lf 48930482233367) (lf 1144024265575612488) (lf 48930482233367) (lf 48930482233367)) (node (lf 140200686117023) (lf 8412724209487914467392) (lf 140200686117023) (lf 140200686117023)) (node (lf 53332690034775) (lf 8781541966586139164680) (lf 53332690034775) (lf 53332690034775)) (lf 3211543)) (node (node (lf 6644097059) (lf 1117021358502264843) (lf 6644097059) (lf 6644097059)) (node (lf 8412670170696942895236) (lf 1026943867054456918) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 9003056068993060733092) (lf 792723704303190052) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3178821))) (node (node (node (lf 10000375941) (lf 3391869) (lf 10000375941) (lf 10000375941)) (node (lf 846773498580123788) (lf 9371765739143089799212) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 13893198023) (lf 134701180911652) (lf 13893198023) (lf 13893198023)) (node (lf 17114718443) (lf 6125057710773940551712) (lf 17114718443) (lf 17114718443))) (node (node (lf 1187857) (lf 981884780365135883) (lf 1187857) (lf 1187857)) (node (lf 105015642742935) (lf 8634031089679745056822) (lf 105015642742935) (lf 105015642742935)) (node (lf 66526426865689) (lf 6051252706886319079432) (lf 66526426865689) (lf 66526426865689)) (node (lf 1007707) (lf 972878686393663536) (lf 1007707) (lf 1007707))) (node (node (lf 156136825421850) (lf 1117009263874179083) (lf 156136825421850) (lf 156136825421850)) (node (lf 106115691421857) (lf 9371900862525073948744) (lf 106115691421857) (lf 106115691421857)) (node (lf 1008928926708908190) (lf 765693309909024780) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3375389)) (node (node (lf 6778363941) (lf 864791188308672536) (lf 6778363941) (lf 6778363941)) (node (lf 57729796874311) (lf 9371972930014716657754) (lf 57729796874311) (lf 57729796874311)) (node (lf 16577847463) (lf 999892585697493034) (lf 16577847463) (lf 16577847463)) (lf 3342667))) (node (node (node (lf 1140924421) (lf 100064618266648) (lf 1140924421) (lf 1140924421)) (node (lf 12819243183) (lf 9150485875051465343020) (lf 12819243183) (lf 12819243183)) (node (lf 6107586627) (lf 1103512763877933126) (lf 6107586627) (lf 6107586627)) (node (lf 1007699) (lf 972878685319921696) (lf 1007699) (lf 1007699))) (node (node (lf 1204243) (lf 105562176667712) (lf 1204243) (lf 1204243)) (node (lf 12819341491) (lf 9371954895824997842998) (lf 12819341491) (lf 12819341491)) (node (lf 1794139) (lf 7305658325498614562824) (lf 1794139) (lf 1794139)) (node (lf 140204310388927) (lf 7969885260326791331908) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 10805829783) (lf 139647037456470) (lf 10805829783) (lf 10805829783)) (node (lf 6644359235) (lf 8634103157169387765832) (lf 6644359235) (lf 6644359235)) (node (lf 123710025179297) (lf 891789697402585100) (lf 123710025179297) (lf 123710025179297)) (lf 3195179)) (node (node (lf 7046750245) (lf 1053947873035026456) (lf 7046750245) (lf 7046750245)) (node (lf 119310502125765) (lf 134700107628552) (lf 119310502125765) (lf 119310502125765)) (node (lf 16712016101) (lf 909835986312708166) (lf 16712016101) (lf 16712016101)) (lf 3178841)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309929) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15772000427) (lf 125351037157400) (lf 15772000427) (lf 15772000427)) (node (lf 13893198019) (lf 1103509461450686476) (lf 13893198019) (lf 13893198019)) (node (lf 109412288176132714901618730) (lf 6125057705276382412822) (lf 109412288176132714901618730) (lf 109412288176132714901618730))) (node (node (lf 1155085) (lf 128652189450264) (lf 1155085) (lf 1155085)) (node (lf 864788446912544912) (lf 8412724198492798189612) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 9003002018649834406084) (lf 891794099207192584) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2023543) (lf 8191237164420267802660) (lf 2023543) (lf 2023543))) (node (node (lf 47832447000599) (lf 109956934729739) (lf 47832447000599) (lf 47832447000599)) (node (lf 69823350956087) (lf 9371900858127027437632) (lf 69823350956087) (lf 69823350956087)) (node (lf 6241869909) (lf 8191210127429340741640) (lf 6241869909) (lf 6241869909)) (lf 3326217)) (node (node (lf 123708011454609) (lf 1117015860944044039) (lf 123708011454609) (lf 123708011454609)) (node (lf 14295802051) (lf 9371954912317672259668) (lf 14295802051) (lf 14295802051)) (node (lf 59930430971941) (lf 765699907515662368) (lf 59930430971941) (lf 59930430971941)) (lf 3522871))) (node (node (node (lf 7158066364012550996100) (lf 3424627) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11068532859376786243596) (lf 1117021358502264856) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 14765555852) (lf 134705744871528) (lf 14765555852) (lf 14765555852)) (node (lf 13503584176538449985582) (lf 972859988790345750) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 1433745) (lf 1026915279751708683) (lf 1433745) (lf 1433745)) (node (lf 34638307581975) (lf 7822320307239519846454) (lf 34638307581975) (lf 34638307581975)) (node (lf 48934106603545) (lf 7453160220494521352200) (lf 48934106603545) (lf 48934106603545)) (node (lf 206716307161176) (lf 101166210482214) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1261056275853262856) (lf 981901273039798279) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 17114325167) (lf 8634103152771341254720) (lf 17114325167) (lf 17114325167)) (node (lf 53332690001951) (lf 972852292208951304) (lf 53332690001951) (lf 53332690001951)) (lf 3326231)) (node (node (lf 15235063971) (lf 1144050653854679160) (lf 15235063971) (lf 15235063971)) (node (lf 12027628456416746422278) (lf 1053967664244621398) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 15638225095) (lf 891802896105521188) (lf 15638225095) (lf 15638225095)) (lf 3162439))) (node (node (node (lf 13221666949) (lf 3506557) (lf 13221666949) (lf 13221666949)) (node (lf 3288719403) (lf 8043645201829859950636) (lf 3288719403) (lf 3288719403)) (node (lf 16040714439) (lf 134702523793446) (lf 16040714439) (lf 16040714439)) (node (lf 17114718415) (lf 7231862355198526914592) (lf 17114718415) (lf 17114718415))) (node (node (lf 2214731785) (lf 1053942377423388726) (lf 2214731785) (lf 2214731785)) (node (lf 9076653869361651925158) (lf 1008906378532274230) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 66526426767385) (lf 7010483398720960593928) (lf 66526426767385) (lf 66526426767385)) (node (lf 208915397443676) (lf 8560181059691454447664) (lf 208915397443676) (lf 208915397443676))) (node (node (lf 1302559) (lf 119852807929867) (lf 1302559) (lf 1302559)) (node (lf 106115557171377) (lf 1053952271081717832) (lf 106115557171377) (lf 106115557171377)) (node (lf 1144036915530023070) (lf 882786900220870668) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3490077)) (node (node (lf 94569074278532) (lf 981884780365135896) (lf 94569074278532) (lf 94569074278532)) (node (lf 57729259986953) (lf 8634103170363527299168) (lf 57729259986953) (lf 57729259986953)) (node (lf 1108016365787955366) (lf 104465953882174) (lf 1108016365787955366) (lf 1108016365787955366)) (lf 3260753))) (node (node (node (lf 79791760533807327459983364) (lf 109960223064088) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 16040452267) (lf 8265096202707324796972) (lf 16040452267) (lf 16040452267)) (node (lf 14295916691) (lf 666609719791681544) (lf 14295916691) (lf 14295916691)) (node (lf 679987) (lf 7969885240535582031904) (lf 679987) (lf 679987))) (node (node (lf 12013707411) (lf 1008911878707740736) (lf 12013707411) (lf 12013707411)) (node (lf 12685041819) (lf 9150639002936354357302) (lf 12685041819) (lf 12685041819)) (node (lf 104576584825608357357961242) (lf 7305676339897124077576) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 140204243271870) (lf 972885277557784644) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 12819095707) (lf 1008926172627337306) (lf 12819095707) (lf 12819095707)) (node (lf 15235326147) (lf 9371999941716876279880) (lf 15235326147) (lf 15235326147)) (node (lf 123709958062240) (lf 747680011448008726) (lf 123709958062240) (lf 123709958062240)) (lf 3375405)) (node (node (lf 3288637449) (lf 109956934729752) (lf 3288637449) (lf 3288637449)) (node (lf 119310502125705) (lf 1103473177297993736) (lf 119310502125705) (lf 119310502125705)) (node (lf 16712016073) (lf 1044943975134068806) (lf 16712016073) (lf 16712016073)) (lf 3391835))))) (node (node (node (node (node (lf 90117) (lf 3318163) (lf 90117) (lf 90117)) (node (lf 1333122667527847972) (lf 1117002666804314136) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 128107668906121) (lf 1103490769484300296) (lf 128107668906121) (lf 128107668906121)) (node (lf 1925227) (lf 127553281785936) (lf 1925227) (lf 1925227))) (node (node (lf 109960827576454) (lf 116557561364504) (lf 109960827576454) (lf 109960827576454)) (node (lf 3288719405) (lf 981879282807259180) (lf 3288719405) (lf 3288719405)) (node (lf 12544200349672429731908) (lf 8190984947447971807240) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 2007219) (lf 747687703466000420) (lf 2007219) (lf 2007219))) (node (node (lf 12013756563) (lf 1053947873035026443) (lf 12013756563) (lf 12013756563)) (node (lf 12013887643) (lf 8265042170506912530496) (lf 12013887643) (lf 12013887643)) (node (lf 121510733373595) (lf 8191147077034557440008) (lf 121510733373595) (lf 121510733373595)) (node (lf 3195139) (lf 1044943972181082182) (lf 3195139) (lf 3195139))) (node (node (lf 8191210140627843104918) (lf 1117012563684425818) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 15235375299) (lf 1053958868151484500) (lf 15235375299) (lf 15235375299)) (node (lf 1876195) (lf 972859992816943126) (lf 1876195) (lf 1876195)) (lf 3522861))) (node (node (node (lf 1597573) (lf 3506539) (lf 1597573) (lf 1597573)) (node (lf 26941055131685) (lf 1026940568519524376) (lf 26941055131685) (lf 26941055131685)) (node (lf 15772377291) (lf 90169886597156) (lf 15772377291) (lf 15772377291)) (node (lf 130857656139978) (lf 6494001593950499291158) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 11610988677) (lf 819749693805658123) (lf 11610988677) (lf 11610988677)) (node (lf 1499315) (lf 9150611975841031946284) (lf 1499315) (lf 1499315)) (node (lf 52232775720983) (lf 1044916486538067976) (lf 52232775720983) (lf 52232775720983)) (node (lf 8523800631) (lf 999889283538616356) (lf 8523800631) (lf 8523800631))) (node (node (lf 84023517546408279781031942) (lf 1026930672914726919) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 11732696719070564040734) (lf 1116998268757917760) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 15101305051) (lf 8191237149027105013768) (lf 15101305051) (lf 15101305051)) (lf 3162383)) (node (node (lf 1008911880453079184) (lf 1144037459110920203) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 13490495621) (lf 9371999948313946046548) (lf 13490495621) (lf 13490495621)) (node (lf 13134550210374361710628) (lf 909815095591780384) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 3375425))) (node (node (node (lf 2483134469) (lf 3449251) (lf 2483134469) (lf 2483134469)) (node (lf 103915460059277) (lf 7822239236948668891180) (lf 103915460059277) (lf 103915460059277)) (node (lf 7449747535) (lf 1103473179177041956) (lf 7449747535) (lf 7449747535)) (node (lf 16040943823) (lf 828755800259641370) (lf 16040943823) (lf 16040943823))) (node (node (lf 1302663) (lf 864791188308672523) (lf 1302663) (lf 1302663)) (node (lf 105015777091751) (lf 8633977046484216512566) (lf 105015777091751) (lf 105015777091751)) (node (lf 48934106505241) (lf 7010456377123196321800) (lf 48934106505241) (lf 48934106505241)) (node (lf 136904835801273) (lf 972868784883367974) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 10671579283) (lf 1026937269984591883) (lf 10671579283) (lf 10671579283)) (node (lf 1581121) (lf 9372062987713613070400) (lf 1581121) (lf 1581121)) (node (lf 123710025195727) (lf 8560289124092278980616) (lf 123710025195727) (lf 123710025195727)) (lf 3522841)) (node (node (lf 15235113123) (lf 94563771711512) (lf 15235113123) (lf 15235113123)) (node (lf 927851487757353094) (lf 1144050653250650198) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 16577798343) (lf 792724803814817830) (lf 16577798343) (lf 16577798343)) (lf 3342663))) (node (node (node (lf 319495) (lf 3441023) (lf 319495) (lf 319495)) (node (lf 4228243499) (lf 9371810775139363586092) (lf 4228243499) (lf 4228243499)) (node (lf 1513262256791076880) (lf 108864000188486) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 15973810352) (lf 828753601639006240) (lf 15973810352) (lf 15973810352))) (node (node (lf 5436219409) (lf 1144014369366392843) (lf 5436219409) (lf 5436219409)) (node (lf 136902151184567) (lf 8265123229802647207990) (lf 136902151184567) (lf 136902151184567)) (node (lf 136904298930377) (lf 828752500516749320) (lf 136904298930377) (lf 136904298930377)) (node (lf 2089087) (lf 108863999836230) (lf 2089087) (lf 2089087))) (node (node (lf 2080595991) (lf 125353386082390) (lf 2080595991) (lf 2080595991)) (node (lf 869299194305118368) (lf 8634058121173113978952) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 53332287299617) (lf 999880490532716556) (lf 53332287299617) (lf 53332287299617)) (lf 3260711)) (node (node (lf 125355869642884) (lf 1144014369366392856) (lf 125355869642884) (lf 125355869642884)) (node (lf 48933166948361) (lf 9372063005305799114848) (lf 48933166948361) (lf 48933166948361)) (node (lf 1908841) (lf 122058139926622) (lf 1908841) (lf 1908841)) (lf 3424597)))) (node (node (node (node (lf 548871) (lf 3490145) (lf 548871) (lf 548871)) (node (lf 58826892337187) (lf 1008922871206674456) (lf 58826892337187) (lf 58826892337187)) (node (lf 1044953874296258696) (lf 1103512759717183496) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 61030076801099) (lf 7010456384819777716246) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 221195) (lf 119852807421963) (lf 221195) (lf 221195)) (node (lf 106114751783085) (lf 1116987273641639980) (lf 106114751783085) (lf 106114751783085)) (node (lf 1531274456747122756) (lf 738671711876317192) (lf 1531274456747122756) (lf 1531274456747122756)) (node (lf 1859795) (lf 101166076264484) (lf 1859795) (lf 1859795))) (node (node (lf 116558232961156) (lf 1144019867529101376) (lf 116558232961156) (lf 116558232961156)) (node (lf 103366039781530) (lf 9371846814931498893376) (lf 103366039781530) (lf 103366039781530)) (node (lf 999920078253867210) (lf 909828288926007304) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3514795) (lf 1044946171204337738) (lf 3514795) (lf 3514795))) (node (node (lf 6509830169) (lf 1144034161448697946) (lf 6509830169) (lf 6509830169)) (node (lf 55531042021381) (lf 8412697198885266473044) (lf 55531042021381) (lf 55531042021381)) (node (lf 1925347) (lf 765696608980779034) (lf 1925347) (lf 1925347)) (lf 3391797))) (node (node (node (lf 1597575) (lf 3162479) (lf 1597575) (lf 1597575)) (node (lf 26941055082509) (lf 1026943867054456856) (lf 26941055082509) (lf 26941055082509)) (node (lf 13624713357) (lf 134702926299198) (lf 13624713357) (lf 13624713357)) (node (lf 7315742821) (lf 8560081966206000955414) (lf 7315742821) (lf 7315742821))) (node (node (lf 385031) (lf 954857684640038923) (lf 385031) (lf 385031)) (node (lf 1466515) (lf 9372062976718496792620) (lf 1466515) (lf 1466515)) (node (lf 65426780905495) (lf 6051207670890045292552) (lf 65426780905495) (lf 65426780905495)) (node (lf 16712130743) (lf 8781650068370359042084) (lf 16712130743) (lf 16712130743))) (node (node (lf 100066162565254) (lf 1053952273028038728) (lf 100066162565254) (lf 100066162565254)) (node (lf 17114341567) (lf 8634058116775067467840) (lf 17114341567) (lf 17114341567)) (node (lf 1843421) (lf 7969885227341442498568) (lf 1843421) (lf 1843421)) (lf 3293455)) (node (node (lf 2885984291) (lf 1144039658738401380) (lf 2885984291) (lf 2885984291)) (node (lf 14295801989) (lf 1053962166686400598) (lf 14295801989) (lf 14295801989)) (node (lf 128108474179749) (lf 1044923084413141024) (lf 128108474179749) (lf 128108474179749)) (lf 3506497))) (node (node (node (lf 10000343173) (lf 3187075) (lf 10000343173) (lf 10000343173)) (node (lf 103915460010125) (lf 8412535047308448284716) (lf 103915460010125) (lf 103915460010125)) (node (lf 6375989319) (lf 1103486373316771876) (lf 6375989319) (lf 6375989319)) (node (lf 1958063) (lf 882790194729222170) (lf 1958063) (lf 1958063))) (node (node (lf 1695903) (lf 954863185889493046) (lf 1695903) (lf 1695903)) (node (lf 105015642841255) (lf 8043735279319965663286) (lf 105015642841255) (lf 105015642841255)) (node (lf 53332287332377) (lf 693629114774667272) (lf 53332287332377) (lf 53332287332377)) (node (lf 1121530463204868280) (lf 891813893100847152) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 2214813709) (lf 1053958870366240852) (lf 2214813709) (lf 2214813709)) (node (lf 1441187619047604256) (lf 8412670170690432434248) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 140202833862815) (lf 720657313635237900) (lf 140202833862815) (lf 140202833862815)) (lf 3277083)) (node (node (lf 368677) (lf 1053936877918584856) (lf 368677) (lf 368677)) (node (lf 57729259987013) (lf 9371954915616207143002) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040878247) (lf 999890386674237478) (lf 16040878247) (lf 16040878247)) (lf 3244363))) (node (node (node (lf 1368199) (lf 123154362793995) (lf 1368199) (lf 1368199)) (node (lf 7449600047) (lf 8265042159511796252716) (lf 7449600047) (lf 7449600047)) (node (lf 5839167571) (lf 134703462613062) (lf 5839167571) (lf 5839167571)) (node (lf 974931) (lf 8560036935707285307424) (lf 974931) (lf 974931))) (node (node (lf 10805715081) (lf 954868683179196480) (lf 10805715081) (lf 10805715081)) (node (lf 16644513974) (lf 9371927874227233570870) (lf 16644513974) (lf 16644513974)) (node (lf 136354006204616) (lf 7969732104954111623176) (lf 136354006204616) (lf 136354006204616)) (node (lf 14093884496544902398014) (lf 122058139484240) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 6375596055) (lf 136348502523990) (lf 6375596055) (lf 6375596055)) (node (lf 5033730115) (lf 8634085142770878251080) (lf 5033730115) (lf 5033730115)) (node (lf 12986944727638820388896) (lf 828747003226963980) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3457321)) (node (node (lf 819750800901554310) (lf 981890277923356696) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 57729796874249) (lf 9372063010803357253738) (lf 57729796874249) (lf 57729796874249)) (node (lf 8121032777) (lf 972885281584382020) (lf 8121032777) (lf 8121032777)) (lf 3359063)))) (node (node (node (node (lf 286739) (lf 3424613) (lf 286739) (lf 286739)) (node (lf 11745468587) (lf 1144030862041055256) (lf 11745468587) (lf 11745468587)) (node (lf 12175328513094792527882) (lf 1103475376589717516) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 109412288176133265261609002) (lf 7305631311597431685142) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 1269899) (lf 125351036649483) (lf 1269899) (lf 1269899)) (node (lf 12953460909) (lf 8634058105779951190060) (lf 12953460909) (lf 12953460909)) (node (lf 121510599237829) (lf 101165002981384) (lf 121510599237829) (lf 121510599237829)) (node (lf 2040053) (lf 855774094523088932) (lf 2040053) (lf 2040053))) (node (node (lf 14228299908) (lf 954873077803057163) (lf 14228299908) (lf 14228299908)) (node (lf 12953559213) (lf 8412670166292385923136) (lf 12953559213) (lf 12953559213)) (node (lf 999919527894007962) (lf 1044936277747367944) (lf 999919527894007962) (lf 999919527894007962)) (lf 3211529)) (node (node (lf 53330676293649) (lf 1053965467167572064) (lf 53330676293649) (lf 53330676293649)) (node (lf 13490495683) (lf 8412724220483030745172) (lf 13490495683) (lf 13490495683)) (node (lf 15772442787) (lf 972862191840198682) (lf 15772442787) (lf 15772442787)) (lf 3522869))) (node (node (node (lf 1335443) (lf 3342703) (lf 1335443) (lf 1335443)) (node (lf 11068262641749675245580) (lf 1053967664244621336) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 13557596300) (lf 118757188919384) (lf 13557596300) (lf 13557596300)) (node (lf 1957999) (lf 8191210135125922136086) (lf 1957999) (lf 1957999))) (node (node (lf 1187979) (lf 1008900880973791239) (lf 1187979) (lf 1187979)) (node (lf 2523172) (lf 8043645207327418089526) (lf 2523172) (lf 2523172)) (node (lf 53332287348821) (lf 7010438362724686807048) (lf 53332287348821) (lf 53332287348821)) (node (lf 2039929) (lf 882806693175001126) (lf 2039929) (lf 2039929))) (node (node (lf 48929945346057) (lf 1144024264971190283) (lf 48929945346057) (lf 48929945346057)) (node (lf 12819292335) (lf 8634085138372831739968) (lf 12819292335) (lf 12819292335)) (node (lf 69825498701915) (lf 909801896888844296) (lf 69825498701915) (lf 69825498701915)) (lf 3227927)) (node (node (lf 11208532131) (lf 1117021359777448042) (lf 11208532131) (lf 11208532131)) (node (lf 1630279) (lf 1053965465221333078) (lf 1630279) (lf 1630279)) (node (lf 1099004218327990436) (lf 101166076821540) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3195205))) (node (node (node (lf 11074117765) (lf 3416479) (lf 11074117765) (lf 11074117765)) (node (lf 846771849111306380) (lf 7379562415175108132908) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14966972619) (lf 1103500666968145956) (lf 14966972619) (lf 14966972619)) (node (lf 16040943823) (lf 6493992592248802672672) (lf 16040943823) (lf 16040943823))) (node (node (lf 1140957193) (lf 1008906381149601846) (lf 1140957193) (lf 1140957193)) (node (lf 135802505322663) (lf 9150539923744552026166) (lf 135802505322663) (lf 135802505322663)) (node (lf 66526963769417) (lf 6125039683181291503624) (lf 66526963769417) (lf 66526963769417)) (node (lf 1007725) (lf 999900284157935664) (lf 1007725) (lf 1007725))) (node (node (lf 1279072873855795212) (lf 1117009265149542484) (lf 1279072873855795212) (lf 1279072873855795212)) (node (lf 106115691389105) (lf 981894675970048072) (lf 106115691389105) (lf 106115691389105)) (node (lf 1144037465621479582) (lf 792714907673296908) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 3391773)) (node (node (lf 6778298373) (lf 900819985864507416) (lf 6778298373) (lf 6778298373)) (node (lf 44535120453641) (lf 9150639022727563657306) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040648871) (lf 101166882127920) (lf 16040648871) (lf 16040648871)) (lf 3178833))) (node (node (node (lf 40133852274697) (lf 105562176487448) (lf 40133852274697) (lf 40133852274697)) (node (lf 16040468655) (lf 9371846803936382615596) (lf 16040468655) (lf 16040468655)) (node (lf 6107586579) (lf 134704670638160) (lf 6107586579) (lf 6107586579)) (node (lf 1007667) (lf 999900283084193824) (lf 1007667) (lf 1007667))) (node (node (lf 1812127763) (lf 105558888153099) (lf 1812127763) (lf 1812127763)) (node (lf 12819341483) (lf 8634103147273783115830) (lf 12819341483) (lf 12819341483)) (node (lf 51133398212635) (lf 747672310303211528) (lf 51133398212635) (lf 51133398212635)) (node (lf 140204310257855) (lf 8560181070686570725444) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 12819112095) (lf 139646433148939) (lf 12819112095) (lf 12819112095)) (node (lf 13356277955) (lf 9150611991234194735176) (lf 13356277955) (lf 13356277955)) (node (lf 123709890961569) (lf 7969903243938975268876) (lf 123709890961569) (lf 123709890961569)) (lf 3244331)) (node (node (lf 3288653833) (lf 1116998268757737496) (lf 3288653833) (lf 3288653833)) (node (lf 128106595147973) (lf 81372988268552) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638241481) (lf 108861583917126) (lf 15638241481) (lf 15638241481)) (lf 3277145)))) (node (node (node (node (lf 1106053) (lf 3359083) (lf 1106053) (lf 1106053)) (node (lf 15772016811) (lf 128649974693912) (lf 15772016811) (lf 15772016811)) (node (lf 14698537163) (lf 82473305202710) (lf 14698537163) (lf 14698537163)) (node (lf 131407411962059) (lf 828752501456273430) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 3020038157) (lf 136348502523928) (lf 3020038157) (lf 3020038157)) (node (lf 1466419) (lf 8634085127377715462188) (lf 1466419) (lf 1466419)) (node (lf 9003002018649834406036) (lf 909808497716707336) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 8523817079) (lf 891802891542118436) (lf 8523817079) (lf 8523817079))) (node (node (lf 47830836371475) (lf 109960491614280) (lf 47830836371475) (lf 47830836371475)) (node (lf 69823350956079) (lf 981890277923536960) (lf 69823350956079) (lf 69823350956079)) (node (lf 761947) (lf 7305793433487435923464) (lf 761947) (lf 761947)) (lf 3178765)) (node (node (lf 105563922088080) (lf 1117015861950873696) (lf 105563922088080) (lf 105563922088080)) (node (lf 15369543875) (lf 8634103163766457532500) (lf 15369543875) (lf 15369543875)) (node (lf 57731139018789) (lf 101165808386080) (lf 57731139018789) (lf 57731139018789)) (lf 3244351))) (node (node (node (lf 1089541) (lf 3252619) (lf 1089541) (lf 1089541)) (node (lf 97318390292645) (lf 1144042956669141016) (lf 97318390292645) (lf 97318390292645)) (node (lf 1695823) (lf 101165137092630) (lf 1695823) (lf 1695823)) (node (lf 1648386740299874350) (lf 8560289131788860375062) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 1695889) (lf 1053936877918584843) (lf 1695889) (lf 1695889)) (node (lf 65424633159703) (lf 900819986804178998) (lf 65424633159703) (lf 65424633159703)) (node (lf 53332287348809) (lf 7969669054559328321544) (lf 53332287348809) (lf 53332287348809)) (node (lf 206716307046488) (lf 972878685722574886) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 10330573015638421454856) (lf 981901273039798283) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 17114325151) (lf 9150611986836148224064) (lf 17114325151) (lf 17114325151)) (node (lf 69825498701855) (lf 999873890375827464) (lf 69825498701855) (lf 69825498701855)) (lf 3375385)) (node (node (lf 11476983971) (lf 1144050654123114616) (lf 11476983971) (lf 11476983971)) (node (lf 12027664488512367419398) (lf 1117018059967332438) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 15638225063) (lf 90169886244900) (lf 15638225063) (lf 15638225063)) (lf 3211591))) (node (node (node (lf 13221798021) (lf 3539325) (lf 13221798021) (lf 13221798021)) (node (lf 3288719399) (lf 8265006130714777223212) (lf 3288719399) (lf 3288719399)) (node (lf 16040845519) (lf 134701315129382) (lf 16040845519) (lf 16040845519)) (node (lf 16040927409) (lf 7969732118148251156512) (lf 16040927409) (lf 16040927409))) (node (node (lf 3288473609) (lf 1053942377691824182) (lf 3288473609) (lf 3288473609)) (node (lf 9076653869361651925142) (lf 1026920777310191670) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 103971162662587912732344344) (lf 7231844327605877866504) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 2007261) (lf 972881985465417790) (lf 2007261) (lf 2007261))) (node (node (lf 2214846491) (lf 119856096297046) (lf 2214846491) (lf 2214846491)) (node (lf 106115557171361) (lf 1117002666804428872) (lf 106115557171361) (lf 106115557171361)) (node (lf 1843297) (lf 891794099475628044) (lf 1843297) (lf 1843297)) (lf 3522845)) (node (node (lf 125355869642914) (lf 1008906378532012056) (lf 125355869642914) (lf 125355869642914)) (node (lf 48933703852101) (lf 9150612004428334268512) (lf 48933703852101) (lf 48933703852101)) (node (lf 1071984269831225510) (lf 107764488765508) (lf 1071984269831225510) (lf 1071984269831225510)) (lf 3293521))) (node (node (node (lf 79174032212100) (lf 109955994812427) (lf 79174032212100) (lf 79174032212100)) (node (lf 12819226791) (lf 8412670155297269645356) (lf 12819226791) (lf 12819226791)) (node (lf 14698569923) (lf 5534653800828964536328) (lf 14698569923) (lf 14698569923)) (node (lf 13651140118577370775602) (lf 8560181050895361425440) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 14161191059) (lf 1008911876090232843) (lf 14161191059) (lf 14161191059)) (node (lf 12684976283) (lf 9371999931821271629878) (lf 12684976283) (lf 12684976283)) (node (lf 104576584825608357357895706) (lf 7453250292487068925960) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 140204243140798) (lf 999906875724660804) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 14966579355) (lf 1026940568519524363) (lf 14966579355) (lf 14966579355)) (node (lf 13624729795) (lf 9372062992111659581512) (lf 13624729795) (lf 13624729795)) (node (lf 123709823844512) (lf 101165137297430) (lf 123709823844512) (lf 123709823844512)) (lf 3391789)) (node (node (lf 7046832165) (lf 981894675969933336) (lf 7046832165) (lf 7046832165)) (node (lf 128106595147913) (lf 1103475376321282056) (lf 128106595147913) (lf 128106595147913)) (node (lf 16712016101) (lf 1071965572898340934) (lf 16712016101) (lf 16712016101)) (lf 3440987))))) (node (node (node (node (node (lf 155653) (lf 3375457) (lf 155653) (lf 155653)) (node (lf 1333122667527831560) (lf 1144024264971190296) (lf 1333122667527831560) (lf 1333122667527831560)) (node (lf 1044953874296258756) (lf 134699301863432) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 61030211084387) (lf 130851816718416) (lf 61030211084387) (lf 61030211084387))) (node (node (lf 109960827576452) (lf 9060401176) (lf 109960827576452) (lf 109960827576452)) (node (lf 4362477613) (lf 1008900880974135340) (lf 4362477613) (lf 4362477613)) (node (lf 1531274456747122770) (lf 675621317093015560) (lf 1531274456747122770) (lf 1531274456747122770)) (node (lf 2023651) (lf 828759099465662500) (lf 2023651) (lf 2023651))) (node (node (lf 14161240211) (lf 1116998269764829248) (lf 14161240211) (lf 14161240211)) (node (lf 104466222563498) (lf 8412616123096857378880) (lf 104466222563498) (lf 104466222563498)) (node (lf 122610245066955) (lf 855785093397463048) (lf 122610245066955) (lf 122610245066955)) (node (lf 3227907) (lf 8191327255104513048646) (lf 3227907) (lf 3227907))) (node (node (lf 1318945) (lf 1144034160575987719) (lf 1318945) (lf 1318945)) (node (lf 1613893) (lf 1117009263874195540) (lf 1613893) (lf 1613893)) (node (lf 15772459235) (lf 999881590581215254) (lf 15772459235) (lf 15772459235)) (lf 3309873))) (node (node (node (lf 1138823) (lf 3539307) (lf 1138823) (lf 1138823)) (node (lf 26941055131661) (lf 1053962166686400536) (lf 26941055131661) (lf 26941055131661)) (node (lf 129207314768067) (lf 134701315686438) (lf 129207314768067) (lf 129207314768067)) (node (lf 130857656139946) (lf 828753600967917590) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 774698310208405636) (lf 864785690750451723) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 12282388643) (lf 9371972904725949218860) (lf 12282388643) (lf 12282388643)) (node (lf 48934106488855) (lf 1071938084302340104) (lf 48934106488855) (lf 48934106488855)) (node (lf 7986667575) (lf 1044925280483409956) (lf 7986667575) (lf 7986667575))) (node (node (lf 819742003734659206) (lf 1026930675263766600) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12953575607) (lf 1144019866924793920) (lf 12953575607) (lf 12953575607)) (node (lf 14832853205) (lf 8560172030501967134728) (lf 14832853205) (lf 14832853205)) (lf 3211535)) (node (node (lf 123158188531856) (lf 1053967664244621323) (lf 123158188531856) (lf 123158188531856)) (node (lf 125908377215173) (lf 9372062998708729348180) (lf 125908377215173) (lf 125908377215173)) (node (lf 13134568224772871192612) (lf 87970862989344) (lf 13134568224772871192612) (lf 13134568224772871192612)) (lf 3408193))) (node (node (node (lf 4630618117) (lf 3473785) (lf 4630618117) (lf 4630618117)) (node (lf 103915728511141) (lf 819749695953223724) (lf 103915728511141) (lf 103915728511141)) (node (lf 5302214727) (lf 1103478676735262756) (lf 5302214727) (lf 5302214727)) (node (lf 16040943791) (lf 7453250302382673575962) (lf 16040943791) (lf 16040943791))) (node (node (lf 1433735) (lf 900819990092513334) (lf 1433735) (lf 1433735)) (node (lf 105015777091735) (lf 9150485880549023481910) (lf 105015777091735) (lf 105015777091735)) (node (lf 66526426882073) (lf 7231817306008113594376) (lf 66526426882073) (lf 66526426882073)) (node (lf 1121531563521933528) (lf 1044926379995037734) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 14698143899) (lf 1026937272601968724) (lf 14698143899) (lf 14698143899)) (node (lf 35738356162593) (lf 954873077937373256) (lf 35738356162593) (lf 35738356162593)) (node (lf 140202833862875) (lf 8781650052977196253192) (lf 140202833862875) (lf 140202833862875)) (lf 3162395)) (node (node (lf 8338730055520019054755) (lf 981879282806915096) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1646665) (lf 8412724223781565628506) (lf 1646665) (lf 1646665)) (node (lf 16577798311) (lf 101166211039270) (lf 16577798311) (lf 16577798311)) (lf 3457353))) (node (node (node (lf 581639) (lf 3506559) (lf 581639) (lf 581639)) (node (lf 7449468971) (lf 7822320301741961707564) (lf 7449468971) (lf 7449468971)) (node (lf 12396644407632502259728) (lf 134704671424600) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1900720) (lf 7305658338692754096160) (lf 1900720) (lf 1900720))) (node (node (lf 9731940489) (lf 900825487650652224) (lf 9731940489) (lf 9731940489)) (node (lf 12886417590) (lf 8412697182392592056374) (lf 12886417590) (lf 12886417590)) (node (lf 1117015867454554312) (lf 7305649318299359805448) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 69826438225983) (lf 972886383511928902) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 4228112411) (lf 125351037157387) (lf 4228112411) (lf 4228112411)) (node (lf 869299194305052832) (lf 9150566955237920948296) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 12986944728738600517712) (lf 1044916486806503436) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3309863)) (node (node (lf 1368103) (lf 900825483422728216) (lf 1368103) (lf 1368103)) (node (lf 57729259970569) (lf 9150639028225121796196) (lf 57729259970569) (lf 57729259970569)) (node (lf 66527500738633) (lf 127555698065512) (lf 66527500738633) (lf 66527500738633)) (lf 3473749)))) (node (node (node (node (lf 155659) (lf 3514795) (lf 155659) (lf 155659)) (node (lf 10994466657705893576714) (lf 1026937269984591896) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 1044953874296242312) (lf 134700107661324) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 61030076604459) (lf 8191048005539336503318) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 352267) (lf 123154362794008) (lf 352267) (lf 352267)) (node (lf 11879702701) (lf 1144008871808516140) (lf 11879702701) (lf 11879702701)) (node (lf 121510599237843) (lf 747678911131074568) (lf 121510599237843) (lf 121510599237843)) (node (lf 1859763) (lf 972878685588357156) (lf 1859763) (lf 1859763))) (node (node (lf 14228299922) (lf 1144019866924613643) (lf 14228299922) (lf 14228299922)) (node (lf 104465551409306) (lf 954868679890862144) (lf 104465551409306) (lf 104465551409306)) (node (lf 999920078253867162) (lf 101164197216264) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3547567) (lf 1044953867785797712) (lf 3547567) (lf 3547567))) (node (node (lf 6509830161) (lf 1026943869403299936) (lf 6509830161) (lf 6509830161)) (node (lf 11953868501719538221060) (lf 8634058127770183745620) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1859779) (lf 101165405732890) (lf 1859779) (lf 1859779)) (lf 3424565))) (node (node (node (lf 1204363) (lf 3244399) (lf 1204363) (lf 1204363)) (node (lf 59926672416805) (lf 1053965465221333016) (lf 59926672416805) (lf 59926672416805)) (node (lf 14832722061) (lf 16442884176) (lf 14832722061) (lf 14832722061)) (node (lf 7315742765) (lf 972878684648833046) (lf 7315742765) (lf 7315742765))) (node (node (lf 647199) (lf 954857688331354156) (lf 647199) (lf 647199)) (node (lf 20669939748) (lf 7379562420672666271798) (lf 20669939748) (lf 20669939748)) (node (lf 103367511432038939215151174) (lf 6124994647185017716744) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2089207) (lf 828755801064947750) (lf 2089207) (lf 2089207))) (node (node (lf 819742003734659206) (lf 1117002666804314119) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 140200686117047) (lf 9150566950839874437184) (lf 140200686117047) (lf 140200686117047)) (node (lf 1810645) (lf 8191246156226359771144) (lf 1810645) (lf 1810645)) (lf 3326223)) (node (node (lf 2886000675) (lf 1144039658134208523) (lf 2886000675) (lf 2886000675)) (node (lf 15369543813) (lf 1117012562409111638) (lf 15369543813) (lf 15369543813)) (node (lf 1099005867797004484) (lf 1071944682177413152) (lf 1099005867797004484) (lf 1099005867797004484)) (lf 3522881))) (node (node (node (lf 11074084997) (lf 3219847) (lf 11074084997) (lf 11074084997)) (node (lf 846773498580123812) (lf 8633895976193365557292) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 7449731143) (lf 855774097408770084) (lf 7449731143) (lf 7449731143)) (node (lf 17114718415) (lf 8560172040397571784730) (lf 17114718415) (lf 17114718415))) (node (node (lf 1695919) (lf 100064618528822) (lf 1695919) (lf 1695919)) (node (lf 105015642841239) (lf 8265096208204882935862) (lf 105015642841239) (lf 105015642841239)) (node (lf 66526426865737) (lf 8191047997842755108872) (lf 66526426865737) (lf 66526426865737)) (node (lf 1040507) (lf 909828291610361904) (lf 1040507) (lf 1040507))) (node (node (lf 6241394701) (lf 1117009263874179079) (lf 6241394701) (lf 6241394701)) (node (lf 175926222913568) (lf 8634031099575349706824) (lf 175926222913568) (lf 175926222913568)) (node (lf 140202699612319) (lf 738671712144752652) (lf 140202699612319) (lf 140202699612319)) (lf 3293467)) (node (node (lf 6778363941) (lf 1116987273641295896) (lf 6778363941) (lf 6778363941)) (node (lf 40136939708425) (lf 8634103167064992415834) (lf 40136939708425) (lf 40136939708425)) (node (lf 15235342503) (lf 1044926382948024358) (lf 15235342503) (lf 15235342503)) (lf 3260747))) (node (node (node (lf 1630343) (lf 94567060045848) (lf 1630343) (lf 1630343)) (node (lf 11879702699) (lf 8412616112101741101100) (lf 11879702699) (lf 11879702699)) (node (lf 6107603027) (lf 1103500669249847366) (lf 6107603027) (lf 6107603027)) (node (lf 974899) (lf 828759099197227040) (lf 974899) (lf 974899))) (node (node (lf 11879456905) (lf 954868679756480523) (lf 11879456905) (lf 11879456905)) (node (lf 136352328261814) (lf 8412724203990356328502) (lf 136352328261814) (lf 136352328261814)) (node (lf 136354476007624) (lf 8191093033839028895752) (lf 136354476007624) (lf 136354476007624)) (node (lf 14093884496544365527102) (lf 1044957171689521246) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 6375858207) (lf 136347495612427) (lf 6375858207) (lf 6375858207)) (node (lf 5033746499) (lf 9150593976835685220424) (lf 5033746499) (lf 5033746499)) (node (lf 123710025212121) (lf 7453178237092054122508) (lf 123710025212121) (lf 123710025212121)) (lf 3522857)) (node (node (lf 3288653861) (lf 1008911876090232856) (lf 3288653861) (lf 3288653861)) (node (lf 57730333745161) (lf 134704670924888) (lf 57730333745161) (lf 57730333745161)) (node (lf 1621361843598295112) (lf 999906879348654148) (lf 1621361843598295112) (lf 1621361843598295112)) (lf 3408215)))) (node (node (node (node (lf 548883) (lf 3457381) (lf 548883) (lf 548883)) (node (lf 11611234467) (lf 119852807929880) (lf 11611234467) (lf 11611234467)) (node (lf 12175328519692063694858) (lf 1103490769752735756) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 109412288176133265261412394) (lf 7969714098252183502870) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 1400971) (lf 125353654517784) (lf 1400971) (lf 1400971)) (node (lf 11879686289) (lf 9150566939844758159404) (lf 11879686289) (lf 11879686289)) (node (lf 121510599237781) (lf 855765302188163080) (lf 121510599237781) (lf 121510599237781)) (node (lf 2007269) (lf 8191210142822503530532) (lf 2007269) (lf 2007269))) (node (node (lf 1237015) (lf 109956934729735) (lf 1237015) (lf 1237015)) (node (lf 1564735) (lf 8634031095177303195712) (lf 1564735) (lf 1564735)) (node (lf 1810525) (lf 1071957875511640072) (lf 1810525) (lf 1810525)) (lf 3227913)) (node (node (lf 87046201075363972919787536) (lf 1053965465221333003) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 117111478853827) (lf 8634085149367948017748) (lf 117111478853827) (lf 117111478853827)) (node (lf 1876069) (lf 738678309751390240) (lf 1876069) (lf 1876069)) (lf 3359031))) (node (node (node (lf 1597587) (lf 3482023) (lf 1597587) (lf 1597587)) (node (lf 11068532859376786292772) (lf 1117018059967332376) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 14765605004) (lf 134705073782878) (lf 14765605004) (lf 14765605004)) (node (lf 69826438324303) (lf 7969885235038023893014) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1187975) (lf 1008900880973791243) (lf 1187975) (lf 1187975)) (node (lf 1499191) (lf 8412580088802280210486) (lf 1499191) (lf 1499191)) (node (lf 48934106603593) (lf 7231799291609604079624) (lf 48934106603593) (lf 48934106603593)) (node (lf 1693419988264484952) (lf 891813892429758502) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 48930482233353) (lf 1144024265844047944) (lf 48930482233353) (lf 48930482233353)) (node (lf 12819292319) (lf 9150593972437638709312) (lf 12819292319) (lf 12819292319)) (node (lf 53332690001999) (lf 8191264170624869285896) (lf 53332690001999) (lf 53332690001999)) (lf 3277079)) (node (node (lf 11476967587) (lf 1144042957273284714) (lf 11476967587) (lf 11476967587)) (node (lf 47833655337027) (lf 1117015860944044118) (lf 47833655337027) (lf 47833655337027)) (node (lf 1099005867796758692) (lf 855774099086491684) (lf 1099005867796758692) (lf 1099005867796758692)) (lf 3227973))) (node (node (node (lf 13221601413) (lf 3441021) (lf 13221601413) (lf 13221601413)) (node (lf 846773498580074636) (lf 7822284272944942678060) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 16040714443) (lf 1103503965503078436) (lf 16040714443) (lf 16040714443)) (node (lf 140203773485263) (lf 828752502127362080) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 3288473613) (lf 1008906378532012043) (lf 3288473613) (lf 3288473613)) (node (lf 135802505322647) (lf 9371900852629469298742) (lf 135802505322647) (lf 135802505322647)) (node (lf 53332287234073) (lf 6493974564656153624584) (lf 53332287234073) (lf 53332287234073)) (node (lf 1007709) (lf 1044936280431722544) (lf 1007709) (lf 1007709))) (node (node (lf 156136825372684) (lf 1144030862645379156) (lf 156136825372684) (lf 156136825372684)) (node (lf 106115691389089) (lf 1008916274136924232) (lf 106115691389089) (lf 106115691389089)) (node (lf 9371954918371161129118) (lf 101165003014156) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3440925)) (node (node (lf 125905692565667) (lf 954863182198259736) (lf 125905692565667) (lf 125905692565667)) (node (lf 57730333745223) (lf 9371999951612480929882) (lf 57730333745223) (lf 57730333745223)) (node (lf 16577519783) (lf 891809493175287856) (lf 16577519783) (lf 16577519783)) (lf 3211601))) (node (node (node (lf 4899086345) (lf 105557411430411) (lf 4899086345) (lf 4899086345)) (node (lf 11745452199) (lf 954857684774584364) (lf 11745452199) (lf 11745452199)) (node (lf 14698586323) (lf 134705744511056) (lf 14698586323) (lf 14698586323)) (node (lf 811091) (lf 7305793446681575456800) (lf 811091) (lf 811091))) (node (node (lf 10134659219) (lf 105562445103168) (lf 10134659219) (lf 10134659219)) (node (lf 12819341467) (lf 9150611981338590085174) (lf 12819341467) (lf 12819341467)) (node (lf 52232909840411) (lf 8191102041038283653128) (lf 52232909840411) (lf 52232909840411)) (node (lf 140203773386943) (lf 909834882237677636) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 14966595743) (lf 139647305891926) (lf 14966595743) (lf 14966595743)) (node (lf 13624713411) (lf 9371972920119112007752) (lf 13624713411) (lf 13624713411)) (node (lf 123709958095064) (lf 720658413683736598) (lf 123709958095064) (lf 123709958095064)) (lf 3309867)) (node (node (lf 7046832167) (lf 1144019866924613656) (lf 7046832167) (lf 7046832167)) (node (lf 110514274869385) (lf 1103469878763061256) (lf 110514274869385) (lf 110514274869385)) (node (lf 2040041) (lf 972886381096009798) (lf 2040041) (lf 2040041)) (lf 3342681)))) (node (node (node (node (lf 1138821) (lf 3391851) (lf 1138821) (lf 1138821)) (node (lf 15771984035) (lf 136347495612440) (lf 15771984035) (lf 15771984035)) (node (lf 15772278987) (lf 134700913033248) (lf 15772278987) (lf 15772278987)) (node (lf 131407411962027) (lf 7969732112650693017622) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 9887652990688889487364) (lf 136347495104523) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 450611) (lf 9150593961442522431532) (lf 450611) (lf 450611)) (node (lf 9003002017000365523092) (lf 81372987916296) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8121147479) (lf 7969885242734605287460) (lf 8121147479) (lf 8121147479))) (node (node (lf 84022336846697872777953286) (lf 981894679258415176) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 69823350956063) (lf 1008911876090413120) (lf 69823350956063) (lf 69823350956063)) (node (lf 6510321749) (lf 7453367386077380771848) (lf 6510321749) (lf 6510321749)) (lf 3195149)) (node (node (lf 123156108132496) (lf 1117015860944044043) (lf 123156108132496) (lf 123156108132496)) (node (lf 125908377182403) (lf 9150611997831264501844) (lf 125908377182403) (lf 125908377182403)) (node (lf 59930162274341) (lf 855771900063236128) (lf 59930162274341) (lf 59930162274341)) (lf 3309887))) (node (node (node (lf 872488965) (lf 3375481) (lf 872488965) (lf 872488965)) (node (lf 103915728511147) (lf 1144050653250650136) (lf 103915728511147) (lf 103915728511147)) (node (lf 5436465227) (lf 1103500666699710496) (lf 5436465227) (lf 5436465227)) (node (lf 13503584176538449985582) (lf 6272640667264605274138) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 1302667) (lf 1116987273641295883) (lf 1302667) (lf 1302667)) (node (lf 11437512784544503578662) (lf 8043681236124437119030) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 66526963769431) (lf 8191029983444245594120) (lf 66526963769431) (lf 66526963769431)) (node (lf 136905775456473) (lf 999900283486847014) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1261056276323049480) (lf 1008922873824018516) (lf 1261056276323049480) (lf 1261056276323049480)) (node (lf 140200551833775) (lf 9371972915721065496640) (lf 140200551833775) (lf 140200551833775)) (node (lf 69825364451415) (lf 1044909887320621064) (lf 69825364451415) (lf 69825364451415)) (lf 3408153)) (node (node (lf 12013854883) (lf 864785690750451736) (lf 12013854883) (lf 12013854883)) (node (lf 12027664488512300269574) (lf 1144039658134208598) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16577847529) (lf 999889287162609700) (lf 16577847529) (lf 16577847529)) (lf 3227975))) (node (node (node (lf 1105927) (lf 3359103) (lf 1105927) (lf 1105927)) (node (lf 4228259887) (lf 8412580083304722071596) (lf 4228259887) (lf 4228259887)) (node (lf 53331750363153) (lf 1103490771766001706) (lf 53331750363153) (lf 53331750363153)) (node (lf 1949928) (lf 8191093047033168429088) (lf 1949928) (lf 1949928))) (node (node (lf 5435957257) (lf 1116992772206690358) (lf 5435957257) (lf 5435957257)) (node (lf 9076626847213796245654) (lf 1053942375477067830) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123709622493385) (lf 7305631303900850290696) (lf 123709622493385) (lf 123709622493385)) (node (lf 2007229) (lf 999903583229689918) (lf 2007229) (lf 2007229))) (node (node (lf 2214846487) (lf 123154362794070) (lf 2214846487) (lf 2214846487)) (node (lf 106115557105825) (lf 1144024264971305032) (lf 106115557105825) (lf 106115557105825)) (node (lf 53332690018385) (lf 909808497985142796) (lf 53332690018385) (lf 53332690018385)) (lf 3178785)) (node (node (lf 1026915284114751620) (lf 1026920777309929496) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 57729796874309) (lf 9371972933313251541088) (lf 57729796874309) (lf 57729796874309)) (node (lf 1108013066850189478) (lf 108864000393286) (lf 1108013066850189478) (lf 1108013066850189478)) (lf 3342673))) (node (node (node (lf 900799099506311300) (lf 109960491499544) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 16040452263) (lf 8634031084182186917932) (lf 16040452263) (lf 16040452263)) (node (lf 14698569875) (lf 5682227753418909384712) (lf 14698569875) (lf 14698569875)) (node (lf 2023669) (lf 8560289137286418513952) (lf 2023669) (lf 2023669))) (node (node (lf 10403111059) (lf 1026926277217255488) (lf 10403111059) (lf 10403111059)) (node (lf 12819259563) (lf 7822320312737077985344) (lf 12819259563) (lf 12819259563)) (node (lf 104576584816600607743361050) (lf 8191120055436793167880) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 140203706269886) (lf 1044942872669454404) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 12819095703) (lf 1026940571136852058) (lf 12819095703) (lf 12819095703)) (node (lf 14161600707) (lf 981901273039814740) (lf 14161600707) (lf 14161600707)) (node (lf 1859683) (lf 882788000269369366) (lf 1859683) (lf 1859683)) (lf 3440941)) (node (node (lf 7046733833) (lf 1008916274136809496) (lf 7046733833) (lf 7046733833)) (node (lf 128107668906181) (lf 1103478674856214536) (lf 128107668906181) (lf 128107668906181)) (node (lf 15638241481) (lf 999910177883537482) (lf 15638241481) (lf 15638241481)) (lf 3490139))))) (node (node (node (node (node (lf 286725) (lf 3408225) (lf 286725) (lf 286725)) (node (lf 1400875) (lf 116554004594712) (lf 1400875) (lf 1400875)) (node (lf 972888033719779464) (lf 1103500665089097736) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 61030211084363) (lf 999917874464931928) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 1138699) (lf 9328836632) (lf 1138699) (lf 1138699)) (node (lf 35737416605713) (lf 1026915279752052780) (lf 35737416605713) (lf 35737416605713)) (node (lf 1531272257522516036) (lf 693635715602530312) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 2023635) (lf 855785095276511268) (lf 2023635) (lf 2023635))) (node (node (lf 7748434236364146507923) (lf 1116998268757737483) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 104466222563482) (lf 8633977051981774651456) (lf 104466222563482) (lf 104466222563482)) (node (lf 122610245066907) (lf 882806691161735176) (lf 122610245066907) (lf 122610245066907)) (node (lf 3318163) (lf 8560262136579375169606) (lf 3318163) (lf 3318163))) (node (node (lf 6509830175) (lf 1144034161180262490) (lf 6509830175) (lf 6509830175)) (node (lf 55530236715075) (lf 1144030862041071700) (lf 55530236715075) (lf 55530236715075)) (node (lf 15369789635) (lf 1044917586855002134) (lf 15369789635) (lf 15369789635)) (lf 3326257))) (node (node (node (lf 1204359) (lf 3178861) (lf 1204359) (lf 1204359)) (node (lf 24741897609229) (lf 1117012562409111576) (lf 24741897609229) (lf 24741897609229)) (node (lf 8634058124478159274122) (lf 134701584121898) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 130857655943338) (lf 8191102048734865047574) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 647185) (lf 900814488306286603) (lf 647185) (lf 647185)) (node (lf 12282388627) (lf 9150638997438796218412) (lf 12282388627) (lf 12282388627)) (node (lf 47834326425623) (lf 5682272789415183171592) (lf 47834326425623) (lf 47834326425623)) (node (lf 17114800375) (lf 8191327236412815376420) (lf 17114800375) (lf 17114800375))) (node (node (lf 86871553228934) (lf 1026930672914726923) (lf 86871553228934) (lf 86871553228934)) (node (lf 12953575599) (lf 8265123235300205346880) (lf 12953575599) (lf 12953575599)) (node (lf 1810651) (lf 7453376393276635529224) (lf 1810651) (lf 1810651)) (lf 3244303)) (node (node (lf 1335331) (lf 1117018060974129252) (lf 1335331) (lf 1335331)) (node (lf 125907571875973) (lf 1008926169741606998) (lf 125907571875973) (lf 125907571875973)) (node (lf 13134568226422339960868) (lf 972865490375082016) (lf 13134568226422339960868) (lf 13134568226422339960868)) (lf 3440961))) (node (node (node (lf 4630814725) (lf 3506553) (lf 4630814725) (lf 4630814725)) (node (lf 97318390243469) (lf 8043600165833586163756) (lf 97318390243469) (lf 97318390243469)) (node (lf 6375989323) (lf 134702523777060) (lf 6375989323) (lf 6375989323)) (node (lf 2089199) (lf 7453277323980437848090) (lf 2089199) (lf 2089199))) (node (node (lf 1695879) (lf 954863185621057590) (lf 1695879) (lf 1695879)) (node (lf 101717107859607) (lf 9371846809433940754486) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332287332425) (lf 7305604282303086018568) (lf 53332287332425) (lf 53332287332425)) (node (lf 1121531563521933496) (lf 828759099868315690) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 14698111123) (lf 1053958870097805396) (lf 14698111123) (lf 14698111123)) (node (lf 175926223028272) (lf 8043735289215570313288) (lf 175926223028272) (lf 175926223028272)) (node (lf 123710025195679) (lf 675621317361451020) (lf 123710025195679) (lf 123710025195679)) (lf 3195163)) (node (node (lf 1351717) (lf 1008900880973791256) (lf 1351717) (lf 1351717)) (node (lf 44535120453701) (lf 8634085152666482901082) (lf 44535120453701) (lf 44535120453701)) (node (lf 15637995687) (lf 891803995617148966) (lf 15637995687) (lf 15637995687)) (lf 3162443))) (node (node (node (lf 1122439) (lf 3539327) (lf 1122439) (lf 1122439)) (node (lf 4228243495) (lf 900814489246040108) (lf 4228243495) (lf 4228243495)) (node (lf 1513262256791027728) (lf 122058139721822) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 1007735) (lf 747685504442744864) (lf 1007735) (lf 1007735))) (node (node (lf 10805715085) (lf 900825483422728203) (lf 10805715085) (lf 10805715085)) (node (lf 136352328261814) (lf 8634058111277509328950) (lf 136352328261814) (lf 136352328261814)) (node (lf 123159866671304) (lf 7453223270889304653832) (lf 123159866671304) (lf 123159866671304)) (node (lf 14093884496544902529118) (lf 999907981276201030) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 6375596059) (lf 125353654517846) (lf 6375596059) (lf 6375596059)) (node (lf 1597507) (lf 9371927884122838220872) (lf 1597507) (lf 1597507)) (node (lf 12986944728738600517664) (lf 1071938084570775564) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3375401)) (node (node (lf 10846928735012479320070) (lf 954868679756480536) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 57730333810761) (lf 9371999957110039068772) (lf 57730333810761) (lf 57730333810761)) (node (lf 8121032805) (lf 891820488291565636) (lf 8121032805) (lf 8121032805)) (lf 3490133)))) (node (node (node (node (lf 286731) (lf 3375461) (lf 286731) (lf 286731)) (node (lf 90068884478223274941366282) (lf 1053958868151468056) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1663051) (lf 81373256704012) (lf 1663051) (lf 1663051)) (node (lf 58830516477995) (lf 6125039690877872898070) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 614411) (lf 123151744958475) (lf 614411) (lf 614411)) (node (lf 12953460911) (lf 8265123224305089069100) (lf 12953460911) (lf 12953460911)) (node (lf 119311307530437) (lf 765693309640589320) (lf 119311307530437) (lf 119311307530437)) (node (lf 1728691) (lf 999900283352629284) (lf 1728691) (lf 1728691))) (node (node (lf 116558232961156) (lf 954873077803057159) (lf 116558232961156) (lf 116558232961156)) (node (lf 1581245) (lf 8043735284817523802176) (lf 1581245) (lf 1581245)) (node (lf 999920078253801626) (lf 972878683709308936) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3383707) (lf 1044957166320730192) (lf 3383707) (lf 3383707))) (node (node (lf 6510092321) (lf 1026943867054456843) (lf 6510092321) (lf 6510092321)) (node (lf 11953940559313576148996) (lf 9150566961834990714964) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1859747) (lf 855768601528352794) (lf 1859747) (lf 1859747)) (lf 3473717))) (node (node (node (lf 1335435) (lf 3285391) (lf 1335435) (lf 1335435)) (node (lf 59926672416781) (lf 1117015860944044056) (lf 59926672416781) (lf 59926672416781)) (node (lf 14832672909) (lf 9933119568) (lf 14832672909) (lf 14832672909)) (node (lf 7315693613) (lf 999900282413105174) (lf 7315693613) (lf 7315693613))) (node (node (lf 647215) (lf 94563771711499) (lf 647215) (lf 647215)) (node (lf 2523186) (lf 7822284278442500816950) (lf 2523186) (lf 2523186)) (node (lf 103367511432038939215151126) (lf 6272568599774962565128) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 17114783927) (lf 828759099599880230) (lf 17114783927) (lf 17114783927))) (node (node (lf 18143619768329) (lf 1117002667811340360) (lf 18143619768329) (lf 18143619768329)) (node (lf 140200686117039) (lf 9371927879724791709760) (lf 140200686117039) (lf 140200686117039)) (node (lf 1826911) (lf 8560181037701221892104) (lf 1826911) (lf 1826911)) (lf 3162391)) (node (node (lf 3422871587) (lf 1117021359509012586) (lf 3422871587) (lf 3422871587)) (node (lf 125908377182341) (lf 1144034160575987798) (lf 125908377182341) (lf 125908377182341)) (node (lf 1099005867797004452) (lf 747687708029403172) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 3547567))) (node (node (node (lf 13221568645) (lf 3375485) (lf 13221568645) (lf 13221568645)) (node (lf 792728653582860428) (lf 9150404810258172526636) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 7449862223) (lf 1103490771363348516) (lf 7449862223) (lf 7449862223)) (node (lf 17114718383) (lf 1044919782925271066) (lf 17114718383) (lf 17114718383))) (node (node (lf 7600842271574581133446) (lf 100061329932299) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 100617327796375) (lf 8412670160794827784246) (lf 100617327796375) (lf 100617327796375)) (node (lf 48933972287513) (lf 8559982879317617229832) (lf 48933972287513) (lf 48933972287513)) (node (lf 1007723) (lf 101166881570864) (lf 1007723) (lf 1007723))) (node (node (lf 156132798840844) (lf 1117009264881107028) (lf 156132798840844) (lf 156132798840844)) (node (lf 106115691421873) (lf 9150539933640156676168) (lf 106115691421873) (lf 106115691421873)) (node (lf 1144037465621479630) (lf 747678911399510028) (lf 1144037465621479630) (lf 1144037465621479630)) (lf 3326235)) (node (node (lf 827429) (lf 1144008871808172056) (lf 827429) (lf 827429)) (node (lf 48933703852103) (lf 9150612001129799385178) (lf 48933703852103) (lf 48933703852103)) (node (lf 16577847495) (lf 909820593149919274) (lf 16577847495) (lf 16577847495)) (lf 3293515))) (node (node (node (lf 1122313) (lf 94560952975371) (lf 1122313) (lf 1122313)) (node (lf 11879702695) (lf 8633977040986658373676) (lf 11879702695) (lf 11879702695)) (node (lf 6107619411) (lf 1103509465343000646) (lf 6107619411) (lf 6107619411)) (node (lf 1007715) (lf 8560081971703559094304) (lf 1007715) (lf 1007715))) (node (node (lf 11879587985) (lf 954868683447631936) (lf 11879587985) (lf 11879587985)) (node (lf 16644571321) (lf 8634085132875273601078) (lf 16644571321) (lf 16644571321)) (node (lf 1117015867454554312) (lf 828753600028393480) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 140204310388959) (lf 891820483728162884) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 10805829787) (lf 136348770959446) (lf 10805829787) (lf 10805829787)) (node (lf 5570617411) (lf 9371954905720602493000) (lf 5570617411) (lf 5570617411)) (node (lf 123710025212065) (lf 828753600296828940) (lf 123710025212065) (lf 123710025212065)) (lf 3162411)) (node (node (lf 2617548809) (lf 1026926274868150296) (lf 2617548809) (lf 2617548809)) (node (lf 99135754527527676485861384) (lf 1103458883646619656) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1908965) (lf 1044942875622441028) (lf 1908965) (lf 1908965)) (lf 3424599)))) (node (node (node (node (lf 548899) (lf 3539301) (lf 548899) (lf 548899)) (node (lf 129204227498147) (lf 123151745466392) (lf 129204227498147) (lf 129204227498147)) (node (lf 99740291233317385788735498) (lf 134699570298892) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 109412288167125515646877738) (lf 8560009908611962896406) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 1663115) (lf 128649974185995) (lf 1663115) (lf 1663115)) (node (lf 12953460881) (lf 9371927868729675431980) (lf 12953460881) (lf 12953460881)) (node (lf 119311307415701) (lf 882786899952435208) (lf 119311307415701) (lf 119311307415701)) (node (lf 2007253) (lf 882795692287361060) (lf 2007253) (lf 2007253))) (node (node (lf 47830836387863) (lf 109960223178824) (lf 47830836387863) (lf 47830836387863)) (node (lf 35738356211759) (lf 9150539929242110165056) (lf 35738356211759) (lf 35738356211759)) (node (lf 6510321755) (lf 7453340364479616499720) (lf 6510321755) (lf 6510321755)) (lf 3260681)) (node (node (lf 123708011454623) (lf 1053965467436007520) (lf 123708011454623) (lf 123708011454623)) (node (lf 125907571876035) (lf 9150593983432754987092) (lf 125907571876035) (lf 125907571876035)) (node (lf 59930430971973) (lf 747685509006147616) (lf 59930430971973) (lf 59930430971973)) (lf 3408183))) (node (node (node (lf 1597603) (lf 3359091) (lf 1597603) (lf 1597603)) (node (lf 11068532857727317475340) (lf 1144039658134208536) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 120959836651660) (lf 122055723802718) (lf 120959836651660) (lf 120959836651660)) (node (lf 1648378493627121710) (lf 8560181045397803286550) (lf 1648378493627121710) (lf 1648378493627121710))) (node (node (lf 1302673) (lf 1026915282100977708) (lf 1302673) (lf 1302673)) (node (lf 30239992635415) (lf 8633941017687197483062) (lf 30239992635415) (lf 30239992635415)) (node (lf 66526426882133) (lf 7305586267904576503816) (lf 66526426882133) (lf 66526426882133)) (node (lf 206716307161192) (lf 909828290939273254) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 1261056276323049494) (lf 116557292945492) (lf 1261056276323049494) (lf 1261056276323049494)) (node (lf 17114325175) (lf 9371954901322555981888) (lf 17114325175) (lf 17114325175)) (node (lf 69825498701911) (lf 8560199052099731406856) (lf 69825498701911) (lf 69825498701911)) (lf 3293463)) (node (node (lf 12013838499) (lf 1144042956669141003) (lf 12013838499) (lf 12013838499)) (node (lf 98530627489893313900199942) (lf 1144037459110920278) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16040927459) (lf 882795696850763812) (lf 16040927459) (lf 16040927459)) (lf 3342661))) (node (node (node (lf 11074183301) (lf 3473789) (lf 11074183301) (lf 11074183301)) (node (lf 1433647) (lf 864785692227010604) (lf 1433647) (lf 1433647)) (node (lf 14966972615) (lf 1103478676869480486) (lf 14966972615) (lf 14966972615)) (node (lf 140203773485231) (lf 7010501426313609642016) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 5435957261) (lf 1026920777309929483) (lf 5435957261) (lf 5435957261)) (node (lf 7010591510958326464662) (lf 981884780365398070) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 66526963769369) (lf 828750301493461000) (lf 66526963769369) (lf 66526963769369)) (node (lf 893021) (lf 1071957878195994672) (lf 893021) (lf 893021))) (node (node (lf 156136825421836) (lf 119855827861590) (lf 156136825421836) (lf 156136825421836)) (node (lf 106115691323553) (lf 1026930672914841672) (lf 106115691323553) (lf 106115691323553)) (node (lf 1144037465621381278) (lf 855765302456598540) (lf 1144037465621381278) (lf 1144037465621381278)) (lf 3473693)) (node (node (lf 125905692565637) (lf 100061329932312) (lf 125905692565637) (lf 125905692565637)) (node (lf 48933166964745) (lf 9372063002007264231514) (lf 48933166964745) (lf 48933166964745)) (node (lf 1108016365787955398) (lf 96766956011568) (lf 1108016365787955398) (lf 1108016365787955398)) (lf 3244369))) (node (node (node (lf 4899151881) (lf 109955994812423) (lf 4899151881) (lf 4899151881)) (node (lf 12819226795) (lf 8043735273822407524396) (lf 12819226795) (lf 12819226795)) (node (lf 14295916739) (lf 1103503968992739416) (lf 14295916739) (lf 14295916739)) (node (lf 811059) (lf 8560172043696106668064) (lf 811059) (lf 811059))) (node (node (lf 10403094675) (lf 981890277923356683) (lf 10403094675) (lf 10403094675)) (node (lf 12685041835) (lf 9371972910223507357750) (lf 12685041835) (lf 12685041835)) (node (lf 104576584825608357357961290) (lf 828755799051681800) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 140204243271902) (lf 8560199085085080240196) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 10671579287) (lf 1008926169741606923) (lf 10671579287) (lf 10671579287)) (node (lf 14161584323) (lf 9150639012831959007304) (lf 14161584323) (lf 14161584323)) (node (lf 123709958095008) (lf 738672812193251350) (lf 123709958095008) (lf 123709958095008)) (lf 3326251)) (node (node (lf 7046750217) (lf 954873077803057176) (lf 7046750217) (lf 7046750217)) (node (lf 128107668906183) (lf 1103472077786349576) (lf 128107668906183) (lf 128107668906183)) (node (lf 1908937) (lf 999907978860281926) (lf 1908937) (lf 1908937)) (lf 3359067)))) (node (node (node (node (lf 1204357) (lf 3441003) (lf 1204357) (lf 1204357)) (node (lf 8633859947400709554314) (lf 139646433148952) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14698504387) (lf 87970863341600) (lf 14698504387) (lf 14698504387)) (node (lf 131407411765419) (lf 8191093041535610290198) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 9731940485) (lf 139647037456408) (lf 9731940485) (lf 9731940485)) (node (lf 417827) (lf 9371954890327439704108) (lf 417827) (lf 417827)) (node (lf 9003002018649834291348) (lf 972858892500008968) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 8121147447) (lf 8191246171619522560036) (lf 8121147447) (lf 8121147447))) (node (node (lf 84023517438318590189256710) (lf 1008916276754251848) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 69823216672815) (lf 1026926274868330560) (lf 69823216672815) (lf 69823216672815)) (node (lf 794717) (lf 882780299124572168) (lf 794717) (lf 794717)) (lf 3244301)) (node (node (lf 123158188531870) (lf 1117015862219309152) (lf 123158188531870) (lf 123158188531870)) (node (lf 14295834821) (lf 9371972926716181774420) (lf 14295834821) (lf 14295834821)) (node (lf 13134568226422340206660) (lf 882793497827508256) (lf 13134568226422340206660) (lf 13134568226422340206660)) (lf 3326271))) (node (node (node (lf 2483101701) (lf 3408249) (lf 2483101701) (lf 2483101701)) (node (lf 97318390292621) (lf 7084369473998944649260) (lf 97318390292621) (lf 97318390292621)) (node (lf 5436465223) (lf 972865488697360416) (lf 5436465223) (lf 5436465223)) (node (lf 1958123) (lf 828753601236353050) (lf 1958123) (lf 1958123))) (node (node (lf 1433739) (lf 1116987274916986924) (lf 1433739) (lf 1433739)) (node (lf 11437512784544503578646) (lf 8265042165009354391606) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 53332287348761) (lf 8559964864919107715080) (lf 53332287348761) (lf 53332287348761)) (node (lf 136905775456441) (lf 1044936279760633894) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1269787) (lf 1008922874092453972) (lf 1269787) (lf 1269787)) (node (lf 140200551833759) (lf 9150639008433912496192) (lf 140200551833759) (lf 140200551833759)) (node (lf 69825364418639) (lf 8191327221019652587528) (lf 69825364418639) (lf 69825364418639)) (lf 3424537)) (node (node (lf 15235080355) (lf 900814488306286616) (lf 15235080355) (lf 15235080355)) (node (lf 13490512067) (lf 1117021358502264918) (lf 13490512067) (lf 13490512067)) (node (lf 16040927431) (lf 1044925283436396580) (lf 16040927431) (lf 16040927431)) (lf 3260743))) (node (node (node (lf 73735) (lf 3383707) (lf 73735) (lf 73735)) (node (lf 7449485359) (lf 8633941012189639344172) (lf 7449485359) (lf 7449485359)) (node (lf 12396644407632502259728) (lf 134701583564842) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 15973810352) (lf 8560027928508030550048) (lf 15973810352) (lf 15973810352))) (node (node (lf 3288604689) (lf 1116992772475125814) (lf 3288604689) (lf 3288604689)) (node (lf 9076653869361651826838) (lf 1116992771199778870) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 136904298930389) (lf 8191075019440519381000) (lf 136904298930389) (lf 136904298930389)) (node (lf 1810621) (lf 891820490707484740) (lf 1810621) (lf 1810621))) (node (node (lf 4228128799) (lf 123151745466379) (lf 4228128799) (lf 4228128799)) (node (lf 106115288670369) (lf 8265123239698251857992) (lf 106115288670369) (lf 106115288670369)) (node (lf 53332690018337) (lf 81373256351756) (lf 53332690018337) (lf 53332690018337)) (lf 3277089)) (node (node (lf 125355399856260) (lf 1053942375476805656) (lf 125355399856260) (lf 125355399856260)) (node (lf 44535120437257) (lf 9150639026026098540640) (lf 44535120437257) (lf 44535120437257)) (node (lf 1108016365787725990) (lf 12349243472) (lf 1108016365787725990) (lf 1108016365787725990)) (lf 3375445))) (node (node (node (lf 900799099506311300) (lf 116557292929048) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 16040583343) (lf 9150539918246993887276) (lf 16040583343) (lf 16040583343)) (node (lf 981901281160872082) (lf 7305541231908302716936) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 2007267) (lf 6494001601647080685604) (lf 2007267) (lf 2007267))) (node (node (lf 12013723795) (lf 1026926274868150283) (lf 12013723795) (lf 12013723795)) (node (lf 12819259547) (lf 900825484362317888) (lf 12819259547) (lf 12819259547)) (node (lf 104576584825607806998102042) (lf 828759097586614280) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3162371) (lf 8560289157077627813956) (lf 3162371) (lf 3162371))) (node (node (lf 14966579351) (lf 1053962166686400523) (lf 14966579351) (lf 14966579351)) (node (lf 15235342531) (lf 1008922871206690900) (lf 15235342531) (lf 15235342531)) (node (lf 7181475939) (lf 891795199524126742) (lf 7181475939) (lf 7181475939)) (lf 3457325)) (node (node (lf 7046832137) (lf 1026930672914726936) (lf 7046832137) (lf 7046832137)) (node (lf 119310502109321) (lf 134702523547656) (lf 119310502109321) (lf 119310502109321)) (node (lf 136904835899593) (lf 118757188632656) (lf 136904835899593) (lf 136904835899593)) (lf 3539291))))))
set_option maxRecDepth 524288 in
private def p38383 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x33a855c0ef033942a61238434a14f0d7c0cd501b8162406c08f4427812e109a852c06b04de033a851c3df08bd42860b2808b01e60ae4819509f87a6118284ec2710cc1425e84b8426a13700f404e472b81621cac84cc803106218ea843c43d00be0db4843472380be421a380c0b10e021c8a84bc02b019d1cb639680b0a12b1b941915093892e13ba848c05f025e047a847c2b503d542362b085528f731c043dc508b8e4602c2844c5ef03b5421e1e983b8a10b156c232508385260d92840c05f00820f9403c507f8ac21192801c0b12006065283ed01d0e911dd64018774a0f703d483c412980d204a283cc06902fe049a83bc06901ea41da3dac83b0f6941de0b881268f871e843e1502ba05602c283ac1b503b11c9639280b0a0e70d7c1774553816211942a98722a0e309cc32e506fa0a60d32836c0e9053141ae1498250a02f06cc80b506980d205f409250678e2a1c7a832c51708de14c427c50638a622f727fdc06b1ff50836046820ca0c3411c101876b1089417e324865ca0bb0a141a6505b80ce012c7f850598526076282bc6c305dd41563ee87a10e41403602b8108848f024407482472019414e42087a6a0a309bc0f5504f8d6e413636c883f10a621423b5c8350ed5412e23684d10a323f9a385c70b0fcd3fee1378ffaa0933e6c2b350478d361ada822c27f0cc11fe642987f8a087178c820c6330cbd21064218840a07f1cac05847e190a61f82375c6a10a6e1baa81ec0e72031217642f885d1fbd40a60729028a00302dc05e9000a07717dc332500780d205f48035039850219823b7c84b0edd3e260268f88a06f06b40f3476190761d8281ac17d058a04aa38ac83b0e2904ae034812aa0670184058901b02453f6e7ed86b6a063012c03e471d909a1c72817c70f0dd540b63878fde8ee321343b8502b8e46212c38d50298122012405250278e4e02c2812c0b107721c9c811c83b0f791d963b288030f8140861b684a90779407e80d80b08f0b1e14058501d90761cca80dc73310761c9a3c2c7291ee60472383c0db01621cac14487070f09406604890008e5f212c397501784f6405603582c303d51d2e417874aa027058c08e4747909a1d1a808c84b0f71400e801875ca01f02dc14c407b81ca01ea806c05301491d8e07a81248e6b1cd44178762a0171cbc42587109ecb025c7b250098e0e1d9240ec8531039401e162812483c71d9405887070e55076e0ed802103c540161ff8080a007212c391500180a202927ffc5e30cbd3ff6035827b1ff706cc0f5408180ce02027fcc497021d3fde2f7865c9feb008c01b81d89fe71ba4387c85d0e1e213e42786d89fe303ac03d4fef88ae1562795c69b1e553fb634d86b71fd7178c32e4fe98c8e1be23ccc697073e14b424c470d8e1a1e620dfc1bd037e1a427d5c69309c23eaa7f3c4851fcb1f9c35c870b8e16211a7f1c6970dc13f8628f818b0acd3f7e34d8fc69fbb0abc7edc83f0f17214c3c5470990821c243d383469fb30a041a347018e021f4c2304fcd8a3e159a2b4c6d90ad23f344284fb18d263ec27ebcf6900713f5635186ea9fa706441a4479590be1e527e8c6010cb93f3e3f08fcd90a6201a7e5c18f06913f260c785669f8f1b34375478d8f1a0d2438487a69f8b217442f87889f870abc7b5c6d91ed61e327e0c5270dc13efe08c82be907320e433d4fbd8eaa1f8e42187e28fef1fdc42f87509f771a9c37c4fb98f2204f43a0c70b0e813ede3ef8fb590be1fda7d9c7f710be20f27d8c5f50d893ebe07782989f5b1a4c7d5c6010d891fae42f87ea9f530c1c18482a9043d3e9e3aa8fa590861e327d1c297051e033a7d0c1c304f2087a7cfc6a5097e046425747b184ea087a37fc52d075210c2239c46d08e60e3400c87b110961bfa7cec527084610c27cdc841108620222d6c6950b593e66351831905793e5e25a8f9588d6120a7c9c1b7036a0c2a7c8c307061602540da8277043d3e3e22b8f549f1b0cac1834f8b80ce03b403d4f8980ce100c0404f8781f204227c2c09708a20dec2134f8381ea04227c0cf811a720f446954f819eea34f41ea8d289eff042401981de9efb0c441854f7b816e02ec2a84f7986261b827bbc0bb019606727bac3e7079e34ba1e1c06d078501f603380eb00f93dce41787349ee316e42e186909edf02541854f6d8db2204c7b5c84310a93da60db81b90d213d9e036845107853d9622984269ec71aa43624f618d8613ba7afc65d0cca09cc7aec45b019d3d6e07d847e9eb314ac21a4f579c0e36142528df69eab05d42a84f53887a118a7a8c5330ad13d3e0758f4d80ce01ea7a5c0eb00ce0ffc03e410b81ea042a7a4c52b0871069605a80c30341067e0d280b7033d1b2e27186ca9e8f1a4c36546c98d261a9c3644f45819206827a1c06701da01fa7a0c067080201fa79fc45f0f72154e42587d28a9f154c065854e9e7b1b641a3885110a61e9279dc4f71e731b643fb885f109d3cde35b85a11e6b20fc408c85310213cce11a86d90efe20d442b4f318d023cbe29586e09e5b145c27c4f2b8d6e1ba4794c83d1e4f217c42e4f258d3a131435c4f23820a0522790c68b0d0e17742eb827d03d53c7e34f86b89e3b11dc23c80389e371ae478cc66d05593c5e28b86d10a6211bc27b4f159e2a12f42608b029e2b2bfc2698b1c9e272c8c59a84bb1611) (ReplayFast.packedGroup 6 0xc541a4519b843218928ccc6d90cce1ae28cbc5850b5d465682686b4a32708641825191852619828c7c6410df146360da821ea317023c0469174a313073411b5187a09a1ae28c2d1770ea9460e41f87532303147c045808922ff063c0a9517da0ca45ee8bb87faa2f320fc3f08484a2ef210435c51758afe185a8b9c46d09f945c604880e7019d45be00f81d8a2db1b7c218516b8a4e1442724c37307e20f0a719c42706ea3d22706c05703bd382e70581631c65382e7068e0b02d63922706c16902ca05b47064e3382ce0594719516982de45728b3c25d068a0c828b2c69503bd458e2c58622a2c309741a2903f0f3a0c828afc041079a0ee4860d0c100f145762838f22a2b703b47a0c04f1e813da63488f690072161c0f0515982d20ae408e515781ae011404e50f38b2643ca8aac4f10aa1454e07c80fb22a317242e78690a29f1b8c2ac514d80a2044c2968697228d452e077819a86ff0dfc1be8690a29314ac218514786ba1b828a2c64d0ded450e13880ef06ae0a627c1c0511f0545061fc807ea27f1104406513d9ed60ac289dc0e9203144e6034817d019d44de1ac86e0a26b0fa403c91338e321f742325007a00e007c7a651318b0a16b2897c6410c4d44b628b8826a25709cc14c50d580d24352894c0c903353f560778fd4a24f110c4064fd586ae3f52892c2490dc1448e1a082a30615448619480ce9ebb06047ae511f8b1618a288ec369076d446e32180cea23340bc1d84f5d84fe3d7288bc5850c51445622b83c2a2271f742335111855a1e2c3d28346a21f0fcc1e1510d84961b82885c3730785442634986e0a20f12a40915105900618e2881c02903b1440637a8558a1ff14b437050fd9ed2078287dc0db07d24082865c67b0f1143160268f4ca1470da41dc50a18f5a1b6284fc05301ce092c052509b8dea09fc1a050919eda1692847c5ab0761422e1b983b0a0ff1b6481bc7ad069140be1bc83770d2140b60b3880ca043110c2304fd582e6066a15ec2ad057a1e543c44f8180963d327bfc0f5024d3dd6097901285bf0f1427642d785ae1a2416f47658eca0ee2393c06b0e4d3dbe044908e88e71b34817447188e211ca7b1c0e3213d1ef622287bc9e5b03748514f2b888241fa78ac26721413c4e032903690bf111c810485b8d9a40b242cc6cd1e55215e3498f6290ab178c7c0485381263dba426c0571efd212e78a8f129087019c865472980ce1ca241dc06d218920e60ae90908e4710fc39148378112426a41ac6cd1fa920ce1f48f748d971a4c365407980be01e230cc6cf0c31185636786148c2f1b3c30b46138d9e184a308c6cf0c2113fe36884fe89f71b4427d44f78da213da04ec0890139083e046820e8283022c0a043b980ca0ee2209c08f08250ede03283b6877b01941de43bb80ca0eea0f3c06303cd048e0308122823f018408f412180c2048208ec061023910460478410882b023c20a4211811a084220bc08f082d1b9e36686e689fb1b4427e44f98da213e2418c6d11e591ba636686e88ddb1b34376482b908620e23f7c8430fdd1cfe421873e9027210c409482190a620da3bdc8530ef51d4e4298752803320ec00c480d9096422a3e3c84b10551ebe42587c68f5b1ebc3d647938f5e1e4a3c1c7af0f051db63d7876c8eb71ebc3ad47438f5e1d0a405c80d10151ff640687fc8fcf20343f34759901a1d6240dc83510411f1641a87c4902b20d440a467b90be19ea3d0c85f10351c163d08704905f1e8441947f58f421fd23eec7a10fb91ede3d087b69007200c418481990062062400c82f10011fce41787f28ebf20bc3af4703909a1c0a3d9c84d0f651b6642d86d890a3216436c483790a21b62414c8570db1209e42a86d88cf720dc33d4631904e18c2382c8290c61006638280188e071c0c00c50f982ca098c190501381e60184809505180d64142832c6d120c91bae36686eaa1ef1aa47d54fa1812a3e823d8c0950f6143d602b8f868b5f1a542d741eb80d607aa10fc095043d1b1634986c489371a5c24d412d80d204b2041c0670105029604880a4824f01a409345b58d2a16d22d8c6950b6116ce34a85b2893f1a5c24f44998d2e126224ec697093901fe033807e8d8f1a4c3634f2381263c8a0a4c09302913ec63548fb09ecf0dec7b34f43809a3d0a7a5c04f1e951d8e0348762a1e7164401c477f906a1dfa878c3130499049603481710249368e6d1814b1ab93fc603481711fe143be3e98462a1db014408450eb82ea15c40ce50e982ea15623cdd01d0f35439e24a8112a1cb15c40ba85569eef3ddc2ab50e38ae2067a870c6410df91e76401879ca1bf1b7c1b050dd8a6e2a0a3e8c7a10fa11d164258744a1b7158c22f50d9839e3cda86bc1750ae9417e2fb905ea1ab05c406750d38366077a868c0b701761562812c3d12049433e033804d00fd4336073819aa1970124394c5f700fd02c639480b080f70124033807aa19301347a750c7809a3e2a862c3fb00fd423e815809c9fe3049400f8ff0810b013c04247338ac2118a393c05f0162017c393883b0e66423c08e50c3811a40ca860d0110e211ef602f808f0f7942fe3d787ad069942f63a387ba8f7b02c4393883b0f7a421a85dc091012e10d285ccbd5178e42de29b8baaa16b1f4c23250b38f761f2642687c8a163025413680cea15f03bc85350ad852a)) (q (ReplayFast.packedGroup 6 0x3442775c12f26353b9e0338ca09c7701a471d4dcb8186031c2ab80270036043c0338dcb194138ee0fb8e3a9c13030c05a819c9b97372c013801b021e07dc7044dcb80d6009c00d810f1b950d8e1b192a70186031c2ab86c31dd533ce0368ee686c74a9c258888d113e33cc99c887126760d8c18a933510690d8e06180b5061e06741b1533b90e24a9c44f80c7018a030c43983410632155c76e53398d561b1a679c01b00521b04679533786221454370533590ca202c28f8564a6670c6441a834726631eb4433532f91a60644460532d8f160aba995c91f10f206444725329825e3602992c95d032223c2953d2a70d864c92993c119122d4c96353801b005233ce6799323a622077a990c189031e223298fccd303ea335298ec1f703fe398298dc06b00ce39a466f81f71cf94c6611d8298a0b30c3c1b248b78396073c45b4ec580d6019c6d58d9703ee3222752c06b00d20cdc15182e09d07006c014905905c933ce03580671d4a33cc74181f719d133ce035806703e207f46794ea580d6019c69e8ec503de3a92953c6a7254d4c5e0f981ef1d094c560e381cf0b6a2492989c06d00d6191c2ef531180da01ac987c5830bb94c3600d930b8052077a984c7eb10094c1e2018082a60b3d3401081eaa6071c5c3df83d3076e002403c53018c3e18842eb516782be459a97fc68b0d1e071297ec21f25f70a8c97cc311060d4bde0bb81268eef0da41e483b6809301243bb5005809e4012737ce6f03e639aa97ac0cb0176068a979c6af0df106fe0df81eaa5e3104c31b88030f9d4bbe27a8140a12b05b41359094a5db039c05252eb87061a42974c26103cd4b9e0b481228eef039403f420f841e1ddc4178636a4fb49f431b52e5a3461aea971c7e30f4d4b860cc8576a5bf20a440d8610a5bb38cc7ac52db824e0b8296cc30f060d4836187920ca5af103c30852d589f24b4e3fb8152a5a30c3c37052cf8c8e4b3635686f6a597012c04051f389c21e623f2c3890fca121c33a86790b4a4a0c15747e58fca1fa440a879323e54b2633b82b0a58f0e24962c57f0b3d4b0e335866d24e14b06357832d0df54afe0b9922aa57b1a6c35a52058a3a481295dc423086d4ae62c191e0a3ef47dc30852b78a2e14cc27b52b5901e1e843084397872e0e9c01c52b38c5e07341428238a5630c641a4511f812e025488f52af9d5a3adc3068ec0a55b00f47b752ab89a6147c8c352a98d524a9e2fa86c6a54b148493952a3812e024429684349fd30c544bac6ad1fd125864ad89610a6625d2950c6a90d8d4a7e08c8e2ea53b0ec4219529b805e07aa94cc6010d8d4a5e9168566a52b47b490550bb8a5642ea949c1d105614a466cd928f9b1a052c6aa528d855e1e4c42486b8a517024400e8095005e4a260ef8252a50f024404a8250a50b137424c5283902a1e3a835c31320d54a0614e82aea4ff148c370527d900640fa93dcd95029635328e5d1cb0db149e634a86e09b3315fc2d04d8b812a362c93c814b1b3149e604880951aa149de2368484a4eb17c40ef526b812e024c292926a9f7f1a947df527388d612e42425271890a49be157926d8f261fa2935c4750a2149a600e802f03b1499e05e802d025949962db86909b1702540498d8aa4c7206c309519fa33e184a835c091012a41aa92bc097012a44ba6c7d2571b1d1c3634f870ca4af495c6ce470d857e1ae43868848a0cf00f403c9067106d49864158862a4bf132423691afa35e209a92ed1ed0905496e3208660a4b31ad441f8811104219bc2d052578296355a92ad08124a7402c08e52518cd219d4256524f8f16208411882b2a49b07040e18690a4973c5c25e853124931fe44038566a48f023412c903ea48b03bc1af8298a48703cc80d4447811e111c406524183fe3afa91fc0ef02e6033a91ec0ef02ea033a91dcddf07be376a42ec85d10793cd679a86b6a47315fc2d25237a456033c049830aa18343041db52359ac204cc6a3523381ce357a918c271053148be3d687fea45b202c428522b812a09dc067522984f607aa913c0f31a91406e030901aa44b016c911c5ab03bd488602d8038a43f06ac113820ca43b163490dc6b10d2148661488313242f0284128521584b206ac111820ea42711341dc521182ee03f4096501f82ba407c090520f9f4a1e9a906c32505460c12905c46b09661212902c46b240948262b3920790162192902c4b30dd612143f18862822714a424c410d8226007c0865203a3961ffa900c753100d47fe1cf849ea3fb11d43cc51fb84ee0d028fcc475093147de2cf91f59026207a8f9c2b10cee16928f8c089011a46228f7c29d0f260ab28f6c7e710a147ae29991e98a2e159a8f3c52508ea126a8f2c62b231513fe29e84fea3c711d424e51e18bfa16b28efc475075212728eec62d109e1e8430a51db8a6e12f42b351d99052206c30b47798f421de28ebc3a90b65475633c82aea3a708647be51d18a5e14328e7c4b10ae9473625b8fe6a3971d6c0aa51c98b0a188a8e3c315060d471629384230a15470e3ac8850a3830e942d651bf8b1200e28dec6e7237718cc32e51b98a6613ea8dbc08b011e46d68b991b388da46c63fd91af8fc612128d6c69b0d7146ae23a850aa15b0a3485651a986221b828d3c51b09f945ce28c9172a34b193c06751a3a0a60d228d0c2f50dc1467e40d8828a33b) (q (ReplayFast.packedGroup 6 0x326a1b7c06700d63234134825b194a196c64842bb82ba02c481f875f20120aea0d8c067193e324c3618bf300d632340d481b1035e322c407883d0b56168c35a89a6857705740f382b502320bb41a18194835f06c40d7867a856f019c5f9806b191a01a4642805d10d225ac15b82bb04ce0ae48139033204600541de42bb80ce177c65242b784d2409c81183bd002a0dc41b7903305760adc35a867b1079424e09884a51109423e2b88ec3993e0f3c64e45df992a216437a897085bf019c2ad85df06c63b0c7e482df193d3c163df90231ee6409c006811e9d87156c99e4e198afe18ac2d04e0d8b0616ba66cc6e106b20bba2efce191e0a0f5c1e685df211e336403580291df23b0c2d58e0c9d873a840f78ec29e0b0d8c98d8cd92619177e8478cd906c63c1484993472636177a9a3c3d7268e3c42849cf05078a0d8c849934d079a3bf29a6c06d1e053c161e2836307da0f6427685df818e030c03685df1e094c360368f00a11f3364847930d26970f6470153498f160aca9a3c0c70186177a986d08f00da01ac6e381f71bf1177e85985568bb7177c34285daa11f3364847806d1be5423e66c83cd1bd2423c1d49343261a36ea9a1c06b03de3722847c3c5079a37a40358dc9211e07bc6dd533d86c64c6a770c3cd1dc1423e015801b211d4c4e2d5930c99b3030c05a819d19b138d633c866d0959336698983eb07d233641e2836309da38d444d88850d3a1aec41f883d0f161fac157867909594cbe34d86e6a657108c311532584920a62989c36326264c6e26984bb12d54c4e0368cd900ce3864695435586aa068a66cc36319b2019c1e883d3079e0b7c6a050b38d5a4c4a69fd0b3082133661e383d3079e0f140338d3f19b2348298ac36d0821490e0b192429a7f00ac00d83c51a7e17bc1d84d3f879e031c0618e191a7e15448f38fc9804e006c0844eeb907e3b7e3c582ac9d071a5c9684e5b991231e40a58c869c330f1466cc36309d932de06180b503463c221b1c5f506c532b67118d0890db01b40338ca307a232621b1c0c310da02d465681a31f6201ac1b18cb719b204bc70c84e111ca3b1424b931505661e2c3d2834d050207fc7374e1999b232b465b812f018621b405a81a31c3138de3f088071b953866013801b021e3b126e5c51d0acd336665b8363018621b405a81a31f6201ac0348cd91c2e07dc7074cd980d601a4013801b265613840878d8703ee35e265bc363018621b405a81a31f6201a40338027003632dc654932b09c2043c6424cb7818621b405a8cad034601b40358067196e0ad408c88f112ba4c9498d8cd31dd60ae472d8cd8996f030c43680b50346031c0338cb719be3bac9898556996f0d8c4368cad1f624cac99784e10d564c4c6e54363818621b405a8cad03460d8c063806d00d601a470c8eeb0aae38dc7419325196e046499785dd0bbe1a3437a82e0996f01b40348067197e0f4465b4e3780da01a41f583d31c6e04bc73d4e8380da019c67083d119b932b67418363195a386477593129d070d8c656933d1c3133ce35386c6995b3ec443684b100da019c446887310f21384204888510fe0e14235851d09061f844038fc890db3ec4258806d00ce32b467986c305c62234438829d10da21e42708409110a21fc1c2846b0a3a120c3f48793074222440e782ac90db33cc65682e31f621b0c1b1869300ce009c00d866506b23a0c149886d0dc2072c296810f19160fac6df4cf3995a3ec476f84e110f217d46794edf9dbe4a82993c04100f20e3c3d987129dbf4c9c65683630c0201b4015801b10f20f4c1ef85fb07623b7a993c5f9195a21e4033802b00364c9c9a18d06a64f0d8c0368067078e3422991c06d26460f4c1ef8de6a64701b40338c99078e325a784c06900ce38ea714c80b1fc132b62fa8cac9c470f4c1ef8ede995b3ec4013801b1c4232b427092a10d82043c7148f09264607fc711532380d601a46bc806b025e3b141af8dc29e1301ac03380270036043c6464e299c423ec465684e125421b047148e2303e2009c00d810f00ce00a49918c8a9c5307dc711c0270036043c711806b1b99388e013801b021e019c014931103be328c0f78dbe9c431aac17186c6995b3ec41b18cad19e638841e9806707a20f1c69286c10056006c98883b1092e328a710c06d00d6019c03b8cf11a5e07c40fa8ce51d06340270cc06d00ce386478483eb1a5933ce1b180670d8e3bac6798e1987a60f446a14cad918a01a4033932700d638847128e29195a07fc0fe8e231d063862710c06900ce006c01486a9262224940ef81cf1c4207dc65553458c0221e269fc06d00ce34fc1e98f049c6b01b403483d31c6a04bc73c5111853a44429a1c5fb0761457e1b4915ea6834d0448f84b512b94d0625984c7122d4cfe94182aca67b031c06185569cb7426c2ef4e1d9c3a33ac0978e5aa67701ac0348d7900d6019c0998c8ca6734ce499d895d09aa245a99dc4bf0986247a99cc88d10f212ec4424eeb818e030c775531b818602d403381910346337a1b1c3631f614a9e3548fac9dd71a9c2ab4d0f9a1e04c46584363818e030c953855706c538ee6498d9b025e35ea091c1e70e6a048a713c0270036043a1b1c36326361b0c013801b1c12389c0848ee69c4f01ac0348eeb1c76389a98dc36300d2382498d8e2f266b04bc739531b80ce) (ReplayFast.packedGroup 6 0x90c11f814722054e468ea8484a20704448814c3790821d5260fd1cb186e30bc2b08c1ea71f15fc8ec5103812e440c370538d96822cfc9a0c6cd209b1a6c8c34c61a09a1aea62dcc5b18c207cc602510386021a4c332866104f217dc9a08693028a06848818c77187a31ca9a0c36502de033c0d8892b124a245c49793410d9e18ac34e9186a5e309e43304c77a5e215742b18da8987b30f42b08c76a5e338042af8da4a5ab146c96a444988924bc29b3c0dd26cd4c0e06e9302a63b03ac0414e6fa63a39ba7b1c44d0c6d1ef62218f62894f03743de40438086129a6f3c0631bcd4bbe137930482cf059c97752c78c564b1a95dc52725754e2e22683baa47f09c491f44ff88de13fa8dcc51723714e26131820c9e5703847954f1384ca3c4a42fc06510bd3d4628b8f50a50b14a4942536380b64d8a9adc43d26b54e1e0bd9124a47318ac91c52f781fa4bda41ac3191069426e0c0909aa417147490551b78a3246da803c0ed200d210e0728842a2bb03b441d483781a620da7c6c30f1f193e860bd915c8c3b18747d05383a7064e228c5d387011202344a488ab2316250a9c4c089011a22d44c7918b13294e1e45581d112854e161ba849ca70722d40e8898ea7031434347830aa6ff116c13c80cea6fb115c724537b9f4e0aba9bcc6d90eb6054a9bbc68906094dd626e8574a6e706cc0f5518b846e1de48c5537185460b629b7c32d25e54db6019801f03bd4c960749324a6d71ac416e93698d1a1772805d00b00f14ba622d81810dea1552713c1ad25d1215635885830bad0aee15d88549a830c2c11d8f9090670aec69e88331a810aee71382baa6cf0fa486d53658096042a9b1c23b0b5607760da81dca6c3148c9afc4750a194d76348902f0b1e00e29adc36b08214d661a0830f06151ec60dd87b0a60f03ac983535782e243329aac04707ba166c1c753538b2210843115351a6a22c4425b8b34a6a312cc25e8b16a69f0864126507d81e614dc29992e720fa05029a6c05501494d2e25c84bf098a2e5a9a3c369087e01148ab8f6f0e3e045c81183b6a6873de40cd533d81da4c1a99cc083010202ec991c02307854c6e98d893d097a24da98dc4c9096e2572989c52d09394c3628c846d090549de3f088070ad549461a98664a48f1b9c79486b8a45b48b42b551258a120522881c69709c943be0ec85b2a14f149c0a45093841a1dd49234dd58c760d4c6ea4ff98a3e15aa7b0c52b0af53c1e40587aa9c1305ac702c4a9023d37ee82986ba9beb149c21a4df18036440a6f3c08d035a1c0a6eac6e306813726295819c9b8f030c6bfc0b5033535f62d688918d1612723e2c62d230d0dbe1d483ee836306c41b78fc900ce4c8c64e4493821236820d8c49307be06c40368fc91be5129e115809c892706c41b7806d1f92379a1f7c5830b590dc642286ba836301dc0d8836f079a0dc4254888486e301a47e48d7c86df37d4013801b1ff2129c1b783ef26960dc21f7c1b1094e37d4783836f1b9212a41c284b10bc61b0c24983ef0f8a211435d896a89273c1c0d884a706de124c1e28891089614ac6e4816b1b8e35fc6eb4dc79baa44dc6af803d01a6371a6e4c0691b01124e1b781b1094e112c78383c5112237d4035806906e20f647018d811b9205ac2498d5f085e37540f98dd69bab031405a9137224a0a62249c3c5112200f40698d7f1bae124c89b8dc780d6372406280b500ba0a6432d82211c0a09a47b7449389263d826bfc06b03e637221b8c06719390dbe0d884a708963c1c6fa83c500ce0f4c1e88ca31afe0ea41b7855b1ec10dbe033837106de01a4642816b018602d402e886d01c2038c64490a7192135fe25383d31e0e0f440338df5036201a464284a9089635fc0338ca306de1b0c0348c8502d601746e38c8901c2118c3e98447101a326c044842b18f1371e2588185110a25ac09e874310921aea6bfcdf50056006c1e283b10926129c03383d30362030c05a855b0ac2322474181a2894f06c403684a71be635fc2ad85611c1236826bfc06d00ce32641f58df91b8e01a46bf816b0882037402e8df110d9371e035806d1b8e096c1348dd50cb637ea6f8c06d0112023c6ad842b1be1129e2538df4a11f1e4c1594f0d992637741e98dde9e0f37d478384a71bbd3c1e78380671bea0f4c2538c929e0f37d403684a71bb93b0e34e86b89d4b3f7435b4df59f9201b47528ec31bea0fa46f94ec387ae0f4c6ff4ea580da019c7618c989c4f0f5c1e983d91e19169e31781d105664a0c2d34df790ba411a652c6a70d892fce098815d0329269e7ed9280912300ac00d86970d2a0ec2436c80d21dd21a63578ea48bbf146493b41b19f9206c2253c4971c4d0fb641f82df8f164a0215dc2bb07d20fac78342bb9e020fb478141b1857606c4036806719320b7c25342bb836201b40338c991be60fac1f483df26460f14033806d193201a46bf8df71bea15c46d0812f1bf23774361806b1b8e226c27583a9110a224434e86b5107e20f440887eb24a207bc2d141b183620f4c1ec8e0303620f341e982bb1bd1129e03b888c85774d0c9898dba856f052c6b141b180ce328416f83c503620d8c99c84ed193d06c6033806b191a01a46428c9300ba423c644815d2126327c64e932310da10fc1e883c701c21b0c15b84a7095606c41b782bb06e302240478c790856)))) (q (q (ReplayFast.packedGroup 6 0x508472c82b7271e50745c98b8b173e3a5c56742b7842a084c0f58159040e103c110819f056d31de940920f06992fc69e5938f16522ad458f9281282a3c5a15bc2b7271e011c5ee8aed0632363a023c18f1b3a36546cf8d4b1b5236946d08d97008e035c220806517e10ade9e58c77271e2ca459e91b50a660adc6d44e59a82239645ca8ba315a23a5c5c64e59a66639640c2834d27534f6c3d3533397b22f8457781cf063236d272cd3a91cb22f345f38af31d2f14cc9994e598712073c74c8e590ac23a5aa10c6011e9a1022a04c6a7281150662138375047e10e20c1d399042a090c213802303be060aa04c69105fa1bea9d1c53317a5316e19d940c8307103c1219407084e00ac01a802302221ca4188821518b609542168097042602840678dd903054e369e58c77271e2ad47ee8b3a9bdb2c5459f8b4116662ce459584c90a664e346de859d1bd9376618885770dc24afca0441838622095405080990306061495f92f90536376283ecba315a20c649f74edd978a2f6c5d88de588da47326ecd37b02ad3636a1193e31b1a2f1c5778bb3063214f476e4d8d9bc635ec6c68dd9063241f20c1c215042637940c1833503d60b9c9d1527597462e845c68b9524ea2e6aa09c0e30e014e8e6e98dc503da36ca93ac5330bce37da6f2c2150622084c103817d25fa50341738de524ea4e3c9d193a597ba2bb418c8dd8a4eb4ecc9e54de5a8464e8c5ec81cf1b65316e884842d04aa49d433247298486109c01a837507060e04a038f85081e088409f8303060205240ac816f0e5208fc11d8e33284216cc10384390db61a446f28c5b283a4e3c7f3cb9317162e746d6c18f24962e0262dcde50d3200d40118111040e4b3c9d2938f18b62f145ed846d239a3f9a62dcc5b0cb636b286cc5e721b14e96a0c93ca9bcb1a641408035004604446f28ba1162a2e545cd818f0bce3dbe1a690530d6d379634c92cf28463dbc90e82e718b62f645ef85e71bc93dbe2f1865b1b5a2f1ca098bde9b5b31dc0c793a5275a352c6d08da91b5a36746ca80d7008e0194225826b1edd508e5a08b3316722cac29981cf1b79316e63b818f275a4eac6ca8dab0b36316aa10c42707060e04349941f8d521a42a0ecb15271e2c4aa0ccc7723691ca6121821506221ca412a939928314f2e9e5941b8c562cc28dad38f236a2ca2a0ccdeb084d505e7da8804a82b3e943fd541196662ce45a08b1516562c1c29983891bd937ae01181de8e53090c2138035029205bc0bb80b706020c0c011811106ea0e0ca038311081e090421685b30aee1ca46f5529f82aa316e3aa875110823ed48b98bc5179e31dc35c4c3d96622cf4a088b288e5315dca0682070cc21994370903b0d2619f439485c118b60b8417384e5187a4f2c3158bb114562f745768bc50a7a4a7a6f5c0231bd5504e8b98fb39f661adaa08d203237137ae33086650dc240ec34987290b82316c2728c3d1bd62e52a06c6fb281719f437054078622084c1499405084e00ac01a8023280e502ca068254a81f16f4348540d852608549cc81dea8170a4ca028097014210b40678f790652502634192f8a80f0c040a4816f06c9501622a8660a80711ac8e654018992122a9ffd0a106953e6e7cd86baa7fb217435c53fb8bf616ba9fcc5370acd4fde8e68be89fcf2ef45dd8bb109921a6c7f346059e4e19ec42886050dcd3e5e1c48f96a7e71804332424384864fca93bc4b3031e49dc90553f589c615d29f9c5270a1a1a048d453f197822fac8e6c69d23990e8e1d18438a7df2e5458a8ba117063f2c34e84bd27db45dc3d353eb899212143f487ad0f263f2c9408ab6a5c72cfc5df818f06924b8c90553e9a40a2eea9f3c7e90f264a029f2d205177d4f8e5f58be115f613247eec29d1fba3c7a8d1d1a31e3d4f861d693df83ae16ca9ebc5fd07421022121d3d704854f764209046a7b73e9415753d7a7ae149c1888215028e107c04b857727b230b605a80a118594f660a2819aa7af149c18886e10d264f4a9eac82b103d4f4e1498575207613aa9e8c16f019d4f3e0e382b2a79b208441f9046a7971b3c41391d91f4a4f2633b82aea78f073c91c4deb97b22dac5d98389096a37aa80fc061203d4f1626484b3177d476636791d8a7871b34410883f25794f0626384c916e54efe26384c916ed4ef626484b312d54eee34d8f36a7732e6c5d0818f039e179c72f53b7831627ba9dacfa705654ece6ef8d9b0ac2378a9d8c48b275f49b41594911836224429d6d3ab1f7a122a9d5c18f02a14ea65bc8ac3031e0c646ce53a784f2197a9d2c18f0ad648040a84c1d831e30729d1c18f1b354e8635386faa73f03dc088539d898e13242598b5aa737131c25989f8a73317bc3325397897a281a620c6ad0df530d60b781a097e3099c7b742438486149c20d841f012e08841888147060208543708bf1272a30b601c843900b60a5412a4c2b986a30b42b08c1c97e3006c088806b00ce01745f88c0c984b1a6c315918697e330d46168c2b184a2fc422080d702da099c95642438a4e106c20f80990486028c0508c41012e04fc370869522064e561098145019d440e4c689930c561b3c8e54c418486440c9ca4c3d987a15742b18c40a72b081c04b840f028e085401c8947271e49e44a0538f8d9e18ac9c75103848649e488153939b4e37fc2b08e06a207) (q (ReplayFast.packedGroup 6 0x440a4dac01b00524a2247ed3bd034a01b4033801b00524e4c27281df04a610ac20485e30dc223f44d7c1cf28ad240648089af132649d44da5459812e011c20d852706224e040a28147083e42b4a29824d036e411418254578d9e15fc31594559eda168261bcc37208d3bae14e8eea9aff0c442bb91a90d060c146bf9045a15a411490b5453a15a00e40518250a617149c20d8311012e3de414992190d021a0c12682510a1a0c140518145064e4c2c06752df8622149c20d8047012e103c62d940d067246a419586810cfa143437b8633242e006c05a939f0e520694a298c1d11fa263260ec6cf0afe18ac96f48fd983a23f2a29c1a5120230744c95217a15a485c06752758d3649d2901c08b011225fc4a4920322e550fe05b943ea8a3063c0c48a2aa89f08f4330544d9dba1ae2a25c6a10a7a11ca9c2c097007204249c25447a88e2da4a24c4d91455511e26984d713fd51160658340a88712ec5df544182de0684a1fc149017600d4213543d8a6e2ea2a1dcbbd24962f428d1c189234545ee5ef8bb3178e2f8434e917b09fd50e600f8023286f05240658426a86b201c7f0543380460dd4a1751778d3645daa18c313221150be24e942d81ee0422a15c52d073e509407b849ca85314b434b91a8a84f06c449748e5836223928d1c319234524ae0d8892aa84b14b4a11c39f02121272a10c147042a14b49ca80390142507e1d58438a83b0c44109802b228a1bec21382fd06760e041c183750d2248dc36d80a108713c1e783834ca7d30a74158402b80564fa2a0cc281069941be83786b8a82b12f45c051758c5645d2a08c4b3177550262f1828120de1ad2a00c13f22e54fde33c82aca7e31a8c18c86e8a7db1a7c35b53eb806a008c08753e9818e109a9f1c383084d4f768568660a7971ab42f053a784da4e9a978c26d25e14f169ee8862a77312dc2668b58a76713242668b6aa75b13249d2c4b717654e8e18c92811f8a1ba29cdc3a125714e360bb80fd02914d4635c9333907e4bf63c587e127214b8e33c8484a57f49b42424fb79e2e3edc905528f9dd61aea93ac4c9230b46149d5478d8f1a4a02917c6cd2799473641f86b6a36b2fac5e986cd1bc946ce615846d099246c28bcc81f10821aea85bc315027e4be283ec5f10b0636b279cc53d17653b4e0c781569d2f4ebc2424e5d898e46cc61543ef8be20fba6fdd1ed0911379679c8c2a9b5b1aa42eb4d8d9f4a0aca419cecf1cda158476942b78a6614dc5be424389964e6a0c1c31525f1011e1218207081e501c02380bb0196115415b852b0852198432e81a1050208ec2f185f5106617bc0c14bf19bca2e620c1c18317e24e3c6c68b9d173e39745c94d8da71e36345e28bdd17b611b4823883f10921e2c3fc881d0f5a0abc27b83470cee1b9430c4d8d9b1a063c6d68bcf08da0d3491792b69b1b2fa40c784c91bf60d325f8d3cb17e24e3c5898b3b165213246c6904697e34e3c59e418397e2060c74b8bdf17b22f847f3d0471f67073c76ed349107d3a5e6c78e9708da4adc3ff87ad031e0d3274bcbd31cbb063c6d6d06f208d363e5f58bd509921aec6c6c46d22f12fc65998b3f162a2d045f88b2a985711b495b4bf188da4adc34d8fb290670a0410391450dfa1a1434c86af062a16cc4198bf1271e3f9c6158bdb18ef500c5d84c2b985611ac0c791cd18ee2bd2615cd8f15b520ce9f78833068e1e9c42086b725c62f7a419cb33167e2c8423593ea8833158443642b788aa106406580bb018e501c1888e59056e1ca60cd8576856f198411f843905020c448849407040e103c0d082b7185649e439442bb857620ca394c3850e524e3c6c68fe69b3f36b45c54d8d9dba0aac6cf92f9062a36349f4869b09924fb41a34d9f827e4eb425984c917751ca6a0e93cb05561ca497c8d9f26a213245914729862a1ca26cfc13f236930ae0d0823f08720c4493c801f070a08ec140831122120ec42fb8e5d18562f645e3846d039e4ebc2444c2b98560aac6cf92f9062a0d1c3d287a30fc250049f24d9f827e4f146cf4c2b967e2ccc2648c2a9cbb2e549dc8b149b3f4eb49d881cf17b130ae59c81cf27610ade11f8439280e08541038097081e00e40a483ad00b20c4488486e10cba1a0c2f192f9062a0adc9c78c2b1b3e2e4a72cd40b228937965e58be31bca2eda6f6c7ad1f950ade9f787a3056e2f1c5ef8ded1765367e6c68d9f17b62f145d88ded8a7a37da6cfd3e9240a37dc2998ba89b1b2f445de846d27ed1ca69e5872928391e8e5ea846d27e11ca69c78b3d240a2c7a15bd3e51bee14cc85b4183972a2e8c5c68b9b031e14cc0e78e5c808f090ca038207012e103c213802b006a008c1c0838306ea04443948183050208fc14a823b215a38cc2d994190db60adc023831505fa0cec19a92bf0d220b9c34c87a3271a4e3c9d98aed251e31da3d1cded24ea4f8c1a387a70f46210479386e91f8e18cc32e85e30d6e4e8c5ef404782b2109c01a802302220dd410a82131f0a081c207822125f24bf434481eb05ce1bec6c6819f05ce4e349c780472749363610a821325fa07ac0ac842706ea3e141108ded1b3e05c46c6907c9b3f011c99942b7884e0dd41c1823b0b6600ac04b90ad052a08fc140838128120adc17e941e9b1f063c63b42b7884e00d4011811106ea08541098f85040e103c97c92fd0536) (ReplayFast.packedGroup 6 0x2a9c9ec8a5ea92b2f949ec8b389543149ca5185750aee12c40c28aa1039e5252550c4b11542072ca4a54a38a425284a5194a583a218bc0ed82b30f261b640868c22a9472a6c0e782b30f221f9c9058a88a9432a845ec949f831e52760e5949ba0ba526690782b2a92f18bc7b54c77861e4b449708c76a92b148415993b10f220e143ac84390132055aa39c7e724e54f96937927298ef1a0c0cb8fa3019e198419394728e871b3c2168521081e31dc3a193e50c56307441386331f4a204c3f1939529271484a378fd1250229041c4945b09154f963a186cf0a42149c9f2862d104e3e943f190bfa50242fc57a53e5954a292c9f2878d030a063c2bb8a988e871d0c36794918a42523e315948da512209aa45c1cf056551bea2e946f14e11d0e36785210a4e1d0c9f2862d2913209ca43cfa5290b072c15947438546103c3a194838d9e148431686d90eb6209c7d282b3055e19dc8ec8207044e088c0aa8f3d027e0c5418647438a42149c5528aa30d56520c54c93f50aea15dc53684b1030a2a1c4e4927300ee1fa43a1813ca9071484a418fa50fc60abc33c84850962131c7d68a6ca907063c3d38809069a0a049f98a8714da12d429b8dca98ef1b3c2908c77290318aca3fc8271f4a21043f1947d85660abc33c866d0912166c35b4c778a42149c63b91cf22fd51ee367852122fe13245768a9928f34a043168f6a98ef14842398c76a8ef1334a3ac5e5278551ce13c8304a8e33e8c330546f9fd64b1aa36c5f50cb951ae35386f6a56b18cc95a53518a424d448bf8523239d51a62718fac904b20943085467870a1b34410883f230e519482383e11699519634d86cd104220fc8c390470962178c20254638c661982a30c5e328bf0a04331545d8bee1972a2dc4b11f6151669d9917ea5d70e049755453a11e1b62a20c4b7151150fe2fd865ca87317bc9bb85db0cc621547fd5411838e4dda9f7c473153d4f9652e8aa327b30c3c88453d588d204fc28653d3896e13245d853ad88e62f729cac1d10565240601b8023120130b606680bb18594c2e34086e0a3df47bc36c50ef850219927ffcaa915f637660e893e89aff0c3c1518325060d30b614c940492030e0c1ba90ee88e713248bf442da59e106c20f80470a2a4a7c18891090dae025c2399381028a30b46bf85210a3e0c4404b8b99127a2e545cb869b28a6240485682a9085a2e4a616d30b0d2a3de2216c24d060a15fc0e3842d1ffe3cda239c0470a3e4ef404b80470a2a0c4494f841f042a30b420d91090daa376423993d3275937661889109129e2e5c9ca8dd8a75b4ef404b80470a2a0c4494f841f042a30b436a93ad08e7085410982070836107c94f8097081e2e6449e8b950d36033c01c939508e6143419a84690d162b349f0829d172615fc9ea9174a77b148402353ad8aee3cc49ec850ca08b41145c15351a75a45fe96193508f1b0c643c6434b8eb61eb40c783111efa0c1409f831522fe0d2c04c828104a14e4e0e3824ca6f317dc2ed50bf9f6212c49c84825a17e20929bbc5830bde16ba94fc47d028e1432944c1cf1b1948763448f8ca3db026412a51cb8f221e4c3f386d90ce212228bdc33722471abc37d5103a3aa1222822c4b1097a2e5429185749b5b17d46d64e378a6e38dc9054f93a3da122a6f6c46b235d37aea088bda987b0a8c90e48fd8a6e4a5a239c50d0d1e4be2146c405009e102a023c8fd051a11cc21480470196109c1c18c36808f011c18888fd051a11cc2148c3d005610b47fb4c3d860a1a3461bc5ef0b5911ce881828c885b025c22a827f242d0a3602388fd24ea00ac188809708e610b41288253051a4db461b8c3d1b3e032c0bc84271f2637aa6cfc149224530f61828309055250e40ef4c3786222fc419d904502924514344830a97e34ddc37d4473808e23f493a831108e615dc8d48bf10d063df4a1f819a97e305bc0b9830890b72cbc78b8b248f470a8c19a830488e711cc18880470f4605e442d47a386221e8c18244738622011c239885b86161e8e34191a888e70c44884804711fa49d4207813f28720524a20939f006a0aac21383051cb20c543d193ef08e62e245c98b9717322dfc315853d10b511ce3678bf108e6307c3158d9e983f37b436c4473971e2e945ce8b850a6611ca5f8cb0f16262c6458b85330c56216a3d1c033008e103c3d18c1f0d9e30dc5f892890502077c1298099187a1a6c79e862b253d30f63678bdb0c56472a61bcb27163a2cc459b853d08e71a842394c1fa2f64e945ef47a3881e011c01987a3183e4a2414081df04a6026461b4c1f83be094c04c8c3d0c56307a3d1c7a327ca132496fc69b26a111ce3158472986f063c8bf8c3706954a269b6824ca4eb0c44149824d04a25014216910d084e1a0c01a8f7d060a05e40a448fd8a4e23f4881c69523512406856945303aa093247ec0470622149c9c08145028e04fc884841b083e025c96f930b1afe23f4480893d172a2e4c5cb90ad049a071c4dac5e728ad2406188809712021b3c88188eb136a25040c780990c564de2881c311012e42b490b9453049a09440db81c701320c1418a827f0cc6178ca2b8b131f9645fc61bc7530f4924064a38ba1162a2e6c5d190ad04a202648bf85e7186d23f604b80470836149c1889381028a4b7c9858d7f027e4424a2c801b273e24044da809911fa))) (q (ReplayFast.packedGroup 6 0x2c4458b8b19162a295457e869b0d9a18b495542238a4e082415d8097085a4a7c3a1840f04461b3449e91bf17422e5c31686058a3e18128dfc42d0a4e025c94f8743127a1a6c8df8b95169a147c0c784d30d72211c40585670a6e2e0a8dfc097085a149c94f8743083e18b42f78911128e071c366908f10921b64823851f1fb317ac5a449478b6a16bc1d691be92830c547ec493d94fe29e4532869b0a3e063c26986b9108e202c2b3853714e9088e5d18a8117322e945a886cf0c5a147c0c784d30db220a441392ab0f5a1e4c40d88410cd20d3430b82231e35209634d92aa84130aec293841b085a025c20782090aea15dc4a3869327ea4b44412929512822c54317893c904b0614a4e8824a08b0744a4d4c778f4a4172412c10d14f629f453289c10c5615fc41281db260e073c03b8c8a928f15d42588577012e103c822928f252a25040e892b5128e31dc58a52b5812e103c316857f1542203c40a87a1108a1844319865d0cc2178c95e894f26a22c5a4a0c577128231dc58952958aee22a463b8a54a51f025c2078ba312aa2a045cf8b1926a218b40e8857f0cc24ad45505045830a0a1c8228a7d17362e8431781d10d361ae441f88490f161eb4156834d0cee0a0479b922d8bc61992822c185208a18b48388b9d03a215fc550880f102e1e848c5c7ad0c2218cc895d4190cc141c6316869b0d7220fc424881d0f5a0d3414086610cca18cc2f186110c2a19dc111928ea08b29ec53f862b0afe1a6c35c883f104a20442f18c25839e1682143cba315022e7c5d281d11542205c40a8793108a3c6a104c2bb0a4e10b4207912b0d9a082434992d1050e2c545898a5520e22c42143c2870dae147c5ca8b9314f224f60e885f50afe2a8495a865c850f1b341438a7d17362e543178605831e181436c42878d9a0a1c3168829102a24f44dac1d1154124f636c87ad172617d40c790ef06990a1e53d8c1d0c6651b2104c40f085a149c15d912b0836025c10482870dae147c5ca8b93172e2c4449e8a7903a215fc34d92d10d0214340a28fa320764a5479b42878a4e106c04b840f184a0a1c4da918b174126d682287c503a226d23e2d41517250a1e3e28b9b174218bc14347c58a4e106c04b840f0f8a462e5ce894f162e07449c78c1d061e515c1038633292a4e023e2c6cd0f89309653d8a7d14fe309431582878bce4f0a104c527041212c491686d70a3e2e545c98b9714f207442bf869b1e6e178c94a918b050e48e41c294a2850f203c40b87a10f5a0a1c30853a3a5060aca916c209245a41145d0522d8412309425886cd0a4e18b44148815245a2e740e894572472178c1c283e129462d3a94acb930bca2d22916c6cd0c5a209c420869b0d6e1b643d6905d2317063c2f38b92984b29fc53c84bd14e90826104851f17262e5c53c894d83a218d634d944c850f18cca0c866284131b34612820917362e84317904c84133094366862d23162144414880b102a4d045ce894d172e07449c78c1d031e159ca2b9239041218d4916853b0dca0f74380828727fd30963668a7b14fa309453f512b97462a045cf8b990d9e41c631581d10a3e20a440a8aa09ed341c43324af18aea15dc578912a8e87149c7b442bb8a4e0aec2bb85750e861a549688af1012e10b494f8f69225713ac2fd943f22561992578c0ef2731295e1518a458d620b72302c7ad20b90aee21685270e86148434a92d1294e0aec52286cd0c0a296c5998b350c5a21443f38fb107de12c41c2848a8c0b10b429387430d2a4b4404b929f1ed2529c15d8a450a42181452b85270d2a4b44366852129562bc414e929516424afe9f3920aa52b1b3431686d90f262922578cab7156218b494a4a578d9a2cfc584862d098e1b6442887930fce121433c8a49a8220ac2302c42d0a4e025c94f8f690a421a549688a5f14c21b3452b94ab08d61a8429b920b147e1f7c3f3829d0c0929162908b4114c62cdc367862d10a21f9c9058b24857710b429394a7012e4a7c3a18f690a42103c57886cd148a292415d85fb274652ac95f8abf096a2b6295fd4ab257d4e8e351831925024e8c3c586330f4a3f6432f52bf95b22bbc235862d235d0aee5b684e50575292654e8a6b149212d45424a498a4252ac5428a4908d64afc9404a45885a149c04b929f1ed2103c0c7878d148a52bc2fd93d50962131c36286890d56520c56153d58a4e063c3c693d51c6e52ac56e54afa73a063c9ea8e37177d29160c794af148a131c2598a66948b063c71b94ab148952be53884c71c6e2a2a578c521295e2f8454f86cf0c5a1b643c9928115e20a8ca4154afa96252bc26384b316b952be0c793d517d617ec0c794af17814f5629086cf0c5a1b64428875b0fce05449ea8484a9632aac54685fb031e52be90594ad8fd219943d69418a95717eca54c6ab09ce1b12a53c097085a149c94f87431ed21484239917f294b12dc2668b54857717bc9bb8f670cca3d0c15d4f69874217f421c85ad20521a349eb806d1ed1528e21c902908193da634a83a10bfa10e42d685b50d161a140298f68a25303bc8948298a8e751cc42854958bc605147d1865e9dd73bac78f47c58d361f129a8c1971f4520960c2865d0cca18cc1408824954315fc31592390b420e142f184390cba199404c8633050218443bc82388e8710b43a193510a42149c5509495294a) (q (ReplayFast.packedGroup 6 0x178c38486b6850f082414389b59f0a160c2f794390b5a11541cd8426850f0e2c2079203242e18ac2bf828716322c5c34d852b0aea12c435c883f103a1844319945d09d50a1e90b820924060e2c1438b8f0a56146c31586cf0716103c4148047102a26d453f4287a42e15fc3159203081e14ac2bb8575030a12c4143869b0d7220fc424881d23154b1e3199038850f480c104838b0a5615d4258840f17223edc14352178412480c1c58b8b173e2e7490b852b0aea12c428d9340a42f0e2c36b9216a4070e2c10492030c561b3c20792c7171e2e5c9eac51710a21ff478b8b84a77b0a8c18652c7a58e103c28d93bca2230c6488853bd8c561b3c60e882710824ef45cc85e7208d4ef641388410c663fb442887fd1e2e2e1a963c62b0d9e2e245c8851f258d3cd63158f3525894b1e34d88271082179c35b520384120e2c3678b8b173e2e745c985172406485e316804714f5480e34d9415230d3ffe6f293069f6f146c0234e598c5e208262dc68906192fc61048c5b17e10e2e967838a98b70824015809706223ffc8d48e59281a316c33e8339283a485a5f8c30f06561bf45f884550c9e3edc2134f6d9eda4b128dac7931e3146ce34991a91fff14540234e5d8a564b426f2c6951b7b14ac8d44db78afe30926c7c53d176130f6319945c952712dc5db438b8412103c61e93bd071624042138455287e4c1c92f865d0bc617f42908a9328b22f4c5ef8e5d16ed2a4e6c78be087174ef461e8209071614842078db7252a36f4366925f1bca2a4c31781d1104e213c7d28fb505620a745778c2b15cd2a4e2078a929bcb37945ec4fb7806e087a6f2cbcd081e3edc5dc4dbd97aa2f9c5548fff0da2525a6dbc521081e36dc92f8dbd23662a9c5ef862f236936f66f28be49b6f14845ea8be715522fac368846d24be18bc9fa8be0871730f4290840f0412480c9de92c7185a109c01b8035004607840888c2d084e0dd41b386cd0a423e1420793d527ce2a4c31781d1104e36ec6dc8db71b7a3e943f1844100ca0e2c158867905420a7c242870309421eec3bb4a9395262a6c7db8a88a7cf528459c52e1831e1e328d9c6cd23ba2a4c8d98a9aa58f2f545f38aa90da247760e890bf8c5e514a6f2cbcd23662f6261ec52104123e140238c3d24be47749708521081e4f9c6f28c1d03a218cc7f594569bcb103c96393e70c5a148436788270fc63e946f29295217d4f9e290840f29023074319840f0a424e3c103920d0d9e18ac41387e310263e94a4952c78d9e148420793e70c5a209c42787e30f424b1c3198c1d0c222fa433a945b09094b1e367862d104e3e9432e85e3258e2fa494a81cb27d22bda9f3c40f28f62a928eed25f1f0a4774970c901084e1154a1c525f861e025c29592e125a215dc06680cb280a1a0c1ab8fa9060a0524019821ea3bb1b3c290840f24be4f9c3168827109e3e943f187a125024e54a00863323ba18441038675241a12142648aeca803103c7f59418a7cf1b3c29093e70c564e3c60e9477104e081c3198fa5241a4a04a2e8a40a4bf1b3c290925f0c5a209c4278fa51f6a4a049ca8af717a250046bf525f8d9e2a9454b8a9f0c56497a9fac4c9235d30f6290804704124c1c61e8521008e08249fa93d528dd526e2bb8c2d2703109c9c08e32a8df1b3c290840f293618ac60e88270c663e9440993951f0a51bc6168427070636b2a4dc6cf1f0a103c6f28c2d084e0e0ca40862d104e213c7d287a11b5a18cc9e4d3c90c2152065488a991f6e2a1a6f2c6cf17b62a8c5e7862d1bc94fd661e8521008e0824a4093f527ab30b49ea54818a42103ca3dcc1d0c663fac963c6cf0c56209c4099457258e07445398fd115554ffe0e89456a7eb103c5e88bdd1f6e2ef261ec521008e0824207948127ea18cc22a842700460e0448093ff187a14ac71992ed0aed30f601a86cf0a4251ec9f391dd040e525436e8c3ca7eb0824290804729024c1c9fa53ef8a424fbaa40c6cf29014fd620793f4a92b0a8c18587a302914fd6290865d0bc64ffc9fa9418a90718b452e5419a7ce18b49e993c2a7ff14849d693f5a2fe473e29591cea7cf2a448d98a98a75b14849d652e1884e008c2958e3325c202929eac52b084e38cc2bb938180464bb29a8c52b0ae9367e0a48d9ea60f240461684269b3f367c18452ef8952358a95ac0ed25dd49be937848aa55707b46a752958546483419286ab05c61ec416c528f8a6e1b9a104d2cf041141c6275857495e3072c9f44aa1828a0cec28686870df523ae316857f03a218448fa8aa091530a1488847438dfa1bdc343867d23421432216d23f0cc10aee2ba857709620614838422389ce3ec2104c527253e10b404b82090d2a1d0c9688af10576149c104869525a2025c216929f0e86107c20782230bf622a45888b19162a2954475851f0d9a18b44a386d91052071c3c9881b287e18cc15686770c2122a620f809711522e540c785fb1222251c0e3866505020d343d2878b27d252ac56848a991524a3c3668097083e17ec4888947038e4a5428f85fb1222251c0e3943f0c66423c43393f129562b3294ac62d28a54a3e5d18b990d9e4a3a454c097083e29e40c785fb1152251c0e3866505020d343d2878b27d252ac521528f8c5a147c0c785fb237f1994140893da1420d32111c52704121a5496882bb012e10b494f87430446) (ReplayFast.packedGroup 6 0x103c8bc8c1d0c6618ac3678827102647641c293c6a3b314b424e8439227619828bac047285245d28d0c53d0a662ed28bcc51f0a362f228bac0471fda0aec0e486cf081e4c1c5e78bdb1546145c316884f1f6a3c5c5dd512b80ee04f242dc68b0d0e216a86cc2a3292a03dc185427786160c1c13b821e8577011c7f682ba9fff2bb428b8ae49fdb1a5c29692d09edf0744a264f1b8d361a745d747fd8a5a1a5c3fe485b83d2178215dc1c9008e1a5c29682bb0ffb46a478d42bb808e0aec0e492cf0a5a1a5c8d48f6f0ffa103c60e86330d9e18ac41388411fd91ff6367862b10a21ff42078fff10b6103c60e86330c561b3c36c87ad031e44aa7ffc40f183a18cc54f8feb27fd3dbe2bf862b0a36147c5e5869b21b10aee0e482ba986f063c7b742bb808e1a5c29691a905752096346830485774b3c0238f1b05763e142079307186e209431691d915222a640c7924b150d2096412839f28c9209636788510ffa1a6c7ff882516c23c5c5ab4fff96d251248c34c37967a30dc5ee4f1b8a5a526a61bc18f28750aee023852d081e146c28f92cf186e4c1c5948a9105762f1261bcbd11ffe2f2a0e4c0470d2e149496881c897e30a749bd815494c7461c413866d27b507260e480470ee70ea431a4743a3421bea31ac583186d083604c8f488393011c5f881c908ea149428681450c6a1d0c36b840f0a3e083454e8773166922ce7b385da8ee707449a487a520ba07440a682b30f1e1dfc95947438dae11d4292850d028a04fc2078b3b1546147c5ed8577030a066c07786610c6652143c787910f16206c3ac87a50c2a4a540a74635808e2fc423a85250a1a07243b991c7081e149423a850d028a18ac10686cf0c6a2cd45308b0903a2209c4288c1d27fe204c405863324721d0c1f083dd1686159429b8b228c6b103c29284750a1a0514315820d027e18d454e81d10c561b3ca2946358c561b3c31a4773808e2fc423a85250a1a05140e4813f081e2a8c31687730aee06140cd80ef02a219843aa87570c663e9440d93c88ee72cec23a85250a1a04fc3678bdb0c6b21443ac93aa841b15fc78d41c994c6147c02384750a4a14340a28bf1238e1b5c2078635041a15d45f88a63008e11d4292840f0a1a051436b91c7041a12641c2904d03a2072453584c1150908362bf8525096207242bb819b01de198433286330bc645e430841c9a70607240e89349107e1aec35c869b0bca4b3c5b741c98afe22cc53585e50d7620fc408878b103a16842cf91750c2207240e9838704ca08343b982af0542006231ac0470a4a2fc4531925f0aea011c2928bf114c611d428691c70a3e2a645b494490c69497e36b84750a4a14340a28697081e12c492f85770dc2066c17c80ef0cca19842f186330d7620fc40e86110afa503a92fc4b10a3e2a6431ac1cb0a3e4b3c31a8bdca3ef3b7435d504da74648e278dc577033603bc07386610cca3d2431985e3070a47da531cbf1008e11d4292850d238e3c6c8ec925f0a4a11d4367840f104e307440986330e86298c24c8385258a48e42f281d114a5298e36784b114c64ffc2f2904d1615298e531947514a5497e3678b0508ea1494286813f10a21d6492f93811661497e26992cf209a2cf28ecc62b29053c6e23a85250a1a04fc367840f24be209c4288fa51082204c3ac91d9183a18cc3a18f1b096212641c292c524724eac0a885e503a206142bc8a6a9e374d0478d86bb03a2179453951d98d9e21443ac84750a4a143409f91d9270315dc0c28150a3b311d4292850d027e1b3c4288759104e3e940aa93ab05660abc54c8677044e476294ac2250699497e23a85250a1a04fc315862d14da4b3c552869b24be2a642bb8575030a12c435c9275907e1d4c0a8525f89a6461634d9184a42f20fc3a993aaa38f0e7ca158fdf893a014421c4fb785460ccc1824bf1a852011a4dac18f25611fee29284750413016c02b849c808f08244da8046871712f45c143838a661fec43191b9050f3f7c09f91c6808f0e2c1438209171a1b445cd8bf10a36011c53e81d10c5e0e0c94a921687072e343688c2d084e0e041c19203242d2fc61c58287173608245c686d1081e3edc53e81d10c5e49d45f8925f17462e5428b882710a23e943fe93f7256d49d61c5828717363edc5d08209162a49d49678ba2a4eb29f431781d1171a1b447c2869b27aa145428b8b950aee15d49c081850962115493a53d58d36209c7d28813055a19dca3385a49f6f0e2c14382091f6e2e3293ac65d2812198290bd1ef15a146ce18c8f3c850f46cc143820900563e1404b92170bea19747b48455084e00dc1c193f4a42f46cc14382091f0a30b4213803707020e0c90185f50d5236b42ee864b03d546ce8d98286a4071a4c15186ab0d210a1e10489b5050e1b3c1c58209081e485c92f9203171e2e745cb862b27a9480e104921724be0e2c0158f85012e49d422a8427006e00d41c19203061e0324193827902920c22901c21f241a4fd48c59202a7eb087c9068665052e41449fa86890bb9480e36785e324054fd618780cf043e0ca418252758412485c92f838b0cc2197414785e323161b3c93a9203a4061a7c35b883f10224fd43168820a7eb29ec6dbc62b1b6d49d69068d7f043e00cc01b9436a42f501c93a5203959e4ffc5214287a59e0a1a8c5c51b0a3e2e22384c65d0502))))) (q (q (q (ReplayFast.packedGroup 6 0x537e36686cf1745537618c8346a9b70b9436354d9a0aa118aa6bc3eb17ed53563559468a86f50dc4274e3388a638caa69c6a928d1534619c94cf8c9e1be2a66c5490df9532e5d884c51455532625e94c8a97f52fc79254c989ae2862023c0470b41531e1cf8430950b14f454254c58a7a0a1aa61c4c5146153061cc849c850f20fc41e87f91e4e0a1c27c54bf907e1f8493953fd8d364ff21b8c3710b4145de375917710c552f61c2933fa67e48e2a5dc1d128a552e60c881191c2145f625e917ca96f103c27b54b5868209fc13d85da90570a74351882aa9670a0411a54b18c5e18ac55354af81c61182a53c1d123315296323865c86e320541b8509384b2424aa51c64728b95286317862b14f9527626884b7142d526e04c92b2a92f0d248298f24a19749b4244492ba1960ac2257c2af125612baa4ac07704094e86237853d09f13eee9d08fbb0aa1425e04b9096a9270b946795209a4123f1aa41c29b060d520627086c4a493145c25f92491e2d20c63358830a8f7132c971c8271f861f8c97150dd8a6643727e2cfc527d151de29985371429184e2bf8612846f07448dd82369b33073c6cc4f6d8d9e3db26ccd3e925063662a3ad33f1b31498e414857f24c54ea69d48fd2a8df0acca33c78b0e793eee7dd845b274151962298550a8b711549758426a27b074489e519d83224672a2cc52f233a4e82a2bc051021d512613e81bea88716b402d81d8a85f50bc5a284bf13ed50cea198b55097227f2a1ec5ff19491ba635c8f290dd145f634e917ca87720848dec861237950e62078385086150de7da84f8a86712d42678a16a85f12ec26a8a06a37b1a8429b91bca7274e4c28851fb861647ec183542b83661772a10c0bb0aad507641088610dcd3ea61958fa8a8331b343678beaa82b193432e540f853a3f0aa06c1b525115026268917ea80f14bc37d54058d121be2a00c19106994ffe36886cf178d4fde3268550a4371a542c1921aa30b1b3c8c25199a3321e4c15686730cda461a9fac6d10d9e2e329f3cb9909ae284a9ead3d516214f6e1428346a7ab134c57e53c9883610c29e3c1b110f14eae9838304a73b4eac9ce938114224d2c5c253aba78e52949d553c796fe2e5c2608b48a7572db425a8bb4a747049c16b539388a6155a9c2c30706120254983538381260254184538189ae12f426989f8a6f74dec26284d916a94dee4fe84c1142d4c1e15482ab00713ea61848307012a1a247d4521da43a497a96dc6d10d9e2f4a94fc6d10d9e2caa94ac6d10d9e2b9a8ccc84923314a26136821e9f530cac7d4830904f21be230ec3050c3a1a4292fc32b0df5492e34d928ca42f475427c448f8d0e123c3625203864a0a8c96d51f383960ab28f7c5dd0bb2471e22c83c2a37736343be51858d9a1b445ea517585460cdc18350ed85460cdc182508f8f4a0d3271bc18f1356055a616c5370ac92aa62598e3694c714dc7f04a5f84560aca495c78b0fd922a653186670ce64a323a1d04703933cdc41f86771dbd011e336933e8057011c0e4802a85772ecc2628a2c8393011c7f680470d2e149415d84750a1a051494f81c9012e471c370857712560be40cd80e701de3d243328661075616f49ae42f58316054215dc743008e149423a850d03920aec7f6852508ea143488482f527421a5c8d491f3027e22a455493e70c5e297c4a68b41a5121d52554c51f15521b344288759129a147c0a8818b13e12aa628f8b4115522f9c0e88c2d129922a65998be117b22a6c5b581d1211e2bbc18c88a8a11f074431792030afa17a484788170b4130b63aa875b1f4a1b6433982b093571d543ad8fa50db219cc1574743a59e1d0a4a6c51f27551d0e0e480471fda11d4292850d238e24ac20d841f253e025c4d5874323760eac2158039055243b429284750a1a04fc34b8c2d129a45d4a218b76a2eb12f42698b58929b1b3460e894d17ca2a9c57c851f0c5e45d24a6c51f230a2532876c145062242b4a108250985b2d045f58be716f2147c2f284d3242e1aea3a1c4750a4a471c495841b083e025c5f08bdf17b22dac34d85e50d6e20fc3c58c2d093212c43a14c2d8d361adc41f878b083e11d434b8097075600e41548c1d15de2ce60e793e88e8705143a182b3062242b4a109392935711d429283a9093a43b421c494d9672297c583862f28e91d0e5ef8bd9129a2a6a0e4c04703921d0c29484df0ae91d0e023874300551ff623784f68ff714cca1e402b80561a5c29687fd084e00dc01a802307024e123a1c1c9008e1a5c23a85250a1a1fec35387428ffb4b448d48c2c8ff7011c29281c908ea1434a19929f0d2e025c37082f905761ff431589ab0d521a442c7803907561fea8ddc04708ea14943fd850c8ffb011c23a85250a1a1a5c0e486e105f21b3c20787fd1052206c2fa86a90d2215f48dd86109fbf062c4fa48eb86321baa3fec047039211d4292850d05761a5c37082f9235247cc94f8097081e1ff41d58fdf0bea1aa432e935d0c6623ac0d891d98a3e29aa3c6c1890f193f7e23a8697012e26ac354935c93570d8c4d5898d0a6e258a3fec52508ea1fee7ef942e8577149423a85fb075216d43fd942e8393011c0e482bb1fda1ff28bac1d123dd307635888138b1e1a4215dc047057607248ba942922f23fb42078c1d0c66204c23b8427019a02ec14c86609027) (ReplayFast.packedGroup 6 0x4b164b889550a3a52fc44f52b98a4e1432859c31f1b0f12f46c34d978cb610226bcc31f131a35e46cb4d878362245c3438d869af335e47c6c4bd09ae22126bcc6af0d321ae441f878b0fc23e3485992811af142ce4668885053a38c27c6c6890186009c0a48f8c9b2f263434c8d969c63135c9464d97863e030c05a806b00ce009c00d89930212067426b818b191251340f78d969c5712f476188470e82062c09b4d8789621e6498d4d798d5e19f418786e10a4a482c4634d7588d612b265fc069057238ba4d0c19d1e11255e18f950f0a6e14cc4ab499b836224ba4c9c89f0a6e22124c6c6a911a524be48b85371261234e06380c300d601a44b5898d125e389446985570d5e237408c889a925f263444d81b1125e25ac18f806900ce006c01484bf132632c471681f703de38c470d83fd2572077a4c9c96b02321ac446e498d8d620baa4aec89b063e030c05a8069004e006c084819d031635d248fc9b90a6e25aa47cc8cd0a6e2382245c5210915234e036806b1d6a12a475e488d87fa127218fc0c3016a01ac034802700360c7c4cd83630362247c300895d11a638843558fab111a068c0878ec511f221ae4358d7891f301b403384a9025e3262435c06900ce21ac6c348d3863e266c0d8891f21ee0c7c4cd81b1123e2574469888d02321804035806900ce009c00d810f1b0e35e4435c1f719091c1e14986648cbf0a4c32f431f80da019c0d8831f123e179c9eb898c8a7f1f847ca431f90d60314036806b00d2019c02e80290362247c2fb85db216618cc31f89a11326411c9e28859107e0c540b6881d258a234c18c831f11f20c3c9818689060a257410f853f197e088414987071c554c0e035806d0bb618cc2ee93110d1a263418282070c254b16036806b00d21ac4aa4868d05c1464e1889192a52b160c036806b2a09224644885b2a3f30e9495c46118c561842309c62b0c25469629694c6a31714848c551618c564b1206ac311269d010e06a8042a18314948fc508f80c24d1a3c2c0610f09412e0af91609e0b01847824a5f87be010403c4839825e4c0c1e98f731072005400290c091b7236c117c6d3045e493c84748db9042209c3d28fa514be0d32148c565240e3f1a145c2910516033a216d2950a522b444ef88db15f210b4aac8ae7234a412a94ac42d2ab24a5457388db15f2277c2bd84b115ba1a7428d9563061e0c4455b8a4d0312461ca26822d20dd558e216955915ce2b7446d8af90d3a277c8258fe315a15566291955891b710b446d94f98a5615da46dd4f9156e558c26f8ad115ba277c297854515ce1464235830f0656236c93954f993be0624ab184df15a210b429585770a8a2b9c28c8add08d612c424287e90eb6055c04c94f8aac710b47b0458d8b1a0f0aab0c04b00fd533e35694cea907178ca5251a58d3a2b7246dc7df0fd23ed43c984f9055e04fca4148d98a9615da216c975259e152446d88d90dea10b2326c64d2349557e32680cea28b15248a2555d84e648f2aadc331065e033aaacc5450aed3f360c78fcca7674ecc5a684d31729217642e92bcaaaf024404b8436aaab024c04b851097c32f045f0853117a9554e3438689020d55462c3839d0b59553e346868505b5553626284d91235552e2e88690aa931ac42ee55478b1207542d74f4581723d12aa2c6452a661982a78d4f1096e133457f55438ab215daaa0c39d08ee1272a9fc63f0c4954a604b9528aa7b0604183553b8a3a15aaa9cc0b3017e0a62a9bc0ef034554d62ab850eaa570334a95553384da09cc3125531809e0202a97c31510b13b662c285af1db254b602d85aca01f0324807552b81760a62a21c68d036e510a8b7c03322dd54a61ba80389b07369c64f812f1b0518e631c882f0f3d549e08f9525801a2032a91c2ab025954868d08bad0a6e2f22921c4a92485547e20f8430aa3b1ac454f8690aa373bac563538181d2199267fccff29c94dee9c0937aaa33072ca8bc2850465080e0e58202aa2b0b74a89c1010d21544653584c914c93b662c2862920ea16ba54fc2a51db12a3654f8a970a622a3267fd51119fd3b661538038997f32fc2548d2e9c5738ac2548ed88dd31a6c37452478d36491aa3bc2b728ed54460fc81ed19dd543e4d089870a6225c2a7ec955096625c2a7dd4fd29f554366898ed59daa07cc75f550b8d1e0b629ead3d516122c5c2638b34a7ab4f5426684c916053b4676d8ed1068a39c2a3bcb7f0a7a2e22a17d477144214f450b4243848650ba98bca290a62287a67fceaf262e33faa84c059021d541e07c80fb0d2154162f886a90bb9540ea808eaf03ee33fa7e2cfc527e14e8e17793a2aa0307d40ff8ceea78b4f1499746f18de21a42890c327224153fe51484cf16cd53eea7d8b16a9fb53f425b94fd09a227a2a77d4ef096e134450a54f5a9ea12dc2688a1aa9fb2c3426289e6a9df28242628b7ca9db53bca7684cf09722d6a719ce331eb153ee59184b913e553e67198434a9ef133426c8a06a9eb2e0c2628a0ea9e753cc26684b714cd53ce53a84c114c94ee69dc8b4d09822e0aa78cafd09822c32a1bc46d0a3250daa77cb851422130c5a754ed940612d450e477d83a236343be8234a9d72bfc556811913c91d0e0e88742a9d3416c20354e7817202dc1a046118afe1842a72cce31d0207cc74254e3866e25d2a70c6b10bb1)) (q (ReplayFast.packedGroup 6 0x271c26489c091f329fc54e84cb139923c626b84d114f12386296843891bb162c2ec48d38c664642466c51b1041230618990829113016ca94487389c61b123cbc06f2a063b523bbc43f094a1dda249c44506da0eda1b1c0fd270d0d461a886e086ab05ac88342bf8b0a18920d2c6410c49031e292935e80bb0694063805d12d60c7c44284d710d23f74466405d818e06c448b8885034a017418f83630a5e1bec15f892f092633cc1aa8904892706c42fc8916857f01740d280c70362245c1b182bf0a5e1bec442806900ce006c01486c9287a0d544b181df039e387215fc4b11f59031e0d2805d063e01b403480c7057e124c1b18ca50d9214bc37d835511120d541b181b1063e23842b0879702324d123cbc0691c710d5606180b506a9124e18f87970926230418f80c702321e5c15f82b5018602d40d182e910e6063c73848c1863e031c3cb8493057e0694035832b12ae227e75d82b91db51e5e25e88c089270afc06382b500d20bac71642bf818e0694249889f023201741b1852f0df60c54352829d057e0b7c3cb489f863e06c443c84e1257e21fa438d26d2415124e25880c70d4a124c784889a8fd70c54a034493818e124c08c895c8e1b14bc2b34493818e0a740d281190962017418f8f250e1a20fc41e83150f161fac37d852f23aa3e7a063c4930a5e0d8c06180c70aa206c40d2831f113e21a4462887111ba3c9441f87e1241647f4463489f8186031c24985510a5e0d8c27484750a4a13b4013801b2845124e0d2805d24be234c18f818b113e02d406181a300da009c00d88f10952124a478c89f016a030c0d188f9034a234c478806900ce384465481f705de1b0c70b48f980da01ac0348e0f09523992478c05d24be0c7c25f80c3016a01a403380270036068c0848d8291c301b40348e15095239e2469c1a510d221c244fc1a5063e0d8c44f889b10e212f476192c1108e35e4439489f86c6069444f886911b9227e18f84bf25b1069602e88d311f223c40d286b3018601ac01382ef24060baa0d2c4b1063e3b0c41e8f27018e030c2ab88e1034a227c08c8e2a91c312c418f869d00d601a448f88e105ba0a6c718889e923f3b0c41e8f27036201b403580690a6e1bac92383150c660b5c9bc88c4834b01ac29b81a50dd523c647c88d3096201744788971018601ac01391ad107e1e2c90192811199242e2c5919a91e325c418f84b100d601a44788885249646b448f829b10920b843d6919c91f3234c18f88f912d60d8c485899b125f009c00d84e1021d242e47c888511f225ac02e81b1122e4a6447c88d312d61b0c485491f919a0a744788e292751242e06180b5033a0c7c482c18b1d8923e67e4890511a6017418f806d00d601a447c86a5053a04640d8890b06c614dc49784e112aa11ac9058d7b18361f7c361867b0afa1772485c90511f2046406380c30aae0c7c034891f12ae38ba47ccfc9120a234c06380c30aae0c7c05a88f9123e06740348ee71b5204bc6c248f981860c7c05a83630a6e23e44c381a3121632dc0c886c31d89261e06180b505c626824abc2b505d5241618f889b13260d8a469cfc9018e030c2ab831f00da01a44698957120a3f2406180b500d2019c442819d1b05241648288d31f92031c061855700ba261c4b581b11f5a245a4c3c31f00da01a44abc5371ead234e7e4805d12e20c7c0348067113e12fc6c1818511a626e4761883f108e1f84405920b12aa479c4ab91e9130d234e0d88fad1261222625184a10abe384a0d2ccbf1d7903167d3815080bb234c35380c501862224355834106c6255c02e831f0abe12c40d28fc923ce264ca7e84bf1c523672469c31f00ba361c46949059f1a0c7a460c4bf11350176444805d118224141b190b3258a1abc46e831f018602d4034898ca58b222402e8905018e030c2ab836311820c7c05a889b034606441778e72a1670174482836312d5241602e89050d5225aa4c6c89b03460ba4a5c4905920a017418f86ad123d2416444805d11821aac18f85370d4e238406180b500d2068c4c98191023238443608e1491830c7c48283630d4e242c29b88f080bb222402e88f1111201744c6831f0d3214dc48586af11823c2614e928c80bb4c844c6831f0a3e1a6418f86b910921eb41a68847101615ac071805d069209740b68441107e1d4c8c081b10e0139a6071834c9c5323c418c88cc931b2224714898d0dc602d406181a30d66031c03480670aae39a41748e2f266a3442734c98d01862224359806b004e4ff418a93a29c530c7c444869910e61ae44238d7990163f324c6c889016a030c0d1831f0d32031c0358067131a1abc4858557113e06447348cdf03e641ba4c6c699063e222435c8847101602d406181a3131a3f34439498d8d660ba4013801b02123c22444c31f131a35e435692c5111225c44c3889f08de3c948be883d027e1fac7cf8d7f11c1222685992c51af20c7c4c686991112221471486b89113222496ccf251c5338a442348898d124b644445311881e188a96cd3fd22fa0c5409f92d8a60706c448b50b3a1662632962c31f131a4b1425884bd09a64c6c860839f122d4b1634392c50a4a263435980270036042424d942509d94b163568d79063e2634962806d00d64c0c4889311248d4c0e036806b260606c49238917262318cc9bc53038d321ae441f87e12415) (q (ReplayFast.packedGroup 6 0x31fc04d824f0d121ac49ac424f8a26217c3e7809b062a31fc12780bf017a02cc00e8095005e024c2f18c7b0d1a162c9ac91850522388436381df2aea3df414c84f3095225a44b3888711ea256c31581890a3641fa279cced19ea07b468142918b16025c0488087012a024c4dd8983136625bc25284ab095234d46418ccd19fa11141b6860d02c613cc6a285cb217633d44cf826119020a4263dc09b017e00bc2f185dd258a178c2ee809b18fe55d43638c7f0a26217c4dd89832176267c2998d108a27026c18a8c7f012e024c2f1926b217631ec28986870d161a3c2ee95750d8e26ec4b7899f240a254a63dcc7f217634b23e7cc7f018202f43e790bb0aad217e63f95768f9f1f3c05e802d024d1f3e1278097006200740498ca7197a32e427a844b06da10443e59023077a0ee425083c50796321465d8cb50f9b125c1d8409b98fe093c03280970122021c04a80931a0a34249338cb31a62382c42f8ca718f632bc65e8cb909ea112c1b6841104c61f3c3e687d10eea1d2c39681670136004c9c44c8180ca035c8124c7da0460ee24b0c7c31da9217e2f186a91a12499c6598091005a025442f8c8319fa098c4b087bb0ee2487c676900d1941258604b8d3506da11140498ccd0122320c05e80b3006200742f183b9078a0f2c69183b11c62331c0d1814b19bd217e35480970062007404a844b0952217c67d826318fa0ef41dd8369078a34741d8926b1c62258263ec097012a33ec0488c810f761dc490f8ce7109a326a42fc0910126217c3dd874719f2330c63e80f302cd33e604a8093198203cc67c4cc390be408c225816900ca021c04982631a4e409c06b8cca9967025c0498d17198634c46598d271a3134c604b80910d5200c400e85e31a5a534c718929c9a5b030405e85569a4f0db422284f51a7e217a682cd051a13024c04a93bc9a0b341466382e69a0b31fc4dd809501264ef446f8d05198e2422682c3191a09331e04a8093198d31fe63f89749a03025404983110611331e187830898ff178c63f8cc719e626cc04b809519ee342c323860d1a2933e604a8093198232bc67e8cf190be42f40b34cc78bc6191c05f802f202a176a63fc6ad0b163a6a127c097012a024c2f18d2719f2331c1278d0919e21b7c88f93831366183463f8d310dea384c293898299e33404356864719e134066808d2d2aaa55de06080bd0ab134b605f80bd012a024c343868b0d1e33c42ee95770dea34b2abbc093012a0c32abac0bf017a02540498d2d85864d62680c093198e025cabb4cf1812a33e404b8d271a62175c306858b136531fe85d8d2c849f024c663809118fe02f400e8095005e178c6788e2103be3394680824f2296052c66e4d01aa7207ec6804cf1817e00bc0f58cf1003a55d2696c9bb018202f44cf85571a5a14dc4b755778a1e384c4c1557583e2077c67251ff89c247faab9c6df074217f421c85b5048e19927f3c5e71fcd513e320944f03494d7e2c1935e912314b41d488909b3318ac6cc48138d5a204aab8c51f162108fe188823f04e20c2c0bc80ceaadf1b5c94bc5e7252d55b628f8bcaaad7147c28d8b26aad312c473c839f26f5559e01c81472709559620d85430a15445e04a8097222d4f7e1d793deaac716240ea91d685430a84157555d8a3e2082a9ecc092a7a31d2a9fc6930d2e13aaa9ec3d318dd54561e98c6c9eab14247aa550f8db610e2a85c43f08c1541634f8fdb27d153f60e781cb153152fe0e586950d2e52faa63d0110fe152fe0e78a7aa5b318bc96c54b984324832a26c0dd14bd3db63158f6ca7832e749e08bdaa85f1334a17543d96d24f045a5542f89a62e4a845c6950d2e422aa11c0cb1ebd4cbe319932ea80f074451a53fda33a19729fdc4d114314c5ea17931714614ea635882e0a747162c31253798c8219729bac5211f854d7e60d85e0a69f073470c5347870214142135345aa0e00e299ac69726430b6416e817d2a2a049a98dc32b06c14b660e880469d3719442eb4ce999d20f5c74d52c5859607aa94dc5f529494a5e0e78046a4c303ac0ce52598a5a0ea424c51e98c8e3fda8cec45b2ab945de22d845322c5441e0bd953c853f0a7c15750db80be036c12c80b08e871a6c3178742a1671a5c29286e0a10714cc99750038a4605227f1c6df04a13f7e34d8f349f3f086418483050d1a040c9c386289f1b162ca9f4f5781ee03ec2864ee78c7e458a76dc6872a153b560af80e10e5920c62998f271f6a20c43734e798a5a127a732d331256138e629088209c63137c3624d939ac2364c0a58da69c5f073c0e58a4a915b22b40e889449c574a6c0674e29807e01e2687cd0f026a04bc7164e1d81e6047a70bc5291fc5384e69684f51a4d383e70183d31bf136a627881489b3b0d3c3704d8784ba400a6c2c4a509b535c601e80789ad305fc0954cbf811a022c6b44cb7888611346b847b78f6e1c82654c04d0b5a077a652c58327f5306e0dd827503d52cde0fe8c8c9373063c0c589e8934326847ef8b369343063c0c48a3093370f3c86d4993889e110c2b2498d889e18f24c3c42322d5072629185450a19011e0e48669008d07260e486b692e314848bf496b8a6247a2385c70b1d85258e21e846083c3016c0f0495d83d207624abc51f252d255625e9176925f14a49ba491fa4b219a43339454920b49847e348f191e2) (ReplayFast.packedGroup 6 0xeec3c38d5d0a720d446b1420f84ca083a67cc26d053208640158cf588a64d1a673cc1b19bf0b0c6aa4cd79aa20c046a44ccd83da35346af8363889a038c1448d6503e631e47c490c91ac2352c63f83cf0fae408c1dc83bb06da1e1c2508d5d06c6358a661c4431abd32f630186369977174c2df8d4f197307d46b24cb59ece35721b1c15d02b635241b18d4686a310fc65a825f087e18dc31d86030dc632e40ac8c0d06ce3d9429385091a9205940ad81631aae352c6a3827b06a20b441a047878022097c071843f00ca1c02144c25f01c610fc03283d103fe07d40fd8c791aaa353c6a690c9202e352c6ab815f0512484c008870085131e1c65d81fb1a9a07fc63c8d552192352c0fa8d4f202e355c0af80e304be0a24110843f00ca1f048118803204e3d8c04686030f62354265dc1ff03ea07ec63c8d551a9e353486490171a960d146ab4cb98772408c65bc7d7295d32d63e38cb38fa652ba3c3c3d1087e1e1c3ee94ae824b10fc6af4071889a0234134806307721eec3e0902320123c4c15a8071195e409a038c0d900e2352c6f380f1024932be0ac812a8ecb1d946b2896183e2431c6a647658e0a0f148ad8d5907f6356c65b83690eca456c6ac80ed011a09a40318f13089a0da415a8ff11a9635548038d5701060f141dc89611abd329e2de926499434f6c90791f2993719343304c95992a34841e98ef8992b0f1c1e68d38991f13642698a0a97e7134426b8b92929739c466b81331c2123e678f8af691e30c444a547d991e223e218bc0e100c204c42b183e708ca1f5c3e987d9203a20343af9013062e2fca643c07b08713216027843899070574252812098ff10fc4cd4c7baa2a31ca60fc0d320cd26ee23087d50f92104a4cfc99f13671a5c086499f85261a4c1778c28932f037489a4991896e2d5a4bed05508c125e602a908a91bb1aa431f88dc92df406c7828969802a0eda4b3c95b1d223afc0f78d1292b7256c0fb81f119c5256e74081fd19dd254e60d8f8c92973df40bc8304928b540ca8649219cde4c7c670491da886076a484c9091ca207dc668490983fa07c4669490588da46c427b48cb83120d32456c1911e0e159a44ac7050cc91ea607680848e0b03b404141e1876200dc0f0460f8a564422304c63f0cb90c2623584b7090908a604b809501260c2418686df0d1e1442012c229004a025c8d285210a3e42ec49f402584521ea40128705112a24743078608912b145c85d89208e0b08a43d48025005a00742f28609021e183c85d88df1322145c4be46098122024c35985210c1249ac441954d09d6364a304c51f0a3642ec4bc4229804a025c304822911be469444a85e510f908a685d80250c12007401681090f5222b46c580b30122232c482818b1152352c11489090e0a1c8441b8f4d1911242600e802f0b2a16640ef8d94920b02547c689969197251401248ad804a42ecab4489989ba15ea304c01d005a043c4a587a9004a02546c5890912a624147c688990d9e182441088511f86209c41f87e7053a3e94a3e88cb05660804456495381261ea4048801d005a043c6c980250d6642ec274494b92a600943d4801d005a043c88b895b1133252c268889892b724246c586cf0c12209c7d294110565254e01287a9222e254c8bf894a92a70074016810f128b24246c586091151242604b80910126368c6c84905912a13444a248df8a5a0ea4aab47a9817a02cc85d819c8d8f399441a460fa4d600b400e810e804b4a8c012860f018200c4a2e83c28c1f191c88f86c72176183c29380c1017a025c04995348c1f26cc4cf89bb018202f44c1855512a611b4299890912b61b3404b802d003a025404987a906120c2c08888df062a0a6c35189050c1e37f24adc02d003a02540888dd09213025c04886df08691e5e1f583e51bd11b1e01280c1012e02447d88e4908650af61878852817f1a2434685d68137147c60f402581360af43cb86ab004a178c05f86c6910f49ec6c4485f8312365205fc201012a024c05f82c327791e5e42f802505c902fe05f80b3003a00bc14c879690bf178c9504025804a02f406080b3017e178c7108e2b003a02540178093198e0cac9ac86890d8e0d4c42f879783b207dc0ff81fd1cfd0af604d81fd03fe07dc05f80b3003a02540178093057a1e5c9de82010532076473f82c31d091e5e04d81f703fa0af406080bf017a0094059801d005e178c71582e70f2e3a0414c81df110e340215ec0931afe331c19588df062a26ec14e86a3057913e623784f891eb063c49e47a98546214a100c09501260a8c7be409b81360074017937703b2026c9bb81c711ea178c2c1954912ce0a044ad81e5012a024c8358969121208043b587a9068e0c549de49698bc618d42c195490d62025c0488087005a007404a80930d8e0b0c160921b091e043c64a8c79191e326464d8c87193a0594131844506da32024b3c95b0d2a02f40598091005a0254049937724d23f8c80693431cb523d604d85e311ea48b24adc0b3003a4e6c03f48f5818202fc05e8025016623d46808e2b110d23d6a9c802f198e4144443485f8122025442f4887817e02f404a8093261e1f3c356935890bf0c4412847cf8d124da2289cd4d0b363562279c5570a46144204dc09b016600747a64291812a024c19b93bc849f025c04a8628813702fc05e80950126)))) (q (q (ReplayFast.packedGroup 6 0x3643954075817a35942e08d670b8e356c2268c79034e01d46b1818102ea04820d3c0bd1aca03240f581b31a9a35540d385f505cd069e63c8d5503f2354c1af83530243069c6a540759ab612a46b38159056a048439c87c31c220ef403a8011002a1e1413582650a26355a05ecc7902b20324606898d03fa07fc6b18d4d1aaa354c9b982c705860b0415a82c91a8e355c05e8d4b02de49146a492270476404c7c687310e6e1d1c3ce8167028242546ae84f128b6359a4c6c17f02ea351c05e8d4a900335340fe81f91a8915062a08d61246a04d40b88d4a8a8315046808d4a8a83032c6618d051aca04bc6a38d550d8639bc6ad80d902b2017c0be8d5704d605dc6a4808b0162200481f8803204e408c0bf8d630dca26343018541078a0ff43e3c7c7077115066b18d4902b2032c27684eb0ab64d842a084f51aba109c1ba8477262539be1fb8e49078613b4275837d0a521272680ccc300be05bc0ba81731a92358c6ab8e8504d61b946804d059aaa03240fb8d4f1a0a351c1638e6e9a0b04bc6a580611a0a3a1606e8d5e9c2312a41dd4d0582e6355c13581751ac61b94227816f1a92340604581590e55069e05e8d6518f203646ab81590192017c0d382b526e6306c6a68d510b8e17046ad8d67089a34d438a8e2907a6357a0d3c0bd1aca31e406c8d57034e35340fc8d530cb6359c67385c71ab5339e0ac826b089a339c2548d6302f63524913808b0f09339e782901f102700441de41a7817a359463c80d90366171c6ad85c11ace11348af92251ab102f663c80d9019202f46b381fd1a9a4dcc2e982b51ab60f644098d6302f635247ba87391ee61f0c38b807900121c8c6af40f383fe354a05ecc7901b203cc6a4817b1ac6113c0d381590192030c05e805f181a07f46a68d5503664dcc40982b505920b046ad85cd0d2204146968d5921024954a92871090270364254844b1072357a079cc7901e606cc40940f3834e31e466180f3011605640648726834f31e4135825f1aae354c0d3881383fa35320dec2b503d5069e19a8ffa823706ec6a8808d036635346a38ce704f612a46b18181034e30346808d05037a357408d8d5e837b02ec0f481bb037a09ec0c0858f1c22204c868850926b1384631293469a0b35346a384a91ac6069c01780290042033c2298d5f1aba046c381cf4d18f1046e1b68065007e421c25387bb02361c0a680c1b31a9a00bc01485d31a0a34046ad4ce7837635440d98d4d005e00a41328d6719ce3d746b184a90ba6356a673c2651a0a359a289cce71aa100ee076803b1e990c5e63f87dd0e7100ee6a385ed1a9638446b2803b009a013c28985b51aaa0b0c6ab8d591aca357c1ee85ed01da09bc041831707f2356c21f836907721eec3d9838e862f357c6a58d65004a01ac6b084050ac604c42e983c11456224c6b380cf0af2110c0bd83171a9139fe1e980dd087e019413792f71a92022c2e083b91ace408c73782d11aae09ac0b290269cdf07ac019812899fb03bc86a42cf80d60b3c348902f02023c7423f482d887a0dac20945ed99fa356c4168d65219235342f68d5e99fb25844168d6501d6355486480831a9a0fe40fd8d53256a0d7c1648fad05dd25866a7882d1aca33f44b08d529ccb196c6a94d459a8a354a13acd5f04ea3544046826f1aa609f46b3806104ae033406480e308861cb4392882f0e8e18dc31d860d0dc61b946ae8d630ab213c42848d49244e050272dc16900c20ae400790272066048e3b0801303cd003e006800f024538ae13d8e13999a353a708c15d02be351c1688d569a0b17046b280bb016e02e40598e1118f234fc6824e118b8207f46b24e0b81fe544a6fec3532135379e0978d089ba3110484644f383021bd430f84f30ab1368e6aa90171a99364e07683fb0cc9362e3eb87d3203a549a6c4c01d012e02cc0128d5d1aca01fc6af83fb0eee356a6a2c65b1ac934fe03380ed019d34e60af825d101934d60468263204d32ee21f843d0882110c6ad8d5d1ac6359c04b919d1976354a698c1ef1aaa0b1c6a74d2da05e4882693cd55058e351a68cc0e3078e349a3bbcd170eee34646a94d278fae258a4cdc65b1acd1dde6938d6322b6356407680e1087a4cf47a68d61003e266c3eb90230eee41e46a34d2781c210f42b0845f0fae408c24984a1267a358268cc43d01c201940478cfb1a32358c0b0908c9a3334640ae815b1a8e348697b8d489a3333ec032808f087a038439287c9101a1f4c68c80e118fe358268cc4031f1235346908d5b1a32156c80280831ab202dc05d915526b534862e392aa9a3310f43e990051ab20f1c22f4cfb84b6097c67d8d4e9a2f0f1c6ac804f078a0202689c0eb03f231e2688c3531aa934260968d469a0b07ec6a94d03878602ec03f4d019eba4bba67ed0c903da353267dc5c11acd20b607585f7010520661af8d548f8f0da46ac45ed83fa07ec63c8d531aaa1f1c6b08f4b1ab2431c6a685ed00ce00948ce8d6306d20d8c21f835f229605c46a384a9076e1eec3d993548bdb1f1c6b08f4b1ab20da41b18d670512484c6a987c1218e206428985ed0d6641cc6aa47c78bc603ac1d984b10f8e101404147c7809e3d3a3c3c0e308c90d8e1e983cf078e31e46b08f4b1ab10d461b18d4f01c61f1c3e9882d204611341e9835108c914e61638d5486a30f4c2268723210e) (q (ReplayFast.packedGroup 6 0x7ac05484151ace09ac09044f387a6345c63c4415882a11646ad84551aba0db422d8d631abe02a405780f1006a007c013802d181a17046b283d107721eec3a3930702ce105c0828d48882b00b401380a9006a007c6069307082a105e2e5954a882b00d40168027003e4c1c05480f10026040423e81051a8e109c6a48d5d0ba6356c0558cf12202358a055d2f90f620c32054c257004e00b401980131a9e096c1308d531aa202a405590ad043d02ae6a782611aa2099c6ab8301015209a46b380130156358c37a84f308fa1562055cd4f04c235441348d670c3e357430182671aae0c046a480af01e213d40b3874f0fa21052054cd4f04d2359c22a8d5d08b2356c1b6845b1ac6009c6af82611aa2096c6a982671aae02bc05580a901e200d400f802d260e0c041798d4909ea059c3a4874f20461f4420b86031a8235340d48019007e31e468b83b89b2f05b465782c51aad36260b08dd09a6318346a8401586821b8c31d400582d20184289812f000a35a4388871520221cbc08e800d002a34c26b4c51300f20f4c1f58d5b1a8b171c6b2400582d2018428980030012001408e8739203a1f0c698c7231ab6174c6b3844304d6409a690cd5702d2351c0b28d209a23004c0934cb59ab60da421f83c50772408c3eb8f2a903335646ad8369087e019404b83c50a26004c22988191a9632d403380ed1a7e42c41388d511aae057c63e8d34996b025c65a8d671032352c6ad8d59078a31e42048d0186d210fc032851322be0ee409787c31aaa351c73f8d6925ee353c1628d4904d2355c0458ed49033004c2f680ef080e15c440c81a2996b114c00982731a7e365a233c3c50ac6144c2334961887a117a400c459002609cc69f801d004a45746b24541811e32d2132c27f0bda352c033801301da0d4c6c4955f0681069e06c813500f1045608a816d02c2355c6a58d110026452a08ac44d04ca023403285130e5a1f0c1e980131c22351c093812b054e0404698921b26da353205ecf05076d01d688a837b06e610ca009c07518f2004c1e281a71ab6032c05b80bc80eb004c6af81a71ab6032c1f483df10023582009cd5f034e356c03a8d4f0026110c6b3811518f207dc18bc5bf1ac9056652f8d58822b357c009843d1aba069c6ad81151ac20fe47b3411580ea353c6af80130882358c0c08d5702fe351c0ba8d4b02f6489c28985630262456488987388027357c0ac89611a960c5c63c80131aae05f40bc81811a8e489c6b18541022a3584251811f1a021ce208ac31718f2069c08a8d5a8a83069c6ad80751a9e02dc0988d6107f2433c3828d4d03da354a009cd5f0a260c5c63c854112c2352c03a8d4f00c6056413380131a8e05fc6e88d62802701d46a780631abe144c2a0815904ce409c3b081a71ab60ae40f38013022a1e14682c1311ac115066af8513034e356c03a8d4f0196023c04580a91aba35241bd817702f205ec6a38d571ac6396c25183c307f2358218bc9611a96357c28980751a9e0c5c0458003001a35240bb81791a8e355c097900b22b10c5e03a8d4f0a820c5a680c7dd1e5515062a08d6700ea353c0f98e648a83357c28981a71ab601d46a7806302b2032c2a08269204e1c5452f8d5919cf0dcc88749619abe144c03a8d4f02b225840b8816f02e631e46a38d49244e355c045826705721e140f981f70a82320e6a9899b1ac9144e06e80e10a250c5e0fb8d64834f357c03a8d4f00c605640d38d4702fa05dc0bf81711aae35246b18d4b04ce022c070831718f20f4c6e8498d80f200241dc4317862e2632398c3c722390c5e6af81a71a8e05dc6a4808b02b201d46a7806302e2352c070817d1aae099c0bf8d63078a37420d3cd5f087e01d46a7806302b2069c6b083171a96038439884a91ac606040bd8d571a92489c13382b90116409c3c29023025e31e44c687c7878a0ffc3e347319abe0c5c6a580e1087e01d46a7806302b202dc41c8c790e62355c0bc8d490116320c813902307760f140414c839abe0c5c6a587311aae06046b18561087e038403a8d4f04b6354c64183c51e7e0eea641cd5f062e352c21f80e110721c1463c47319abe0c5c6a5843f01c201d46a782671cb50c5e6af843f00ea353c4b0816f02ea05cc63c8d491ac6355c06e84a91e29069e6af843f00ea353c25281a71a9625840b7817318f235246ab80dd1e29069e6af80e1062e04c403a8d4f1906069c398498d816e020a400ce491ab11cde2c5861f0bb11cc615c8d5681b7037c06d85139a9617b463c41a782b205f40bc81811a8e489c7028d628243337c6ab4115819602dc1fc80bda64601fa03ac0b70192045403a9305017a349a08ac0bd1a8e02dc064811518f23d34010853903d5045605e8d47019215046b38d5510020b1c9b940bd822a0ad405e8c7900ea150409780771ace352c0b78175244e358c2e98d5b06aa12a422587390f860eea08ac0b7019207ac01081b3022a3d3463c85411002359a08ac0c903d6008405b8f4d00e902f62f68d4b016e02f42e085c71ace356c08a81310106100c6b04115816e3d046ac82b50bda352c6af844d06d203841e38ce70772355c3df817903023dcc91383551ac502f608a8d650076354c0fd90c51a9901d605e8d6518f2017c0ac85c10b8e359c6ad844d00ea351c0be817702fe05c46ab8d491ac6352c13586e50116) (ReplayFast.packedGroup 6 0x2c46a780f10f0a079c66680170352354c1dc8d4d078a01dc7a18c78820f029c6ad844d0162353c031813f1a8e058c0458061015203c460782b5054e041c234874f207e1cb43c2903320121f0c2558ccd03ce005c0d481af07721d9c6af807707a208122eac0a70f7502c601980b104f60f0666f81ea81e71bd486840b18e9e02c46b285bb0b8203cc0538d5b1ace1134031813f2aa6351c0b1808b00c202a40788035003e009c0168033181a1cb481987c3095212946b18d610782354c828933d1abe0a9ca8e82db18f23c74361908709d635741fe88188783355c0588d650b82359c2dd80f3014e356c2268159814e356c0318d470116058c07880a9206612946b084a91ac6018481f879d209605641904167814e356c0318d470116058c07880a9206612946b084a91ac6018481f879d21f2412c0acc34321c6352a079c0a71ab6359c22680631a8e058c0458061015203c401a803300260ad43a58d5301b607ac60d8725207e03346a88747100605042788625084e357430681670c7a453c6b140b19aae029c6ad812500c6029c09f85e301e609f43a785cb1a8e058c0458d5b00c202a40788035003e009c01680330026303481f80b10f3a3dcc38183551ac6116c19186e30ab211f4a8e81ea81e7554c05f85d70d16041a053c3c118f2029c0318d47004e00b40798d4f0572355c0ac816b02ba358c6a58457247e119a0acc0631a8e029c0798d4f1aaa0ae46ab83c118f2056415a8061015200d400f8027005a004c60685d50eca354c1a98d5f0682144c37186ad260e07dc6b285b90b7e1a446b381051a92022c395476587821d360f98c788bab09c4233c1f31aa503ce1e08c79014e0ad401985c720a203cc6b243c1814e0ad40318d47006617b46a5815d0782119c6ab43c18baa009c016801307820fec6c98d65019e09c413d8d530ca707d46a745d5806a007c681453981760f0a0acc53902b2355a29cc0ad014e0ad40318d470066119e15c8d4f058b09d40f5415982b231e421d8027005a004c23380cf04fe0b12233cd9300ea357c2208d6282b310ec05382b5005a00cc0098467017205646b281ff03ee354c8528d4e88cf07ac6a781f71aca05662df82c4814f029c22b8d6300c6351c21d816b1abe144c07880a908a235740479033094635843c280610e5a1f7481f8803201211646b380bb003e0f0403f8c79025e35546a581591aca171c3618d4f09da13ac71381ef0ae611e46a881f31a9a12749b18d5282b30fac23285370c75029e01a83c308ce31e40538d4f02b2354c0ff8d4482b31d3432940a788ce31e429c8f730e2e07cc0ac8d53014e194a233c5390e721f742f683f91a96357c2338d6082b3018c0fb8d6507ee0fcc91a81591abd14e60318d470eca02b40ae86531a96354c2f68c790baa14e23b2c7751aae018c6a380f1004e00b408e876518f248d409783f71a96359491f87708eeb018c6a380f1004e05a408e876518f248d409783f71a96357c6b28cbb0ca61dc60fb8d4f0ba6198a3b2c5ed07f234146a5465380c6351c03080a90eca09bc138826d1a9e355c6a88169011a194c3a790268e6b1cd4713476580c6351c05480f1004e00b40098c0d019e34fc06880ef1abe31e46a5812f02ba04743c28f730116000c38b8d4900f2040c08283eb1ee235922eac0631a8e30340b5815d02c6358c6a58d4922d2040c2ea474d998633c23a5c26f0e0700cc0de46538ec2389a20ac1ff1ac90b166618d6684231d343ce8775035a0ae49c4828521f1018e16280631ace09f46a7801f017209cc0808d528347068c6a5410183e61c0a031c74b058a03f46a4808b020203fc0548c0d082a354c136826f1aa2353c108876518f207dc6b286531a9e018c226874f0e49084607e8d49058a10546a9826d1aa209bc6a781ad0e96033405480f1006a1dc43a382110282180c30684f1084e357220ac83b1a9e3554163841490770b1405c801f03e633340fa8c791ab620ec6b2474b858a033407e8d49004e00b40ad81651a96355c2f6923f04f631e46a9853983e6353a162c02d195e14e46a7810101fe30346a08d65058a194e7b88d5a858b00b40138013195e033c06886531aae14e46a7806301fa352404580a901e200d47028d67199a11346a98d3f247e31e46a58d5f02b63554058903f094e0b141a9874b10063574a7381410dc613c431e8603084d381601685391a9e32bc6a08d65020203fc6068ca6995f1d3c6574cbd88a63572657c6531aae32f46aa82c5195d32f621d85391a9e018c07e8d49011602a4058903f0e96200c7028d671cca114c65e802a9ccb03f46a4808b015210ec29c8d4f00c602c43a59027204602ec078801f1aba059c6b184571ab6357c1b69087077231e41e2807e9c0b03c422d84551ac6059c6ae4d41802607d40fb8d531a7e31e23e8d2b9084d1eee0928d5a8e9f144c6af46538026194c358812a8ca703f418a810101fe00cc60686910b160c3497c821e8a7314e43a745d58b9a17543484415802604aa054c257006602a40f587d11ace1eec6ad8415015202bc0788013181a0ad415385c10ca2194c20b8d65020211f46a385591ac60d5439c87c31c220f446af47d18152095c01981eb04d61f446ab47bb81521eec09080a904d633c62e98d668fa3337c05447bb8152095c3a7c03303d5105605482570066))) (q (ReplayFast.packedGroup 6 0x4621f815d02620f3c25280bd002225ba03ac1211aa633ec6af85130bda352c01d8d4702ba018422180751ab604046b0813118fe12946c541019ab604046af40bd82620f3c05e407587f615041fd80751abe144c221803b1a8e01840908d5319f617b46a5815d08310486382915b1ab2357c2f68d4b07f6356c65a87771ac620646ae407580ea358a083c45504e634fa05ec15d094a02f206dc43f01b5040621f933d200a04046a98d5920460f1c65b4101887e40146ac80db878e428a058c5ed1a9610fc22d8d631a2e15843c340a9825e349a053cd55000b0ad416382c31a8e00146ab40638b0a16ca01dc00f1a21005e0b08446802b0b046aa400f814e356c0928d5f002e359c01d8d4f001e358c013802d002a352c2f6919d08ce31e200ac0171ace041c3a78015014e356c0318d4700c202a4078801f02ba20e480d902718f204c481181ae802f1d3c00a80a71ab6018c6a3801f0162354c6af80171a9620e47c58c78802f005c0078d63004e02c46a98d5f002a018c6a3803b1a9e1d3c05480a71ab6396c6ab802d0bda48f41ab836318f2114ca95938b03de35743e08d4d100608ec69886368163029c6ad803b1c25005e00a803b1a9e029c6ad80631a8e02a43a780171ace396c6ab82711c56354a00bc0150076353c0318d47015203c413f82791aae35440b482b9218500563a780a71ab6018c6a384a51ac200ec6a7800f1ac602c46a48027005a00540ae81691a96355c2f6857118f2005c0f98d53247a0d5c97a40178ae202e406690e5065e30d200ac03b1a9e029c6ad80db1aae0054138827f1aa633346b34015802a041c0808d66802b018c6a3803b1a9e005c6aa82b501b6355c0538d5b094a35840078d6300c202a4009872d105e04846a98dfd06a600546b3412183da07cc0fa82a71a99005e0538d5b00c6351c2528d61001e005c6b140db814e356c0318d47094a358401d8d4f001e358c15c801781b604846b3810708b6018c6a380a901e21e1403090270ec2408c01d8d4f014e356c01681e71a82005c0d48d650772353403b8f8918f1048606d803b1a9e029c6ad80631a8e01840548101204e408c3b08ccd03ce354c00b81a9077235346af83d3218e31e2080c0a7007618cc0078d630162352401a8027005a004c046808f1aa235742298509084e033c86886212795036e06d8d53017200ec6a7801f0201036e01d8d4f00c6351c03080a904da354404681e31c4d00ee01d80631a8e09ec6ab816904e900ee0588d49020a040c606821101b6357c0538d5b00c6351c0788033007631e41e983bb0f7e3dcc0f582b525ce048206dcd5f001e358c0588d49014e356c0318d47015212946b080db022e09946b3803b18f204bc6a5857102ce129c6ae4265816235240828103181a105a06dcd5f016235240828103181a036c63c803b0423105c6b3403b8162352408280a71ab6018c01a801f004e00b40198c0d03d654742dd8d6500760a246a940db80c6351c6af874f015203c401980db0e4e05a46ab8033078106f622d86f521c9059e2298f5481b7029c6ad83d3001e358c0588d490026023c0018d5d00f2114c28487190aa21f74842400f8066003c6a780db04f606f40318d4702d6029c6ad84a9015203c41aa87390f86059a06dcd57014e356c07880631a8e036c1aa87390f8605ac25480a902cf1d3c409903281b7003c6a782b500c6351c0b580330589003e0318d47001e0ae406d8d56801f029c6ad80631a8e05ac25480a901e21d3c007903281b7036c6a98167042214bc00982b51aaa0d4c1a0946b05d908460538d5b00c6351c078826d04e235446ab82b90e6a0d520b3c0db1aa6018c6a3816b014e356c25480a901e2004c3a781072066059c15c8d4b1aae0d5c8a541078162352401a808d011e35440838d5c82cf036c6a9874f00c6351c0b580a71ab612a405480f1203640cc0978d55056a0ae463c82651aad036e0318d4702d6029c6ad84a900c202a4078801f01b607cc63c85ed1a96059c80d872d02621f0c0d7cd610f8e02020b3c08d1aa202c46a480a71ab6018c6a380f10602355c15c835502b31e6c8b3410788aa187c0a384268163029c6ad80631a8e0184054808b02c602c46a782111aa6036c0838d630952112c39687c31c220ef41e283691ab207cca988c78820f029c6ad8125020e359c0ac8d570dea00b41088d5302ce009c00980db035e033c0318d4702c6022c03080a901e21c943a3814109e24342153cc791f1235920acc2111aa602c46a780631a8e0ae40ac4211820e359c0588d4f00c6351c0b1808b014e356c05480f1004e00b400982730e9e06bc0678d3f01de31e46a58d5f025e10fc6aa92430f0a358c15a82b91bfa355a0d7c1071ace018c6a381630116029c6ad8061015210ec22a845b0e5a35746b18d5f0f860db425484f3076d056606d85d502b1059e06d81071ace02c46a780631a8e058c0538d5b01e200d400980cd04fe09e46ab8d51057208440b38141089611142788d631aba109c32b8558820f02c46a780a71ab60a9c08380b11a9e018c6a382711aae0ae43a781ae820f1d3c0538d5b0162353c08382a7999a354a083c0631a8e02c46a781af1aaa0ae46ab80a71ab611340b180a90116018481f8803020e004c6ea41af814e356c22680631a8e058c054808b00c21cb43e1903f2012) (q (ReplayFast.packedGroup 6 0xe5c898412586324f6a091c5e717b904860c08556823b0864314411b8072164c10e8115884618a2080c5210a3e2e5a05ec6d1286d02be346868505b102b6220816d101902a60868e3a814f03dc0a4407581be0402038c04b228100ee070913e802b149c21c400f80aa54a2006c4a91c0100160068005017602e4059800f1a9e096c1348d411905003e0078d4b001a02bc03a8c790076355c12e8d531abe029c00a403b801a02bc01d400f800a03bc6a9800d04ba355c12d8d4f1a26368a006c00d024a356c00280bb017202cc0078d4f1abe110c6b38d41062d003e6af81251ab6110c678400d801a003c6a7803b99be00ec6a3800501a202e403a8c7903d63ff46a681f903fa354c6b280ef0b8e357c6a58d5b023620e2007c00d0076351c00280d1017602e4059807518f2017c0f98d411aa635940778d5f1a9604bc0ae8071101a409c388902314be003c6ac80090e46339c6ad4071811a022c66b400f800a034405d807518f2297c03c8d5907d20f4c6b08e491ab5003601d8d47000a034403a8c7900be355c0b4800f1aa603bc6a5812f001a353c15c81f703de35940548d4c801b003c6a9800d1aae005603a8c791ff6353401f80050076351c0778d4b025e357c0b480d100be306c6a88d350e2a35a2007c00d00ea31e40fc81f3001e35340d98d4e801f001405c807518f207cc0f58d4e801b355c0388d4f002a00346ac8d5f001e02346a881bb011e357400280b51112353403a8c79015a07e46a9400d802a003400182b50076351c0b4800501a201d463c80bd1aa603bc6af8d4b07be04bc9298078817b005400682b50076351c0b4800500ea31e405e92331a9604bc0ac811c817b04548088075017a31e208ac07518f20f7c65940158076351c0b4800501a201d463c805f204e408c6af80ad002a354c6ac80bd83fe35942e380db1ab5005603a8c79000a02d4059800f181a02b46a98d5505820b2400a80b1836634b2056c00500ea31e4077812080e30ad401d8d471aae05a400280d100ea31e402f807103de07dc0f98d4d1aca354c054c0a9204e048c3c240a9800a357c01d8d4701a201d463c808d001a354408e93631ee6356438b8a5e80e300ec6a3800500ea31e40978d4b01de119a009c4bd09922c32002c0050026353c03a874c80270014009827d2071004e6af800500ea31e420a800500ea31e40098c0d0b8e356c21f85c10b8a16ec6b3825f03f235346aa8351202e4dcc163863b0c6e355c1608d470c061b9434881691ac6129c6ae84530a0a425a00ac1f91a9900166a980a91aca001400a85c71a9d00566af8d53000a01b400980bd002a110c21e8d671aba09cc04b80ce802b354c0548d651336354c00a8d5104c2357c289807518f2017c056808d204e1d8471382b5017a0014036800f002602c46ae8097019e09c40388d56816300546a882611abe144c03a8c7900be02c4056c0bd002a35440d68d551aa6001403680a91aca004c0568d2104e20d4c067865b0532025c6b382211aba183410740bd802a3544130807518f235546af85131aa6001402f843b08ae114422c8d631aba359c0588d9702d6351a058c60d011a49f200ac07518f235540f78d4d1abe144c6a9800500da02a46b2805f002642c400a936308ae114422c835f06a635646b18d5d1ace352c6ab83df011e09a40af8dd0800b356c03a8c791abe144c1e9843f000a06ac6ae407185723422002c0050026025c8528d4f1ab601d463c81ef1a9a01c41498df11f4501c603a8c790152359432d8d671abe07bc6a68c0d00e21b8412281db0b5610e2038c07518f207bc6a680151aa204546b1843f07a6144c0548d65002610a46ac836922be01c491a856d1a02068a00ac26d263100166ad80a91aca01d463c8c0d087602c436f80050352196c6b38d5f017a353c2dd81670b8a06bc6ae84531ac604546a88cf9002a1a420d7c07518f20f4c28981ab8f72421a05ec221087601d463c81ef1a9a08ec6a88115035a02f20d4c2930009059e60d8ffb04a504860538d4a800b02a46b2865b1ace01d463c8d5f07a6144ca95843b00be003c00981211a9e42246a68d5506be0d4c6a58d57000a057c60d8de71aa238a438a8d34824301d463c83d3087609a46aa835f06a6352c6ab815f094e35742298d631e561b9484c87da8163356c6068121016254aa090c221015210ec6b2807518f2303432d8d671abe1b8411e82451aa235340d58115017b083c6b1860d197902c689b8d54815301d463c80a900d607dc6a740a9804a01d463c800f002630340fb81fd1a9e35346aa90a51ff606cc164843b05821d3c6968d590162356c8af80a9215e352a058c451086501d6009806700ea359401280bd1ace06a40588d5304e6192406740b19abe06a40908d5b017a359c03a8d65004a019c009843f07a2059c13e80cf08aa02c46ae87d706da31f20d4c1211ab602f46b380751aca0094033800f181a02e40768d531abe10fc1e881a91a9e17440fd8d4d1aaa01349b981b3058200e420b8d2d06ce0e046ac83b91aba408c68c41a980ea359405d80b9004a35020b3cd4f00ea32e2098c04f1e99048603a8d65017a359c4008d530ba6194a080c25f204d02f6319865d00eb01d46b380bd0b7e356a05ec0751ace04846a98cfb1abe144c2f68d4b0076351c0088d611f1235340f685c11a9d) (ReplayFast.packedGroup 6 0x3e526a5c2ef11ca019c30084e31a952266294889881fb03f4908817724053c4e1818690817f1a34344868f0bba512405f4d7d875214b46be4dfba3960abc33986791bf53c1e2ff94809e0b18cc7e24f018dae4ec277cc68523810c262908308836716240d985ae9d9b18347664ef181264f42742cbcf0a662f6a29cc37307ea14e2654cca90101118e74284629adb02240478d6c802f158400b4ee386220c12570c69d15c13b5621e845f1d0b415404e4e7f89ba14a424f42619e3a1272107c261041d32a673f8e85036632a273fc5fd1cfd3a6e348847b88fa11ec01c4ca9809a077c2c18ca89d23110c2324e85836601341d081de9cff01348694d598bfe356273cd0d70af539bea74857a9ccb047422a919a8b27014c0ef42178b26085c3124e61862208641284e5b8a42514a729c09526fd3946045902c9c83128c63c4017887a038400b90b49b1f363c5ee4e3d8a6614c45ae4e2b8d2e43fa713c30f0609387678f8f2927e1386e0158ccc95bf13342648a6a95a7019c025934489732b4c25c89e1096e275a25cc4b909a22b7a569c9d5159213145694cb7974a132c5f14393872632da709c08d04b2409a708d37b16da12fc5014e058a56199421a80e91bcd380610c82be9bfb253428f91c29be34dec50e8b5b09aa2ed26f3c435269a10c26ead4b1154618b45f24dd18a8a4b3a6d1c5ab0cc9365e8bb85509b27108c8b14d8b8abe17826b8c479021135a692c868b23ad359e32086f69acb1e2c3f54d63a4da177a6b0c4d52255357e34f8ea49abb133435d4d5b8a362d7a6acc3a12261355e1a6906f0f4a19b49964d558df6202c2978fcc9aa703ac86747eb900e1e940c88fd30fd6159a6a8c34920a6411a6a7c5e70bd62c126a6c27b1d49352e036840b11c9352628d81510eaa1d447d28fb5242d351e28f8b989a8b14849714d41831e255a698c5212ae133067208e3d03e63302695ca2b0c5628b2693cb930c562e52690ca0d0c56283a4a5c0492a6210e241ac94b10692ccea0d8b329a3325c4557426384ce098c7564d1793e22ccc0c48a2c856349b41584d13a75a2e7a688c13f23a1343e07f9068895b11bc29e84ac95c31a7c34d8ae09a1354845eb401181c2004263fc0e118fd3416350928e920b14644824d0386223e7a680c08d21b533ee22194ae90571b344154cf98a420552678c1f32481111622293148e6310fc3984107812e041a46ec5f511b9339e29694c099bf148cab24cd78a5a47fa66ac0d31ae1334e14990f0999b14948d54cbf811232fa661c3c7211d32f631594749977148493b4cb98c5e462211bc62f046d32de293951e8eeb1dd4a764cb5861e3ea2550c527279115362a68aa0983b0a9460e4cb38a4211ca1d1c09f07450df61b9837d093932be5a98b670a6e2d7a656cf6708693256187938484b7142412d4c8380ae3f5a63ec109021a01648604c7982c6387261ac5091ec9303e13c861f2319078e0f18c9507ae0f3c1e48d1e83c7078c60783e307b634a2607ceef07d2346a0f1c1e31de130366568ee293e3062c0c789f0970b135c7cd8fe094bf14b48d4499b8d424104947496f8a6e200a4a5d2071f99242e18a8fbe9077191c9b74839a0923b0a40cc6a920fa4c3c706827d26e5204e0ba8f769007063c36341c583d20712400cf6708611f362c191d68f8f0c5489147c3870a103c8a447c1814238ca3ddd32f0cc5078e0f18f0083cf0c4c0f347b98be238823cdc52102a11e160b0815f10b91df61d091e08eef2e1c2688a1e8eeb1dd426094f68eeb1dd426284d116891dd64fb84b713f11dc69fe86648487090ca198b491416130c5bf47678a5a12622d1c4970b451d9602c87cc888f046422347618bea38823a7c44328251d3624b810c8e971254086412f9cc638940978cee8e8f137c7a34737839e168239ac30f2635168641486d9102a1e4c2d0472d8c5e0744408878b0b434b242d0472b822a1a2c4c3413b80c2017c09d47278a3a51ea391c4d323591c0e25e8ec28ca743cc31442b99d023a1c15c8e1a8c8b00dc8f7463d898a245a31dc43f107117b635691448bab0e842da45a380b24fac1d8455f86fe0f0a2a0c033006e251c1d845138a424ec2279c055223112ae2fd85850b5e16b402d9074894f19049b744678bfa465a1dbc44b0abe12841db94c709b51146413866f0b3d113618990b282df03dc0b78148888f04dca3392808877179c5ba44198c5e1df2129c6290856094a20ad52117c50a260e7828905650f06211912e877b164c08a43bb87760ef466a81ef1cc10ef60fc81ed19a50eee7298cd103e63942040c04d01010e5e7c287371f190e062a78363830225d21b0c2190622094a1aad0030dc10d462969108865b18ac93143178c7e242a164c64522350b1e3378f36858b18fca2e42a78b16513a13dcf1b04f61a7434f8ad70d321be41968b1b062a19b4157878b0f4a40e41a34289a506168a13dc6471e3509d629091ae84e71ec49d44269806a008c0844261a696098426884d716fd0996298924884c34d2c5da934b09962e12107c20f145e28442598a1c84b705eca3242119bc235ec0998c92841f083ca4e8a0a841f13249cb41fb8d0e1a3c16d41e785260d820f1cc9507be34aa0d7d2f705b502c603580b0835b343c4a541ab873e39e20d4c68b23c1068e23794c482cf3dac5784159843a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b34368806b16ce1b3c5bc85270c4618f41c292bb03a201440298c2290af1b3403586cf16f21b445b38b75126a47144c38147104a340c7ce81db2a12073c61148258036261c0a391c508460c0432986271eba1d9e04f8df48c7b01ac36a86730da61b3497c863c8dfb0864412811c8c7b29cc8e592928bf312dc5ae44518a4e46a2035c06b0d9e11445a686d50ce62d649f28a0088a3114435386930bf2186e320863c822b006c88b85851f8204547ce445180d61b3c2288b772772114442b4115822a0eb410e82f71d351146228806b273a114403584e50c822fb42fc861b0d0a18f631e918e8c37190499585f888a317e422885a98a46151434586850a16186c38444518bf2148c2a286410dfa069438482f328150de6291854520e101ae2fc852508ea1d9c24e83ab003617e423a85250ece127493586970d9e0de40359541260e11445bb86a71afa16a4348445180d617e43b391e70962199c35c86ad08a101ae2fc876723ce12c4492886b0d4e01aa492c5f90ece479c26f886a86f317e434b847524d614943b3849d23ce046c1ba8379199a14442a284ed0d4e3c4c897411b8036261c0a3811a922f21e434849098a4a477a462cfcb1f9a0c5429790e0915316140d244518a4a49ac23a84511af921ae3678b7116ee17e4292876723ce12c434b86d50da646a4a538a6e88a3006c41f8811108212741c286970daa1b3c36985e308a22dc4aa083af0b524c1c34847678bf222a43b386a710d612c424b88c500a24aec03548c58bf222a43b3886b09621a9c23a8109028e261c035c2110daa1b3c3398b07140201ac5b5486b8bf2149423a88a90ece084443584230a22051c63e486b833e1b3c5008b5916d621ac25f8c3e8ecf149426f8766915317e4292847504221b5436988c51ece24242a281c922f64bdc2ba84b105d2318c6338c3b095222a45ad49098bf213b4462831f04221b3c0cf8c3f084621aa472c18f13f923162fc852508ea33342888545028e13b463e4879803643ca435c9f116d5215e36a86cf0da622a45bb47678a8a15d2384c5450ded18f629384230c4e188e17986e08bf31ab436885f925362d922fcc6d104222c043678b630cce19048c783150e1219821aac25b0c450c7e7088df084230cac4ba41b18bc64de2087d25f0cfa0c3c90e8147028a0d52061c2970cc101b64038fcc80d7359415740699606151458540678da23cea02ec01b0122515c01c8f1d07321d9a014c1e929c1009e70581268037017418f801b29a64f1a00dc01b004e04240d8821100d601b4087933b0362030c18f82e3005201a403392950bf2231449289090232073c655421180ba0c7ca69891680d701ac014821111c9043e0358857063d01ae03681b101860c7c171805d00d601a4013801b1e52137c361887926062314087811910d501b6036831f1e8e18f4658406d8362017418f84df1e5201b2014c02900b901b60368878805314ac014491186d20e3245bc481021d0846061806900ce08441af8d8290d3071c775431f916e509c49b88b7122224dc0d888b710d22314498831f09ae3f72498c52901861a5c43488b705d600a46a5914714ad21a64348937116e244402e81b1126201ac0348529191a0b5c01481b10186009c00d81091fce2394492835924f1323619280c29223244426881b1122e3b0c41f87e1061124de45b93c68053006c014893703b122de02e80c3116e0a4c29589371f92239245bc52b116d2396035806711ca357c64681ed1921357e0f781f91b8522de061806b00ce009c00d802903b204246af8d7712ce0d6493c88b718423cba6bbc01b004e042401481d9018617f445b8c21226e36ca6afc01b004e042401481d90cca17f445b88e4926f030c189801b0052459437048e580d6019c6d78c8b03e636c231ec01b00d2019c1088027021112be08c829d095d02d68a494f9081e14bc3fe406d8362245c05a806d00d2019c013801b021e3cdc10890eb126d030e31e80c320ae2392490c52523c523966e388e4921304cc0f78d7691cb3d8402e489b9212397c67081ef1cd5030e44d89210186452c7e48ec4913723940c4889a9243226c472806b00ce371c0c48920996318049e3489b80ba4f1c65894690c7a4f1c65884e30d7e226a658c2ef0c79253e25f8e14918f0a749f2489b80da019c2054885897a20e243fc29d1abd1c2e25b870b0a423c5231ec63d00da231c442887f00ba1374294889b1cde39fa44dc8c70c7a22141cf887e910b120446392a9004e006c4a7889b110a043c25b8de091374aa4463889a929f12c44b8889a918f030c05a806900ce009c00d88c70902043c0cd8e3a926f35ec6ee84a91bc5231e472806b00d2019c013801b129e38b408782111c7612c40c289371e4a21243d68349062a0b5c4638eeb023232c40f78e249c5b38b431e494f8c7a4aa44a78e2d9c5a137402e4e2d818602d40348067033606b244fc89f1c5918f631e92a9284e295e9e381b100d601a403381ad0962245c34e928d053a295c462463da552509c0d888e5030a4f1c7a088c50c7a3c7c42487ad1dd60d340e382811a953d06034806b05ae0c540d89497122d3cde03480671c764f1a794c4e300b9352e035806719fd239647285f71a9601b4033801b00524f5c0ef4d4b9a9601ac03389669a973ca46a5831e9e53156c02e4f15896e) (ReplayFast.packedGroup 6 0x32ee1519371035f06bc055458d8bb6176422b858c8b2709342c9825089e710c427984348e1317ac2f3870894af067c7388d4f0bce17ac52b8b68887717ac21d4c9b804a178c9a887711ec1323626c8b5c8eef1ddc25b84c51425318e2909408987f24bc44c8b5521d130ee61d8bb709ae287a61dc4bd29852d8e26284b714192d7e290940296ab13748fe4b4da5ee0b825a3c31512a92c06035809b160929a63668ff294a71b343678be6932303d416e42b188d60ac424248eb91d62d5a4a7ce4d1dfd2496319952e9247146c5344839862a0614460480f8a42147c5a447c18a5a3de2384c991169518f60c28f608bf317e45a8461d960a468c4ff45a7995e14cc29e8b548a9b0614a7c4381983622ca1aacc6322c50cc68c783310c821a5c29680c31b3a326a174c2a302fe05ec05582e080d34a6c034406d8c82463c87086890d0a0d54183406980d23fb4036406985d201a450142e980d20e042a6831105d218bc4df454d9c5601b229ac51f209d0e0694b82e980d227fa0d2d2cf0702365a05ac5490f8101a6034819f016a2dcc5848b6d0312147c5b68b0900d60c7c2768e7105d21abc19b863d231e18ac5bb40b580d201b434b80b50a2a147c8d48b692906187205ac069033e01b40d28b030316135c05a41a5831201a40cf806d063e13b473882e90d5e0cdc8bd918f0a5e069471589250622215a0d2cb6910722d5a05acb0309da2bfc41c8c8d0a5e2c048bd85250a9a248a034c06d016a146c0348b65034a151470d4069816a146c2ad86e30a6a2c0403492ce8a6b02d428d870903123c9442487ad1fd20d2205ac06d0a521a5c40791a9129e2c24538853516b60acc3c787890f2220547da8759016a0e142d392390bc64de45bb494f929e2bfc52984c50d3a3dba4a7c189124a18bc42b8a670c82131433082811aad249e96984fc924b01ac0c48fe920fd1c2635686470e122d4a407c06d0a521a5c0358b0516e61a945ab81890d3a3c948c3906f107e1e2c15991a9045a29b2223c18b097e111a3d0c80f0f42184a491c9e515fe53ac095894e921f147c55f479b8176032c0cd47838a961bea352cb7313fe13145ab463d90421faa257c6a5095d187696c8a6a8b531a2c3478d8a8a6b0744538406d842201b21bcc2971aca1934a6642a78656351492f42619f420524155861c821f1514087406d80da12c47d8877500db4a6c0368afd121e244c5a78261108e212440587ad054e2d2428f818f1f9a3f2c1a6856b088205b412e9412854f01b45a58b4f04c220fc0358379168e146c72c882114ca18ac1538b4c84c33c7ca718ab880db4a6c31e806d160632cc584406d8c7a090c03686930c7a1a9c29a82610a4e46a42d4861b10ad16a6293852100d6209c36c87e30f0630ec61f85a9070a526c21c426184c21e6c3158b5916d62d8c0c78d4b24151e6e290806b104e1f8c49285df16bd0986353864124ae357c8c7946b0676098229ac923124e2da45ab8cbb031e482c3f487e10f5a1d6c403834d06921e6c7e680e304ba059429a870084c3154405d952b1935006e00d82609ca7006c7294ef180363bc274dc01b1d3511ee00d847a9907006c6414c95803632523b8c01b0ee1194e00d865282b3006c0ac454180361502164c01b0591003e00d800e9a5b006c69648898036222264dc01b193508fe00d823e9e43006ca8e4f1d8036559a78ac01b28453bfe00d93aa8517006c1454ef78036556a762c01b28e1193600d864c9cd7006c8ce4e4d8036448254fc01b153d38b600d93069c2b006c9c249478036251a708c01b26b9382e00d90b09bfb006c91e4df1803648aa6e3c01b246d370e00d923e9afb006c8564d7b803645c26bbc01b1eb9359600d8fa29963006c7af40cf8036033a01cc01b007132ae00d8f1c92af006c7904925831e147403588271bfa3e9409f928112ad01b631e892500da1474ab78b6c80db01b45ad8cb316a901b69ce8cab16da482c96787e10a5e01b2655ccab0c5e18ac3b38cb11abf19048cd82190d1a1a148978f7d04b61bda6a5cfcf12d5249631e89249a8b4fdc37c463da53618f205acf490132055c0c281892ab202d44fd4d03830a055a658d40314cd32ae035947e8c7b148431e8a03280627e231ec5210c7a01aca048c7d14e21dd41538d450c561d9a63ec62f18f918f65b9863d0a320de45b0495780d621443ac815701321f9c4ab8f93235e177c297838508d245ec2198abd0846106c20f87d099234ebc9394c8d8a6220e263ec1d11cb5319e259925c98c73d9c2f045a98c5e01ac7c941a58c82151438485a921c21a1c0d28301039130fe9058a66987714840358ded16a9295e0c889fe93e3497433591868f83006c85d854b215a198432087c10c9924de3179296926b191c3304931881e3b9a492cb7319662da2435c52b26a215ec71980e725da379c0118f6490af18bc3158a6e8ecf45fc5bb42a78c8219844cf82a71e5d18f6a0489fe8c47006c8a293dc82373bfc77b84f51c9901ae36686d10d9e01ac49a8b6716f2046c08ac6950c461a1c08a46238036108c2c28629043a261c4128f9d05f60eb41cd956682371b3c366806b16f21b445b389350c4611d47ce83990756046a311c01b00d61b345ba86cf16f21b445b3893516a2108c42b86810d161a3c314932b023a0874539847b0c4605143b382c88c47)) (q (ReplayFast.packedGroup 6 0x178c316862f0876072c77584b1193610145ec84731735120e29f861d0d3e0b6c2f194a50906461c2588c9b080a05f230ec0a90bce292a29fc2db0bc6529424188271f4a14fc258840515e210ec30e844c880b0e7c8d291fd080914fe8c3869f0a7d187636780a91c5e396a29fc0a91c5e4662241c5e714a5113605485e7159d10ee05485e715e5102e290926e85b70b6c2f1836f090617ac16d86970152178c1888e170816113436b851525a210ea226c5e301520b6c2f5848308161c2435983111c2e0c7c34f806b230e1ae441e8f27089a01a45ba8b6911d62c12226c5991dd5102e03483111c2e01ac5608ac3121e2afc563862b109e3c9c2268aad031e102c29785331c362af2226c44d0cbe2af431990828907178c16d836f090614fc3e885eb0152120c03485e313e2179c30e8b7493e309840348ac115862b1c2bf91ad107e20742e647d189060b6c3b3c5291d05120e2f582610e12120c21dc0690876353c18c85e716022da2241c0a909051c267f682da8907179c560426190ae29b43168b70821f0c3c356832b196a043c92f86f902f609820d9c1b303b10ca6086800485b71c2405491e926ee071c19482db0bd62bf45a88ab91a7e0a74241911085b71c242f1832926ee071c8f480a905b6133425b865d29e22aec7828b5c890707d43c487951f310b6e38482db26ee071c31a838523d2379405485eb101e546c34d91ad090620fc33c8ede85b70b6c25886b319364e7216dc70926ee0ca43b391e9038e02a42f18ae10fa20b6c32e8633248e14bc0158e048fa33bac56a42db8d72211c4058eeb155e2b3416d8ac88ecf1c249bb81c70ece12c464d84cd00d64ecca88862d1cb51d9e3849377038e18d41c280a90fa235e4290806b0d6627c43b34d799dd629023e8c6b30e124ddc2f18ff50cba1f4405483290d660b9c27291c71dca0f4477443298dd20ca269fd3e9157132a628a92d086531c249bb863500b6178c19449f18c5a27c2194c69525a20c3c8b7907528863e447138329214d1c26a41870901522b842f18d3f0bce17ac5ba8ac10dd22c1435c88490f5a32a269fc0a90bce17ac5608a6d19fb072c7754ca99c3a18cca2f94dc987f3f7457b4b6389b213345064aa1875216d2327c39b0b590a2e145819906260d920f4c583261e0dcc8f740a9815247a40f4433d867a193c97943af873a0eba52bc3a90b591ca67938d04880b3e1420243af8b060ebc2e541e981524e6c0f4445b8a52032c22d872883d302a43b981e892b7451c2bb49478a8e15da49ec3d907a232720f4c1e90d661f462758c9a8f8b4e9c10f44839fca120a0f4c1e9273602a23ddcd6506c91e0e2da839b128d1ba62f1870685b714dc7e642cf9542155a0f4c6b301521ba431a937700b6160c3588695004a178c1d4839b09ca4e748f78a9f03d232a474d80390a9e541c90d82cf033e0b6c70346e98c6a4ddc02d85830d62178c1cd91ef03d21c1c0ec433f8d5e0cfc3c145cd8cba173470245d796c64fec5c045cd8c664b5a2e4c2cb1bcd155651584c9141914fe2588c9a88171b34410893d10c20a043dd435986b219921dfcd8f17890e563248d64815302a42f18f690cca0a5c012865d0c92033c30487071afe051413942d9816e02ec2aa42cb816e5082139c2a3064a09ca146c6b309d909ce6bf920d271a09ca0fdc69708ea1a420d7cf392171048e1cf84048153295c0548feb0c8e19240d7828d030202a47f586470d66295c0d78649051a05d444c817f0a5e33f431982ef05ae553c0fd85d3072a12c435c9247108e39c46bc8122851b15645aa8556835f295c0548feb0c8e33f432486330d2e00942f181af062a14fc16c840b03d20b2c20b8cab077e0a32205c2d9004a295c05486b31fd61924325853f035e0c543238cfd0c660bbc2f1936b22720efc20580ed0cc90b6635880a90d663fac17785d30b920b621dfc4b10d721ba44248e71134240da16cc2a3266906be35886b31fd618fc17781af05b10e5634b80250bc6101414683951e410b663598a5701523fac31f864905de1ac42f182d905ae3b6c3e792f7077e1f448d245cb8d2e32ac790453fa59e30fa199c53f10c10b762c5863f265505f60be85e70f8905f62f393d2815f529409040a981521acc10784e905de295c05782a30bc605f40f48c650d62009416e85d3081610148178ad31bc10b763588c650bc605f40f480250bae0efc6f0950715a65424206417d8b9a172c205828d1f16198a057c0a90d6613a4177820f18ca1ac405782a3264102be75d86b10d1a02bc16e817d024e4db40f88e8c85b73d6c6c1931685a30ccc19a80ce81533fac323863f0c96192431986b10d660bbc4ad82db0a5e326c2588571248e00942f181af05a206043328d3f0152367216dc2a305b533f634d8d9685b714ac0128feb0c92192c35982ef0d62178c2bb8f2905b633f43324f29804a178c7948576835f0a8c0d7495b85461acc1778feb0c96192435880250bc60b6416e817d024e4db43328d3f12b53ca66e186649ce3179c59e4d9d943e2d7c5094d978d3a179c5de4d8b86e6471a6a5c55702f6144252bcd4b0d660bbc276937b14ad352e3598c9b09620bbc7f5864708761a6c6a5829b2519352e323843b096218cc3748315248e14bc32586490d6200942f182db0cca33f4a7c4d458a4e37d4285809f08f5) (q (ReplayFast.packedGroup 6 0x118e06b846284a70c4410c82529e3b152c0674f15aa6641b2531c5e3232e05f22fec4bf14c516d62fe85b4990f401436f8c869e1301ec86382509e0b1f8c2ef43558c821ab4a51858b06a91e863d08e188caf1bcc37a86228cab195c32a80ce865f0cbca674deb839a5152688cdeb173924264848d109dff4e945ca4ef9977e2f7c2598ba09dd32f6c0c78b3a9dcb178c898817c8fa3147c3e84ee18a3e2f7a737c2191cdd3b7e2908ba09db73ef49524ed78a3e2f6a768c28123d93b369948c9c9d8f05cc37d4ea188720144052843101764f8a544c6d70c5618bc7cb8a889d13025c0598de68ca73a2412744258072109432946a58d662bcc35244018802126274ec66928a9351e2908d469a1714846854e918a42146c53b4e898d1655523a2c74502813a0e0c481509c1f383c6514e718d9a1b445eb4e6f861605e405348e1873e238271ec0c9043e05e2713c05900a23d221a0c305068205e618281790615388e0669444913f06b444f4e1da87a50bc9e04e1b8d9a507270ac5210a362e3a6f0c18b03122cd24e8ca2f031e27ca472c8e513c9227e768889f13a1371e8318bd09a131084314450da726143265bccb714791056a9084151a1214c45e1460d8c1a4aba6dbc62d2329367613781be9a6f13d469b4d97806a0ec21c0c63f1dce0e047c64d8f8c7e0d526bad3171b1d13566ba8cee863f135418f4d8f8a9e3c4226ad37b09a9360e29684369af314a47bc41339d7604cc7124d759d6a0f4c75c4ceb99d63a841e98e9c9a1b06643264d079d120f4c74541e18b560782306cd0703e61832683cec71d9a3b5a2e1c5c30abd32be05c80c903392dbe11d940c8b4f169c6578e3d16dd065606c81948a7f1a2c343853e981b2eec5e7853d17d128766068d071dc2343226acd7509aa12ec50e4d75945e130c5da413980ee04e26b6c5f12541353e50e818b1769341e71183c71a0d34fe3b482049a2334444484d15816a15da688c8df075214b4aa0843900a6006cab180a50176109c37f4d0b8a362e4267bd3511ec217dc3b849db8a563d844ed8cc39cf243325f9c529093e24bc7378e791fdd2bce26c84c114312b862908b0c8c23204440e91612872184256cc5210a362e2a0a6c6d720ba0a140a64ab18a422e024edce3326a1275e28d8ae28ceb148457944898cea12224a6c62d18c11f4628d8bc48c1b342c68a860d19ed199e7e68d1112990dc618883708a231b3c33343718552085418588f1014d04b600f812c83530dc40d48cc313be131456e44b9873e1f4471541a986e21acc66184b91562330c28883710962275c26084bd13a606a44ed4ab1998614444ee8371096205f44eb869d0c561b3c79a904f070a146c5f9451199860dc435984b906e2330c28884d709b213142588abb03522b62288c371098a330c0be8ab109b213142588abb0312144428d91fd15ad1446288862b0d9e413c83f8fe915c1120e24186b683530e940d481129a73146c5d34d198a3e14845054cc38d3e05f44d34ab783aa16ca1b8c17d06e2330c4ef8d39156d28fe3c58b38829b05340e5823886e305f46618a3f06e227744b8877313a928fe0be8d39147d343e68c82b2947f343c661817d147e072c8fb4d0f82fa343c69cc6bb10921eb442387410312232c8fb8d1983f204f2687ccc3285234621b8c57f0c56073c1b84a5b8316296a67ecf650055339ea0893e88bab17f42ea4cc382fa0fb634f83ed0d69320641f88111b6d2fce86089d88fa34a148b68cf5125d199e316955c8a8351449db8b30828700b40a143358a461f42174c33505d102d62a280b481c7038c74844ad8d4212b2163c667058d00be01785408c77036431d40298b1e00a237ec3110df92dd62ff8ef8818302ec060464f80d22dd22c3c5870c9d2f9e0458d6c859b0b346874bcd88ee339a5b8c6cf233d2d560448c808697147c1a5474f84be1d3a11fc091047d206606b8cc28b3f17c440c4159812a0562196c6cf06590b1e36982c68a8300842a040df81be34e201dc161007508a61148f1c8183030478a4581a7063bfa1c3c3870b02167a599cd170c5651449db8b3295bf544456f84d314f12b0e26c8ac28b531a1c2d44b5189b2130450d4b019772068c5e64ac3898227a22fccac30bf12bce28f8b94958713042668b86957b146cab64ab98a362b9254cce3917450ce619d83391b8d2a4ea6494ca9497147c51549f1876635d24abc52114191fee1958c408dd3146ca07451195b613144ee44c9853a102a202c69d0d3e2b6a0bec405062238ac0be43bf8ff60efa1c5c4c907150b6e9f384c91525084e0a282130a1e1a3c8834213828a14420bec17d27360b6a0bec4050bc6084c188817d0cca267c797417d81521acc176817d09d21ba24a7cd7d047623c2374c10d1bc1084e374840482870c4401a801f1dfe38541098143019d251e015850e817f1a0c05f490f8bce175a2aacbf30aa923ae290851f15991f460cb89468e13015c01c461d8c5a2f9a29fd42b12ad1136187894e8877528453d862d1735101616d939b05b610ec20285e70a42147c53d8a9909ba326a202c2db0bce113420284b119f9120e41f878b15e110162f18405193611ce28f85211725113605485210a3e146c2268aed16aa2b9221dc4830876187434f85e708e612c4784447385b6178c64d8405153211cc53d443b85b6) (ReplayFast.packedGroup 6 0x2d6c0be95048737082c31f8b5914ce18b49bb863500b6191c5ae85ef0c92160c34a891b07360dbc71683c3168a148429f86910d522d6c0be922e8417082c7738f8d1ece197c2f788b310aa306a32fc65f19d2082a32fc20b08e3162c7738f671b59082e5ac820b16ae01a42bf862b039e2d7411a946d16b508d60be93ba8417082c358858323d217bc9bb85d916ba071c0f28663287e0a045ad817d20c1082e7fb8b57066a2d6c35485f529b62d5c19a8b5b157601a45ae86a3039e2d64315857f053a246448a806b0cbe299c6ec878f0f124cfc3bf867b061e517c11a8239041601142388b5319d7149c8844ce996b62d5c49b831714cd33966758ce907d20f3c6724d9f862208646cf4f9783ae075401c4f9585ca1aac1774cb785b632da7c9ce2d06193e4648e830c9ecb17146ce4f5b8d8619927a8c1cf0396297279fc5f507013ce60e58a7a9e6b1aa4a6d4dc781520cd2163c0a9058d33765e282f514450efe6e383bf1779336e0be93cc8de3336c1e583e519b915d62f7838084ff0c4434a811d0b0a380410c93e10b221604716827f23a623c42ba8f230de13cce34a8f2e9dff05f435b4e679e7e036a37ec83f107a1fe479386fc9c1310f47964969878e542a225c72f202212a422589691c1103660208079289a03647334dc7877e371a094c1290256007c05b8f4c9ceb26e450b4cdb9cea0f6466d4e7f8b8219826cbc01f1b2d39e603d8f39010538f671e814904ed377e0c58189160526461348109153e2642200c40308012a26a0389cc911b1a1c544449b911a126a6eec0a910b1376e6ef8ddb078e3772737c58915f64a1255bcd7b04a91e0eaa3803903ae1e0a2c4c589156d2bee34593df195524be8f58fcf0bbd156625d9208889b14ac26e892f089a39e457d85589c4f072c158495d8d6218d42f7937703d2016c4ae4e238b0a4caa6f5c39b075a2a7a6b8c31122e91bae10c919306960c5443386ea8ccf12c43334cdf9f4e055a4b5d065282e25aa44cc5290d2e137444c91471e6933369058fcf0bf932ee28f852114f123f636688fc86fb09a41be4c859422062c5cb4bcd84d22f3257dc0bb083a379a3e0c4dd0356389c3e04a9b942e145c50a4a898d161a3c9904333866634123efc2a323251ca639487de95034bfc24c4a7d862239ba528c2a3066e464a0a1c2d102852936296843093c7027c21c49cf83a2168248bc6af066e32ea42bc41d05a1195632a8856904b202c2fe40318092321403f401d803a00c41d895568f831e646b881aa87170e2c77f47bb9956245a312d3530c4a087401c465595125282321c62f1bd50de61a6874f1ea10b3e8fe84dd059d0d860e88f76867318bc0e88f32866b179c19a423f862208641b080a3014216440488e2d0b0205e419c8655083a189a06ac311043203541b085910122028c71685811c4608fa19ac33506f20c5c0d445f986c23dbc0518e2c847b18fc7c68661133e08f4797457584320d021bcc379066a15261aa81a889a318fc2c58ee70cc25514995841d201e3ebcaa143358bce0cd2226c52b073e24bc26e92851cfe15ec67a903d08650cd619a83578c564a5a19ac3570d2e1f0419a4357866a11341ab8fe709a215d42a4883e8aeb1aeca5193b28a930cd422683570f162ce47ad43579fce3d941ab44d1974614847a084d1147511368358293043239842c89219014611343218660885b41ac189852b0dc21a0c33f89d6866b0cd421692d91eca2932216c3790d5a0cc21bccfe71eca10b219ac33514a23f9c0368548866b3f9c19a835706f229f429094411e810de634f872d107e0de219ad0bb1fce0a3c19a8d0b0aea2a047a084d1139d15d685d828f0a563f9c396883f0f761a7c35a84b10aea15ec3b885f70bf11eee56a8f4109a2278a19ac30f1e5e1a0485d8ccd066a337c4128f290f75294696c8a7d19662a6a2a4d2d927de2a02216d2d914a10de6a7a86b486af10b457d428f851e496c0cb835706f10a3ea7c852b0c82496c46c854901860a3c0674f3186263cc49424f8b944a17f45d54f5b95de32cc7f68ad09ccb1ebc85a4e4d873e3d7a666c335217614ac06186611bce106c6b246fda1063d6c95b411d8846047437e868b1049275e10c91931cca486472649878a3e275a167c42308ea0e7c666898702f60b3a7bbc51b0a3e2a3a469c8d321053ca60cb8f289ebf13747af4f7585463dba311c6af067e190492b86229edf464c4a080d48b3b0acc2ce9102854b0cdc1524f078b163c821aacf8d18360d5268ac57d2621247e0e7891e9a1313147ee4115a22e045267bc52b1a29163e85d8cf6838b163c0e245918b2234225bacb751e0d0a2e059828a88b702ec22d4d4581663512493c51b124d0176028805c9ed7148c2bd4d8981c236225aac43f16a908be36b822e8663495c19842b18a420ac211fc0e9047d3d960e795049ec713347a04d798d2e35e215dc2bb097a135c50d4e9da20e155a163c2c71d3a413a7afd0c117e5024e04980970a1d3d767bd8e52969b0a8c5a683069dab035c76a4f5b8c664c427aacf7b0c99323664684c509822812646cc8d143d3d3e36686cf17810a9632092f2838b0a940e240fd8f6203f49d44f4387fa15ea7a0d2c326661ad279dd0cb25013ce607682549e6f103c8e4406d861e0cac0364d0d832e343279ac6610af639e4794c1990591)))) (q (q (ReplayFast.packedGroup 6 0x1c543ee85531d5e03bc0768cef0e131e1c6e2437b9d7a002c3b78eb706f602cc4758cef01da3abc12f82591d823ab430f8f850086149c7408dc51eae06d438448eb93323abc07788eb1b892666141883691d73ae4220802301a244cc3c3c06f004602dc3c38cd48edf3ae42208023016e1ccc3eb87d50e2a1f243b78eaf01d203bc0768abb1add1e1e7bf812e8edf3ae412e825f04b23ac47608ead0ede3acc2df8cf10a7233ba3b7d35b09ea0c0471f473380463ae4068845e80173ae475e8441001635bc07280e901ce3abc2a98cef00be398c75c8441004603443e9803b807639443b7812e8077017c3eb87d30e2a00ec00180788aa7008c3c38eb880173ae475e844100460344044800b1c4a01840b5855280173ae475e844101a2002c73180eb19de017c3998e510edf4bdc71f412999de00f402f8eaf01123ae4220802301a23b5422f82250fa63ab472880ad1c7e0c04758400b81123ae475e8441004602e40c287330f5e00ec02f8001001633bc0768eaf02523adc76a8413044208ac11286031d024634756412980be33bc7b383f907f615e40948ebf1e8e02a44cc473380463ae406890b480473ae405d83c500463aec1ed83cf1d66442c75a47259b8a00d65ac8eb680473ae405d872500463afc1ee803480471c942df872501763b0401180359c923aca011c0231d7a3ae422180d107be33bc07680e501d63abc6b78e6316ba1584a6c40239d72110c39283c501a202ec05b937d1ece3acc75b83c307be023c01a802319de01f407680e5024e398c7578d6f1c4a2d7412f806102ba40aa392ceb901a2135475a80ed01ca03ac032843f078e0f447578d6f1cc63acc75f808916ba1c743998ec104be23ac392473381da3abc0328eb9087e03ac73180e51ade02245ae871b01be3ac439087dd0f5e03443998ebd0ede3adc22284f125d2156c7a9476f81da3abc0758e6301ca35bc04480df1d6231641ba8c391d5a1dbc5ad473381da3abc0728d6f1d7203ac7318b5d0e421f7421f80d10e6530e630f82fd19ea329a3b7c76f01123ae405d8259242a052c01d86031c7e3af4284842696bb010c5adcf891d012d660a58e3f01ee44925abd3871c7d2d4e60f8043044208947408b45981e3ab257fc12f20f6371255dccef13f333544ae812e931b052c71f495d9efe3712475c15b02ba219e71f92f71c491d8e09787631b89217e3e99366901f10fc06e845f0fae408c38a898c8ceb30e4370464b83963b72239c0a91bed040642f895d08e60cd4080864b0c663f4440788eb0bd2366479f86748c97217c4ae8473066a040428a864b27b234c2325c9f91a8e217c47593f110ce32ec188885f12ba11cc19a864b0201219e43387ad13f2351c42f812511d525764ae86951951299e0e38a6292bb217c8c5895d020204540d4495d93f2351c42f88eb1a620c6414e864b194225724fcc9f923d211ca4fcc85f066a4a6c080485f93f211cc28a885f221255bc08049f98a2a49e442fc85f061e34c242fc85f12bb0c4465d485f92ba072c110834303b604340cf885f1a312576110939b12b925ae6df8ca303de373223dd16b25fe11ea48cc2a325f635c48e983152832026a446c18f0f5a1d6c1a68ed11da520be7d287ab056608b41a6479f85de2232212c14708491b9628f92810316337a2e6c5e30b9912263f384888c7309646c44637861e3cca281c6cd2365129e25f896a86733c043f243218f1646f215ec18b1ff10a5e278854e843735fc09f920d04360a8c15e94b9064a0c3c3b08343094e10a4773840f0c3e27e42818661052e35947788145067202a471594f923160c84a7e8919208e20fc42087530706073c66e4321821a076c6e083211b690ce64fc920d1afe0c3c1928ee70c3e198415182bd1aca05142538503297210a40ed82070ec20d0c48d833906423aac31b8e17082918de0868dc086730a046258e87189a1b8428a835f1e5e0ce2190c603056a113c1904503857a0c3c8838ec4889f09ac22790950dca18e2190c26b0c060ad462a86e10a064e3470f816906421e7c417863708863a8a31bc26b0c6d27e620e8ee68673395c74a8e930ac22a7419c8bda88533b9c1879279085218d24ebc18b0a66352248dc1cf122924660e78cb71e822e7a280c5010a9d24560e58aa28c3b294c6fb8c610c3a2a9216ccdf51eb20b62459c035006e38f23c1c6d9236a413a129c58504a6018a2cecff504fb160c2f886a923de4dcc066827d078641f22c9c7e10f1638e4290859c89570a4c29f42bf9c0212ac15f453f8bf61992105c3150fbd06e618782190526334c2c981b90552275a0ebc53f03ae01a45ae8b57041618cc31f8b590f062d6c34d817d066a216435b8315107e2074309820705463b8a3c1cfb10d2614fc1888f2f06a2139a32fc5f50cc914fe0eb806916ba2d5c105863300d6299c31781d10a7e2aec7e28aff066a2d6c187940f0c97145488445a781521d0a29fca6703ae2d5c0348b5d0a7e2bfc2d387430ec22d6a2d3c5e30bce38845ad453f94ce075c5ab81d1050a27e41cdd4991195075e2f7820b0c8e0e6c35885830d2a082c48d853f14ce16bcaa385ad03ae07a42c38deb0f063a6c7909507020a4bec8e98f7d0586516c1208f590b4e153c6f1453f873608844ae439b9576082c31f864b0bde18d49bb81c70736551c0f581e90d52) (q (ReplayFast.packedGroup 6 0x440ca83fd0b56156c03482ca806b000c07f9078804f002c001868d0d1202dc62c8027025d002e001868d0d1202ec05b8c5901d633bc0058eb3006a009c09990e50ae2371424b84e909ce0ff4679403580163acc05980bb017237f475780b71af635bc0758cef00463354389871d00061a2434780b318b2307c02182211d02016c87e8e2d073a4fac6e2400b816602ec05c8dfd1d5e02dc6bd8d6f01d633bc00186890d1e008c0688c590016307c110822b1b8a3a0407c8057190643f41b38595264d002e0058e3f016e02e405d8d7b1ade3ae404480eb19de017c0598dfd1d5e000c3468689004631640138e250266058c6e2874f1d8206f4758825d006a08ac87a8e80806b3ae4011808900be1d3c76080030d1202dc3468c59004e389440c8eb50b7e33c2005c0b7017202ec6bd8d6f1d7202cc6fe8eaf01d633bc0018023002e20dc60f871b00161ebc2b88f7b04b613c401a400b801604ca00bc0030d1a1a243478c59044a005a01ad35b1d6d005e7898eac802333bc0118cd5025235ba005c2a32421000e01d8eb3002e3aec06d8cef006a35bc0738e63026a3ae42b180e91d5e017c005802301a202dc0598c5903ba3ad421f80f31d82097c0718011132e1f4c7128003007e037c406812b1b8a3a04758815b01ea0b5471f902f1906141c05340f39d72077475a843f006a35bc00b8ebb01b633bc0738e6301d23abc0058023017607840d3800305063ac437a80f31ed60482141c05f01be217a0f0ceb903ba3ad421f80351ade005c75d80db19de039c73187190fba4d9a0eec03b1d66036c01a8d6f01d202ec1b983c307e6251201dc0171d76036c67780351ade039c73181351d72158c0748eaf0016008c1c2803b01b21c643ee80e31c123b0475b8f670b7e103201ac0db19de005c05b828303ba3acc05980bb001602e401a8e631bfa3abc06d8cef002e3aec0118eb919aa307c3888719044208ac11287af0fba3a0475690fb231a3b04301861f105a3ada0eec0b30176002c05c80351cc637f475780db19de008c0f08c1f044208ac1128e811d5a016c0ee85ab19e10a0e4ae813283c3036c67780170266371405b8f7e806b036c677803d002e3aec00580231d72158c0d387190fba008c75c80d1016e117c6e2843d0069036e00b8ebb0016008c75c80d1016e03940758d6f1cc6158c06d8eb30296371471f8b59014e3adc278843d1cca4d6a06dc0db0a723ad206dceb901d6398c00b8ebb001631fc3ea87c901ca35bc0758e631b8a02dc0f0814b09e201d60538e3e802f3ae406880171d6a01d475989690fae408c06d4075850603b475780751ade3ae400b8eb5087e008c068837b1d0225f4021437b85060ffc07680751ade005c75a800b00460dec6d1806886f703ac7318eb9087e008c06882cb21a2156c278845f0faa1f240f0436d96b23712141c075002e3ad400582591cc602cc05d80b91bfa15c40cf873521c909666b78cef1d7210fc01180d102d61f2c3eb845f0ab63dec27881e1816e11143924075802e002c07280e901ce33bc7578aff00763acc02a8cff03fe3afc6e283fd092e02840f0403b81ca33bc75a802301a2010401d80790e221c6438a87dd1d72039c73180e91d5e10fc032802301a231644b184651d6e156c12d8e3f0116056c06f80751c263ac47608c391d5900ee0728cef01d2490475740178176316400b803b1ade0394094c0e9128900ee005937d00463ae4068803b1d5e03bc0768cef04b240847608099001631648a88129086509663eb87150e1104a62828f491ef500ee62c80bb002e0a0401d83f9128900ee2af85cf0cc5005e1fb85c280173ae405d8c591d7a002c2b0855d1cc63aec07580ef19de3abc00b8eb519e20fdc2df85a91ee1005e75e80171d6e02dc05c80bb1d7215847318d7b1ade02240758cef00be03bc7578441004600ec110822b044a3a047568c0f231a3b04301825f0e9e1ef429d91050fb500ee05b80b901763ae42b08e631af635bc0758cef0882008c068897d106d005e75c85611cc603bc75780b7017202ec6bd8d6f01d633bc220802306da005c41b871f0e36408c3d784930a62104200bceb90046034405c8221045608947408ead231a180c4dd400b9d723af4011800b1d6a005c6b782591cc603ac0778cef1d5e00f401d8eb702520a0c76a403b81d633bc0778eaf00763ae4220802301a2117c3ea8cff0e3a20dc11082251689096604480651d72008c6c4837b19de03b4757825d04b23ac4756830113190dee75c8441004603440b587d708bd05ae0378185004602dc0b5403b9d8200ec75780ed19de03bc73180231d7202dc79587d702d71c544fc403b8112019475c84410046034412f80e30fa62034728816b10cd005e0058eb500ca3af40118eb901d2039c7578e6300763adc04780171d82097c6c440179d6e0db40738e6301d23abc0728cef00ca3ae475e80230c66005c1bd8eb2802f010470487d70faa005ca8081f90f6a1f2412c838f0f4220b21bdceb7011e039c73180e91d5e019475c802306f618e4756437b80aa03a407280b919fe09048c681dd0b563b6201dceb90882008c068846501ce398c0728cef00ca3ae4220802301a21f4c2a9803a80173af4005876f1d6e0dec6b7855381ca03a4757825f04b23b0475680a1181e33fa1bdcebd1d7211041bd871f0e42) (ReplayFast.packedGroup 6 0x1c607a8e2501ee38fc0b180f100be3aec001803b023e3dcc38b814b1cc640c46778cd507d23ae202fc0230a56017c08684dd092e200202fc00100463e04677855b00063ad475c84d5101d010e011855b0006010a025c42b0095015e07a94568097258475b4043a89a1c643ee8f2c8047008c0864035aac233ba011c0031d72008c75d8043009600d44fe4045a76a053a01dc4a3007500d60228eb5006a0dcc75c80231d76010c2ae803ba22a3af201ac05719de3ae40118ebb0086011475a8eb3218200ec001944d0e321f74704803480af010c0009560809700041ed83e91d6633bc02c807e808b008c75d8eb9079e010c02081d68087008c75d8eb900860e7c75990c100963ad402080448097000c1fd8cef289a1c643ee803b0b7e3b042218f2c808b008c1cf90c11d66010c1e28ebb1d72120400180451d6a0fec677944d0e2e1fcc01d84da808b0e7c75983c500463aec75c848100060ecc39884070f7e1fcc26d85630aba398c75e817524c1010e011812300460e7c860852d0f321a1c1cb8430808312842528ebd20f6389201dc5630aba398c7c78ebc80473ae42408001092e1244759803b004600f67c08cee8047008c0018c5901ba0104a2687130e321ecc3ee8911071a0e4475a836706d60fdc75b8ebf012e40842cd8ec11d02454c2e78c8280773ae424b8eb30046120400180012ac233bc020944d0e261ecc488838d1d6a0dac01acf671d6d008e00083c707be3ad40388cee802f00047c0400380063ae2005c10d021203ec24c40038046000c73180011b92008c00580031cc605cc00b819f21be45346e240238002000c7318023002e00d40cd4017801601ec00b8eb50006398c0b88e2502ea3af42548cef09aa04cc6e2810d09ba075a01ac00b0006398c01a903d1b8900d662c80010006398c01181972685008e0018e63000206740b9819f001637140f3903c802f002c03d800b19de005c6e280351f0604cc7b38022806b002c0018e631b8a40f40288cef002e000401a817126ae042c798819c806b002c677813307ee2514013c24712cd008e02890e70861005e00580031cc6000462c8dc5207a10bc9a181710e9a04ca005c023002e002c7598cef02661d346e2402380163acc0008130802f000c73190771b89002e000800b078a0f7c0418cee801735bc1c2800b002e008c0018e63001e035c013822112fa455a013c0031cc63f54758800f19de017c06b912908c21f4c013819706ba003c06b808918b2359401a8ec104d62034056816902ca3af47128e3f0a864e3201ace6b0dc215cc9a840278006398c894835d18b233bc8558171026637143a586e08047025c2194017801633bc6b78eaf00461ed40058cef1d5e35bc00b80238e3e1f2c3eb8837008633ec11082251d023b0475681b5181e09e410f8eb70c0620b200bceaf19de011404480031cc6408c6788cff1b8a015c00b80231d6a41dc02f8e2502660fdc013874f0b7e3b02013c11703ad008e6e288b71221005e6e2805f01ea03dc7128e3f02c61d3c76085bf1d6a0da421f83b88017002c0258dc480231cf409e400f888611047608e6b1d79000e000800319de3e046e2400b80023d32003c10900a2052c6b7400380de061409780031ade4bdc4c6400380de06146e28f83025d000605980b700061a2400580071ade039400087631b8a01444c84001800e35bc0728cef01d23abc0008ebd0016398c75c80230022003c756401180be023431c400f800e35bc0728cef00be03a475780011d7a002c73181611d72158422080030d1a1a2434780d118b23c4c17e8e3f1d62022c1a28d86800f37140058e63000e02dc0a580748017371405b80b9017635ec6b780eb19de00f407780030d121a3c0118eb90166316407c800b001e06dc6418367128a077c0ec85950b56088475991570f6e0e3a007c0eb01de33fa005c0ef01d6015c67f40078002000c34792b91d72000475e8441000602dc17f8eb106060a8c0b68ead000e35bc07280e901ce33bc7578e631a0215841a2875f0ec60652003c00305fe3ac41818ead00023af40b68eb9088203440038eaf01de03b47318cef00be05ac69a400780060c0c75682ff1d62098c0008ebd02da0894005800719dd002e75c80011d7a1104068805f255900060008d6f1b8a01447c380028003000475980230016003c0138cef01b21c443d78e6300063ae405b814b06da38fc75b8103029213c49ad400f8006001e6e2804b1f0d00060058e63001e33bc02780e51ade000475d814b1c7e371424b939e8003003c67780e51ade03b475780030016398c00880231d72034405b856302960db471f8eb7002e10f476a83030002001c8498eac8023057c0ae8eb1059a3892007c00b1cc63ae405d80b700de009c01a8e25001e3aec2b1803b1d6a0dcc1e183f300221c643ee80a71d6e0db42158d6e814f3ae421e87328077129431d400f8016398c01a8e2502ba01bc013805f00063ae4068937d1d6a10fc12c80e900aa3abc05387151c263ab40e0803b011e022c75b8e3f0206003a01dc00300de002c731937d1d6a09640748eaf00be00d4712815d1d7210fc068802700aa029c38a8e131d5a00ec17e8eb0814f01bc0018cff002206dc911403b80de002c731937d1d6a09640748eaf1d7210fc01a8e2502ba009c02f8023068a037c388875d19fe))) (q (ReplayFast.packedGroup 6 0x2fac3098be881b70a040e181c1003e1ec41038557003e14bc883818102fe0c3c9d491ef03521a643548dd501b61b9c70d88611dc2207430a40db955610645f440379bea149c00f8de7006e149c37082fb22d611d434382f701d219942fb84f28047246ca7e8f510046029a01bcdf50d021a5c8b5814728ae007c81483010a4e379c21880b901d2039c04f8ee70dba0d9433286970a4e1ec410f803707623d0c61094fd1ea2063c1dd401f8a4e0c4406e801f04261b844cf80db04aa09340508e530cc1036e00f852706221b8493c80dd01b609046fa40db933e1a0c188928b04a23b8c0508d770cc1025e5a1818f17c5007e06e83110a4e142420d801f0dc20c44341899f220e4be41858df10142036a00fc0dd083e106c2848097062200cc00f82ab0452441c1858df11afa028412a852724f24db206ec52701260474015852706224c2c28540db8622094412a8439042a222206cc4b30d9a37b2069c4dd23fa1132068c3dd192d02ce0c98e692a75029e0c792e50d760c546aa8846810b0144a16408389c6326a040c2c50701017ea95900f1c15010e2f9815880770e2c77c4035806a29e402f82a301022e4c01d893f24360fbc652837700863e5c11d81051ef9020601d808100be0404300803514f224fc33282c51fa22e543198649065a35f410383110f450206040803b2952017a040c5f5007501e60408e7880eb161c13e407187e2167a02fc03514f200ec02f80618bea1c1a02fc03b00af1aa42fa94da809717ec79a40438cbe00ea020c2e30d564a6201dcb9700762b3434f80411726269c2f1817d22620e847ec4041972e0cd401dcb97020202a40208b950d9e012c5cc80430075012e0208b97015204049178d270d2a02a482382a3006a29e4188893f02021ac49bb863524360754696847d16fe068c5c44043a3d2349a020cb9700822c4401a8a79015224fc52882190fbe2e6418a90471bba212431987ad0c4e0d1c1408e610142215a020cb971afe04fc192803514f223040c2804110762e62020c0a9020249d4823403d8bde1c1a01dd04f0d3a2dfa01ac10100762e4c31781cd006a2e5c1638334806b00d4588803d0ec22b3201ec03b172600f45a485e9056a366479f8b94807b00ec5c9862f007a2e643668035162204043008e2102ce2b3201dc041006a2c4411087b90d524ddc01d859c808300f45cc8035162204045cb8041015248bc316821b172901065cb8221159a18d49bb805b038e41d4a828f8d02f900f601a8211162100d601e8acd068600d45cb81a90d3e01043178b930b0a1df45a485eb090501061428035172e00f456681010a062e6494b91e9172500d62fa803d008218b401a83811729010602086930d9a1b443678b9917122e54353861a807b012c0218b95007a18bc5c9863f057d00f65058043172a0a945cc86cd050a040401e404b80862e541528b9900862e54025862f1726015c5cb80a9278a0454a3b40578096010c5ca862f17262e5c05482b5020218cc8e48e23081e2e241528b990d36411c41f88490ff21eb41428347089e13dc33c8ea480972e5c0548043172a040491782a51731010e31686cf008304041428a0b007b4284465403b9f5a17fc9bb86350b060e9c1f881b30bb900d6317862d172635645ca402d887e399a013c1cb1391008e48d81cf0aa9005e6d98dd303f2324a007cd4b0a9d00262788426800300046e240079ece4522001c5f708190006011805f0002389407a8eb900064d94677800f0075000e29490770af5000675c801719de00040138eb500123acc62c80430886454c760400180123acc02f8ebb0002000c1e283e30069000e0168e3f0006001c731400380123acc02f8023000231640018ebd02ea15bc75c905b19de003c0218d6f08864064760910d1ca6515c540805c800700b471f805f1d76008c2ad80030002128c72087391ee61fd438b84db090200f40018cd50077515c6b7402d8012017c016816f21820432016c02d00be15e4011402d8012017c0118fa102260432013c0091d66017c75d80230ab6000c1e48027090214a424c80fb005a38942528d850fe24044397844b092631e475e8b571d6d00b601180270a52002402f849901f6120475983691d760f2400190771cc60edc83c8ebc804f009c6b7802d00ae3892016c00100be3aec0048eb307920ecc25281d71f02101a013c023041a002675c80091d6a017c75d800300020f3c01687d70e2a009c75b842b1ade335401e402d80123ad402f8ebb079e10fc011855b002e33bc06e845e804f017c75d83cf20460104249400980b20004004802d19dd002675c80091ade009c007c00300be3aec1f48cd50e321f74389871d01a6008c2ad845f0882110c21e8ebd1d823adc9c3809716a638fc757814b001e398a004c05f1d76000c000901908563ae475b843d007633bc06e83e900961f5c3ea87150f9238a403c8e810012091c1208413128a16fc306403b80b20004016c3f500fd009e1b9805f1d76000c00080f101ea03dc7128e3f02c600b46b780270076047c39c87dd00960214677404b9d72017c75d80230ab603741f4804a804f0fd41f98ebf004e540a016c0f51c4a03dc71f816301160184016837300be3aec001800118b201c41e283f519de3ae40698cd50e22052c3978e631c823af40ba845722a6033c7608257224d) (q (ReplayFast.packedGroup 6 0x19942b9857126ee1a54027895b1f5d013e1229278806f4ddc34a93510ade1dc433291470dc20914a9c402b8ee24d4200bd1170b0a1df401580370cca19842fd931d1e52013c1d485ab05de043400b404f80561a5429586e10b0a16cc84f8f48806f3794015852b0d2a451c2c295451f5d00ae01585850d2a14ac37080370492091c07485b3075a029201bc02b0b0a551434a852b006e379414c91370b0a3d241d4877d1ec235b427540378a5610d421194f91ec23d241d485850efa4344320943f09d500ae2c2802b23ae1df433285fb09d63d82015c66524b653e434a852b0dc216ac7ce8f490496014c86880a4804315cc2b79350803f007c293802103b645bc34a9279022a55cc01b80930056251c285916d05f21a1c2d580b103d100de2938021003e076c93c803722da16ac8548664806f00dc010801f03b604547fa841b186a17bc01980af1f2100de00f802103b604547fa8037009e30d4015404f803e008429381db006e49e4ab9869525a204547fa89470a8a150c2a383c319ea17bc48e80331f22486ca5a40379c0a16ac8a44033836a1f12010d377004200cc01b841f005630d467a8023009e016415193bd05a61a4420b85bb0cb90166011802b19ea01643328d9d0ba2197202ccf651cfd013e2938021006600dc015841f186a008c968801f009e01640d4891b2536007c0108033009e149c01b802b083e30d401192d100b23d442978055012a1b1c71740958312009a02cc527004200cc01b802b083e30d401192d1003e3d4429793bd062a0cdc02a8473123617d4332865d050218cc1a393310dd901560e781cb1549013e02a8527004200cc01b802b083e30d420d801f012a027c02793bd066e10e402c87710aae3d843a6888680b3149c04f801f004200cc04a804f006e00ac20f8c35277a10e420d82d100b223841d180e280b3149c0108033003e00dc20d841f005630d467a802300aa013c9de8337013e10e42fa82a325a2329c33091430aae3d843b282ef1b65013e04f8527004200cc01b802b083e30d401192d1003e025421c80db21363e4c02c804f01921dc444340c98cb6032206dc527013e10e40108033006e00ac20f8c3500464b440d480550dc233d420d801f012a198432e915b01b6151406e80ef01be1bcc17886910b7203c407c83fd0eca221a07cc6c9025606b47468a2f1caa158c74540f185ce3f443618ce500d1037ea02830c81bb033c9188c5b29a1036e3308527004200cc01b802b083e30d401192d1003e036ca73923081b7149c04f8439004200cc01b802b083e30d401192d1003e02547c9805905ca36ca04fc055004200cc01b802b083e30d400f809f01b6037433080e9025a029206ec52700464b4484d95230619027e01b8021006600ac20f8c350046106c00f809505464ef4168809f01d207143588e9b0cca16dc33040db803e00840199029006e0154293802b083e30d401192d1012a036c0749231227632c418685e30536066c17282b91c76277c65e89dc81b7007c0108033205200dc293802b083e30d401192d101930b9467f40558a4e008401980370056107c61a802325a233d400f80950192151c0c08175201e4ef418681a90d121a3415481bf0cca17d4173891b00aa40a4a7240558002036c948805515a6539206dce5503da39b201bc01f006e02562938e8880ff246c6234027839e009a02ad4fd031e3d4201bc527086a007c0108de701d2198433285c1006e142c97f8d44806f149c21a843100aa008400f8de701d2198433285c108f6051c2de90291f4200dc370807f012a315c0f78bfc812b07b40fc8bf880ff2fdc62281f3188500de36e82f91c2100ce29384230ca61cac1de83c10c52189c21281450d160b24285809f05b1008e36e868306150086011830f05e60bdc36e80370846149c06e802b19ea036c00f87b1083e106c04a8021006601fc13692891bfa403c836924d08721ab42ab8f610eca137c177929080ff108c67a8ca70cc100ce29388e10c02126c200907b05de44ec16b94e50352246a010c023061e0bcc36e8037084603740158cf501b6007c3d88033019202dc2a3817f02ea403c10f924d0bee008403f80f1183a037a078c6ab0d7a1afc121889e8067008c18786dd006e108c06e802b19ea036c00f841f08364bc401940df85ce33fa019c095043e0084019924d0b7a044406785270cc237f4074843907623d0c7e885570d5e0b9c9484023806e108c29380dd005633d406d85e3003e442471586e12816037c0e48cb522ea0b9c0118c4681bf38ac29380370846007c06e86e10d0600ac883841b060e37c4884852f01b6107c207820701be03c40cc8f610bee13aa07ac5211e8103c63418277004200cc0888307062a178c8fd80e308724bb40748f610cc217dc258863301e203ce48d8c2081e311cc35d883f0fc2207407886d70daa185454c40f18c3a195448f40e38bee0ec206fc6831d390376284802a81b7007c01b84230f8a070c0e087b108360254293802b19ea037406d865d0a8e199472981070ee235940748f61087239242ee95490d520b9c4b340dd8cba1bd437783070dba1a4206dc01f006e108c293841f005633d429787c5038200cc01087b10836103c10386650cba18cc06d850d0242441c0bf8c950dba4ea492681a90d321aa46ea9425283204044148e1b1036) (ReplayFast.packedGroup 6 0xacc0e38ea10b65078608086970a2a4b440d441af82fa079c95e883f03c207ac9e1862d035d07ae5428a8e83cf46140be8a8d129a2f820f0c5370a6643742888baa83bf152c76388d883bb1934067909d0df107660ec89bd031e271a0ecc18914b507561c4833883931b6484887932591070e31789ce838319b4094c0a90d6d01d634f8fa510824fa453386b6805f160c2f8832f0f7201d42d88129005e07aa0dfc01f038618ac0e085110fc21acc2ad8603039227240df81cd13821f642ef41cd979a0ea406f8a4c8393007c0e1862b0c0605f418881c9144632cc2999047141a4f144208fed0c0e06a415183828393180ca14801f02fa1acc2ad86e30bde4e6c277939d1ae9070e301817d0d9e1a6c29a41c18d36180c0be91cc837f14444e2400b8016127a0dec5f5036e056c3548fb1016238c425889cb138218ac0e787e48373137c7d841ad8a4206620d3c3130c1d06660e782b3051212243c8415b837206f44f281ad140602a40ad8159002e27f40cc8a01037e281434d88e5186e354414281a6837f056c8f48158837b06e40cc821b140106e60ad81590bde06641c08a0082b70664500815b0367178c304415b83721a4c0d989bf0c5e056c4f281d100d632a42d041b9836626fc2ca8069140a280c2f387428367056c4f285950332280443e81b882b7056c50181ad833204ac500415b8bce073c2ca8069140a066450087432a0a26fc4e9815b0fbd069e10589be8333069c319946d0331069e0de89fd035a066434991a90a2a069c0348a05036627940ac862b00d60cb441086d9040e21849f889d305460d2a0dec1ad033206de3498dbc836706b40308198835b069c0ac8199137e06b4187876113a636642f1860f13fa147c0d941ad834e26fc0ac81ad13fa0664301806b003e276c26f8c7d13ed06b64f289bf0ab623942888c76834f075c0d689bf034e005c4fe91e9140a18b4035870f1a0906ce316819900d638840b389d2835b066425581990bf6551c43e92a9194a3ec41f782e5038e12c41c28513075e27da0d3c0170a3e27f20cec62b19b506665018199140a47a403441998c0605f4823883f033227940ce89fd002e0564315857f039e08d20ceccb30a2227dc4df819b862638aa0ccc60302fa411c42487ad108e202c41e8f2710f621dc0358343003e27ec28d8cdb0c56056400b89fd11ca3f2c841831d06f1065e1058348832b17ec0c9c58514ad04ce30090ef115901c631a8071026503fe37880fe8303358c940417f874a39ba0b8c54b0cad02de05b828a82df086c139416d8a3e08ac1168e3682d70c4444641658a3e0bd20b0cf2503ad01d62f8807482bb2b1c0ac85ef02ba274c00b8abf05661e44405816a82bb071c706415982b229b40b08b0502ba1d845608af10f221f9c0ae8161160a0c3c0b78b4b003e183c5b08b6902ca177a0aec16f0c9e2dcc34d815d0f26212482386b90962326c70e415d82da0584582817102b2086c130815c82eb02a4823417182de14845a5416f9fda2c140b0c15914da0a144ff81cb07350576327806b04361d8466d8b7282b30c440b78b7302b20d445a5415982de2dcc188815d02b22b0494087910fce05942ef816082df193c18b817d208e20fc3c5815902db4a04560415982b21d844ff8b7302da1b5ca048fed169505763078b6882934db40a441598622193c0ac91091f6212c400f852b06a22d842a08b69125e2d2a0accb7302b20c5497d813f02da1b5c0ae416d8c9e02a4188922f003e38ac56c416b8bfa075a0b2c4b303ad057632780a90d361adc41f87f902b9058600f8b6082bb193c00f8b612742075a0adc0a90d361adc42487ad062a2164963834682b302a4327885908e618cc2979191160a05645b4864f0a9a35420acc64f12aa075a0a5d11704fd05160808f63006904d614993f2826717d403a9376825f463c4a0925a825b341c671412b8bea1822094c6a90be207a42d841239c060f7c6f741218d563eaa08fc46b1d2d045e31f8216822b073c142872d1a7d04464a988dc821717ec1b7410987a23682006cdf3001a3602083ca4f1e7629fa081d3af090d03fe73d8e77079a338207cc8db02ad03c68bd82e91eaa1be2077c1cf1469036e27080db01de0b1451c40ef8c06038a06ec86923ad036e06e80c90152178c06d84b1066a28644ee94a5146e14dc41a8fed13dd03768fc8fed01ba286406d84b101de13744f786bb108e202c52585411f9a4fe4972852f0f8e28da077c0dd01de47e450c40ef81ba12c48fc869d0d6a20fc16f89dc81bb0cd406e80e3a34a2f3406fc01f19f9037606d84b10d76211c405805901ba137425891a508460a944fa93171f99037602c80db09621aec423880b107e1fe426e86cd0dc64694167840f262e217418a87df01ba3c5c7e689ea81bb2a6c72c89c281b7137406d80af1456371c25884dd142e3b0c41f87f901ba036c0578a2b0d2e14b48d2840f0846037c39689c681bf288450b851b0ffa4c5ca2786e081bb162c06dc4dd01b647e451540db89ba285c34e84b102fa1ad441f8a2d0a5a30f430840c9874a3b92057c3a5015d02c631f8470815f17cc898409fa8d2180404acf950d95024e177891680b3086c19a40539bf629fa027ca27171e133c5b24037aa5a16ba00bd377006e53e400b804f003e38ca027c247273100de2f780371ed2))))) (q (q (q (ReplayFast.packedGroup 6 0x8dc12089ad208e178c0404241808a021c147806c836306c4119802304820cd446b869f02aa3bfa0d8c2330046090419a8247135a235c34f815503621ada123c2410046055482382438bc602040be4241839e08de011815502ea08cc022883b135908ce8f48017003e055431a82330742087a119c023011626244d1917d12e5087e011869b02ea008c35b85e3070205f20aac04502aa007c10f422d8ea6090210fc21f107d08ae9f488d6843f20743fc80230116023c187821f23ca01644bf91731c56252210fc30f0116023c4bd91731c56250a0aac155061e38ac41f878b0ea6339c0cac08b011233e4464417b9202037a0aac3251afe48341518429061e1a5401186b3011e022400b92d1007a1ec40aa801f0baa38ac9c688b305c2037c342824309de16cc2178d7282ab48345b7821f2319054e67c88aa828f008c0be80dd80ba1aea038ce1923ea4792022c023008a02a400f88f701ba22940388903054a24343a1817511fe20fc00b85850f1623ec8ea86fc80e303744528071003e23dc28d86d100460114054862d0f05037600f88f702a650a4476407180e223ec00b80dc80e3071c03880dd839e23fa038c02319661f34476404580460cd40d488c311fe161400b877d11f6239c65984d301ba23b2011c045004601c447d8147008a008c0bd81b911d901c6022802302f623b443a8071114a051c04580890a3e05543aa87570e7e1dfc0ca91f111fe2dd40f688e6832b0114011817b11da01c445281470c5a18bc481819511fd05ee011804510ea022c044852102aa1d543f192a511e501160228071028e02240bd88b52302063c3aa87591f4a1cfc3d5886f0dca500445186ab1a1e35842588fad114d05ee022807110de011403880171172022c04481891682053a022c1cb028e022c044817b025608b40c4804482f705ec0a382810a7d05ee044808d237608ca038c071046e08ac044824712ee05ec46886e51115091e01182370116022412388fb11e614c423792d5031621d2123c071046e051c045808f0112092c4af846f048e249a125c51b0116023c8c0818f0ea21d647da87ab28b213ea0a9c08b011e0224126407180e2008c486822b1312022c047808912e611bc4938189114101c6038822b0116023c11b897702a61d447da84ff12bd054e0388237004623ec0458089045625dc28d8153048f062444742378622183c0a34071804608ac045808f011201c44c4890d031e249c237897280e3147c2ad822b028e022c047808d046e46043a88fb52372091c4bf938f12f64e6c7d88773295601c2123c22b0116023c11b91810ea23ed48dc87590f56063c970819711a108de188822b0046022c047808911ee46e43ff875b19f223b41a8814684570c446758147828e007c4c041478046241c04580890a36051c3ff875b02a6062444e41478a36022c047814681cb021c067808b011a32fc72180e501d20b0c660402b89c61804015857a804708ac0118247046e069c045808910de22bc76d8cf8848f08ac0118fb109be08dc045808911561d844648bf10a2a50c211bcfb109be02240468247046e18dc4a142479f6212c4123422d912e08b444942478a4209043aa8fa50fc64e42120c08b011233e2011c22b004609020a3c24709f9008e01189b104564794411822d117a092c6bc895080470c3c01188bd028e08ac045808f01121b8493f8529130209344a841478112023434b869512a226a412587811971008e1158089011a0c4c6bc89510432095c93f80231826051ca2b8c2684af022c0478089130209368b987ff0eb633e2125c08b01121d6467c4241802e26a2116c089011a47943bc8cb88457007c115822d04822272123c46f12d90906115818b003e08ac1168981011e09944b6422d8482091c1168fed110108b628b808f0116092c27d852f1e2e46e40448973258208b2125c08b0ffe1d6c0b242479f6212c48db424192b2222c3b0844711a108ae00f899d0ec225dc28d822a845b1b94467422b811602245f888d484530ed4224422582a21fdc27c421f864e32bc82c4217958a2c245bd880316d908567668da484272f645c28a32841b37844e8420b98521b82013d4fd0316009a0f8c1f1166d07ce0808447118e00d20f7c6d10dd107b60c58d6081e3073c07841eb86fa0f0a0f3cf951c61078600b81da8227537c6e893f481f7071c2ea40f183962a1a02ec05d03d603c454991f926f503c602e80f103c1017602e8b5101f60aec078c4b903d50176089862b066a079c02e817d245e30ec3578337052203c20bdc6af062245d419b90ed22f605ec7ae86f8822718ac36781eb03ce0174258817d245e3db482783850d32044c23b81ed1ebe32320f6d145084e45220f5c1e700ba05f4a7794f50da207ac2eb862b0e6d07ae3598017041d079e25881e7096205f435981ed23fa0c7c6e881ea83db1acc10787751ba21ddc0f6939b0bad07b6367805d033907ae2588475218247f492c838501f632347ef8af283cf53d45a891fd01f7056c26281d680bb55bc02e80fb03c3005c35241ab8dae011a07dc05d0962163a02ec51f02021454258817d03c234e434e84c11ab61e641cf81ab01f61adc41f878b0566071c21c8d6900ba1f441b8836083c312c4359831f23fa04020d7c17d035e14540808abd1eee4af441f878b03c2169c1df83a91212) (q (ReplayFast.packedGroup 6 0x11ac65281c707de0e1408140f7821602e65e883c5016202e2077cbcb03222af47ee8d5715d602a435d91f71092071c0b6816b152d039651484c3175d03560e784811316039406a86d70a2a040401594ff0fca2d9a072cbd72ade502451440d5839e2ebc6488a2881732f54315918501722e446858baf28e628a205ccfb10bea1aa42708e3116ce2af4052c5e9135d023643882b2810f010458794d5006a04043558fad096228240438b91066e45ec15282e91f75021e15b813280db497c153830f220d018e043806d1472018c4e6862d00e20404367948880c701c40808a1100da28e4367806313e60c4c04681c705661e443c987e70db218ac51a869527361b849ce85270bbe289a046c071020201b451c86cf26ee523c51a40718a5601c403189f3061e3ccc51a80a5235238ac086808c814b01b451c806313e60c3c7998a350afe18ac4e68a8905661e3c40a881b0b9a4d3a046c1cf184101c603189f303c20c4c0368a39002e28d431581c70d9e38ac72d8a1080db01b4077941100db023403189f3062e2734036801f04363fb451e8a271ce2278450881010d460a749f4816708da1e243c8862f0cf61f9c51a857d00e2177a046c06313e6086c046408f8c5e3e3431f820729661982046c08d00c627cc2958017085a0bac0ed8c4725a1023600b80ee8117028496e406380c628e40458a350c56007c51386d10a365232045c343002e1dcc023408983a2146ca29406380c62844043c52d0d2e007c513851b0da246a44e68773146a2a2485f4063803e289c3688063146a31f418b89cc81031e8c7db8f6f26da367a031c06309021614038c77d002e4e72031c01f144e06042ef89e10fd20a8c3d687930566071c7b781cb1399011e1778045821a067c1068d9a8053147c0c3853b0acd008e03180290046011c41f804502521a7405492d912c900a60118047107e0114094869d115e01140148a510046011c41f80810089018e0118047107e0114094869d02ea47a44b94045808e20fc014802300c601c434f8f1f0d6e179c2f58045135a24cc00b80af05b501160118045008e20fc038869f0d6e17ac014858b10c21e949f881250c66466c16288a680e3018c023883f0052238c162821e80c70d54014404780c6011c014802300e22944040c175011204a2038c071038e018c0148045068608fc06a407180e2018c3c58029008a0d0c011808704fe0cd41154071808e1e2c0118f190251018e0238063011e022c038814702a60204046408f80c608b40e588aa811b00a40118a6308ce02346ae8932811b411c011408b808e1e2c01193e9055a070445140638ea6011c045802300c624dc3b980452302263a045c0290046005c04582c502b225942608ec2811700a4011833502ea04a415280898d3a25ca031c045230222d2023c78b279e011c014811d0f1602941d5806323aa039421187f90ef6022c0478089011a02e2072c78b075647543fc877b0116023c044808d1b06014449080b9817232e48d388b08173022c04791a712f502960238029014a10841cc8a4c814b1e2c0238155023a022499680b9000a14b40438029014a087400d808b011e06542158d908173021c0148155014a087401c829d0116023c07b82b3017240a489d80e5199207e472340e58d2e00a431091d72a0e1ac411940b9810e00a410e803901ee01141a180230d66022c0448be71ad618842e582ec814b0a740148087036202e40528cbf01ee21e401c91d7038a08ca05cc029010e022c047808d1c8a18a407b8878814b00a4043841d0856018c11981c5007203dc0529001061a02e40724233846e008a0d8c29d0a5a008c0438891036208cc215801b038a08de19a88d68467023c0468dce83630224002419585f638aa0aac29b055d047602288490f5a1e2c0148087043216442fc80290622021c08e80dd0432071c156829b23a605e40a440dda79e094a023c753005201141a18023010e0374116811d008e250c2c2827f0efa005c054891323020512023c023045a0cd405480dd10921eb449d87f90f16008c045808f02aa071c15680470cf21b5c27e41558052008c0228f750669054e0e3877b008a02240469516828f1dec0228089011a545c45540718ef601140448071045a4acc45540dd8ea6022c04481530ef60114044808d2a3102063c5875300522bc4152819480e31fe4045808f128645cc00f897a805300a4011817d010201c48f24081804601140be8081132a03748c186ba81bb01740114081810220fc0a340818ff214ac014802302fa022c04792d9003e22ec4bf91a922e61a5c4a440298052022c04089b7008a008c1a181a902ea20fc3fc89a5011e005c00f8995237225fa014c02302fa00a4038c81f10820372014c023008a0d0c0d48081005219a433b8129107e1e2c3fc8a490116023c4d6801f12f613fc4b24029804601141a181a90102023c04686170c3218b43198029135a22e4038883f02e901c6045808f0ff20c4400f897b22e646e44a18e17131d00a60118045068606a435880870d2a160c9bb85ef0c6a00dc2ec802910aa37ac74d807116de198a040c023008a0d0ca7181a880e3008c0be808f011a3e142e38ec8808b008c0aa8233010205f4022823727da235a022c023010205f40d88155008a0cd40388175107626da040c0450046016411981550046) (ReplayFast.packedGroup 6 0x1b0c2df8f0c824b0494356808b173a37445c581e100263ec42588a0d021a2e0423781a71e72076c0e08db305c62b3a0f0c1251ba22b64356808b173a51a403481e10962283403b8189027a1cf43a9878b1d064a04159813f159e35c479c41e181163ec45ce4125a9c6022c5ce8041017e28340f98ace808302fc5c0401583c2165400a80690202049200ac08b002a2f7c0f0808b04662efa00ac1e100763ec42588041046a0604090810125021e443f38485002a11ac50d4015853a102c1c281f317661b9404c8014846b2bbc56e8233839e02320f0c03b01162e8450781e1170601040f98ad083c3022c1118ba0807700ec009808b174200d42ca86ad141e073c15987910f161d040f081ed09623eb4034403ba90600ea0bfc01f25b504be2cb8512807704bc369808b0d5a05fc5ef8b3f031e164c3d2880706920c5437d852f00763f320bfc595020205fc0348389033105fe3008d17021a067c6d5412f8202522c3c78793102a1b643378c24814f017407a408b8d5a022c0538651115247249cd812f1ece4d7a097c1950115029e04581950465022e097817d0116528c034811304221ab40bf8035014e004a097c12f030e21243d688471016528c034817f0422022c0898035118a004a0bfc08b294601a4089810122fd04be0458335025e2b3c6598aec825f022ca5180691fba044e2668c8e8117374410886ad011608d40548187107e21243d6801702fe004c09782370876044c41042379d224b6456c417f846a05fc05480f4846b0d54119408ba17608d419e86ad228a188c19f8dd10116033a11ac6ad0466190405a86f6846708440d4422da57e2efa100d1d70a5a22441d48ea083eb1b4446641e9899a03d20e2cf9b0acd02de2f6832f06561fec66380b71e39030e2f686ad0c8e42ec37c80c31ded042e3168af115a104165208a73136a29aa05fd39b017d0336366943a817f042c0e28fb081570404a2940459be632641f58df8800300041168017003e153a000c22d062217bc01e80170b0616bc2d6939b008a07a434486a90d6200041b983c3238e0334331823b06810006173800103520c4442985db0c92253c055894503ea354c7678ecb10660f445b640ab9dda007c20a40458bde00dc2d683112a8e01149148c1b060a16041b980be808b17bc2d785ad2a8e00f400b869504020a8c358819524360ebc69681050156405c9548044845b08b42f7801712ea0cec96794150aa108b634a8450843f2bec2769258840b134c2638b8e83c3147c3f54081843202020eac1cf03a905c6368912c812b0254a34401383c22c5c0098017162605c41628b15035205f4640818682e3078458b8013002e2c4c4778afd0bca073c1028a5502e22c64823883f062e204470c8b1482e325d40b892ce840b078458b8013002e2c4c57e85e525b1078600989e70d5251a457e812b162a005c58980770bd2073c70c88170eda0814140865e8027004c4ba8337002647a4589833525362c5a009c03503c22c540958b17062e295449b8b1326ee071c0ca80131dd62aba0f0c6031632087c1168b130afe07840e78235162d08b630181e1162e08ae0ca81a8843f2c6401a862b1626007c2f7939b161e2bf429981e109ca4e742a78b170bd63c420f0c223163200d458689e70d4214dca2e86330dce209443241c5802e139a0e0c29d250212bc3c4852f0f2a242c37d41b1853a328207ec6b1043635fc19280fd24190656a088edd030d02ce0c3883f0152208491786d10165061e0c380a90d76411c02e82c51919061e0c380a902fe1aea0c3c0a90d76061ca51937a830f02a435d9047187505fe3579145096201743209257231e19846e18f60815b1ec438387b10b824642011c023015905d6011874e82d7008c436416980461c0200cc023003105860e79349107e05820a9c58b1b1d05261d58caa82431b8c07283c5023b04744ba85f5255204841619492828f0a1458d413386c64b3a08ec975023a4aa2094c12903160624593412993d6063c5104125871217a40cc41218d4e4b3c32385f50b1904767d886c324a103de26781d481cb039402c40ef979223d459640e5a3d2528c03440d5978e32cc5c640c9918e2b8a05cca09159607cc5be405981722f5c02c8b6721ee2e4406a8bd1002e2e440598aeb17964afc5d740b381722f5c0598761165d02ce05c8bd700b22d9c05980c917a102ce01180b917ae1aac15a805916ce26142ff8b75145221cc5c881011796132c0c892fd0e7a1e94403813728020d24059953b1b9605a412e8441207e1e7419140c981aa04845c840b981722a5c064893717a1032606480ef05661e4c42480e481df01645b383a11dc9032605c81cb152d02e605c80a900b22d9c19a8bd11dca03241c28b910e162eba05cc0b9172203d425b8bae81b70acc13d8fda817302e45e8805916ce2ebc4c5817f17961c0c41f8753074a162457d84bd0f32036c684816501de2bac09f8d7f165d02e60e780b881cb3c6c35b40b9aa0a2bac78d8edd0251016607280b917ae17ac35d883f109220443d680f717a2047457581cf0e5a386454b8bd50546016410c91d3165e23c40a48f6e823b02e45eb85eb01ca0fb2081cd69002e13b207bca2900ee02e45eb85eb01ca1aec4238741108a1dac41f878b26ee071c10280171796062c68740b98172039407b8b91175e))) (q (ReplayFast.packedGroup 6 0x2a0c63e806b817e2ea2032cccd0191016e7c58bc680ab1acc2a482a501250136018852d0dc24de4470849b24b61a2ca99932480930ad40d481b310fd00fe140922c8063012401f86950dba00c402681db22ca06d478440318d2e043401886dd00ca095402a86950d2603ca02ac03f00aa03ac36d809a80ab015401f86db1295015602a89b318621a5434b890f00aa26cc618805b0a5e1a5c04586330db64f142bd82da80ab00fc201805480cb01ec01f405b80b61a4c34b84e900b626cc34b808b0d2a1a4c61881051fce0b6a02dc6db0aed01260188660807f012401f40558062199201fc05b007e00a402a83d707d231aa02dc0310cca16fc3304055807e00a401886650cc230141e785bf18050126018903a807f00c433086650d261a5c2df804900521a4c34b84eb18f500c601f803100d61a543498697133e076c0568bf7123653cc024c4eb180d00fe035803f1ece1b6c02d8cac807f00c403580290d2a1a4c34b804918d60fac1f48c6f18da13944cf865b0ab6076c6388c4f0262110c01f8462809301ac01486930d2e0f4c0ad40318d2a08840ed806b009203b40184049844201fc098804900d61a54349865b0bc600a433f867d0d2e2fbc6028bf71816246c221808b00aa2ffc0a685e1180609bc03283cf20da4914603835317ea139460080e10f0a156c135816a826301ac01486db0262305c1e98cad182904c603586db02b204c403580290d261a5c635815b87ae13ac639415980d600a4349869707a60fa40a684eb18d9053603586db02633d9c02dc979086101260358029026231d460c80492a7a30244bc805a826301ac01486950d2605347c6817d12363044628804929ad01fe0ac822102620534136806b0db61a54349869700fe49142bd8101273a2fb4629823118c2246a03fc07f00d600a46238c65099a52fa0acc06b2a7d0536035867f0cfa178c30492890f621912098c6db00d602640a68cad026200a43d4815907a6317c1138c5082b32fec1138bf6829b0264a874131989e089c62e41058aaa3442035c5f700d502b636d80ed013701ec098843880d71a5c04d86930db61b7403582eb0152043433a409b8d261a5434b899f03b6246c0868c2080ff1a5434981db00fd01ae36d86dd0d2e043410540318db600c202dc3df18d100a602d802900d602063498e5c80d70574159806b0f221f9c01486a900b617d4718801303ae4a940ad406b80d6057415980810136514a040c78f0f161dfc3d2814d0101026e0568029036e016a034c8250f21016e0e0805b020a00a40348e211616026c0ac818d03ae147c0b040698bea00a202dc169020a00a434980690f7232942f8858307de23a402d9551091e3c820e0c15d02d200a4349815b0382078452f80ac83c301aca2941c1831a06446c687a720ba02020aec029038e32940ae418d805202fc0ac80b116d618ac08292a905c62c0c0e7815b00d6377c15994530f1631dc04041758c561c9a0b4c223005104160148fb109ce3fb40824161805217d40958b070c5603320aec1cf02b1041602b8028815b00a405f812b04c1026e05f80288103145401486932352007c491407583ce1d1a014c081015a005c0148159020a040403a88df2ac6087a03ac105010201d40c3883f0f1652148ec407580ea00a404d8080820b020403a810500520564035815d030e20fc3c5882102c218b45358cb30ee629920b0d48514dd05760408075013705f40d4834310fe026a082c02902b201d4000402980ea02040358595066a01a40c3883d108e2104793880b020a209c315892916d62de40eb805d12aa14dc68293f9005215944c9826b031a05a2082d56f010101d60408075015b05640b0815a80eb17bc03a85850102061c41f878b279e16ba03ac0810b0a01d48eb81c70b2a47a40ae95050bc60e0203ac1750b2a47a40ae8075015a071c2f79196815b005c04080ad007a4f54775407582ea16548f4815d0102005c03a87a7029604120bac175010247a42ca815d0d3e178c2414175810247a40ba859502ba06c62c285af038e005c9ce8eea82eb16548f4815d0b0a475c0e38a570bc65412056cadf1dd5026e0ae8211155902262908dfa810306c40408d7f003e4e340d88081241a086c19282a3015a4ea2040c01f16ca01ac04d801702b20204538862f0111020600f8b6501360c4470b8b4f08da005c034815903622c2403585930f4a05d4297808116ee18ac8e7827481030c4400b82a3010105d604d83111c2e2d3c0ba831716ed05d600f8b650a3211b404d801702b218ac6fd87c300cd026e0d88b09003e2d94496806b16da145c0c781c103c201a40ac8b7b0a660c5c5bb862b1232026c36c884f0ad204fc18e87ad106205d41a641e1862e00020e0ca711612527c5b641b183620c440e08e2b169d07060e081b1158a0a740ac806b062e2ddc315937483632b140e0806916f629c40f08b09063206c20f0c1c102b229c40f08b770afe0744562829d00d22dec351801f16ca01ac7f68b4f08da24aa0f0c1c102b20744562829d23e61e3c3bf808e83832b1400f8b65002e2db40a58a7103820a740f091e916f61a8c29991f30f123c9c7da8fed0dce2d3c3198f3718550786538801f16ca005c5b6851700d651e45bb41c1a3d2005c5b6801f16ca2dec2998216829700f40a58000808b383c49e8044834f) (q (ReplayFast.packedGroup 6 0x452039c65d1c0a182422d8426803309ec26c801900e6062483786b9107e211c3c587411a1d01ce011805b002e2ca200cc03109b2008c027852900b60cd42f28187107e211c40887530f161cb49a4874105420a7c0e98019031246a452c4019827604f409b8073010e00641c386d702ae054404e81630e8a1c6a043c71f0e9220dc0a78163028101f601891a880df005c011406b802e01f2027c065078a016c0378b2d009e38545c7818900d501be018802309b2022c02c86cd235a20fc295806f0bca164c396807fa35229da037c4d91fba01ba03ecc63171501be011809b015203d400b8b8a80cb3ec4011805b0962137c03281890026075405f8b2880d74bf439e912a80cb01dc018805b0046137c08680650d821b0c25883c5027a1cf43c582af053601ac644879b0abe0112035c3c5263a4ce46d581091b4901961e28d9b0f3601946498f4b00fa4c8c6ed4065878a01bc91d910b1e19008e049805900b6008c047807f017e04a40328a211446147c0e786cd28a60acc315862f0f1628944e287a5032d019602d81290046023c03f80bf00d62f1415181cf05661e443c587590f4a0d2482e8315151e4be4032813f1d0501ae02d812901260164011808f00fe01ac0438029039e51bc0f64087804601fc047809300b2016c094806b0d9a1aac0cf86011f563eb4043810d0962073c393812f1b5501ae36686ab017e0a8c0618d6100523eac0358ccd1715030e28f873d0e821d4caae87ab02ca3b4c1178349027e060c54840938242008a047c023024201640478ae313b22b5c25f8092811f016c094805900fe1e3498b86c680ff016c01180bf1652048402c86cd2ad601fca478b2a80ff04ac011c05b00462c9c596807f011e2ca449b8a59163602e402d80550fbe2d1c02c408f80b632cc0098585015e475c01481c709a63bac0ca8ab280ff016c659801303522cac94f8187107e557431587731651008e0118bc900fe4ffc5e3817d011e01640618101028a067406d802901f62f12061cbc7039a0d5c5e2408f80b6015203fc023179201fc047802904f6030c35c84c1174d030e0118bc900fe03142c291d7038e165441f878b27d2030c57140c5978a24dc18b8a8e811f02bc5e280b9126e2a3c10c82a306221e8c18590d9073e3c8c989407f806a2d7c5d340238046063c03f91e900b2023c5c78aa91759023e03f808f23d20164011818f22f202bc01480d525c22ba40628a95175a105411784bb1da648047e640d580b2063c5d684bb11f9023e03f802322f2016c96d8bd300022a54316808e80ff008c8bc8bcf00fe4b6ca478bd280ff008c5e7807f152a03546af805881ab0314574896f1759031615186eb175901fe011917900b618bc03f808f850a03ba03fc1a51ce1008e03f802300b6015402c80b9030e21243d688471016147c0c78fcb062a1f7c8ed8ba9126e2a0a011c07f23d2016402d8023015e00a42698723107e211c3c5880b01ba0ea4772869b0a3e063c7e68c3727f2051c86e402380fe04048f480590b0a1654301877d0052134c3919341108e212440587ad031e32cc7e58fcd0ad624e418d845d00464174318407f80fe00040bd81cd01aa016c0d48187107e32cc28886ff14ed01fe02d80550a3e461402d81a9030e20fc410805902fa01fc315818f00ba42e40e2407f80b606a40c388471016063c5d4805d27f10196018933680b7016c0648065011e01fc1088059018a2a3c2d38bc501524e6c0148fed0289031606280e1806236f2062c05b011e01fc01e8bc504223f9c02c40c3832a2f1202dc05b00ca35fc09f808f00fe061c41f87530422016429b81651429016e032808f00fe02a41088059278a18cc8c8855b00ca023c03f8187108e202c10880590152030c02e81af00b62e140df40c384360192047c76100c901fe03f8065006235fc09f8325007a4b444608bcf0a2a06140e780c5056501fe0b7806580fe019404780c315d22f3c5c7829d01922f24070829d0052039436693750c560b145e940e1840a0e2420540c980623972047c08f018701fc05cc33515ca090c43f408f80fe01945e7819b00ca2ba414e8983152a074405c93e90f1e20543bf80c3011e00a444c8f5f297a2f4a047c1d10bd24d3c0478bd28173019454a8ae922f2074431793e90f1e205405c86e30d5a03942f4934f06622f4a05cce7102cd01fe03f877300ca005c5e48b8f273600a41028ae9053a102c1c2863480ff084402c869b0d9a00f400b939b005201fc0be80b902fa261c5718a4715ce134c6db407f84224e6c02c80651fda00a400b8113235a20fc3f0807f0bc6026c05cc29d1a99026e4b88aca80ff005c0148113226206c41c2848b159501967d8809b09be019401484b100fe2b5c5be829d017e102c1c48ba880ff3ec404d8065096201fc05c89d9053a02fc1588a2303a206f205cc07f1f62019401484b1017202fc0ea8ae480ff3ec404d84df00ca00a42588acb00fe282205cc521118d02b605f8a2281373ec403284e70a5a4f62049c5370d421b3428f818b088e17f49048807062a1d4c3c582f502ae0abc09f924f05364be4523407fa50204643c887410271019609a8fb109c2138c1e280e5096202e4032807f012611ac57184af1441024e05c92bf011a072c523407f82022e9c5be8a1525fa50d2032c6e30d9a0404a3b931700ca) (ReplayFast.packedGroup 6 0x40ea071c17d05460c4406190471762007c00c87d103450376189803081b705f4823883d1e4e210434d80550186294c18880db0546007c00c90830706181c29a40db82fa411c41e8f270352007c469801880ab084402a4073a73601ca06ac52d283d034e285801881a3031c00c40c3866a3ecc0c340bd895a08a43fe407582e6370c55b406d8ea62e7c0ab86cd249d013625a80288037006c026806d1675006e00f8bbb009a2cec00d8be9003201d45ed8fed173a04149028839125d01d6026804b1675013603a804c8173062407c407580362fa41a18bbb003e006460680e117b625bc57a8ee90d42146c1128aa9027e2e7497d8003062a1564014401b9776031403a8ed717b6006c03182111676062436884a7014a0a8c19b813f25f22a8a03ac01b00c6084459d81891ba201d400c86d10a3602e200dc06315ea006c6e8807503de0062052c0a511b638da05cd07f13560c540a88157027e236c97d8aa2814b1b5c1178ed30eaa1d647d287ab056605b41a64075946a1b5c03a852900de2cec0c4807d154608bc0ab87550eb220ba03ac01f146a00645ce86d701c214ac551806f16760624117832902ae01d43aa84b11e0901b61088be9061e01b476b801f00323a147f68b9d17b602e410d8af50d462a8c366816725020a740528788817311b45f28dd5017a05c4033813f1afe2bd43518e1b0c1620aa052c6cd1f6a3c9c1878dd5003e3fb403680191d0a2e745ed86e708da30ac3198d150cf5013648a949915460a144658a34809714ac02640458b761714024402f8bea3ec426f810d005e138c014804b014a4df402240a5821a0292025cc8700d900be7d8917b28d61a9c27180290172401401785a30096069ca6d404b8a5615dc85d8d0d28d500be8bd8fb109be138c017804a81733ec4a3584e3005202e436185bf143a4c74a7c40b9a2f61a9c37d8cf324a2536a059ccc509ea3472054c1e3080e00a2052c0a50f2e034464e40a58246328a03accc30af5013e0598b1f0152073c061812b0bea4a6c5908f4f13d2013c58e80750172004c07b8028809f18ac0e7855b014a013c0148003002500ae28a802b00060402061c0c3018b007c00c40c38152145c28c8b1d0372004a05cd4d3015102ce05f80a981522c8a057c003005102a635980a900262b84a7d808b25be2c92054c003005201cc56180a923ee071c05781cf163d02be3598102806300c47e040ad80621eea055c03119b1028601892ea813f00c493f409d8062367204dc031021d024e018855e811f00c41bf406d80623cba026c0311ef101260188690800743dc001403980621b82001c01f073e00e400184dd17e5000e00f80390a9e000c02484151fda0bb4106819f1ce50126018852d0072007c001833525a206a405780490fa20efc5768adb156a063c44240398f822f34049801f073e14b401c849d0d0e1a3c036804c8073007c01c823f21ea29f201cc8e12276496a00dcaf517b6111c5dd400b85821f3a001c03900062384051839f0a5a10c4aab8bcd0136002c2c581170b95002e00584e100f63e14213840901961154047801b0922021404e8d7f05dd006e24e885b003502760188a450b763c8201cc0310006238405080a30a5a0e7caab843108ea0e4c20d8c1d028600e2028c2a301f9000e0718f8d0006086c296839f093a335c218861f2aae014400d83a300bf017c3304051806206ec3cf400380620e7c29684312aae238421080511e0e23841cf807b0922000a04dc68f153e0144989409381be4692047cf7f024e11e424e4087839e3ce203fc527003101ce03f806b000205f40398029002e044c31a8385003e1aec41f87e10f1621040898019261a00d40b8810b1fba290a03fc57500d501ce03585ef006201acaa88073154249a48b7819300fe1a2c3428c83121101fe52b806a80e701ac00085ef032501ae19a805b80b6015403540718062082487e406b80b6012402d81a900522bdc56d84c11d8620fc3fc801f00322ae429e89310ff9016e014806b066a2d8c108805b00b320fc3c5897100b101ae3b3806a80df00c4968406b866a007ca238211066a016c61f8fdd00320cd47ff8aed249614cc187867905360a1a02dd1ad11f101669408ace809f120405540238c5e44f200cc04f0032008c03880ad0046013c00c807100b627ac090805900d6276403781d122224b1c7e2406f8032016c027802300e2027c0de406b8032013c01180710372013c00c802300e21aac09080590d9a282463e9469037901961c48028809f013c037806515b201fa032c06b00ca061c027808b00b220fc3668593171a067428a807280d701940358187009e01bc42487ad015201fc56c81ab046e071c7ba407f8062013c04580650166061c037883f0ea602a4011852b00e62e2c4b880db235212c45488f610462340a039c031030e20fc04580590d9a169c2c9807e80d7061c41f87e1009e016c00983091635019601180170171013e018804f066a02a40c3883f0e5a008c294801923522712027c023002e288c00cc023003200a407286e31c9a0194011806b009d019602780191fce0392027c0190052008c027805b013d013e01880230a5646a40378bcf0032039437186cd0052008c54a80d318fa2e3a00cc0310046013c29491a900ca00640378bcf00b62cb40278023152a2f3403985e300ee)))) (q (q (ReplayFast.packedGroup 6 0x2ac06940ff839e006a06ac0d500b614c402e40fd8d9a070a07dc537015e3f32014c3c7005103e61e8802881ef0f3c01440f5879a00a2076c3d3005103ae1ef802881d30fac01440e787b200a2072c3e7005103661ea802880ef01dc01440d78bd200a2067c3dd005103161e5802881870f9401440bd899e00a205bc3e1005102d62618028815f12ec01440198a1e0062056c423003102ae2928018814b148c00c402d878e00b203cc4b300f1026e0928b9e8133008c07a40918a3a0362016c0d7005901e628e833280eb063c04f404b821a067c2a08da6808f03fc014403b81be10d2013c1db113625ac0138031991607dc6d7401d80f640142194001926a00eca518133259e000408e8031003e00747158046803b1b7c1229377003a114c21a401d9afa1544935801c8063528c08e864712ea24d41388031069e19742f780f303b61b7c01d829901da00a465680ab025900c64ba832b000200c44ba893504e24b3c7bd82988077191c330864701221974421929b294625d409992cf000209c407480cf08ae00ec715803909ca10bc054403b84e209241a7906c8003520c000802f0076005400b801b126a0a04a51802900960e148b088170eda018c0799494809742ec2958f4901d21ab48a281df03b900fe0e8862b209a4e541c2878f1e9220543bf80991c3200fc11c4001805e33dc05a8001188100ee1528354804350a4070801f008d00060b98001003e0384a9b4001804205cc00f8311250e3d140d092f501ce01d41288e61038e081c00a8001003615fc31586cf007651548218b70807750a40804021804201f200fc04b1fda0394014831300c613bc9ce8079021a01dc64f4015802a50a401d4015813600ec00f84b1000600a400a80af097602b200ac01501b6005c64d801b0386008e28d80c4803f00ec0018023003e030c04d801501b602bc075803c804702b400b802901c6007c06180150046036c06286a10a3607d429e884f28961fb470d8fb5063602f201dc03b015e005401180b7003e030c0c78aa9015900f60c780a48077038401d801701c500ee070803b002e006a01dc09b03a200ea00dc03d0035011e01e804680c700f403140f5807a041a029c03d00a5025e01e809681e700f448d40ef807a3212075c03d1dc1038e01e8dd481bb00f46a740db807a506206ac03d2341032601e8bb4818f00f459a40c3807a2cfa05bc03d174102be01e8bde815b00f45df40a7807a29fa051c03d1539027e01e8a60813700f4553408b807a2aaa039c03d117d01ae01e8b4280bb00f45e1405b807a2f8a02cc03d1749015601e8a4e80a300f45454023807a2faa00fc03d1fda2e8400f804b17be08b401e8af9003e00545f58023003235fc09f806313ae012c5ef403b807a2e8400a94191cb5008e06e801f807a007c0648bde803f00f400f8d7f027e2a9c0318165290e1d5200fc03d1fda2e8457c8015154e506400f801918fa060400d939b277d00568f4803d002a2f7c01e8023167e02dc04d4015807a006c2ad8015007a008c7f68b3e8047538c01e8af900462e8494087910fce00ec5ef8dd10032177c2588dd101c221aa01dc03d00463b7c0c7803b154e05fc052403b807a008c1a1855b0076052c00d4023807a2be40288bdf1dc250a401e829d154e47a400d80550046149496d4055807a0a7400d8dd5004607446ec866f25b61e3c3c88475102a1d6440585a5070a199c8604051807a14a400b805100fa3752028c03d15f2005c00d8dd10032146c96d86d90f262ce2024c475003100f60248051018600f4162805a8093061c41f878b02aa00f4162803d0b161ac40248187107e1fe402880c300aa01740fd8059003211a4773840f0fa213da02ec055007a162c358804908d2061c41f87f900a2030c04581010c7e3b9c6c9840f00ba006202ac03d0d6201542c5804900a201ac295858b0c7e364c9a98661043611fc78a8d97087101ae01e86b10b16093c02a804908f218fc3308fed0c4a3c5406a4055807a08f402a405d877e13da02ac03d223e162c358804908d2061c41f87f900a2030c02a847903f614b400c87d1022e02b40a48059014652dc21b405980a200f4061852f1ace0efa02ac58b0d620124234818705ba030c0458d13020200641df8311050d014601e80378b164ddc2f78f8d006e0c5c83a403d80d600f402c8054807b0174028803d00e6061c41f878b00d601449e7820080d701ac039c07300a101ae0c3883f0f165214028805d007a4e6c0148187107e1d4c02c817d1afe04fc0a28cb302ca270202ec22b00a1016600b805080ab01440018475051a4962028c05500b200a40358187107e1e2ca4280c3139201dc0c388470e8220fc3c5805d01860acc09e81cb0312014452e40598006015402c818700ba05f407a80c30c9629ea02cc17d00ba030c20280590d69015602a817d0186027c05780a7173d02be061809f00aa02bc51b8003018600a4035807709b2061c4238741027a06240258b3c815f05f405780c317ba28dc5c284d70a5e1aec41f875302ca04fc06383be815f030c689409f8186036c0be809f17b22ee429b8212813f030c06d817d208e02bc5cd85210622038c151809f160102be06d80af018605f40f48b9b0a5201f206dc0e101b5038e03e817d035200848c889251181036e06180db01c6016c0d480e58526) (q (ReplayFast.packedGroup 6 0x16e0008b8680b3396463b4027800a005401686cd0026063c0138ac90d562e0c3158851104e1b643a08fa50f5a0d3402c8fad140e12c468740598d9a18ac06b8736805b04ac00a4027a56228fc3d24005802a3ec47f684b100aa1b0c171805b29a60014013829d017e00b428982ad006a01643c591bd170241340888b82804f009c016c015000a02fc0308062804f005402a82e31fda001402d94d302023ec425893b1056600d402c89d500d22b22002c01500d602fc149800500be0acc00a8027005a001402c8fb100aa1b0c1904027802a01ac14980bf000a017c03380590d9a3fb402d94d3020201541718b81159229d42cb8166800b0054016806b052602fc02a802705c64ad4863835306be016c7d883f900f63fb4086806f01e200146da8dbb1b5e36e40338d9502be099c1b48b54805b00540358293017e009c863805b1f620fe403d94d31fda0434a7e80051b7600b46dc406f802a01ac14980bf00aa0b8c04692bf1c5d016600a800100b6534c7f6803500aa0b8c5098ad5088e2e1a013c02700d6005402a82e3183601647d886c106a602743478304804f00547f6805b29a601540868fb10d8601ac1af80bf0526009a035c65f0029016e02d801480cf005402a81db1fda04347d886c31b7d018e00a805505c63ec42588e2f0992017a030c0610029017e7f6808680bb01940cc405b9fda3ec404084e680b3041c00a403192d607c40184055a5520052026c0c3018a34a2014c02901d2033c07c8d1a8053013469280291a5d014e78180f51a790146028805300aa0164061810b1995016677a84f51c95015607480cf0165014e02980e9019e348a029cd3b01863bea028c103023603ac089404d81d603b4779404586220762021c1cf192100fe0c88011a5fa004201ec597276100de2fa801480673a7c75380f71d45008e7d880148043180400a401b817e005200bc1b9002b00543b98016802b00f4000801b006e005c001801500660084011804f00d6031c425809f0c5e0132011c021002e0054000803301aa1b440118003007a006c01f80430116028c05780fb261212b2021c017002a000401980d50da2008c001803d003618bc4138fa51cb21fb40e881c303920ab405b8e34807f0144064862f0386063c6a080e50ad100ce01f8017000250a400a852d01c602b42e48032807f00dc00b8001285200540118003003600fc02e805b0116011404b80af23ba363406d88090e1a00ca01fc01728520054011800300361b3401f804300a647740284053815e23f2021c01b002e008c00a803728521b3401f91dd00e900fe8ee80a2802b008401b8023002e000c01e800100c6010c06d80e3002a00fc04f8051104226ac05a8fc30fda3a0c71a84ad01a100fe02180e30002036c01194bb003500560008043002a006c01f808a80870004021404d82e21fbc25640458002022c0e8801a807b00f401b80210046000408b804501c6013404f805101163cf4350828128c629a2026c021007a011400a8001022e006c2bf80170006008c06b8642808b000408b8023008a006c31780011dce010c20780ad01aa396403388610cd611bc7e3805c808b014404580450d4220147938ee700863f1c06a80ac808b005c0018037013e014404580fb0086028a01ec001022e00f2021c0170a5a00dc268403d807a00dc01080230766000400d81c3013e022c18c80550086038c07985a080871ac41518073002e000c29680371f1a087431f8ee702a6162c9809353008a172c0a489e300bd00f600d80170006035a01bcfed002d00ce056801f8092034a00bc10d007a02e400b800109d2083c00f835b102600e470380d500fd007e080803709d2083c6d38c3301de37b406e4017807a007c00b81db007a007c00b916f24d20c3c02185ef00662474332865d02f20e52021c03d043618fc9d180430ae9005e00b803d003e00dc02981cb020a013405140539892005c080803728a5005e00b80ff021a36ca01ec021012201bc080803d000200dc029808900b200d4366860480df02640378021014d01be000809900b21b3400b801b007a00dc0374099807a00dc0444091800201ac3668013007a00dc010804f08d6024400b810118ce031a048c09f0d9a00dc00d806f83a2008c0e4403d807a01bc010809e80df00f4110800100d61b340098037004621443f3804f2416031c00b80f328a500f61c280010046008403780b90122046401e8673013212cc71341198002022c03a8aa900a102e6010801701e6008c01b811928a50266366805c8123000402d86cd0146008c01b8c7d1cb64b8c00d81c70b6a4e72037c0210046000401b80a700b21b3436c875b0172018a026c001011602440284037806e006c315801500de08f408e8037003618bc053806500a201340e7851280df000408e8037003618ac00a862f0042029c04580a300ca0144235806f0436026208ec037003618ac162801480df006c317811c806f000400b8037002a18b4090801f00de029c02880a30fb2022c03f8537120a482c30387288243000400b8037002a18b401080a700a2028c045811d80ea2aa2068c13f0a5e0342052c0a500f9046600081178da2036c0568ee68227393c78784f51e15043e64e8e0301ce37ca085cd3309ea34ea084c7ad2801041e7d886c306b104160e580a68207350c69b8cce81a7) (ReplayFast.packedGroup 6 0xc01a40398006040201bc0031a4100c60018b80805f000c5c1402b8006284a013c003140d007e0018ba2802f000c04d400780060044003802b004e005c02080e11391005e001810d000e00ac00880170002012ca28802f005236ac01894ad003e122c51b80c3003100c601c8a2a803f36aca56892f091601fc061894b1911005e2588022800f000c0068037004600b400f866529f21c140868007002e365c83c8045014e0884702837501bd001e9be8006803f000c01580030202008c258802d006e0034032801f007a022200fc0890027000c08680991b55004600180130022073c034803700d612c400f806501ae06b200fc003002601640188101023d0046008800100490046030804d01c2000c0318101002601a400f8037001a4bf44038049021a025c15e801101d236aa026c003004e013a024c0750042018c8de8030808f00045de4041817a00e201dcbbd00a62f7201cc0770031007e258806f017900260508008803314840c48010801f000c0154005a5c619c433992708007001400180a30a5a2f3401d4005800a006401b852d00fa4c4c9c0934c800b00dc001806900d6001424b808504d2125405180df086d001600192cb006e01a4048806b092e00e431a800d0006125402081eb008e025c00281d1013e0064188807104d2000405180df0116003c00f853d00ad010600180bb2ac2010201cc03700d201ac24a80388083000c01b806900d609a424b8091002e3d9c020911500a2015200cc05d009200dc343809100020a5c035848d00ce11e4039868f002e3d9c049804d0031017601b868700d6019c44a40579d3233b407a8e9e80ab01240558f67003e115c7b3800e808b011410a400b80160152014c05700a9003601b800c802f1024014400d805e008c2b9807d00d2003404380810546023c04991c70106198a006c069010e005c98e810d001a011602280f901d23262022cca301da37e2020c65908ae4b32019c06d00ce00d2013c10d0396009c080801b005e08840ed8c231b2a42fc04b402780aa00cc04a80550066009c020828503960884086801b03b636c404e8055039614847b084b100ae00349d880cf1b7d010602a80a500260114290808d00be0164054804100b902360e5808d006102a600d8060808b072c15987910fce004c952803080530154054805700520112056c0550152015c204409f8062062404f401980a20062029c1912416324400887e903f20422026c0cb1b510116022804d00a5011668f8efd01ce3bba002c0050089012e002804a802b4a9c00a40a7837a0052052c0051f29028e0588014813f001473a409d800a44a204cc0051665025e0028540812b535400a40919c620052045c0051341021e439801481070014a954081802a0014a6d4075a8d20052039c48f002901be7d6801480db138c00a406b8d8a0052034c6a90029019e2708014802700140094063800a2cc2030c00513dd017e00289ec80af1b0c00a404f800a2972012c0051679003600a804f0c020054701804f010600040068005033e26846d2400d800a005402f8057009e0154371802b08d602fc030810105ca3e547d684b1090a1f844038c2d00c60a8c03e83110cca197414a8025060a0c1c5a6905f1c1614040bb85d300190096002801500ae02fc030805f0202013c02a8f951f5a12c4015846b090a1f844038c2d00c6199414a82e51c06009481a82d100be030432e84590019018e0ed94fd1b75018600a8005012a013a01ec5990079017e00a804f017e380c02b8c2f00be018425884e3020200d45d881cf007a4b8a030c015254e013a02fc0050ab6067c00289b91b490166a69801480af005466b804f802a01540278e030d863ec2027c057009e375c02c8de901861c1464e40598bc6015c1b991c70cb9015e2f18df3021e03640628dff200a37a2027c04f1bd2030c99c8c9c809f362ca304041802a178c43980d6806700141724031800a013a017c005033d00ae00a800500ae009e0028015006200d4017802b004e004c05f94d500b2062405a80770066010404d853d027a029439e806d14f50106002801529aa00ac02c80770026062401380d7022a010202cc015017e00bc5068a13037a035c07e4041802a073c02c81bc8067001400a8031006a535405f802f0056009c00982a30066283404d80b500ee04f4350873d0e761d4c0368f271d0629ec85b8fc680670054018803529aa02fc06b8023006615b42b8807d039e076c0208e5e80670054a6a80d7006639cc3618e7c8067005400294d501ae0a8c05f86ab0f3615cc049807d039e076c0194041802a1b0c2b88e54806700540198e8f0d863aa2018c005004e004c2ad818f006202bc086819f09ce369a018c031050240ea018c0050026063c1a687a50f56202c3c5801b004e522c50685fd013500ae00280150036040408685150d56004c0208957110600ac4a580d7037a1cb411082850ed21e940ed820327b641740f283150c7a4dc436180308083006c0868041004d016605a80771f720aca020c0050026145402088cb0f4a1e2ca4282b3039e01f453d4041802a040428a828129aa005405a894b00ee327c7ad8c92804f005405f802702022ac40028013140e0624070904514e9009e01380410029009e0138035000a0054009802f170e1b34503818900b2038453a4027804e))) (q (ReplayFast.packedGroup 4 0x1c00c8001800e005c00080590072000c518803500862eda001c007002e00b400080590072000c0078a3b0086007a007c0070036004400b800100b200e400786cf0c5620843d28027005650040ff89ae804f001c00b8059007218ac00a84b10009000e00b802d0002287c0018bc11e9e05d2011c007003300542588026802f006c003802100020164008801917ba005c51b804724160644a564019800e006c008805900720054258800f004e008c97e80190f4a07f40ff8c9128022ec2011c0070036004402c8039002a12c40108035004a00c200cc0070036008400a84b100b200b401c800d00260012007c007001e12c400a400f80360044003801b001e00dc011806d007200a400c80330322009401881cf001a33444268c88804b064429b8567115a20141408f271335006600c8036801f001c00d8037004600040368039001e009401d8016801f006c008800f000e00dc011800100da00e4020803f176d0106003802300da00e40218037800e006c011800100da009c51b8a1f005608cc5184027800e01b4013801b0d9a00e40168041006e34ac0024037800e30f401b404180362864a488a1a806f001c350853700f234141c28863015a1fbc4f84027800e006c0368039005200cc013802d006e0332003c01b000d000e001805a806b) (q (ReplayFast.packedGroup 2 0xffc01680690872007482f800900fd00060008023000e006c0018005002200043668017004200b402c8039002a12c40c88025005e18ac8df4003800e006c00280010d9a005c010802d00b200e400a84b1001a000c0078726800b006c0038017004200b402c8039002a12c40068035000a003e01e80128007) (ReplayFast.packedGroup 0 0x4003801500f600841fc80690102002c0008007002a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38383 : (runProg 6 (evenMask 217) (s38383,get4 s38383 0) p38383).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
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
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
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
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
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
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4001 := (m.poolC true [11, 35] [2] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4225 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4497 := (m.poolC true [35, 52] [2] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4557 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5939 := (m.poolC false [43] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 10] [60] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 46] [60] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 30] [60] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6559 := (m.poolC false [27, 46] [60] 0 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h10 h14 h20 h26 h28 h30 h64 h76 h78 h84 h90 h93 h102 h104 h107 h115 h120 h128
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u29 := (R u93 Z1447 93)
  have u38 := (R u102 Z1924 102)
  have u51 := (R u115 Z2613 115)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u118 := (R u126 (R u120 (R u102 Z2812 102) 120) 126)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s38383 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3754,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R u20 Z991 20) u28 28),(R Z4845 u76 76),(R (R u20 Z991 20) u28 28),(R (R u20 Z991 20) u28 28)⟩,⟨Z1860,Z5994,Z1860,Z1860⟩,⟨(R u120 Z2709 120),(R (R Z7164 u10 10) u104 104),(R u120 Z2709 120),(R u120 Z2709 120)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),(R Z4011 u76 76),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1182,Z5276,Z1182,Z1182⟩,⟨Z2136,Z6725,Z2136,Z2136⟩,⟨(R u121 Z2952 121),(R Z7491 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4454,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u93 Z1487 93),Z5590,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2325,Z6832,Z2325,Z2325⟩,⟨Z3318,(R Z7823 u104 104),Z3318,Z3318⟩⟩,⟨⟨(R u71 Z751 71),Z4643,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1703 65),(R Z5755 u107 107),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 Z2515 57),(R (R Z7048 u10 10) u104 104),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3533⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3806,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1076,(R Z4876 u76 76),Z1076,Z1076⟩,⟨(R u102 Z1903 102),(R Z6114 u10 10),(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨Z2764,Z7213,Z2764,Z2764⟩⟩,⟨⟨(R u102 Z289 102),(R Z4047 u76 76),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u57 (R u26 Z1245 26) 57),Z5299,(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨Z2194,(R Z6745 u10 10),Z2194,Z2194⟩,⟨(R u57 Z3030 57),(R Z7557 u104 104),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z518,Z4488,Z518,Z518⟩,⟨(R Z1574 u29 29),(R Z5621 u107 107),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R u62 (R u14 Z2367 14) 62),Z6859,(R u62 (R u14 Z2367 14) 62),(R u62 (R u14 Z2367 14) 62)⟩,Z3380⟩,⟨⟨(R Z808 u78 78),Z4670,(R Z808 u78 78),(R Z808 u78 78)⟩,⟨(R u102 Z1750 102),Z5784,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R Z2582 u58 58),(R Z7075 u10 10),(R Z2582 u58 58),(R Z2582 u58 58)⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3860,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1108,Z5210,Z1108,Z1108⟩,⟨(R u7 Z1986 7),Z6338,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u120 Z2853 120),Z7332,(R u120 Z2853 120),(R u120 Z2853 120)⟩⟩,⟨⟨(R u71 Z326 71),Z4318,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1369,Z5448,Z1369,Z1369⟩,⟨Z2250,Z6767,Z2250,Z2250⟩,⟨Z3107,(R Z7596 u28 28),Z3107,Z3107⟩⟩,⟨⟨(R Z625 u29 29),Z4566,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1604,Z5649,Z1604,Z1604⟩,⟨Z2425,Z6879,Z2425,Z2425⟩,Z3437⟩,⟨⟨(R u65 Z854 65),(R Z4774 u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u115 Z1797 115),(R Z5813 u107 107),(R u115 Z1797 115),(R u115 Z1797 115)⟩,⟨(R u115 Z2646 115),(R Z7094 u10 10),(R u115 Z2646 115),(R u115 Z2646 115)⟩,Z3649⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3882,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1141 7),Z5245,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2053 u38 38) u56 56),(R Z6514 u104 104),(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,⟨(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128),Z7412,(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128),(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128)⟩⟩,⟨⟨(R u7 Z343 7),Z4366,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1393,(R Z5480 u107 107),Z1393,Z1393⟩,⟨Z2282,Z6791,Z2282,Z2282⟩,⟨(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),(R (R Z7743 u28 28) u104 104),(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u7 Z714 7),(R Z4596 u107 107),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1654 u128 128),Z5681,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2463,(R Z6897 u10 10),Z2463,Z2463⟩,Z3501⟩,⟨⟨(R Z915 u90 90),(R Z4811 u76 76),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1832,Z5849,Z1832,Z1832⟩,⟨(R u115 Z2665 115),(R (R Z7133 u10 10) u28 28),(R u115 Z2665 115),(R u115 Z2665 115)⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3760,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1027,(R Z4860 u76 76),Z1027,Z1027⟩,⟨(R Z1867 u104 104),Z6022,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2729,(R Z7170 u10 10),Z2729,Z2729⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4018 u76 76),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1206 u56 56),(R Z5281 u107 107),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R (R Z2161 u10 10) u58 58),(R Z6733 u10 10),(R (R Z2161 u10 10) u58 58),(R (R Z2161 u10 10) u58 58)⟩,⟨(R u121 Z2957 121),(R Z7524 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R (R (R Z487 u76 76) u78 78) u90 90),Z4464,(R (R (R Z487 u76 76) u78 78) u90 90),(R (R (R Z487 u76 76) u78 78) u90 90)⟩,⟨(R (R u93 Z1497 93) u125 125),Z5596,(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,⟨Z2336,(R Z6841 u28 28),Z2336,Z2336⟩,⟨Z3333,Z7830,Z3333,Z3333⟩⟩,⟨⟨(R u14 Z770 14),Z4647,(R u14 Z770 14),(R u14 Z770 14)⟩,⟨Z1726,Z5761,Z1726,Z1726⟩,⟨(R u121 Z2542 121),(R Z7054 u10 10),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3563⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3817,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1086,(R Z4882 u76 76),Z1086,Z1086⟩,⟨(R u102 Z1955 102),(R (R Z6130 u10 10) u28 28),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R (R Z2770 u118 118) u125 125),Z7225,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z309 7),Z4214,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u121 (R u93 Z1279 93) 121),Z5309,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨Z2207,Z6749,Z2207,Z2207⟩,⟨(R u121 (R u115 Z3046 115) 121),Z7564,(R u121 (R u115 Z3046 115) 121),(R u121 (R u115 Z3046 115) 121)⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),Z4497,(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨(R u93 Z1582 93),Z5626,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u126 Z2386 126),(R Z6864 u104 104),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3386⟩,⟨⟨(R u1 Z814 1),Z4687,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u102 Z1755 102),(R Z5790 u107 107),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨Z2589,(R Z7079 u10 10),Z2589,Z2589⟩,Z3617⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3864,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1116,Z5215,Z1116,Z1116⟩,⟨(R u7 Z1993 7),(R Z6363 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u120 (R u115 Z2857 115) 120),Z7367,(R u120 (R u115 Z2857 115) 120),(R u120 (R u115 Z2857 115) 120)⟩⟩,⟨⟨(R u71 Z330 71),Z4331,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1376,(R Z5464 u107 107),Z1376,Z1376⟩,⟨Z2254,Z6773,Z2254,Z2254⟩,⟨(R Z3120 u128 128),Z7676,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R Z647 u78 78),Z4575,(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5665,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2435,(R Z6885 u10 10),Z2435,Z2435⟩,Z3445⟩,⟨⟨(R u26 Z873 26),(R Z4778 u76 76),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨Z1820,Z5821,Z1820,Z1820⟩,⟨(R u115 Z2651 115),(R (R Z7102 u10 10) u104 104),(R u115 Z2651 115),(R u115 Z2651 115)⟩,Z3663⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z3939 u107 107),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1148 7),Z5250,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2083,Z6622,Z2083,Z2083⟩,⟨(R u57 Z2939 57),Z7420,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z363 71),Z4424,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1443 u76 76) u90 90),Z5486,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R (R Z2291 u76 76) u107 107),(R Z6801 u104 104),(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨(R Z3233 u64 64),(R (R Z7759 u28 28) u104 104),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u7 Z722 7),(R Z4608 u107 107),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u1 Z1663 1),Z5687,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2478 u64 64),Z6920,(R Z2478 u64 64),(R Z2478 u64 64)⟩,Z3509⟩,⟨⟨(R u115 Z958 115),(R (R Z4829 u76 76) u107 107),(R u115 Z958 115),(R u115 Z958 115)⟩,⟨Z1836,Z5862,Z1836,Z1836⟩,⟨(R u20 Z2682 20),(R (R Z7147 u10 10) u104 104),(R u20 Z2682 20),(R u20 Z2682 20)⟩,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3776,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z1049 u29 29),(R Z4866 u76 76),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R Z1893 u38 38),Z6046,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2740,(R Z7192 u28 28),Z2740,Z2740⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4026 u76 76),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1222,Z5286,Z1222,Z1222⟩,⟨Z2166,(R Z6737 u10 10),Z2166,Z2166⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7529 u28 28),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),Z4474,(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨(R u126 (R u93 Z1535 93) 126),Z5610,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R Z2346 u125 125),(R Z6845 u28 28),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3351,Z7849,Z3351,Z3351⟩⟩,⟨⟨Z777,Z4652,Z777,Z777⟩,⟨(R Z1738 u38 38),Z5767,(R Z1738 u38 38),(R Z1738 u38 38)⟩,⟨(R u121 Z2550 121),(R Z7062 u10 10),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3569⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3824,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1095,(R Z4888 u76 76),Z1095,Z1095⟩,⟨(R (R (R u102 Z1971 102) u104 104) u118 118),(R Z6154 u10 10),(R (R (R u102 Z1971 102) u104 104) u118 118),(R (R (R u102 Z1971 102) u104 104) u118 118)⟩,⟨(R (R Z2795 u38 38) u56 56),(R Z7255 u28 28),(R (R Z2795 u38 38) u56 56),(R (R Z2795 u38 38) u56 56)⟩⟩,⟨⟨(R u7 Z317 7),Z4223,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R (R u26 (R Z1312 u10 10) 26) u28 28) u58 58),(R Z5434 u107 107),(R (R (R u26 (R Z1312 u10 10) 26) u28 28) u58 58),(R (R (R u26 (R Z1312 u10 10) 26) u28 28) u58 58)⟩,⟨Z2242,(R Z6754 u28 28),Z2242,Z2242⟩,⟨(R u121 (R u115 Z3059 115) 121),(R Z7588 u28 28),(R u121 (R u115 Z3059 115) 121),(R u121 (R u115 Z3059 115) 121)⟩⟩,⟨⟨Z553,Z4510,Z553,Z553⟩,⟨Z1589,Z5632,Z1589,Z1589⟩,⟨Z2402,Z6868,Z2402,Z2402⟩,Z3424⟩,⟨⟨(R u1 Z827 1),Z4715,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1762,(R Z5796 u107 107),Z1762,Z1762⟩,⟨Z2610,(R Z7084 u10 10),Z2610,Z2610⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3874,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1126 u118 118),Z5221,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u71 Z2016 71),(R Z6382 u104 104),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u115 Z2862 115),Z7398,(R u115 Z2862 115),(R u115 Z2862 115)⟩⟩,⟨⟨Z334,Z4339,Z334,Z334⟩,⟨Z1384,Z5469,Z1384,Z1384⟩,⟨Z2258,Z6779,Z2258,Z2258⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7693 u28 28),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R (R u14 (R Z675 u10 10) 14) u30 30),Z4583,(R (R u14 (R Z675 u10 10) 14) u30 30),(R (R u14 (R Z675 u10 10) 14) u30 30)⟩,⟨Z1635,Z5671,Z1635,Z1635⟩,⟨(R Z2449 u107 107),(R Z6889 u10 10),(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3451⟩,⟨⟨(R u26 Z882 26),(R Z4800 u76 76),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨Z1824,Z5827,Z1824,Z1824⟩,⟨(R u115 Z2657 115),(R Z7115 u10 10),(R u115 Z2657 115),(R u115 Z2657 115)⟩,Z3670⟩⟩,⟨⟨⟨(R u20 Z153 20),(R Z3990 u76 76),(R u20 Z153 20),(R u20 Z153 20)⟩,⟨(R u71 Z1163 71),Z5256,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2100 57),Z6650,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z2943 57),(R Z7449 u28 28),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z387,(R Z4434 u107 107),Z387,Z387⟩,⟨(R u93 Z1474 93),Z5493,(R u93 Z1474 93),(R u93 Z1474 93)⟩,⟨Z2295,Z6811,Z2295,Z2295⟩,⟨Z3255,Z7799,Z3255,Z3255⟩⟩,⟨⟨(R u71 Z736 71),(R Z4618 u107 107),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u1 Z1675 1),Z5694,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2487,(R Z7017 u104 104),Z2487,Z2487⟩,Z3519⟩,⟨⟨(R u20 Z974 20),(R Z4834 u76 76),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1846,(R Z5958 u10 10),Z1846,Z1846⟩,⟨(R u115 Z2694 115),(R Z7152 u10 10),(R u115 Z2694 115),(R u115 Z2694 115)⟩,Z3725⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3799,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u93 Z1058 93),(R (R Z4870 u76 76) u107 107),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R u102 Z1898 102),Z6094,(R u102 Z1898 102),(R u102 Z1898 102)⟩,⟨Z2745,Z7202,Z2745,Z2745⟩⟩,⟨⟨Z247,(R Z4036 u76 76),Z247,Z247⟩,⟨(R Z1229 u84 84),Z5292,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2183,(R Z6741 u10 10),Z2183,Z2183⟩,⟨Z3018,Z7543,Z3018,Z3018⟩⟩,⟨⟨Z503,(R Z4479 u107 107),Z503,Z503⟩,⟨Z1560,Z5616,Z1560,Z1560⟩,⟨(R u62 Z2354 62),Z6853,(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3359⟩,⟨⟨Z804,Z4665,Z804,Z804⟩,⟨(R u102 Z1743 102),Z5773,(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨Z2573,(R Z7070 u10 10),Z2573,Z2573⟩,Z3579⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3837,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1102 u30 30),(R Z4899 u76 76),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R (R (R u102 Z1976 102) u104 104) u118 118),(R Z6162 u10 10),(R (R (R u102 Z1976 102) u104 104) u118 118),(R (R (R u102 Z1976 102) u104 104) u118 118)⟩,⟨(R Z2849 u56 56),(R Z7283 u104 104),(R Z2849 u56 56),(R Z2849 u56 56)⟩⟩,⟨⟨(R u71 Z321 71),Z4231,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1358,Z5444,Z1358,Z1358⟩,⟨Z2246,Z6758,Z2246,Z2246⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R Z7592 u28 28) u104 104),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R (R Z570 u10 10) u28 28),Z4557,(R (R Z570 u10 10) u28 28),(R (R Z570 u10 10) u28 28)⟩,⟨(R u93 Z1594 93),Z5639,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2408,(R Z6874 u104 104),Z2408,Z2408⟩,Z3430⟩,⟨⟨(R u65 Z847 65),Z4730,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1788 u51 51),(R Z5803 u107 107),(R Z1788 u51 51),(R Z1788 u51 51)⟩,⟨(R u115 Z2642 115),(R Z7088 u10 10),(R u115 Z2642 115),(R u115 Z2642 115)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3878,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1132 7),Z5239,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2022 71),(R Z6410 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u115 Z2868 115),Z7403,(R u115 Z2868 115),(R u115 Z2868 115)⟩⟩,⟨⟨(R u7 Z339 7),Z4354,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1389,(R Z5474 u107 107),Z1389,Z1389⟩,⟨Z2262,Z6784,Z2262,Z2262⟩,⟨(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),Z7716,(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64)⟩⟩,⟨⟨Z705,(R Z4591 u107 107),Z705,Z705⟩,⟨Z1643,(R Z5676 u107 107),Z1643,Z1643⟩,⟨(R Z2453 u107 107),(R Z6893 u10 10),(R Z2453 u107 107),(R Z2453 u107 107)⟩,Z3456⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z4805 u76 76),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1828,Z5839,Z1828,Z1828⟩,⟨(R u115 Z2661 115),(R (R Z7128 u10 10) u28 28),(R u115 Z2661 115),(R u115 Z2661 115)⟩,Z3692⟩⟩,⟨⟨⟨Z163,(R Z4002 u76 76),Z163,Z163⟩,⟨(R u71 Z1171 71),Z5270,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2119 121),(R Z6713 u10 10),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z2947 57),Z7470,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z421 65),Z4442,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u93 Z1479 93),Z5504,(R u93 Z1479 93),(R u93 Z1479 93)⟩,⟨Z2318,Z6822,Z2318,Z2318⟩,⟨(R (R Z3259 u125 125) u128 128),(R Z7808 u104 104),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u71 Z745 71),Z4624,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1695 65),Z5704,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2505 u104 104) u128 128),(R Z7040 u10 10),(R (R Z2505 u104 104) u128 128),(R (R Z2505 u104 104) u128 128)⟩,Z3527⟩,⟨⟨(R u20 Z982 20),(R (R Z4840 u76 76) u107 107),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1853,Z5978,Z1853,Z1853⟩,⟨(R u115 Z2700 115),(R Z7156 u10 10),(R u115 Z2700 115),(R u115 Z2700 115)⟩,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3756,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R u20 Z992 20) u28 28),(R Z4847 u76 76),(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨Z1864,Z6002,Z1864,Z1864⟩,⟨Z2719,(R (R Z7165 u10 10) u104 104),Z2719,Z2719⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R Z4012 u76 76),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R u20 Z1183 20),(R Z5277 u107 107),(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨(R Z2157 u58 58),Z6728,(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨(R u121 Z2953 121),(R Z7496 u104 104),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4455,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u93 Z1490 93),Z5591,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2330,Z6836,Z2330,Z2330⟩,⟨Z3319,(R Z7825 u104 104),Z3319,Z3319⟩⟩,⟨⟨Z754,Z4644,Z754,Z754⟩,⟨(R u65 Z1704 65),(R Z5757 u107 107),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 (R u115 Z2535 115) 121),(R Z7049 u10 10),(R u121 (R u115 Z2535 115) 121),(R u121 (R u115 Z2535 115) 121)⟩,Z3534⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3808,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1077,(R Z4877 u76 76),Z1077,Z1077⟩,⟨(R u102 Z1905 102),(R Z6115 u10 10),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R (R Z2766 u118 118) u125 125),Z7216,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R u102 Z292 102),Z4195,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u121 (R u93 Z1274 93) 121),Z5301,(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨Z2196,(R Z6746 u10 10),Z2196,Z2196⟩,⟨(R u57 Z3031 57),(R Z7558 u104 104),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z519,Z4489,Z519,Z519⟩,⟨(R Z1579 u29 29),(R Z5623 u107 107),(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨(R u126 Z2377 126),Z6860,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3382⟩,⟨⟨(R Z809 u76 76),Z4671,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u102 Z1751 102),Z5785,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R Z2584 u58 58),(R Z7076 u10 10),(R Z2584 u58 58),(R Z2584 u58 58)⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3861,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1110,Z5212,Z1110,Z1110⟩,⟨(R u7 Z1987 7),Z6350,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u120 Z2854 120),(R Z7333 u28 28),(R u120 Z2854 120),(R u120 Z2854 120)⟩⟩,⟨⟨(R u71 Z327 71),Z4319,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1372,Z5450,Z1372,Z1372⟩,⟨Z2251,Z6770,Z2251,Z2251⟩,⟨Z3117,(R Z7623 u104 104),Z3117,Z3117⟩⟩,⟨⟨(R u93 Z637 93),Z4567,(R u93 Z637 93),(R u93 Z637 93)⟩,⟨Z1606,Z5652,Z1606,Z1606⟩,⟨Z2429,Z6881,Z2429,Z2429⟩,Z3439⟩,⟨⟨(R u65 Z856 65),(R (R Z4775 u76 76) u107 107),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1813 u107 107),(R Z5816 u107 107),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u115 Z2647 115),(R Z7096 u10 10),(R u115 Z2647 115),(R u115 Z2647 115)⟩,Z3651⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3883,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1143 7),Z5246,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z2054 u38 38) u56 56),(R Z6543 u28 28),(R (R Z2054 u38 38) u56 56),(R (R Z2054 u38 38) u56 56)⟩,⟨(R (R u120 (R Z2929 u104 104) 120) u128 128),(R Z7413 u28 28),(R (R u120 (R Z2929 u104 104) 120) u128 128),(R (R u120 (R Z2929 u104 104) 120) u128 128)⟩⟩,⟨⟨(R u7 Z344 7),Z4367,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1427,Z5481,Z1427,Z1427⟩,⟨Z2285,(R Z6796 u28 28),Z2285,Z2285⟩,⟨Z3211,(R (R Z7749 u28 28) u104 104),Z3211,Z3211⟩⟩,⟨⟨(R u7 Z716 7),(R Z4598 u107 107),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1655 u128 128),Z5683,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨Z2472,(R Z6898 u10 10),Z2472,Z2472⟩,Z3503⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z4812 u76 76),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1833,Z5852,Z1833,Z1833⟩,⟨Z2666,(R (R Z7134 u10 10) u28 28),Z2666,Z2666⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3762,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1030,(R Z4861 u76 76),Z1030,Z1030⟩,⟨(R Z1869 u104 104),Z6026,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2731,Z7179,Z2731,Z2731⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4019 u76 76),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1210,(R Z5283 u107 107),Z1210,Z1210⟩,⟨(R (R Z2162 u10 10) u58 58),(R Z6734 u10 10),(R (R Z2162 u10 10) u58 58),(R (R Z2162 u10 10) u58 58)⟩,⟨(R u121 Z2961 121),(R (R Z7526 u28 28) u104 104),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R (R Z488 u76 76) u78 78),Z4466,(R (R Z488 u76 76) u78 78),(R (R Z488 u76 76) u78 78)⟩,⟨(R (R u93 Z1498 93) u125 125),Z5597,(R (R u93 Z1498 93) u125 125),(R (R u93 Z1498 93) u125 125)⟩,⟨(R Z2342 u125 125),(R Z6842 u28 28),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3337,(R Z7835 u104 104),Z3337,Z3337⟩⟩,⟨⟨(R u14 Z771 14),Z4648,(R u14 Z771 14),(R u14 Z771 14)⟩,⟨Z1732,Z5762,Z1732,Z1732⟩,⟨(R u121 (R u115 Z2544 115) 121),(R Z7056 u10 10),(R u121 (R u115 Z2544 115) 121),(R u121 (R u115 Z2544 115) 121)⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3818,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1088,(R Z4883 u76 76),Z1088,Z1088⟩,⟨(R u102 Z1957 102),(R Z6134 u10 10),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u62 Z2777 62),Z7246,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u7 Z312 7),Z4215,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u121 (R u93 Z1280 93) 121),Z5312,(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨Z2209,Z6750,Z2209,Z2209⟩,⟨(R u121 Z3048 121),Z7565,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),Z4498,(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R u93 Z1583 93),Z5628,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u126 (R u102 Z2388 102) 126),Z6865,(R u126 (R u102 Z2388 102) 126),(R u126 (R u102 Z2388 102) 126)⟩,Z3388⟩,⟨⟨(R u1 Z817 1),Z4690,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u102 Z1756 102),(R Z5792 u107 107),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨Z2602,(R Z7080 u10 10),Z2602,Z2602⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3866,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1119,Z5216,Z1119,Z1119⟩,⟨(R u7 Z1995 7),Z6366,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u120 (R u115 Z2858 115) 120),(R Z7372 u104 104),(R u120 (R u115 Z2858 115) 120),(R u120 (R u115 Z2858 115) 120)⟩⟩,⟨⟨(R u71 Z331 71),Z4332,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1378,Z5465,Z1378,Z1378⟩,⟨Z2255,(R Z6774 u104 104),Z2255,Z2255⟩,⟨(R Z3123 u128 128),(R Z7690 u28 28),(R Z3123 u128 128),(R Z3123 u128 128)⟩⟩,⟨⟨(R u14 Z654 14),Z4576,(R u14 Z654 14),(R u14 Z654 14)⟩,⟨(R (R Z1630 u30 30) u64 64),Z5666,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2437,(R Z6886 u10 10),Z2437,Z2437⟩,Z3446⟩,⟨⟨(R u26 (R u20 Z875 20) 26),(R Z4780 u76 76),(R u26 (R u20 Z875 20) 26),(R u26 (R u20 Z875 20) 26)⟩,⟨Z1821,Z5822,Z1821,Z1821⟩,⟨(R u115 Z2652 115),(R Z7104 u10 10),(R u115 Z2652 115),(R u115 Z2652 115)⟩,Z3665⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3947,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1149 7),Z5251,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u57 Z2086 57),(R Z6634 u104 104),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2940 57),Z7421,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z365 71),Z4430,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z5487,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R (R Z2292 u76 76) u107 107),Z6802,(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨(R Z3234 u64 64),(R (R Z7760 u28 28) u104 104),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u7 Z723 7),(R Z4614 u107 107),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u1 Z1666 1),Z5689,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2480 u64 64),(R Z6922 u28 28),(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3512⟩,⟨⟨(R Z964 u84 84),(R Z4830 u76 76),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1837,Z5871,Z1837,Z1837⟩,⟨(R u20 Z2686 20),(R Z7148 u10 10),(R u20 Z2686 20),(R u20 Z2686 20)⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3778,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u93 Z1051 93),(R Z4867 u76 76),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R Z1894 u38 38),Z6054,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2741,Z7195,Z2741,Z2741⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4027 u76 76),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u120 Z1223 120),Z5288,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2173,(R (R Z6738 u10 10) u28 28),Z2173,Z2173⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7534 u104 104),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R (R (R Z492 u76 76) u78 78) u90 90),Z4475,(R (R (R Z492 u76 76) u78 78) u90 90),(R (R (R Z492 u76 76) u78 78) u90 90)⟩,⟨(R u126 Z1541 126),Z5611,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2347 u125 125),(R Z6846 u28 28),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3352⟩,⟨⟨Z778,Z4658,Z778,Z778⟩,⟨(R u102 Z1739 102),Z5768,(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨(R u121 Z2551 121),(R Z7064 u10 10),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3570⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3825,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1097 u30 30),(R Z4890 u76 76),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R (R (R u102 Z1973 102) u104 104) u118 118),(R Z6155 u10 10),(R (R (R u102 Z1973 102) u104 104) u118 118),(R (R (R u102 Z1973 102) u104 104) u118 118)⟩,⟨Z2825,Z7262,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z318 71),Z4225,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R (R (R u26 (R Z1314 u10 10) 26) u28 28) u30 30) u58 58),Z5435,(R (R (R (R u26 (R Z1314 u10 10) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1314 u10 10) 26) u28 28) u30 30) u58 58)⟩,⟨Z2243,Z6755,Z2243,Z2243⟩,⟨Z3071,(R Z7589 u28 28),Z3071,Z3071⟩⟩,⟨⟨Z555,Z4511,Z555,Z555⟩,⟨(R u93 Z1590 93),Z5634,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2404,(R Z6869 u104 104),Z2404,Z2404⟩,Z3425⟩,⟨⟨(R u65 Z840 65),Z4716,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1765,(R Z5798 u107 107),Z1765,Z1765⟩,⟨(R Z2611 u118 118),(R (R Z7085 u10 10) u28 28),(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3875,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1127 u118 118),Z5235,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u71 Z2018 71),Z6386,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u115 Z2863 115),Z7400,(R u115 Z2863 115),(R u115 Z2863 115)⟩⟩,⟨⟨(R u7 Z335 7),Z4342,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1385,Z5471,Z1385,Z1385⟩,⟨Z2259,Z6780,Z2259,Z2259⟩,⟨(R u62 Z3181 62),(R Z7694 u28 28),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R (R u14 Z676 14) u30 30),Z4584,(R (R u14 Z676 14) u30 30),(R (R u14 Z676 14) u30 30)⟩,⟨Z1637,(R Z5672 u107 107),Z1637,Z1637⟩,⟨(R Z2450 u107 107),(R Z6890 u10 10),(R Z2450 u107 107),(R Z2450 u107 107)⟩,Z3452⟩,⟨⟨(R u26 Z884 26),(R Z4801 u76 76),(R u26 Z884 26),(R u26 Z884 26)⟩,⟨Z1825,Z5833,Z1825,Z1825⟩,⟨(R u115 Z2658 115),(R (R Z7118 u10 10) u28 28),(R u115 Z2658 115),(R u115 Z2658 115)⟩,Z3689⟩⟩,⟨⟨⟨Z159,(R Z3998 u76 76),Z159,Z159⟩,⟨(R u71 Z1165 71),Z5257,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u57 Z2102 57),(R Z6674 u104 104),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z2944 57),(R Z7450 u28 28),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4435 u107 107),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u93 Z1475 93),Z5495,(R u93 Z1475 93),(R u93 Z1475 93)⟩,⟨Z2304,(R Z6813 u104 104),Z2304,Z2304⟩,⟨Z3256,Z7801,Z3256,Z3256⟩⟩,⟨⟨(R u71 Z739 71),(R Z4619 u107 107),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1689 65),Z5696,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2493,Z7023,Z2493,Z2493⟩,Z3521⟩,⟨⟨(R u20 Z976 20),(R Z4836 u76 76),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1847,(R Z5959 u10 10),Z1847,Z1847⟩,⟨(R u115 Z2695 115),(R (R Z7153 u10 10) u104 104),(R u115 Z2695 115),(R u115 Z2695 115)⟩,Z3729⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3801,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u93 Z1064 93),(R (R Z4872 u76 76) u107 107),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R u102 Z1899 102),(R Z6103 u10 10),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2757,(R Z7205 u28 28),Z2757,Z2757⟩⟩,⟨⟨(R u14 Z261 14),(R Z4042 u76 76),(R u14 Z261 14),(R u14 Z261 14)⟩,⟨Z1235,Z5294,Z1235,Z1235⟩,⟨Z2185,(R Z6742 u10 10),Z2185,Z2185⟩,⟨(R u57 Z3019 57),(R Z7547 u104 104),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z506,(R Z4480 u107 107),Z506,Z506⟩,⟨Z1562,(R Z5617 u107 107),Z1562,Z1562⟩,⟨(R u62 (R u14 Z2358 14) 62),Z6856,(R u62 (R u14 Z2358 14) 62),(R u62 (R u14 Z2358 14) 62)⟩,Z3372⟩,⟨⟨(R (R Z805 u76 76) u78 78),Z4666,(R (R Z805 u76 76) u78 78),(R (R Z805 u76 76) u78 78)⟩,⟨(R u102 Z1744 102),Z5775,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2576,(R (R Z7072 u10 10) u28 28),Z2576,Z2576⟩,Z3609⟩⟩,⟨⟨⟨Z35,Z3854,Z35,Z35⟩,⟨Z1103,(R Z4900 u76 76),Z1103,Z1103⟩,⟨Z1977,(R Z6195 u28 28),Z1977,Z1977⟩,⟨(R (R Z2850 u51 51) u56 56),Z7290,(R (R Z2850 u51 51) u56 56),(R (R Z2850 u51 51) u56 56)⟩⟩,⟨⟨(R u71 Z322 71),Z4239,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1361,(R Z5445 u107 107),Z1361,Z1361⟩,⟨Z2247,Z6760,Z2247,Z2247⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),(R Z7593 u28 28),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R Z571 u28 28),Z4559,(R Z571 u28 28),(R Z571 u28 28)⟩,⟨(R u93 Z1595 93),Z5641,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2411,(R Z6875 u104 104),Z2411,Z2411⟩,Z3432⟩,⟨⟨(R u65 Z849 65),Z4732,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1790 u51 51),(R Z5805 u107 107),(R Z1790 u51 51),(R Z1790 u51 51)⟩,⟨(R u115 Z2643 115),(R (R Z7090 u10 10) u104 104),(R u115 Z2643 115),(R u115 Z2643 115)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3879,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1135 7),Z5240,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2023 71),(R Z6430 u104 104),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u120 Z2911 120),Z7407,(R u120 Z2911 120),(R u120 Z2911 120)⟩⟩,⟨⟨(R u7 Z340 7),Z4356,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1390,(R Z5475 u107 107),Z1390,Z1390⟩,⟨Z2264,Z6785,Z2264,Z2264⟩,⟨(R u126 Z3205 126),(R Z7737 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u7 Z707 7),(R Z4592 u107 107),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1644,(R Z5678 u107 107),Z1644,Z1644⟩,⟨Z2454,(R Z6894 u10 10),Z2454,Z2454⟩,Z3458⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z4806 u76 76),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1829,Z5841,Z1829,Z1829⟩,⟨(R u115 Z2662 115),(R (R Z7129 u10 10) u28 28),(R u115 Z2662 115),(R u115 Z2662 115)⟩,Z3694⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4003 u76 76),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u71 Z1172 71),Z5271,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2126 121),Z6714,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R u57 Z2948 57) u58 58),Z7472,(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩⟩,⟨⟨(R u65 Z422 65),Z4443,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u93 Z1481 93),Z5505,(R u93 Z1481 93),(R u93 Z1481 93)⟩,⟨Z2319,Z6823,Z2319,Z2319⟩,⟨(R (R Z3260 u125 125) u128 128),(R Z7809 u104 104),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R u71 Z746 71),Z4627,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1698 65),Z5707,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2506 u104 104) u128 128),(R (R Z7043 u10 10) u28 28),(R (R Z2506 u104 104) u128 128),(R (R Z2506 u104 104) u128 128)⟩,Z3528⟩,⟨⟨(R u20 Z983 20),(R Z4841 u76 76),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z1854,Z5982,Z1854,Z1854⟩,⟨(R u120 Z2703 120),(R Z7157 u10 10),(R u120 Z2703 120),(R u120 Z2703 120)⟩,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3758,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R u20 Z996 20) u28 28),(R Z4848 u76 76),(R (R u20 Z996 20) u28 28),(R (R u20 Z996 20) u28 28)⟩,⟨(R Z1865 u104 104),(R Z6010 u104 104),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2720,(R (R Z7166 u10 10) u104 104),Z2720,Z2720⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),(R (R Z4014 u76 76) u107 107),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R u20 Z1193 20),(R Z5278 u107 107),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R (R Z2159 u10 10) u58 58),(R Z6731 u10 10),(R (R Z2159 u10 10) u58 58),(R (R Z2159 u10 10) u58 58)⟩,⟨(R u121 Z2955 121),(R Z7512 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4462,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R u93 Z1495 93) u125 125),Z5592,(R (R u93 Z1495 93) u125 125),(R (R u93 Z1495 93) u125 125)⟩,⟨Z2332,(R Z6839 u28 28),Z2332,Z2332⟩,⟨Z3321,Z7827,Z3321,Z3321⟩⟩,⟨⟨Z758,Z4645,Z758,Z758⟩,⟨Z1712,(R Z5759 u107 107),Z1712,Z1712⟩,⟨(R u121 Z2538 121),(R Z7050 u10 10),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3809,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1079,(R Z4879 u76 76),Z1079,Z1079⟩,⟨Z1914,(R Z6118 u10 10),Z1914,Z1914⟩,⟨(R (R Z2767 u118 118) u125 125),(R Z7217 u28 28),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R Z294 u78 78),Z4203,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u121 Z1276 121),Z5302,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2198,(R Z6747 u10 10),Z2198,Z2198⟩,⟨(R u57 Z3034 57),(R Z7559 u104 104),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R Z540 u76 76),Z4490,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u93 Z1580 93),(R Z5624 u107 107),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u126 Z2380 126),Z6861,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3384⟩,⟨⟨(R (R Z810 u76 76) u78 78),Z4679,(R (R Z810 u76 76) u78 78),(R (R Z810 u76 76) u78 78)⟩,⟨Z1752,Z5788,Z1752,Z1752⟩,⟨(R Z2585 u58 58),(R (R Z7077 u10 10) u104 104),(R Z2585 u58 58),(R Z2585 u58 58)⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3862,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1113,(R Z5213 u107 107),Z1113,Z1113⟩,⟨(R u7 Z1990 7),Z6358,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u120 Z2855 120),Z7337,(R u120 Z2855 120),(R u120 Z2855 120)⟩⟩,⟨⟨(R u71 Z328 71),Z4322,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1373,Z5452,Z1373,Z1373⟩,⟨Z2252,Z6771,Z2252,Z2252⟩,⟨(R Z3118 u128 128),(R Z7625 u104 104),(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩,⟨⟨(R u93 Z641 93),Z4568,(R u93 Z641 93),(R u93 Z641 93)⟩,⟨Z1614,(R Z5663 u107 107),Z1614,Z1614⟩,⟨Z2430,Z6882,Z2430,Z2430⟩,Z3441⟩,⟨⟨Z859,(R Z4776 u76 76),Z859,Z859⟩,⟨Z1818,Z5817,Z1818,Z1818⟩,⟨(R u115 Z2648 115),(R (R Z7097 u10 10) u28 28),(R u115 Z2648 115),(R u115 Z2648 115)⟩,Z3656⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3885,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1145 7),Z5248,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2055 u56 56),(R Z6554 u28 28),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R (R u120 (R (R Z2930 u104 104) u118 118) 120) u128 128),Z7416,(R (R u120 (R (R Z2930 u104 104) u118 118) 120) u128 128),(R (R u120 (R (R Z2930 u104 104) u118 118) 120) u128 128)⟩⟩,⟨⟨(R u71 Z361 71),Z4422,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z5482,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R Z2289 u107 107),Z6799,(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3231,(R Z7750 u28 28),Z3231,Z3231⟩⟩,⟨⟨(R u7 Z719 7),(R Z4599 u107 107),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1656 u128 128),Z5685,(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R Z2475 u64 64),(R Z6899 u10 10),(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3505⟩,⟨⟨Z917,(R Z4826 u76 76),Z917,Z917⟩,⟨Z1834,Z5858,Z1834,Z1834⟩,⟨Z2680,(R (R Z7135 u10 10) u28 28),Z2680,Z2680⟩,Z3712⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3763,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1044 u29 29),(R Z4862 u76 76),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R Z1870 u104 104),(R Z6030 u10 10),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2735,Z7185,Z2735,Z2735⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4022 u76 76),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u120 Z1212 120),(R Z5284 u107 107),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2163,(R Z6735 u10 10),Z2163,Z2163⟩,⟨(R u121 Z2962 121),(R Z7527 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R (R (R Z489 u76 76) u78 78) u90 90),Z4467,(R (R (R Z489 u76 76) u78 78) u90 90),(R (R (R Z489 u76 76) u78 78) u90 90)⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z5608 u107 107),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R Z2344 u125 125),(R (R Z6843 u28 28) u104 104),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3339,(R Z7844 u104 104),Z3339,Z3339⟩⟩,⟨⟨(R u14 Z773 14),Z4650,(R u14 Z773 14),(R u14 Z773 14)⟩,⟨(R Z1734 u38 38),Z5764,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u121 (R u115 Z2547 115) 121),(R (R Z7058 u10 10) u28 28),(R u121 (R u115 Z2547 115) 121),(R u121 (R u115 Z2547 115) 121)⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3821,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1089,(R Z4885 u76 76),Z1089,Z1089⟩,⟨(R u102 Z1959 102),(R (R Z6150 u10 10) u104 104),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u62 Z2781 62),(R Z7253 u28 28),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u7 Z315 7),Z4216,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),Z5431,(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨Z2210,Z6751,Z2210,Z2210⟩,⟨(R u121 (R u115 Z3055 115) 121),(R Z7568 u28 28),(R u121 (R u115 Z3055 115) 121),(R u121 (R u115 Z3055 115) 121)⟩⟩,⟨⟨(R Z545 u107 107),Z4505,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1586,Z5630,Z1586,Z1586⟩,⟨(R u126 (R u102 Z2391 102) 126),Z6866,(R u126 (R u102 Z2391 102) 126),(R u126 (R u102 Z2391 102) 126)⟩,Z3390⟩,⟨⟨(R u1 Z823 1),Z4691,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u102 Z1757 102),(R Z5794 u107 107),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R Z2607 u118 118),(R Z7081 u10 10),(R Z2607 u118 118),(R Z2607 u118 118)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3868,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1124 u118 118),Z5218,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u7 Z1996 7),Z6367,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u120 Z2859 120),Z7375,(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4334 u107 107),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1379,Z5466,Z1379,Z1379⟩,⟨Z2256,Z6776,Z2256,Z2256⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z7691 u28 28),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u14 Z667 14),Z4581,(R u14 Z667 14),(R u14 Z667 14)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5668,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2443,(R Z6887 u10 10),Z2443,Z2443⟩,Z3447⟩,⟨⟨(R u20 Z877 20),(R Z4782 u76 76),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1822,Z5824,Z1822,Z1822⟩,⟨(R u115 Z2655 115),(R Z7105 u10 10),(R u115 Z2655 115),(R u115 Z2655 115)⟩,Z3666⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z3982 u76 76),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1158 71),Z5252,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2089 57),Z6638,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2941 57),(R Z7434 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z366 71),Z4431,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1445 u76 76) u84 84),Z5488,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R (R Z2293 u76 76) u107 107),Z6803,(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨(R Z3235 u64 64),(R Z7766 u28 28),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u7 Z725 7),(R Z4615 u107 107),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u1 Z1672 1),Z5691,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2481,Z6926,Z2481,Z2481⟩,Z3515⟩,⟨⟨(R u20 Z971 20),(R Z4831 u76 76),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1838,Z5939,Z1838,Z1838⟩,⟨(R (R Z2687 u51 51) u56 56),(R Z7149 u10 10),(R (R Z2687 u51 51) u56 56),(R (R Z2687 u51 51) u56 56)⟩,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3780,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u93 Z1054 93),(R (R Z4868 u76 76) u107 107),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R Z1895 u38 38),Z6074,(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨Z2743,Z7198,Z2743,Z2743⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4028 u76 76),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u120 Z1224 120),Z5290,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2175,(R Z6739 u10 10),Z2175,Z2175⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7536,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z493,(R Z4477 u107 107),Z493,Z493⟩,⟨Z1553,Z5613,Z1553,Z1553⟩,⟨Z2348,(R Z6847 u28 28),Z2348,Z2348⟩,Z3353⟩,⟨⟨Z783,Z4659,Z783,Z783⟩,⟨Z1740,Z5770,Z1740,Z1740⟩,⟨Z2560,(R Z7068 u10 10),Z2560,Z2560⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3830,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1098 u30 30),(R Z4892 u76 76),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R (R (R u102 Z1974 102) u104 104) u118 118),(R Z6158 u10 10),(R (R (R u102 Z1974 102) u104 104) u118 118),(R (R (R u102 Z1974 102) u104 104) u118 118)⟩,⟨Z2839,Z7274,Z2839,Z2839⟩⟩,⟨⟨(R u71 Z319 71),Z4227,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1341,Z5437,Z1341,Z1341⟩,⟨Z2244,Z6756,Z2244,Z2244⟩,⟨(R (R Z3092 u58 58) u64 64),(R Z7590 u28 28),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨Z564,Z4512,Z564,Z564⟩,⟨(R u93 Z1591 93),Z5636,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2406,Z6871,Z2406,Z2406⟩,Z3427⟩,⟨⟨(R u65 Z843 65),Z4718,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1767,(R Z5800 u107 107),Z1767,Z1767⟩,⟨(R Z2612 u118 118),(R Z7086 u10 10),(R Z2612 u118 118),(R Z2612 u118 118)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3876,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1128 u118 118),Z5237,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u71 Z2019 71),Z6390,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2865,(R Z7401 u28 28),Z2865,Z2865⟩⟩,⟨⟨(R u7 Z337 7),Z4343,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1386,Z5472,Z1386,Z1386⟩,⟨Z2260,Z6782,Z2260,Z2260⟩,⟨(R u62 Z3182 62),(R Z7695 u28 28),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R (R u14 (R Z677 u10 10) 14) u30 30),Z4586,(R (R u14 (R Z677 u10 10) 14) u30 30),(R (R u14 (R Z677 u10 10) 14) u30 30)⟩,⟨Z1638,(R Z5673 u107 107),Z1638,Z1638⟩,⟨Z2451,(R (R Z6891 u10 10) u28 28),Z2451,Z2451⟩,Z3454⟩,⟨⟨Z897,(R Z4803 u76 76),Z897,Z897⟩,⟨Z1826,Z5834,Z1826,Z1826⟩,⟨(R u115 Z2659 115),(R Z7121 u10 10),(R u115 Z2659 115),(R u115 Z2659 115)⟩,Z3690⟩⟩,⟨⟨⟨(R u20 Z160 20),(R Z3999 u76 76),(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R u71 Z1167 71),(R Z5268 u107 107),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2115 121),(R Z6682 u104 104),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z2945 57),Z7461,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4436 u107 107),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u93 Z1476 93),Z5497,(R u93 Z1476 93),(R u93 Z1476 93)⟩,⟨Z2310,Z6815,Z2310,Z2310⟩,⟨Z3257,(R Z7803 u104 104),Z3257,Z3257⟩⟩,⟨⟨(R u71 Z740 71),(R Z4620 u107 107),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1692 65),Z5697,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2501 u104 104) u128 128),(R Z7038 u10 10),(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,Z3524⟩,⟨⟨(R u20 Z977 20),(R Z4837 u76 76),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z1848,Z5970,Z1848,Z1848⟩,⟨(R u120 (R u115 Z2697 115) 120),(R Z7154 u10 10),(R u120 (R u115 Z2697 115) 120),(R u120 (R u115 Z2697 115) 120)⟩,Z3732⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3803,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u93 Z1067 93),(R (R Z4874 u76 76) u107 107),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R u102 Z1900 102),(R Z6110 u10 10),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2758,Z7211,Z2758,Z2758⟩⟩,⟨⟨(R Z270 u38 38),(R Z4043 u76 76),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u57 (R u26 Z1239 26) 57),Z5296,(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨Z2187,(R (R Z6743 u10 10) u104 104),Z2187,Z2187⟩,⟨(R u57 Z3021 57),Z7548,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z514,Z4484,Z514,Z514⟩,⟨Z1563,(R Z5618 u107 107),Z1563,Z1563⟩,⟨(R u62 Z2360 62),Z6857,(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3373⟩,⟨⟨(R (R Z806 u76 76) u78 78),Z4667,(R (R Z806 u76 76) u78 78),(R (R Z806 u76 76) u78 78)⟩,⟨Z1746,Z5777,Z1746,Z1746⟩,⟨Z2579,(R Z7073 u10 10),Z2579,Z2579⟩,Z3611⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3858,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1104,(R Z4903 u76 76),Z1104,Z1104⟩,⟨(R u7 Z1981 7),Z6334,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R Z2851 u51 51),Z7320,(R Z2851 u51 51),(R Z2851 u51 51)⟩⟩,⟨⟨(R u71 Z324 71),Z4247,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1363 u28 28),Z5446,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2248,Z6761,Z2248,Z2248⟩,⟨Z3105,(R Z7594 u28 28),Z3105,Z3105⟩⟩,⟨⟨(R (R Z572 u10 10) u28 28),Z4562,(R (R Z572 u10 10) u28 28),(R (R Z572 u10 10) u28 28)⟩,⟨Z1597,Z5642,Z1597,Z1597⟩,⟨Z2413,(R Z6876 u104 104),Z2413,Z2413⟩,Z3433⟩,⟨⟨(R u65 Z851 65),(R Z4771 u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1791 u51 51),(R Z5806 u107 107),(R Z1791 u51 51),(R Z1791 u51 51)⟩,⟨(R u115 Z2644 115),(R Z7092 u10 10),(R u115 Z2644 115),(R u115 Z2644 115)⟩,Z3645⟩⟩,⟨⟨⟨Z88,Z3880,Z88,Z88⟩,⟨(R u7 Z1137 7),Z5241,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2048,Z6466,Z2048,Z2048⟩,⟨(R (R u120 (R (R Z2925 u104 104) u118 118) 120) u128 128),Z7408,(R (R u120 (R (R Z2925 u104 104) u118 118) 120) u128 128),(R (R u120 (R (R Z2925 u104 104) u118 118) 120) u128 128)⟩⟩,⟨⟨(R u7 Z341 7),Z4362,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1391,(R Z5477 u107 107),Z1391,Z1391⟩,⟨Z2279,Z6786,Z2279,Z2279⟩,⟨(R u126 Z3206 126),(R Z7738 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u7 Z710 7),(R Z4594 u107 107),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1646,(R Z5679 u107 107),Z1646,Z1646⟩,⟨Z2459,(R Z6895 u10 10),Z2459,Z2459⟩,Z3469⟩,⟨⟨(R Z913 u84 84),(R Z4807 u76 76),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1830,Z5842,Z1830,Z1830⟩,⟨(R u115 Z2663 115),(R (R Z7130 u10 10) u28 28),(R u115 Z2663 115),(R u115 Z2663 115)⟩,Z3696⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z4004 u76 76),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u71 Z1174 71),Z5273,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2128 121),Z6715,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2949 121),Z7486,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4446,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u93 Z1484 93),Z5588,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2320,Z6826,Z2320,Z2320⟩,⟨(R (R Z3261 u125 125) u128 128),(R Z7810 u104 104),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R u71 Z748 71),Z4628,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1700 65),(R Z5753 u107 107),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2507,(R Z7045 u10 10),Z2507,Z2507⟩,Z3530⟩,⟨⟨(R u20 Z986 20),(R Z4842 u76 76),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z1858,Z5986,Z1858,Z1858⟩,⟨(R u120 Z2704 120),(R Z7160 u10 10),(R u120 Z2704 120),(R u120 Z2704 120)⟩,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3759,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1023,(R (R Z4859 u76 76) u107 107),Z1023,Z1023⟩,⟨(R Z1866 u104 104),Z6014,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2722,(R Z7167 u10 10),Z2722,Z2722⟩⟩,⟨⟨Z194,(R (R Z4016 u76 76) u107 107),Z194,Z194⟩,⟨Z1196,(R Z5279 u107 107),Z1196,Z1196⟩,⟨(R (R Z2160 u10 10) u58 58),(R Z6732 u10 10),(R (R Z2160 u10 10) u58 58),(R (R Z2160 u10 10) u58 58)⟩,⟨(R u121 Z2956 121),(R Z7522 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z436,Z4463,Z436,Z436⟩,⟨(R (R u93 Z1496 93) u125 125),Z5594,(R (R u93 Z1496 93) u125 125),(R (R u93 Z1496 93) u125 125)⟩,⟨Z2334,(R Z6840 u28 28),Z2334,Z2334⟩,⟨Z3326,Z7828,Z3326,Z3326⟩⟩,⟨⟨(R u14 Z762 14),Z4646,(R u14 Z762 14),(R u14 Z762 14)⟩,⟨Z1715,(R Z5760 u107 107),Z1715,Z1715⟩,⟨(R u121 Z2541 121),(R Z7051 u10 10),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3551⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3810,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1082,(R Z4881 u76 76),Z1082,Z1082⟩,⟨Z1923,(R Z6122 u10 10),Z1923,Z1923⟩,⟨(R (R Z2769 u118 118) u125 125),Z7224,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z306 7),Z4207,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u121 Z1277 121),Z5308,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2204,Z6748,Z2204,Z2204⟩,⟨(R u121 Z3045 121),Z7561,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z4491,(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R u93 Z1581 93),Z5625,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u126 (R u102 Z2382 102) 126),Z6863,(R u126 (R u102 Z2382 102) 126),(R u126 (R u102 Z2382 102) 126)⟩,Z3385⟩,⟨⟨Z811,Z4686,Z811,Z811⟩,⟨Z1754,(R Z5789 u107 107),Z1754,Z1754⟩,⟨(R Z2586 u58 58),(R Z7078 u10 10),(R Z2586 u58 58),(R Z2586 u58 58)⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3863,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1114,Z5214,Z1114,Z1114⟩,⟨(R u7 Z1992 7),(R Z6362 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u120 (R u115 Z2856 115) 120),Z7347,(R u120 (R u115 Z2856 115) 120),(R u120 (R u115 Z2856 115) 120)⟩⟩,⟨⟨(R u71 Z329 71),Z4330,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1375,Z5453,Z1375,Z1375⟩,⟨Z2253,Z6772,Z2253,Z2253⟩,⟨(R Z3119 u128 128),(R Z7633 u28 28),(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨(R u93 Z644 93),Z4574,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5664,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2431,(R Z6884 u10 10),Z2431,Z2431⟩,Z3443⟩,⟨⟨Z864,(R Z4777 u76 76),Z864,Z864⟩,⟨Z1819,Z5819,Z1819,Z1819⟩,⟨(R u115 Z2649 115),(R Z7100 u10 10),(R u115 Z2649 115),(R u115 Z2649 115)⟩,Z3661⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3886,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1146 7),(R Z5249 u107 107),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2056 u38 38) u56 56),(R Z6559 u28 28),(R (R Z2056 u38 38) u56 56),(R (R Z2056 u38 38) u56 56)⟩,⟨(R u57 Z2938 57),(R Z7418 u104 104),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u71 Z362 71),Z4423,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5484,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R (R Z2290 u76 76) u107 107),Z6800,(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,⟨(R Z3232 u64 64),(R Z7751 u28 28),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u7 Z720 7),(R Z4600 u107 107),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1659,Z5686,Z1659,Z1659⟩,⟨(R Z2477 u64 64),(R Z6900 u10 10),(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3508⟩,⟨⟨(R Z943 u51 51),(R Z4828 u76 76),(R Z943 u51 51),(R Z943 u51 51)⟩,⟨Z1835,Z5859,Z1835,Z1835⟩,⟨(R u20 Z2681 20),(R Z7145 u10 10),(R u20 Z2681 20),(R u20 Z2681 20)⟩,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3775,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1046,(R Z4864 u76 76),Z1046,Z1046⟩,⟨Z1871,(R Z6031 u10 10),Z1871,Z1871⟩,⟨Z2738,Z7189,Z2738,Z2738⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4023 u76 76),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u120 Z1217 120),Z5285,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2164,(R Z6736 u10 10),Z2164,Z2164⟩,⟨(R u121 Z2963 121),(R Z7528 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z4473,(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R u126 (R u93 Z1530 93) 126),Z5609,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R Z2345 u125 125),(R Z6844 u28 28),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3341,(R Z7846 u104 104),Z3341,Z3341⟩⟩,⟨⟨(R u14 Z774 14),Z4651,(R u14 Z774 14),(R u14 Z774 14)⟩,⟨(R Z1735 u38 38),Z5766,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u121 (R u115 Z2548 115) 121),(R Z7059 u10 10),(R u121 (R u115 Z2548 115) 121),(R u121 (R u115 Z2548 115) 121)⟩,Z3568⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3823,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1092,(R Z4887 u76 76),Z1092,Z1092⟩,⟨(R u102 Z1968 102),(R (R Z6151 u10 10) u104 104),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u62 Z2790 62),(R Z7254 u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4219 u107 107),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R (R (R u26 (R Z1311 u10 10) 26) u28 28) u30 30) u58 58),Z5433,(R (R (R (R u26 (R Z1311 u10 10) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1311 u10 10) 26) u28 28) u30 30) u58 58)⟩,⟨Z2212,Z6752,Z2212,Z2212⟩,⟨(R u121 Z3057 121),(R Z7578 u28 28),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z551,Z4506,Z551,Z551⟩,⟨Z1588,Z5631,Z1588,Z1588⟩,⟨Z2401,Z6867,Z2401,Z2401⟩,Z3422⟩,⟨⟨(R u1 Z825 1),Z4714,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1758,(R Z5795 u107 107),Z1758,Z1758⟩,⟨(R Z2608 u118 118),(R Z7082 u10 10),(R Z2608 u118 118),(R Z2608 u118 118)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3873,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1125 u118 118),Z5220,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u7 Z1997 7),Z6374,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u120 Z2860 120),(R Z7390 u104 104),(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4335 u107 107),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1381,Z5467,Z1381,Z1381⟩,⟨Z2257,Z6777,Z2257,Z2257⟩,⟨(R u62 (R u57 Z3129 57) 62),(R (R Z7692 u28 28) u104 104),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R (R u14 (R Z673 u10 10) 14) u30 30),Z4582,(R (R u14 (R Z673 u10 10) 14) u30 30),(R (R u14 (R Z673 u10 10) 14) u30 30)⟩,⟨Z1634,Z5670,Z1634,Z1634⟩,⟨(R Z2448 u107 107),(R Z6888 u10 10),(R Z2448 u107 107),(R Z2448 u107 107)⟩,Z3449⟩,⟨⟨(R u26 (R u20 Z879 20) 26),(R Z4783 u76 76),(R u26 (R u20 Z879 20) 26),(R u26 (R u20 Z879 20) 26)⟩,⟨Z1823,Z5826,Z1823,Z1823⟩,⟨(R u115 Z2656 115),(R Z7112 u10 10),(R u115 Z2656 115),(R u115 Z2656 115)⟩,Z3668⟩⟩,⟨⟨⟨Z141,(R Z3983 u76 76),Z141,Z141⟩,⟨(R u71 Z1161 71),Z5254,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2095 57),Z6646,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2942 57),Z7442,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u71 Z368 71),Z4432,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z5490,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R Z2294 u76 76),(R Z6808 u28 28),(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3254,(R Z7798 u104 104),Z3254,Z3254⟩⟩,⟨⟨(R u71 Z733 71),(R Z4616 u107 107),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u1 Z1674 1),Z5692,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2484,(R Z6961 u28 28),Z2484,Z2484⟩,Z3517⟩,⟨⟨(R u20 Z973 20),(R Z4832 u76 76),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1844,Z5954,Z1844,Z1844⟩,⟨(R u120 (R u115 Z2693 115) 120),(R Z7150 u10 10),(R u120 (R u115 Z2693 115) 120),(R u120 (R u115 Z2693 115) 120)⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3783,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1056,(R (R Z4869 u76 76) u107 107),Z1056,Z1056⟩,⟨Z1897,(R Z6082 u104 104),Z1897,Z1897⟩,⟨Z2744,Z7200,Z2744,Z2744⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4035 u76 76),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u120 Z1228 120),Z5291,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2177,(R Z6740 u10 10),Z2177,Z2177⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7541 u104 104),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z500,(R Z4478 u107 107),Z500,Z500⟩,⟨Z1558,Z5615,Z1558,Z1558⟩,⟨(R u62 Z2351 62),Z6850,(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3355⟩,⟨⟨Z794,Z4660,Z794,Z794⟩,⟨Z1741,Z5772,Z1741,Z1741⟩,⟨Z2572,(R Z7069 u10 10),Z2572,Z2572⟩,Z3574⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3833,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1101 u30 30),(R Z4893 u76 76),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R (R u102 Z1975 102) u118 118),(R Z6159 u10 10),(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,⟨(R (R Z2848 u51 51) u56 56),Z7276,(R (R Z2848 u51 51) u56 56),(R (R Z2848 u51 51) u56 56)⟩⟩,⟨⟨(R u71 Z320 71),Z4230,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1355,Z5439,Z1355,Z1355⟩,⟨Z2245,Z6757,Z2245,Z2245⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z7591 u28 28),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R (R Z569 u10 10) u28 28),(R Z4554 u107 107),(R (R Z569 u10 10) u28 28),(R (R Z569 u10 10) u28 28)⟩,⟨(R u93 Z1592 93),Z5637,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2407,Z6872,Z2407,Z2407⟩,Z3428⟩,⟨⟨(R u65 Z845 65),Z4719,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1787,(R Z5801 u107 107),Z1787,Z1787⟩,⟨(R u115 Z2640 115),(R Z7087 u10 10),(R u115 Z2640 115),(R u115 Z2640 115)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3877,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1129,(R Z5238 u107 107),Z1129,Z1129⟩,⟨(R u71 Z2021 71),Z6406,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2866,Z7402,Z2866,Z2866⟩⟩,⟨⟨(R u7 Z338 7),Z4347,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1388,(R Z5473 u107 107),Z1388,Z1388⟩,⟨Z2261,(R Z6783 u28 28),Z2261,Z2261⟩,⟨(R u62 Z3191 62),(R Z7696 u28 28),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R (R u14 (R Z678 u10 10) 14) u30 30),(R Z4590 u107 107),(R (R u14 (R Z678 u10 10) 14) u30 30),(R (R u14 (R Z678 u10 10) 14) u30 30)⟩,⟨Z1640,(R Z5674 u107 107),Z1640,Z1640⟩,⟨(R Z2452 u107 107),(R Z6892 u10 10),(R Z2452 u107 107),(R Z2452 u107 107)⟩,Z3455⟩,⟨⟨Z909,(R (R Z4804 u76 76) u107 107),Z909,Z909⟩,⟨Z1827,Z5837,Z1827,Z1827⟩,⟨(R u115 Z2660 115),(R (R Z7123 u10 10) u104 104),(R u115 Z2660 115),(R u115 Z2660 115)⟩,Z3691⟩⟩,⟨⟨⟨(R u20 Z161 20),(R Z4001 u76 76),(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R u71 Z1169 71),Z5269,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2117 121),Z6690,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z2946 57),Z7466,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u65 Z418 65),Z4439,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u93 Z1478 93),Z5498,(R u93 Z1478 93),(R u93 Z1478 93)⟩,⟨Z2316,(R Z6819 u28 28),Z2316,Z2316⟩,⟨(R (R Z3258 u125 125) u128 128),Z7806,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R u71 Z742 71),Z4623,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1694 65),Z5703,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2504 u104 104) u128 128),(R Z7039 u10 10),(R (R Z2504 u104 104) u128 128),(R (R Z2504 u104 104) u128 128)⟩,Z3525⟩,⟨⟨(R u20 Z980 20),(R Z4839 u76 76),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1852,Z5974,Z1852,Z1852⟩,⟨(R u120 (R u115 Z2698 115) 120),(R Z7155 u10 10),(R u120 (R u115 Z2698 115) 120),(R u120 (R u115 Z2698 115) 120)⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3805,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1072,(R (R Z4875 u76 76) u107 107),Z1072,Z1072⟩,⟨(R u102 Z1902 102),(R Z6111 u10 10),(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨Z2761,Z7212,Z2761,Z2761⟩⟩,⟨⟨(R u102 Z286 102),(R Z4046 u76 76),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R u57 (R u26 Z1244 26) 57),Z5297,(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨Z2188,(R Z6744 u10 10),Z2188,Z2188⟩,⟨(R u57 Z3022 57),Z7549,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z515,Z4486,Z515,Z515⟩,⟨Z1571,(R Z5619 u107 107),Z1571,Z1571⟩,⟨(R u62 (R u14 Z2364 14) 62),(R Z6858 u104 104),(R u62 (R u14 Z2364 14) 62),(R u62 (R u14 Z2364 14) 62)⟩,Z3375⟩,⟨⟨(R (R Z807 u76 76) u78 78),Z4668,(R (R Z807 u76 76) u78 78),(R (R Z807 u76 76) u78 78)⟩,⟨(R u102 Z1749 102),Z5778,(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨(R Z2581 u58 58),(R Z7074 u10 10),(R Z2581 u58 58),(R Z2581 u58 58)⟩,Z3612⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3859,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1105,Z5209,Z1105,Z1105⟩,⟨(R u7 Z1984 7),Z6335,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u120 (R u115 Z2852 115) 120),(R Z7322 u28 28),(R u120 (R u115 Z2852 115) 120),(R u120 (R u115 Z2852 115) 120)⟩⟩,⟨⟨(R u71 Z325 71),Z4248,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1364 u28 28),Z5447,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2249,Z6762,Z2249,Z2249⟩,⟨Z3106,(R Z7595 u28 28),Z3106,Z3106⟩⟩,⟨⟨Z599,Z4564,Z599,Z599⟩,⟨Z1598,Z5648,Z1598,Z1598⟩,⟨Z2418,Z6878,Z2418,Z2418⟩,Z3434⟩,⟨⟨(R u65 Z853 65),(R Z4772 u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u115 Z1794 115),(R Z5812 u107 107),(R u115 Z1794 115),(R u115 Z1794 115)⟩,⟨(R u115 Z2645 115),(R Z7093 u10 10),(R u115 Z2645 115),(R u115 Z2645 115)⟩,Z3647⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3881,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1139 7),Z5243,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2052 u38 38),(R Z6474 u104 104),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R (R u120 (R Z2926 u118 118) 120) u128 128),Z7409,(R (R u120 (R Z2926 u118 118) 120) u128 128),(R (R u120 (R Z2926 u118 118) 120) u128 128)⟩⟩,⟨⟨(R u7 Z342 7),Z4364,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1392,(R Z5479 u107 107),Z1392,Z1392⟩,⟨Z2280,Z6790,Z2280,Z2280⟩,⟨(R u126 Z3209 126),(R Z7741 u28 28),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u7 Z713 7),(R Z4595 u107 107),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1649,Z5680,Z1649,Z1649⟩,⟨Z2461,(R (R Z6896 u10 10) u104 104),Z2461,Z2461⟩,Z3472⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z4809 u76 76),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1831,Z5848,Z1831,Z1831⟩,⟨(R u115 Z2664 115),(R (R (R Z7132 u10 10) u28 28) u104 104),(R u115 Z2664 115),(R u115 Z2664 115)⟩,Z3707⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4010 u76 76),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u71 Z1175 71),Z5275,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2131 u107 107),Z6724,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u121 Z2951 121),Z7490,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4447,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u93 Z1485 93),(R Z5589 u107 107),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2321,(R Z6829 u28 28),Z2321,Z2321⟩,⟨Z3317,Z7815,Z3317,Z3317⟩⟩,⟨⟨(R u71 Z749 71),Z4635,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1701 65),(R Z5754 u107 107),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u57 Z2512 57),(R Z7046 u10 10),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3531⟩,⟨⟨(R u20 Z989 20),(R Z4843 u76 76),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨Z1859,(R Z5990 u28 28),Z1859,Z1859⟩,⟨Z2706,(R (R Z7163 u10 10) u104 104),Z2706,Z2706⟩,Z3741⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38383 ok38383)
