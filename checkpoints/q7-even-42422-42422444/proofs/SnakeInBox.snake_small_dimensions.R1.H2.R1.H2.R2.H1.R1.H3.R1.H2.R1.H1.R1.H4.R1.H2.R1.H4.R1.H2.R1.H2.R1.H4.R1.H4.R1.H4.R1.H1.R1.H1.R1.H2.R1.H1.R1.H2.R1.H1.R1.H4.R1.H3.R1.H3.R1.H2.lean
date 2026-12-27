import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1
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
private def s18723 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 14630518874) (lf 90117) (lf 90117)) (lf 3154468903) (lf 12913153249393756454942) (lf 3457383)) (node (node (lf 1155085) (lf 981884781841825846) (lf 1155085) (lf 1155085)) (lf 4362575901) (lf 15638249700) (lf 12483387450)) (node (node (lf 12282159251) (lf 119854284406874) (lf 12282159251) (lf 12282159251)) (lf 1892551) (lf 8121147447) (lf 7516880907)) (node (node (lf 53328528777241) (lf 8191075026037589147668) (lf 53328528777241) (lf 53328528777241)) (lf 14966972619) (lf 3162407) (lf 837755299040804892))) (node (node (node (lf 1204359) (lf 819749695819005996) (lf 1204359) (lf 1204359)) (lf 105564995961004) (lf 15369789603) (lf 3424633)) (node (node (lf 647215) (lf 102262098264122) (lf 647215) (lf 647215)) (lf 1581121) (lf 7315693645) (lf 1106032)) (node (node (lf 120407060603027) (lf 855766401699463176) (lf 120407060603027) (lf 120407060603027)) (lf 1044949476048404616) (lf 17181802716) (lf 12482723864)) (node (node (lf 1859747) (lf 828753601236353050) (lf 1859747) (lf 1859747)) (lf 1728707) (lf 3277117) (lf 8486529180390187106332))) (node (node (node (lf 10000343173) (lf 864785693971841068) (lf 10000343173) (lf 10000343173)) (lf 1499191) (lf 1892455) (lf 3408255)) (node (node (lf 3288473609) (lf 1026926274868412480) (lf 3288473609) (lf 3288473609)) (lf 1153027619828400288) (lf 62129856946225) (lf 94567328907308)) (node (node (lf 88521223397517) (lf 5682263784414951669772) (lf 88521223397517) (lf 88521223397517)) (lf 42336231399437) (lf 3211529) (lf 100063074762776)) (node (node (lf 88859811120685952352403462) (lf 999900283486847014) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 1794139) (lf 3162443) (lf 125356540198966))) (node (node (node (lf 1630343) (lf 1026915280557473836) (lf 1630343) (lf 1630343)) (lf 12886417590) (lf 135805726941383) (lf 10469212171)) (node (node (lf 12013756563) (lf 8486529206778466173004) (lf 12013756563) (lf 12013756563)) (lf 13758931139) (lf 811059) (lf 112159514853452)) (node (node (lf 6375596055) (lf 828753600296828940) (lf 6375596055) (lf 6375596055)) (lf 1695823) (lf 3277077) (lf 125354795368476)) (node (lf 1417261) (lf 6241869901) (lf 3539285) (lf 126456722931776)))) (node (node (node (node (lf 155659) (lf 14630715482) (lf 155659) (lf 155659)) (lf 11879702695) (lf 53332690051105) (lf 3309935)) (node (node (lf 81000834017446539126980612) (lf 864793388674187322) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 106115691405487) (lf 16040878251) (lf 1106004)) (node (node (lf 18143619768329) (lf 125351842578528) (lf 18143619768329) (lf 18143619768329)) (lf 15638077639) (lf 2023655) (lf 1026940568519524363)) (node (node (lf 53330676293649) (lf 6125039690877872898070) (lf 53330676293649) (lf 53330676293649)) (lf 16040845519) (lf 3309863) (lf 8043645193033766928412))) (node (node (node (lf 1335443) (lf 7084387488397454164012) (lf 1335443) (lf 1335443)) (lf 1499315) (lf 1859779) (lf 3539321)) (node (node (lf 1695883) (lf 1026922976333529146) (lf 1695883) (lf 1695883)) (lf 1441187618913386528) (lf 1941709) (lf 983051)) (node (node (lf 120409073868947) (lf 7231844327605877866504) (lf 120409073868947) (lf 120409073868947)) (lf 12175256455500754599946) (lf 25636487262) (lf 14630469656)) (node (node (lf 1417379) (lf 104465953980448) (lf 1417379) (lf 1417379)) (lf 46734814781461) (lf 3408193) (lf 105564659515436))) (node (node (node (lf 13221601413) (lf 8412634126500250615852) (lf 13221601413) (lf 13221601413)) (lf 1396180759362191382) (lf 61029808136231) (lf 9059893259)) (node (node (lf 5436219409) (lf 112156629172300) (lf 5436219409) (lf 5436219409)) (lf 13624713411) (lf 62129722695761) (lf 94567329038380)) (node (node (lf 121506840682637) (lf 6493920523659648335884) (lf 121506840682637) (lf 121506840682637)) (lf 100344827939109294114947084) (lf 3178765) (lf 102262098051096)) (node (node (lf 1035927981061849222) (lf 1044936280029069354) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 12765570287955624935450) (lf 3391821) (lf 12482936890))) (node (node (node (lf 1188963496369373188) (lf 7084387493895012302902) (lf 1188963496369373188) (lf 1188963496369373188)) (lf 1414163272302936090) (lf 9076870068535266394310) (lf 819740903416971292)) (node (node (lf 46730922074131) (lf 1026940568519524436) (lf 46730922074131) (lf 46730922074131)) (lf 13758931077) (lf 2023635) (lf 112156629106695)) (node (node (lf 14966595743) (lf 1044936278015803404) (lf 14966595743) (lf 14966595743)) (lf 7449747535) (lf 3277079) (lf 6862963500321660567580)) (node (lf 11068532865973856059404) (lf 6510321693) (lf 3277151) (lf 119860458373196)))) (node (node (node (node (lf 548883) (lf 983136) (lf 548883) (lf 548883)) (lf 12819226795) (lf 1585320401323032608) (lf 3457393)) (node (node (lf 112711552966797) (lf 918836584202731578) (lf 112711552966797) (lf 112711552966797)) (lf 105015911309487) (lf 130857723248810) (lf 14630871130)) (node (node (lf 1269787) (lf 5460866824533992112136) (lf 1269787) (lf 1269787)) (lf 1712325) (lf 1693419988264583272) (lf 9329115232)) (node (node (lf 105563922088092) (lf 8781370837496880168982) (lf 105563922088092) (lf 105563922088092)) (lf 12396644407632502292496) (lf 3457325) (lf 918820092333621276))) (node (node (node (lf 1089541) (lf 837764095133827116) (lf 1089541) (lf 1089541)) (lf 12550856883) (lf 13134604257418583777378) (lf 3391869)) (node (node (lf 1433759) (lf 918839883542921280) (lf 1433759) (lf 1433759)) (lf 106115691323553) (lf 1957999) (lf 918828887084204039)) (node (node (lf 1286173) (lf 8560009900915381501960) (lf 1286173) (lf 1286173)) (lf 13758980291) (lf 3252619) (lf 917528)) (node (node (lf 1876101) (lf 1071957877122252832) (lf 1876101) (lf 1876101)) (lf 1728663) (lf 3522881) (lf 11543511084))) (node (node (node (lf 1105927) (lf 94564443127852) (lf 1105927) (lf 1105927)) (lf 135802505322663) (lf 135805726957799) (lf 1138712)) (node (node (lf 1812127763) (lf 981896875395989580) (lf 1812127763) (lf 1812127763)) (lf 14161633475) (lf 13577312605488510992432) (lf 981884783653765174)) (node (node (lf 990878240020267148) (lf 7305577262904345001996) (lf 990878240020267148) (lf 990878240020267148)) (lf 112713566560397) (lf 3162383) (lf 94568469331996)) (node (node (lf 11745468587) (lf 936856486981271620) (lf 11745468587) (lf 11745468587)) (lf 999920078253867210) (lf 3244369) (lf 126456320278586))) (node (node (node (lf 106507) (lf 918834385179476022) (lf 106507) (lf 106507)) (lf 104466155454634) (lf 9076870067985174806694) (lf 85769423388683)) (node (node (lf 10537312403) (lf 125351037239380) (lf 10537312403) (lf 10537312403)) (lf 1630279) (lf 1728691) (lf 112157702848519)) (node (node (lf 12819095703) (lf 8191029990041315360788) (lf 12819095703) (lf 12819095703)) (lf 6375989319) (lf 3195163) (lf 8412490002516081475612)) (node (lf 11611234445) (lf 14832853197) (lf 3408225) (lf 13691125836)))) (node (node (node (node (lf 1138821) (lf 15435956326) (lf 1138821) (lf 1138821)) (lf 16040583343) (lf 6778806307) (lf 3506547)) (node (node (lf 253969) (lf 918836586081779770) (lf 253969) (lf 253969)) (lf 864796144299327646) (lf 1941613) (lf 15301959780)) (node (node (lf 85232590957989897410068490) (lf 8191020976244990836744) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (lf 1908945) (lf 761917) (lf 9329115248)) (node (node (lf 2886000675) (lf 999900282413105174) (lf 2886000675) (lf 2886000675)) (lf 14027440332) (lf 3522871) (lf 85769960718364))) (node (node (node (lf 1409392645) (lf 864785692092792876) (lf 1409392645) (lf 1409392645)) (lf 12550824083) (lf 15638241507) (lf 3506557)) (node (node (lf 1140957193) (lf 105560633147456) (lf 1140957193) (lf 1140957193)) (lf 141300197695665) (lf 13503521126143398363182) (lf 94567328809004)) (node (node (lf 18143888187405) (lf 999900281473581064) (lf 18143888187405) (lf 18143888187405)) (lf 8043708269824413548682) (lf 3514795) (lf 94564442800152)) (node (node (lf 10846928735012479320070) (lf 882806693175001126) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 1630359) (lf 3227975) (lf 11543707692))) (node (node (node (lf 581639) (lf 8486484153190006341676) (lf 581639) (lf 581639)) (lf 9076653869361651925142) (lf 128108608413863) (lf 9060384792)) (node (node (lf 14161191059) (lf 1026932871938179148) (lf 14161191059) (lf 14161191059)) (lf 46734412128323) (lf 974947) (lf 918836583665713163)) (node (node (lf 2214846487) (lf 8559955859918876213260) (lf 2214846487) (lf 2214846487)) (lf 8707800064226900869260) (lf 3293455) (lf 112160655638556)) (node (lf 11745452195) (lf 999919527894007962) (lf 3391829) (lf 12885590080))) (node (node (node (lf 1155211) (lf 918834387058524214) (lf 1155211) (lf 1155211)) (lf 4362575931) (lf 66528037642343) (lf 12214919222)) (node (node (lf 84022336846697872777953286) (lf 125351842578516) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 12027736546106338197510) (lf 958549) (lf 9328918612)) (node (node (lf 53328528793629) (lf 855771900062990356) (lf 53328528793629) (lf 53328528793629)) (lf 14027448519) (lf 3391773) (lf 819740901605031964)) (node (lf 1433647) (lf 53332690034767) (lf 3375461) (lf 15301640276))))) (node (node (node (node (node (lf 155653) (lf 125358956118106) (lf 155653) (lf 155653)) (lf 7449468971) (lf 14967070927) (lf 3309929)) (node (node (lf 42334217805837) (lf 1026920777310273590) (lf 42334217805837) (lf 42334217805837)) (lf 4094009373) (lf 16040960227) (lf 12886007872)) (node (node (lf 819742003734659206) (lf 119854821277786) (lf 819742003734659206) (lf 819742003734659206)) (lf 15503777987) (lf 974951) (lf 9060679764)) (node (node (lf 35736342732817) (lf 8560009907512451268628) (lf 35736342732817) (lf 35736342732817)) (lf 16040714443) (lf 3211559) (lf 8412553052910864777244))) (node (node (node (lf 1204363) (lf 8043600165833586163756) (lf 1204363) (lf 1204363)) (lf 11879694508) (lf 1892579) (lf 3449251)) (node (node (lf 81605370723245044590002182) (lf 102262635135034) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (lf 175926223011888) (lf 7315693613) (lf 917515)) (node (node (lf 120409073885339) (lf 8191029983444245594120) (lf 120409073885339) (lf 120409073885339)) (lf 1663051) (lf 210014640652382) (lf 12885426200)) (node (node (lf 11476983971) (lf 828755800259641370) (lf 11476983971) (lf 11476983971)) (lf 1728659) (lf 3309885) (lf 1026906484464451612))) (node (node (node (lf 1122437) (lf 918828887621337132) (lf 1122437) (lf 1122437)) (lf 1396146124410372118) (lf 61029942616135) (lf 3441023)) (node (node (lf 5435957257) (lf 105560633245760) (lf 5435957257) (lf 5435957257)) (lf 4765294659) (lf 62129856913489) (lf 1026915279751708683)) (node (node (lf 86322065875085) (lf 5903624713299868942348) (lf 86322065875085) (lf 86322065875085)) (lf 59928820162629) (lf 3227913) (lf 102260219002904)) (node (node (lf 127005875298467) (lf 1044936279760633894) (lf 127005875298467) (lf 127005875298467)) (lf 52232909840411) (lf 3195211) (lf 12214730806))) (node (node (node (lf 1122313) (lf 1026915281094344748) (lf 1122313) (lf 1122313)) (lf 1531963) (lf 135805726941351) (lf 10470121500)) (node (node (lf 14161240211) (lf 1026932872743518284) (lf 14161240211) (lf 14161240211)) (lf 15369543875) (lf 679987) (lf 981896874993221639)) (node (node (lf 10805829787) (lf 828755799320117260) (lf 10805829787) (lf 10805829787)) (lf 5436465227) (lf 3162391) (lf 126454307012636)) (node (lf 26941055131661) (lf 6241869853) (lf 3359067) (lf 12885819456)))) (node (node (node (node (lf 286731) (lf 15301640288) (lf 286731) (lf 286731)) (lf 12819243183) (lf 53332689952801) (lf 3342703)) (node (node (lf 95118293049477) (lf 8043645209526441345082) (lf 95118293049477) (lf 95118293049477)) (lf 106115691405471) (lf 16040681643) (lf 688139)) (node (node (lf 18143619751945) (lf 126451891093600) (lf 18143619751945) (lf 18143619751945)) (lf 14027382921) (lf 16577781943) (lf 119854284357643)) (node (node (lf 87046200935750735069642768) (lf 828750302432985110) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 1712209) (lf 3326247) (lf 864776896805077020))) (node (node (node (lf 1597587) (lf 7527109346167288709164) (lf 1597587) (lf 1597587)) (lf 1532083) (lf 1859747) (lf 3187075)) (node (node (lf 1302663) (lf 102262098362426) (lf 1302663) (lf 1302663)) (lf 106115691389105) (lf 1941677) (lf 1138808)) (node (node (lf 6862900449933387776138) (lf 7305631303900850290696) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 120410416455883) (lf 2105536) (lf 786456)) (node (node (lf 1876131) (lf 891813892027105312) (lf 1876131) (lf 1876131)) (lf 12544308438262509879364) (lf 3440961) (lf 112161729380396))) (node (node (node (lf 1220741) (lf 8486421102795223040044) (lf 1220741) (lf 1220741)) (lf 105015777091751) (lf 108203214755541699262988326) (lf 1105931)) (node (node (lf 1204243) (lf 1035940071327039564) (lf 1204243) (lf 1204243)) (lf 14161584323) (lf 62129722695729) (lf 94567329103916)) (node (node (lf 720662262378037388) (lf 828743704692031500) (lf 720662262378037388) (lf 720662262378037388)) (lf 100344827939107644646129676) (lf 3195149) (lf 981890277923356696)) (node (node (lf 8486322024707295297670) (lf 1071957877793341482) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 12765561280206010400794) (lf 3457357) (lf 119859250413626))) (node (node (node (lf 1188963496839159814) (lf 7527109351664846848054) (lf 1188963496839159814) (lf 1188963496839159814)) (lf 11584825526706189451290) (lf 8781695141208057757862) (lf 85771235786780)) (node (node (lf 46731190542357) (lf 1035947767908483156) (lf 46731190542357) (lf 46731190542357)) (lf 15369543813) (lf 2023603) (lf 112156629106699)) (node (node (lf 10671579287) (lf 6124994653782087483412) (lf 10671579287) (lf 10671579287)) (lf 5302214727) (lf 3326231) (lf 7084324429206577840156)) (node (lf 11068532865974057410572) (lf 6241820749) (lf 3318163) (lf 13690994764)))) (node (node (node (node (lf 548899) (lf 126459138850916) (lf 548899) (lf 548899)) (lf 16040452267) (lf 1859683) (lf 3482023)) (node (node (lf 774704907278172292) (lf 8043699252721969889338) (lf 774704907278172292) (lf 774704907278172292)) (lf 105015911309471) (lf 130857723052202) (lf 1106016)) (node (node (lf 50031738724379) (lf 5903624711100845686792) (lf 50031738724379) (lf 50031738724379)) (lf 14027366537) (lf 206716307161204) (lf 125351842578443)) (node (node (lf 10805821596) (lf 828753600967917590) (lf 10805821596) (lf 10805821596)) (lf 12396716465226540220432) (lf 3178801) (lf 8486421093999130017820))) (node (node (node (lf 872488965) (lf 8412553061706957799468) (lf 872488965) (lf 872488965)) (lf 12282388643) (lf 13134604255219359170628) (lf 3416479)) (node (node (lf 1695903) (lf 8486421113790339317824) (lf 1695903) (lf 1695903)) (lf 141300197744817) (lf 7584211047) (lf 918828887084204043)) (node (node (lf 18143888236565) (lf 828753600028393480) (lf 18143888236565) (lf 18143888236565)) (lf 14698520779) (lf 3260675) (lf 983064)) (node (node (lf 125355869618308) (lf 828755801064947750) (lf 125355869618308) (lf 125355869618308)) (lf 1827015) (lf 3547567) (lf 125355869110316))) (node (node (node (lf 73735) (lf 94566053740588) (lf 73735) (lf 73735)) (lf 135802505322647) (lf 131407277777095) (lf 100064618266648)) (node (node (lf 10134659219) (lf 8412697194487219961932) (lf 10134659219) (lf 10134659219)) (lf 15235375299) (lf 13577312604388730732592) (lf 100064887046198)) (node (node (lf 990879889489035404) (lf 7453151215494289850380) (lf 990879889489035404) (lf 990879889489035404)) (lf 130305886822541) (lf 3211535) (lf 100066027552796)) (node (node (lf 102815948431523) (lf 1044943977549987910) (lf 102815948431523) (lf 102815948431523)) (lf 999920078253867162) (lf 3260753) (lf 12483166266))) (node (node (node (lf 221195) (lf 8043699250522946633782) (lf 221195) (lf 221195)) (lf 104466155454618) (lf 1908841) (lf 11543830572)) (node (node (lf 10537312389) (lf 126450683084884) (lf 10537312389) (lf 10537312389)) (lf 1468216364241534982) (lf 135255098540210) (lf 112157702848523)) (node (node (lf 14966841503) (lf 855768601528057876) (lf 14966841503) (lf 14966841503)) (lf 7449731143) (lf 3244315) (lf 774704905868115996)) (node (lf 11879686285) (lf 14832853149) (lf 3440993) (lf 13691191372)))) (node (node (node (node (lf 1204357) (lf 15436021862) (lf 1204357) (lf 1204357)) (lf 62126769446957) (lf 15504023779) (lf 3252619)) (node (node (lf 385041) (lf 981886979388637242) (lf 385041) (lf 385041)) (lf 864796144299262110) (lf 7584194661) (lf 15436144742)) (node (node (lf 102815008792731) (lf 6124994647185017716744) (lf 102815008792731) (lf 102815008792731)) (lf 1712265) (lf 1711431637323710524) (lf 10469212184)) (node (node (lf 1368227) (lf 1044936278686892054) (lf 1368227) (lf 1368227)) (lf 1728595) (lf 3359035) (lf 981870487116922908))) (node (node (node (lf 4630618117) (lf 8043645201829859950636) (lf 4630618117) (lf 4630618117)) (lf 1466517) (lf 15906709733) (lf 3539325)) (node (node (lf 2214731789) (lf 981890278326222912) (lf 2214731789) (lf 2214731789)) (lf 141300197695649) (lf 16040911055) (lf 981879282806915083)) (node (node (lf 85837127663781805736280084) (lf 1044936277747367944) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 1679437) (lf 3547567) (lf 1026915279751708696)) (node (node (lf 10847144907794593103878) (lf 891813892429758502) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 2023575) (lf 3260743) (lf 12214501430))) (node (node (node (lf 1122439) (lf 981879284283686956) (lf 1122439) (lf 1122439)) (lf 9076626847213796245654) (lf 131407143526599) (lf 126452897726488)) (node (node (lf 10403111059) (lf 1035940071327137868) (lf 10403111059) (lf 10403111059)) (lf 55531042086981) (lf 974931) (lf 102260219002891)) (node (node (lf 6375612447) (lf 8781316788803793485836) (lf 6375612447) (lf 6375612447)) (lf 8707854109071898132620) (lf 3326223) (lf 10469670940)) (node (lf 12550791339) (lf 1810525) (lf 3424597) (lf 119859653066816))) (node (node (node (lf 1269899) (lf 981884780365381686) (lf 1269899) (lf 1269899)) (lf 4094124077) (lf 66528037642341) (lf 12214951990)) (node (node (lf 10256524826167014998022) (lf 125352379449428) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 1630403) (lf 2023543) (lf 125351037141003)) (node (node (lf 53328528793625) (lf 7231844334202947633172) (lf 53328528793625) (lf 53328528793625)) (lf 14966989007) (lf 3178785) (lf 7084387479601361141788)) (node (lf 3288719403) (lf 6510338139) (lf 3391845) (lf 15435874388))))) (node (node (node (node (node (lf 286725) (lf 126458467762266) (lf 286725) (lf 286725)) (lf 7449468967) (lf 14967070879) (lf 3162479)) (node (node (lf 80999653353768227677749252) (lf 100063075106870) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (lf 11658630518499585654812) (lf 15906660555) (lf 12885426187)) (node (node (lf 18143619768341) (lf 1026940569324912730) (lf 18143619768341) (lf 18143619768341)) (lf 1630405) (lf 974903) (lf 9329115220)) (node (node (lf 53330676293661) (lf 828753600833699860) (lf 53330676293661) (lf 53330676293661)) (lf 14966972615) (lf 3227943) (lf 837755300114546716))) (node (node (node (lf 1335435) (lf 819749696624312364) (lf 1335435) (lf 1335435)) (lf 12886352046) (lf 15504007363) (lf 3473785)) (node (node (lf 1302667) (lf 8412697184591615311930) (lf 1302667) (lf 1302667)) (lf 175926223011872) (lf 7315497005) (lf 1138800)) (node (node (lf 120407194820755) (lf 6125039683181291503624) (lf 120407194820755) (lf 120407194820755)) (lf 99739700883462732043010058) (lf 25636552814) (lf 13690830872)) (node (node (lf 12013854883) (lf 909828290133966874) (lf 12013854883) (lf 12013854883)) (lf 14698569923) (lf 3350935) (lf 100067101294636))) (node (node (node (lf 10000375941) (lf 8043699245025388494892) (lf 10000375941) (lf 10000375941)) (lf 1396180759362289702) (lf 61029942616103) (lf 3506559)) (node (node (lf 3288604689) (lf 1026926275673751616) (lf 3288604689) (lf 3288604689)) (lf 5033730115) (lf 62129856913457) (lf 1026915282369413164)) (node (node (lf 88521223348365) (lf 6124985642184786214924) (lf 88521223348365) (lf 88521223348365)) (lf 44535388872717) (lf 3260681) (lf 981886979388424216)) (node (node (lf 819750800901554310) (lf 1071957877524906022) (lf 819750800901554310) (lf 819750800901554310)) (lf 12765570287955625001034) (lf 3244363) (lf 12214796342))) (node (node (node (lf 9739988966106397196292) (lf 1035922479812231212) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 1414163272303001642) (lf 131407143297191) (lf 774704900767711243)) (node (node (lf 7748434236364146507923) (lf 1035940071998275660) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 125907840311491) (lf 13651122103079349665842) (lf 981896874993221643)) (node (node (lf 10805829783) (lf 882806691430170636) (lf 10805829783) (lf 10805829783)) (lf 5436465223) (lf 3211543) (lf 10469900316)) (node (lf 11068532865974057410602) (lf 6510321749) (lf 3391835) (lf 12885884992)))) (node (node (node (node (lf 548875) (lf 15435874400) (lf 548875) (lf 548875)) (lf 16040468655) (lf 1585320401457348688) (lf 3375473)) (node (node (lf 112710479093893) (lf 864793389479493690) (lf 112710479093893) (lf 112710479093893)) (lf 106115691372719) (lf 15235375275) (lf 14630838362)) (node (node (lf 1261025489527685140) (lf 1035953266137808996) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 1908935) (lf 2023607) (lf 119856096542810)) (node (node (lf 87046201075363972919787536) (lf 7305631311597431685142) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (lf 53331750412365) (lf 3195179) (lf 8412580074508629049372))) (node (node (node (lf 1597603) (lf 837764094328520748) (lf 1597603) (lf 1597603)) (lf 1466531) (lf 1876069) (lf 3219847)) (node (node (lf 1433735) (lf 1026922977138868282) (lf 1433735) (lf 1433735)) (lf 106115691389089) (lf 15906676941) (lf 819749699509993516)) (node (node (lf 8043492070650799079562) (lf 7674566185375712411656) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 13893214411) (lf 3187075) (lf 15301640216)) (node (node (lf 1417349) (lf 999900283084193824) (lf 1417349) (lf 1417349)) (lf 12544308438262509879316) (lf 3473729) (lf 11543412780))) (node (node (node (lf 13221666949) (lf 918828889500385324) (lf 13221666949) (lf 13221666949)) (lf 105015777091735) (lf 131407277777123) (lf 9060679691)) (node (node (lf 1543675923) (lf 112157702914124) (lf 1543675923) (lf 1543675923)) (lf 15235326147) (lf 62129454063665) (lf 918834388870463542)) (node (node (lf 990879889489084564) (lf 855765302456254476) (lf 990879889489084564) (lf 990879889489084564)) (lf 114912724082885) (lf 3244301) (lf 119853210615832)) (node (node (lf 1400875) (lf 108864403341382) (lf 1400875) (lf 1400875)) (lf 121510733373595) (lf 3490125) (lf 12483035194))) (node (node (node (lf 9195012228) (lf 837769591886659638) (lf 9195012228) (lf 9195012228)) (lf 105015911276699) (lf 9076843046387410583718) (lf 85771235885084)) (node (node (lf 10182728842672787832836) (lf 119854284357716) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 125907840311429) (lf 1859795) (lf 112159514951756)) (node (node (lf 12819095707) (lf 6493929535256949604372) (lf 12819095707) (lf 12819095707)) (lf 6375989323) (lf 3490073) (lf 8043555121041219354652)) (node (lf 11879686315) (lf 6241820701) (lf 3342687) (lf 125358016593996)))) (node (node (node (node (lf 77978150488493595035746308) (lf 15301738596) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 12819226791) (lf 6913040483) (lf 3359091)) (node (node (lf 918820095354028164) (lf 918836585008037946) (lf 918820095354028164) (lf 918820095354028164)) (lf 7084410014100092207262) (lf 129757540335786) (lf 786443)) (node (node (lf 85231410240267290920763402) (lf 6493920521460625080328) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 1908933) (lf 893021) (lf 125353654681700)) (node (node (lf 12886220958) (lf 104465953898518) (lf 12886220958) (lf 12886220958)) (lf 12396716473473078771728) (lf 3309873) (lf 85768350105628))) (node (node (node (lf 1409359877) (lf 837764096207568940) (lf 1409359877) (lf 1409359877)) (lf 12282388627) (lf 13134604257418382426180) (lf 3441021)) (node (node (lf 1695919) (lf 918839884616663104) (lf 1695919) (lf 1695919)) (lf 141300197744801) (lf 7584211023) (lf 918828891312324652)) (node (node (lf 18143888236557) (lf 104465953783816) (lf 18143888236557) (lf 18143888236557)) (lf 14698537163) (lf 3318163) (lf 918828887084204056)) (node (node (lf 1368103) (lf 828759099599880230) (lf 1368103) (lf 1368103)) (lf 2023647) (lf 3162439) (lf 126455380754476))) (node (node (node (lf 188423) (lf 981879283209945132) (lf 188423) (lf 188423)) (lf 7010591510958326464662) (lf 131407277777063) (lf 100064886702104)) (node (node (lf 10403094675) (lf 8486484170782192386124) (lf 10403094675) (lf 10403094675)) (lf 8338874188302428700867) (lf 974965) (lf 1026920779927552054)) (node (node (lf 1302559) (lf 7674512144379207122956) (lf 1302559) (lf 1302559)) (lf 8707854109071898132676) (lf 3244303) (lf 102265050841116)) (node (node (lf 11611234467) (lf 1071965575314260038) (lf 11611234467) (lf 11611234467)) (lf 999920078253801626) (lf 3342673) (lf 12483231802))) (node (node (node (lf 352267) (lf 918834385984782390) (lf 352267) (lf 352267)) (lf 104466155389082) (lf 62129454243941) (lf 11543085067)) (node (node (lf 85771907383428) (lf 7516979284) (lf 85771907383428) (lf 85771907383428)) (lf 12027736546106338197510) (lf 991349) (lf 112159515148364)) (node (node (lf 1318945) (lf 6125039689778361270292) (lf 1318945) (lf 1318945)) (lf 7449862223) (lf 3293467) (lf 6863008536317934354460)) (node (lf 15906218125) (lf 14832738461) (lf 3490145) (lf 14630469716)))) (node (node (node (node (lf 1597573) (lf 983152) (lf 1597573) (lf 1597573)) (lf 11216124826914795126800) (lf 1876195) (lf 3375481)) (node (node (lf 647185) (lf 102261024522298) (lf 647185) (lf 647185)) (lf 864796144030826654) (lf 7584194637) (lf 15435874315)) (node (node (lf 120407194837147) (lf 6493929528659879837704) (lf 120407194837147) (lf 120407194837147)) (lf 15638077577) (lf 2105565) (lf 981870486713761816)) (node (node (lf 1400995) (lf 1071957876451164182) (lf 1400995) (lf 1400995)) (lf 6107603027) (lf 3391803) (lf 8412697168098940895260))) (node (node (node (lf 4630683653) (lf 864785692898099244) (lf 4630683653) (lf 4630683653)) (lf 1515669) (lf 15638241477) (lf 3359103)) (node (node (lf 5435957261) (lf 8412697187890150195264) (lf 5435957261) (lf 5435957261)) (lf 141300197630113) (lf 16040911023) (lf 981879286095626284)) (node (node (lf 85837127663780156267462668) (lf 1071957875511640072) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 44535388921925) (lf 3383707) (lf 1035922479140667416)) (node (node (lf 10847144912192639614982) (lf 909828290939273254) (lf 10847144912192639614982) (lf 10847144912192639614982)) (lf 14161600663) (lf 3293511) (lf 119858981978166))) (node (node (node (lf 1237127) (lf 94565516967980) (lf 1237127) (lf 1237127)) (lf 9076653869361651826838) (lf 131407143526567) (lf 9060679704)) (node (node (lf 12013723795) (lf 112157703012428) (lf 12013723795) (lf 12013723795)) (lf 46734412128261) (lf 974899) (lf 1026922976333217803)) (node (node (lf 2080595991) (lf 855768600991186956) (lf 2080595991) (lf 2080595991)) (lf 8707854107422429315212) (lf 3195157) (lf 119857237147676)) (node (lf 12550758563) (lf 6510321755) (lf 3473749) (lf 12885688384))) (node (node (node (lf 1400971) (lf 100062001266742) (lf 1400971) (lf 1400971)) (lf 4094124061) (lf 1621361844068098150) (lf 12483354682)) (node (node (lf 10256632915856673923078) (lf 8053981268) (lf 10256632915856673923078) (lf 10256632915856673923078)) (lf 1695943) (lf 991351) (lf 125353654517844)) (node (node (lf 53330676293663) (lf 7305631310497920057364) (lf 53330676293663) (lf 53330676293663)) (lf 16040730831) (lf 3244321) (lf 837755298235498524)) (node (lf 3288719399) (lf 6510338127) (lf 3424613) (lf 917588))))) (node (node (node (node (node (lf 548869) (lf 14630649946) (lf 548869) (lf 548869)) (lf 11879702699) (lf 122610177917086) (lf 3285391)) (node (node (lf 81000833945388945089052676) (lf 7527136375461634375738) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (lf 106115691405495) (lf 15906463915) (lf 13690830859)) (node (node (lf 13745439023113) (lf 1035947769116541018) (lf 13745439023113) (lf 13745439023113)) (lf 1712327) (lf 7986798647) (lf 119856096346202)) (node (node (lf 53330676293657) (lf 7674755343157132083220) (lf 53330676293657) (lf 53330676293657)) (lf 16040714439) (lf 3260711) (lf 864776895999770652))) (node (node (node (lf 1597579) (lf 819749697698054188) (lf 1597579) (lf 1597579)) (lf 3959873587) (lf 15504007331) (lf 3506553)) (node (node (lf 1433739) (lf 981886980865081402) (lf 1433739) (lf 1433739)) (lf 175926222913568) (lf 1941733) (lf 1106040)) (node (node (lf 120409073901723) (lf 828750301493461000) (lf 120409073901723) (lf 120409073901723)) (lf 12175202411205714526218) (lf 25636552798) (lf 688152)) (node (node (lf 15235080355) (lf 828753601639006240) (lf 15235080355) (lf 15235080355)) (lf 14698569875) (lf 3375425) (lf 102266124582956))) (node (node (node (lf 1155205) (lf 918828888426643500) (lf 1155205) (lf 1155205)) (lf 1396180759362289686) (lf 57731273252903) (lf 3539327)) (node (node (lf 5436088337) (lf 981896874993287244) (lf 5436088337) (lf 5436088337)) (lf 5033746499) (lf 62129856716849) (lf 94565516541963)) (node (node (lf 121506840682645) (lf 6272559594774731063308) (lf 121506840682645) (lf 121506840682645)) (lf 100344827939109294114947140) (lf 3326217) (lf 1035930175722176536)) (node (node (lf 1035923583015338118) (lf 891813892698193962) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 12765570287955625000986) (lf 3342667) (lf 112162668904506))) (node (node (node (lf 1188959098322862084) (lf 94566053969964) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 1414163272303001626) (lf 135805189808295) (lf 774704907143184412)) (node (node (lf 1220629) (lf 119853210615892) (lf 1220629) (lf 1220629)) (lf 15369609413) (lf 2023651) (lf 981896878281670732)) (node (node (lf 12819112095) (lf 909828289194442764) (lf 12819112095) (lf 12819112095)) (lf 6376005711) (lf 3227927) (lf 10469965852)) (node (lf 90673421238059478307651596) (lf 6510321741) (lf 3490139) (lf 13690896460)))) (node (node (node (node (lf 286739) (lf 917600) (lf 286739) (lf 286739)) (lf 11745452199) (lf 1585320401457348640) (lf 3441009)) (node (node (lf 112711552835717) (lf 8412580091001303466042) (lf 112711552835717) (lf 112711552835717)) (lf 106115691372703) (lf 130857723248842) (lf 14630469643)) (node (node (lf 1261025489527668744) (lf 125352379547748) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 1630345) (lf 1693419988264583272) (lf 125353654517856)) (node (node (lf 106113677910173) (lf 8191075027137100775446) (lf 106113677910173) (lf 106113677910173)) (lf 62128917192781) (lf 3391789) (lf 918820091528314908))) (node (node (node (lf 7158066364012550996100) (lf 8043618180232095678508) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 1466515) (lf 107598678076773038304280644) (lf 3375485)) (node (node (lf 1695879) (lf 8043699256020504772672) (lf 1695879) (lf 1695879)) (lf 141300197744825) (lf 15906480301) (lf 837764092583575563)) (node (node (lf 8043618172539944263818) (lf 8191075019440519381000) (lf 8043618172539944263818) (lf 8043618172539944263818)) (lf 120410282221763) (lf 3195139) (lf 15435874328)) (node (node (lf 1876141) (lf 1044936279357980704) (lf 1876141) (lf 1876141)) (lf 12544308438262509764628) (lf 3506497) (lf 119858310889516))) (node (node (node (lf 1613957) (lf 981879282807242796) (lf 1613957) (lf 1613957)) (lf 101717107859607) (lf 128108608643271) (lf 1105944)) (node (node (lf 1812111379) (lf 112158239785036) (lf 1812111379) (lf 1812111379)) (lf 13624729795) (lf 13577312605488510992464) (lf 100064886947894)) (node (node (lf 990879889489084556) (lf 7231790286609372577804) (lf 990879889489084556) (lf 990879889489084556)) (lf 114912724082829) (lf 3326221) (lf 125351842578456)) (node (node (lf 10994466657705893576714) (lf 127556101013608) (lf 10994466657705893576714) (lf 10994466657705893576714)) (lf 122610245001371) (lf 3178833) (lf 125356808634426))) (node (node (node (lf 1138699) (lf 7527136373262611120182) (lf 1138699) (lf 1138699)) (lf 105015911211163) (lf 9076870068535266164902) (lf 1026906486276390940)) (node (node (lf 10182981046450943836164) (lf 119854821228628) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 1026932878448541828) (lf 1859763) (lf 1026932874555457612)) (node (node (lf 14966579355) (lf 828744804740546580) (lf 14966579355) (lf 14966579355)) (lf 7449731147) (lf 3162395) (lf 774704904257503260)) (node (lf 97318390292621) (lf 6241755165) (lf 3375457) (lf 126457528238156)))) (node (node (node (node (lf 1106053) (lf 15301804132) (lf 1106053) (lf 1106053)) (lf 16040452263) (lf 6778806339) (lf 3391859)) (node (node (lf 918828891447050372) (lf 8486421110491804434490) (lf 918828891447050372) (lf 918828891447050372)) (lf 864796144299327662) (lf 130857051963562) (lf 15301640203)) (node (node (lf 85232590831888008332066826) (lf 828743704423596040) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 1613961) (lf 892989) (lf 126453166309478)) (node (node (lf 1335331) (lf 891813891356016662) (lf 1335331) (lf 1335331)) (lf 14027448525) (lf 3359031) (lf 1026906483659014172))) (node (node (node (lf 4630585349) (lf 7527136367765052981292) (lf 4630585349) (lf 4630585349)) (lf 12550824099) (lf 13134604257418583777348) (lf 3473789)) (node (node (lf 927837191354269830) (lf 1026926274868314176) (lf 927837191354269830) (lf 927837191354269830)) (lf 106115288670369) (lf 7449927727) (lf 94563637493771)) (node (node (lf 15944730714125) (lf 891813890416492552) (lf 15944730714125) (lf 15944730714125)) (lf 14698504387) (lf 3482023) (lf 981879282806915096)) (node (node (lf 56628540203047) (lf 104465954029606) (lf 56628540203047) (lf 56628540203047)) (lf 1826967) (lf 3211591) (lf 11543642156))) (node (node (node (lf 319495) (lf 8412697176895033917484) (lf 319495) (lf 319495)) (lf 9076653869361651925158) (lf 135805324288199) (lf 102263641554968)) (node (node (lf 12013707411) (lf 981896876469731404) (lf 12013707411) (lf 12013707411)) (lf 1613893) (lf 958515) (lf 100064618807350)) (node (node (lf 2214846491) (lf 8191020978444014092300) (lf 2214846491) (lf 2214846491)) (lf 8117504253868195217548) (lf 3260687) (lf 105563585773596)) (node (node (lf 12550774955) (lf 1071984267011932264) (lf 12550774955) (lf 12550774955)) (lf 990912328639266970) (lf 3375445) (lf 112163071557696))) (node (node (node (lf 614411) (lf 8486421108292781178934) (lf 614411) (lf 614411)) (lf 102816283967642) (lf 66527500755045) (lf 11543863340)) (node (node (lf 1237015) (lf 8053850196) (lf 1237015) (lf 1237015)) (lf 1468229558850871302) (lf 958565) (lf 119856096297044)) (node (node (lf 35736342749213) (lf 828750302298767380) (lf 35736342749213) (lf 35736342749213)) (lf 14027448523) (lf 3326235) (lf 7084369465202851627036)) (node (lf 1062946280693907596) (lf 1826911) (lf 3514795) (lf 786516)))) (node (node (node (node (lf 1138823) (lf 7527091331768779194412) (lf 1138823) (lf 1138823)) (lf 11216124835161333678096) (lf 15369789635) (lf 3408249)) (node (node (lf 647199) (lf 1035930175722389562) (lf 647199) (lf 647199)) (lf 860289795624386718) (lf 7584194605) (lf 917511)) (node (node (lf 102814874558611) (lf 828744803935240200) (lf 102814874558611) (lf 102814874558611)) (lf 1908873) (lf 1941725) (lf 11543085080)) (node (node (lf 1466531) (lf 855771900465643546) (lf 1466531) (lf 1466531)) (lf 1794259) (lf 3522875) (lf 1026906483659112476))) (node (node (node (lf 9463472261) (lf 8412580083304722071596) (lf 9463472261) (lf 9463472261)) (lf 12349489300) (lf 1062977070778040516) (lf 3383707)) (node (node (lf 2214731785) (lf 981890279399964736) (lf 2214731785) (lf 2214731785)) (lf 869299194036617376) (lf 131407076245678) (lf 94564442800139)) (node (node (lf 88521223397525) (lf 5534689831825006821388) (lf 88521223397525) (lf 88521223397525)) (lf 44535388921869) (lf 3178761) (lf 94565516541976)) (node (node (lf 10847144912193109417990) (lf 936849888703545382) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 1108007568218308758) (lf 3342663) (lf 12214599734))) (node (node (node (lf 1368199) (lf 94566053838892) (lf 1368199) (lf 1368199)) (lf 12953526455) (lf 127008828350631) (lf 10470088732)) (node (node (lf 14161207443) (lf 112158239883340) (lf 14161207443) (lf 14161207443)) (lf 55531042021381) (lf 811091) (lf 102262098051083)) (node (node (lf 6375596059) (lf 855771899526119436) (lf 6375596059) (lf 6375596059)) (lf 8707854109071898083468) (lf 3227925) (lf 10469769244)) (node (lf 6862972516324592599178) (lf 6241869909) (lf 3490133) (lf 125357211287616))) (node (node (node (lf 1663115) (lf 1026920777310175286) (lf 1663115) (lf 1663115)) (lf 4362575917) (lf 15638257893) (lf 12482723851)) (node (node (lf 10256632915856606773254) (lf 1026940568519573594) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 15503843527) (lf 8121147495) (lf 126452897726548)) (node (node (lf 35736342732825) (lf 7674566191972782178324) (lf 35736342732825) (lf 35736342732825)) (lf 13893198023) (lf 3277089) (lf 8043618171436002656284)) (node (lf 7449485359) (lf 6510338079) (lf 3506533) (lf 983124))))))
set_option maxRecDepth 524288 in
private def p18723 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x976286825684ab0954275825c8c57015c51a41bf80ae06fa311c07714f514b602c852c8c37030c1c8458186ce160230cc0771505184e1b68a548c1701c4536460982b229da17ac36505e9022603880888b1308042c4406780a6019a034c05300d101960298064886713dc219443589ee10d208ac073022906e602b81b8839f01d40e7411780e6045a08cc073023102160388084864f01dc19342f380b20bca17cc05905f10bde02c82f6837b015c0de41c180ae07020ddc057037503fe02a80fe81f7015407d40fd80aa03f207cc05501f10c9603b8324810f01c40434347871e0d1a1d7c4f9075d0eb627c83ac865301dc19443ab89f20eaa302c27f13b110de27b8436885f13dc217443189ee10c2020c05d008117f631185fc8c0318cc30c45c98c6617222c7c6330b1d15e631985788abf186c2af45f78c5629ca2e0c62b0c0916ce31585c08b6316cc2d8459f8b66167a2fac5f70be9179e2fb85e68bbf17dc2ef45cd8bee17322f6c6130c01172e30985ca8b4b169430545eb8b4a17b22eac5a50ba914ce2f585328c0f17ac30446038bd6180a142c607050917a630385e88aff181c2bf452f8c5a14ba28dc63b0a3518be31c851a8c3318c428d45a38c5e146a2d0c6350a35139630c84e4850b168414245338b460a1200ac533002914be2978014948f034402a8a469533055c54c433980fe0ce204bc079012d071602f81c48397017c0e541c980be07220e3c05f038d077e03e81de93e701f44f9410380ba040a04ac0790129024e03c8092825b01ec096412b80f604aa54dc219148528fe02e8a3e953301cc067813302292a5e214802e80db00fc02e806c952b05a40c94a93880e2a461cf83d6951f12ac0fb45c78b4a171a2b7c62b0add2a3603d816f151115460cd81b28147028c26385510c56164c10f45578aae028a021c04314092a2e01f8a0495130dec05b4a87841a08922b0c0ed0c0e15821c9c4c707252a162da853e94cf15c42db418d94ce0632541c2c7065106fe0df80a2950316dc2e1c62d0b8529fe03e8207016d293e02980a30aa218ac29f8067000a28d22dcc0a3149e03ea2aac0a30aa21554315861b0a7e16e4032800705e529f605185510aaa18ac30d853f0b720bcc0038066811300cc0444a7b81820dac29842f580a60bd253cc0a30aaa150c033455b8ab6028a53bc053021203ea53ac5430ba114c6029853094e715440514a35946a06ea30bc6330c2e1392035c05300d529c6029803700c916062058394837f16040df45738ace15ca2dfc5a50b7d154e2a980a294df298c1544a6d80a602e4042806514d7150c2a6420980be08222f2c4f50bc929a613c82a28b3b18cc2ce4a678ace15f2532c05b0081153e2ea85a50a9d298e31085aa8a231444530c51b0c3e18cc318459986020efa289c4f50a2514e629c85de841308242cc463f9422103a2f2c4fd0a21169e31985e48b37295c2cd863f0b4d188631186208ab3156405145138a260e741ef861f075a176631985d894bf11dc4f84a57844e099a521c37d016d28c60528a30946f01740b88a368b1b073c0518a430b19161630d85848a87186c2a14a4d80aa028c52780fe946718fc2cd454b8c5a152a4faca3304391856272851b13ea1852524c4f5145a18f628d89f50c7917e64f285f88b1301d402b819914ae073c2c1c5830c5a16322c0ca4d0b0914d602b8a568a5b16042c4852d0a6a14fc2de8a4894bb15540514531814615442aa852d0a6214fc2dc8a499492019a52dc61b0b7129662c485eb0b79295e0cc81ba94ab0b1c17c4041808201b2529c07f14a30ddc05b4a4b9496028a2b3c61b0acd293e2b38a4d8c361552525c5570ad203e22cac5350b29292600382f48ac718ac2b14a3b94761602523c15d01f1291631585808ae318b42b845b58c5616d2521c62d0aa52906158829a825f01ec0974a3f81a6040a51ec563147718ac29f455d8c5a157251cc5350b1128de1268102946b162405185350ab128ce05185930c561542518c0450125184602f82150b33066c0e2453b80be08540cd81c68a6f14dc308429989fa14944f3850e852f0a640588296834f14ec2cc41a5834a069c27945398a72189a517c3e90302103a2d3c5a7054914f630e853d0c7a28b627e8526945708a411f4a298bea14e42d782a4944f28240174a258a7a18f45104a23833a011c0d94a218a0a149a2cbc63f0b2d287e2068a1d8bb218cc2f84a1b89ea144a50cc3f10a41176e31185da8adb14e42b64a17809606ca2f1c63f0bc5285625483f106660d52306c523099e18f431f860c94271034508c6210c4617ca4ffc5050489067e0cf819d04ed0b3e16789fe941f16ec2b4c6070ad1283605480af005d282e28d85fd0c4618d2504c19f034213ca503c389016d281602d806c9407034c07a4a018b6a18ac2e749ff80fe0dfc19c434d80fe0b241a68377067127f628d82a30c6218cc2d449fb836206ac01749f987ea14824fbc51b0bc627d631f862e93e7068c0ef49f189ea144421886378c3e17ee31985fa8b23146c2c886130c6d27be27884e902d605b412c49ed87ba0f1a4f5c4f509fa11b42388473096214444f4c52513cf18744f2c63f0c79278e27684e908da11a410b81c493c313d44efc5010a25277611389db84f209921a3c49d07ce0d1a4ecc21b093e0792287c4f50a1d) (ReplayFast.packedGroup 6 0x1fc03e865515661bb232ac6f900fe01f4554870f00f2009c00c833b01060bbc16d896489cb1be436982270a0213d432a851f07b60fd41f986ed0e0e0e7403f807d15521254387841305b61394333c5df0755195637c86d30a0201e403d815101ce2a442898706803f185c32a844d0cd219ac00f83db07ca0f7454886f6803f007c0ba827b09ea01fc03c86670bea10441c589e10c3e180424c84a50dde19be1fa835a803f09ec05480a7014a007c03c807b02962b9c07386e1094a2bfc530466b889a19a433583e504f613d403f807d1552277c337466984f613d436a86690d9e0f9431785df0bea0f9403c807b0d9a05d40a7814b07e61bf2366c3e500fe01e4208840f07ee2ddc1fa83f30d9a1b441ce8b6b07552dde1f2807f00f201ec0a883d50dfb039c5b886d08cab195436786170caa13d41f4827b0dfa277e25189de92bb12fc24b46fd80fe01f455486fc8cab0fa430b827b09ea01fc03e86550a02286c30f861d0c02279424c86c58d82124a32ac6d515fe03ac32a46c18962149235cc6010d6b187c2f246ad80fe01f4554466784f613d4313862f13c21b5230bc44d0d5a1ae4360866707da09f4113850109ea01fc03e8a1b0c3e180424c86c50d6a25745bd861692bb01fc03d839b073a2b9435e46c18a021b044ae839d16ee0fcc35e495d87ca01fc03c807b1436187c31385d90bea25741d683ab02ea039c208815107ea1ad45b5c345067a259a226cb6b089a19da5bbc07f00f60e6c1ce83d70d791b1603f807d0d89257603c807b029e052c1f980e716e21af2362c4a115521b12226cb79056e0aac5bb8663089a25725bdc41309292de603c807d151d2dde11e807900fa01ec0a58151056e147c0fb4b758c0e1562577caef0b412ace2548ab296d707845b54aff87ca2bfa5b9c5a10c422c125b5c07f003201f40128b6a95ff13d431785a10bbe2bfa530c4f50d9e277e53089de8dc309ec27a86cd0dda277c31086ef0b420f9437046ef80fe01f425186ee96e30e741d6444d8046006407a4247889a13ca0d3c247034e143a5b7c0a9014e01fc03e8ab39566124a31ec63d0a491bbe55486ee96d72aa40d9495f88f61a924aec07900f6257c4ae499f8a022dba4afcb6b12f204dc4af495d92ba267a5b7c2471436069e0d3862896db177c31389e08dab01fc03e84a30da92c861fd83c6952301fc03d8a9094d700cc0328a6b01111b5655486d48a7314e41d645db8bb616824b9cb210755144627a851092bb25cc09c895c96d704cc09a894c96d3083c0d181c696cf012404b4b658336071a540c36b058e0be4540832886df0dbc5b1c2c708920be25b0c07706da17da5afc16d04de04aa5aec5030a492d6e0b380b696b305a405b41ed840e07b45abc19d03bd2d5624d8b2c8c6f11ec21b86370a1d2d4e13f82a496130e7c5844b5184fe086c4fe4b4f89a22b6629b862489bb2b641794249892e12a419c4243848613741244b4d80660cfc043432587860c9208ac15d01a204525a5c5f50c5d2d2603e8211016d2d1e2548490968b03340688940968309041568b408a5f14bc2a045b980aa16e25a1c04f005d2d061158296967f109428584f2967b0dcc22182f89677131c10f4b39850e08c41384b3793c22cd64f3852696670fd40488152966327942914b2f8efa0a044444b2d882a10c2595c40f165317d43224b27873e0f4a592c0d502552c8e108829c84d309e41344b218bbe18ba58fc3fb07ba103a58ec5d90bf610bc26f83aa96370fac16d834a962f0fc427e841d06660f4458b848e963314341df4b1789620fdc2914b1584562c4e0eb827696230fdc1e94b0f883a123a586c3f106660f42585c3f31613048c1e94b0787f60f222edc5db07592c1627e8a1a9607084414d4b018be217cc2ec8aff8c420eb426d8a1a86930e3c24e83488843108420f802e95db0f7c5764afd94c60a9257dc62113c1079e10d81e695f3075c2484af783ae09c257ac1d715e708ac1384af180ee01c41c7834895df188450d4aed873a0f2a575c0570b7a296c51c8a5d001606ea574c079016d2b9e1fa80b700f2053a572c3f107ad2b8e024809495c30be45428066951305a45444adf80aa184c50780fe95bb00dc060806695b7108c2474ad9950a019201fc03f0129100e201839f07a12b5e257835c95ab130c22184b895a705ac0814ad181aa058c09f812a959f06cc116823e9553129c554412f825604bc07183d0844712ac1114a9788562a5a566c165032928ee51d81ba95970ae4290422184160ac41104ac9873a0f1252cca5903792b1e02e8171016d2b16019834500ca2b0e5358086958312a424a4abf895227e255ec41d087d2aee1588ab6957308c413b4ab78416089255ac28b016d2aae0b98aaa956712fc558c42309292abe16182f2955b16942c54a9b82e2017454d4a9d87122a72555c219140d2aa620e849494b3296417b4aa7819e03b2552c01b14092a8e1a28086954328cc2d14a9f941206ca54ec219097d15ce07d8573022d2a0e115827694f7098c14a463b8c76040a53bc44714e70b0c17c4a6d82e228fa52ac49b0c0128d604b83f50299276625485208c77037411f4639895a27e231ac54d0abe03b21a9c54300d50b3628d85b105490b2e16682cb09e507d602381f506a6025a319c065147a291a318c219053918b62c3856901fd)) (q (ReplayFast.packedGroup 6 0x1642aa40d781ae03642794ad787ea2b5a55ac3a707a50a261448ab4987f048c1eb4c3d87be0fac4394ba58a1213cc212c425174930ee5fd802e9873048c1394c3787ca1fd261ac12316121014591454f8a9e0e422a4c5b30a9130ce130823e986313e41ef89fc973303cc0468b9896572cac2934a1384fe284a617c3e517e930b61f283dd11d923a61f283dd11d130ae13f89fc98530e5c05b45df85b62e4c2ef8436834b085c0d249e993d2286a613c3a113f50bee10d87d885ab0e8417d82d4984b086c3ed4c23874213ca610c3fb166b13f459a496f830e25ba60fca1f17253076307843e983728844384b2384ee2c8c13944d18436134260cc3eb11b92b660cd846c8d9b300456c86cc982f0e2c1fb840c982b106c5f54c0f8a12303a609c21703892fae1808bea98230fdc5304c0f860211b2509c1870551232646888c891cf284c50d4097812e0542464c8c907ce0f7446348c991920f844734c0d89b625ca590c39d1641240e1f283df1205302e1f283ae981308dc13848ef87ba23ba577c4f515dd301e139827500fa08da602c07b00fa09d211bc237047200ba4efc9df0a49300e5a785e4980312cc23c84ce97bf12b45ef4bff82220f2a272c18109c92ff608183be82770fa409d4bfb8a16109c2794bf989de09c231fc63f14352dce27a8b7297ef14242794a2584620a44138440993c22f1c30e84091449190e1fd864314592fd642783dd10a1199e25186008bff199c2ff4bed85b62c72468c3df07d60f944684a5f882a13fc52f4bb98a16096a5cac2d7172925ce27c89728f2b13fc5f6479187e62ee2317c231050e09ca2e6c59103d10d2e041862f0b9a0d2a3c7c79117ea1e3c1f3879497eb0fa41f788c88f230fac1f283ed0f212fce0c282cc97e32c7435a4bef874e04a41e943a987520eaa5f6c4770a1d2fae284846897d308c414982709417282c2184be781660a725f2c3a1005d29be5378a1a97c7141429245df8bbe17fa5f0c9f715d92f1623c8bd5178a190a366c4790d992f7e173861497bb12cc23c829897b709645ecc16b01b604b25ebc47b09a12f5628184b30a452f4e1ce866897a300bc11c8bcf874613ca5e6c3a302022c625e5c3fb16612f260758512942328442f2435f85d20d7a5e3cafd13c12f1631085e4969706145a54bc389fa27c25e0c61f0a1d04ee0c2813a977f03244fa4b378a0a2cda58bc4a9162d1c3e061870e9677032459d4adf82c22b7a56ac37315a91bf60af86fc8cd70fc43354aa3817a2a8a583c3dd160d2bc624e8af0958b02f45624581818e1602309c0590c252eee1f98bba935b05bc4d6497787ea25da48fc10b123d2d5623a8b5496130fcc5844ad381b62b4a044c0b901112c3e2538b0e93e7083c4f94bbd88921c325ddc12307a92ee609183d309e209da5dbc213016d2ed61c7840c9767066c0e242578462095a2aac5550002003426e4bb1893610ba124c24909212ebe060870c975b13c412d4bab855a0982597c22b04e51c36497870c8ddf06643774787965e09e413e87868c1700cc3054ba9833a06ca5d3c16f16492e96213802e95c313f45704ba384ee0a7a4d6c381135928de06d8a36974312a42148331091d024e0248092973f296c1794b9d894210ba5cdc4a113e11c1e224870697330fd40a94b97828202525cac39b07552e4e1ef839d07552e46223869a966b2cd450d4b8f8936133a5c6c52313ce286a5a5cb4b08212e2e0ac80c50b712e26155829c970f0aa420885f50b5d2e160b080fa970709041304b818a9602125bfc1f101252df6030805f0a1211b22e1c5b70b860c9a2f5c55b0bd610025bdc06100ba13b427383be96ef12cc5ae4b7589e213ac1df4b71818207f42fb85b90a7e000c0324b6b833218aa29ac2010a692cc629e85e495cf0f7c5b84ae18a1e2cc430e446f8b76296c2b48a5d001203ea235c46f09ce11aa559c0ab03292ac6083897c94c313f42914a3b8666123a4d6c3cf080d25de257809106bd25be1f2840e925f004c0028ae08c5b017402d862c922f14fc2da82f28c5b18b44978917123f017402d8105123d24be02e862d00b6249a316c62d0212042c4b7462d92ee041c4c541c18c5a0702491c1091359246602e805b124624bc082891893bf0a8c2d8864693a30fcc091814c92cb0fcc290471980c2017402d8997126e1c5e08489aa8e2b017c02e822904b51c4620d846c8e1f15142dd82f3000e0192386c52d03751c1e10281ba88b311645b2470585920ce20d2c1a503891bf61e181188deb01540b085588ddf08040e046e1809a0bba36ac1431649100e1f8832b080515ce0ae80d1026604142b946d396ea12e2368c1870d9f2bf42f246cd89fe143a365c50d09e519ee0b38b48886b137c1d643a989be0ea421a466d829e053402280968cd70ccc1ae461588361852334c3dd07f60f1232ac4af012207da307c2e305d600ba2fec07f00fa2ac2283c5fd0c1d006600c8680889b28ec033401f89ea0fa45774019803e1b2c13d87110cf6089c38284f907ca00642268719093e141a30ac47f087d141e03f807d0952125420984230c2a141c38b444d80fe01ec1cd839d15ca1c3200cc0a90732113400f87110e321bd4382807f004e006403e838f15521c5417782db13a1185e03f807b07e60f52272cb4b081d007e30b801f089a139433680a9014e) (ReplayFast.packedGroup 6 0x24420f6c15502e205b40f6893e8007000c5de8cee8007010c00140fd96762532001c93f19ea2444084800312b6066c07e41ed968a03ea001c911021202fc0aa8cf719e2085c000800308de07fc101894d129207b44a3421799f602fc6788633128205b44a640fd8162071c10b8951038a0904220815519fa255c1b88bbd127e0bdc50780fc99fb05cc4a64cfb99ea042467cc93f02e2253267bc37306ea002c4a84cf5928633ce0b3894c99e30904677c0b11765082612081c483db082414981ec864f030c53c41c186c60b14193400b8766255a004c00900160702676c215155a2512675c20b129933a6183895499cf0c7c4ac4b4380b602da53fc1fd0402252453f894685970b2c5a14ce58556252a112c225056e252a671c0c300cd0e5606484cd072932a610a894c977b093c4a54b6b86e60bda59dc24b12952b5603a8b6a955b11f44ac8a37063e2442527c0130e0d28de0648205177906ee262844503fa28dc00581ba946f07f402b86d2889b11142268a4e8c0728dc4a5444d8002002c22641bb89722ab40dd45c199c2252a23ec5c11676110c0ff836508fa0be42de860715a911f626381ff0192170410e827f08860d9402c800d05ee16f452d86030c0e174452e847d195232341ca83ff07ce29222e0c1ff0b26170456a4ba384322e8a670cce11757250c5d5894c99c3055c569894088a31124161837305f1091e228824699bf28ac66ec04b01e9241e29284fd120d04761f9811c99b70fd41aa498799b6261c1a0895499b70d1419e895294d702e45354a4f840a293a66cc56901f52e1e14083e9170d2d2e1408b4a99af16e41ac8cd580220bca669c27702da09c25d1c4ef09122e8a668c3e507d21d6a667c407152202da666c0e10255332e25281e892bf0e3c20846ab8d5a1a644af86aa96a312bc4fc446989d613bc23449a9893e2d424cac9a90212265255cc07d00f62ae25a5c3e91695257605480a700fe01f44ae4a83826a062a533c07d00f62a0a309c61314ce1bf221fc4ad087d245601583a515ca24541e8479787d20f943cb4c07805e04a46034cbb98ba012c65d4cc985060fa43004bd789362f5a663c219092133160668b849987068c6504637893618da542ca85191101a654280689983030c53840a38192028a65fc4ab197b108c2484cbb83ae07740d94ba795ca2e9c1e84b1d963a2f0265cc27f05453116622802e97770ccc5dd4c6782de319a530c3fb14c1099611382648c1b11d425985030c192ef61b98bbc996f02e40334cb589f20fb43004cb39962205c40e8475103532c6658881508f2204a658c47708f62062042c0330109034606880fa995f0e041e78704825f05b4137812e92db0f04096491d8066019248ac16f025506364b6891d1229028e0ff80a281f30564107818d01f1083e082894a8347068c10781c4995b1544655c22904be012c11f462b801a004c3154ca9893e12e2653c37506d210324c7c4a7131d32961998ae499470fb45774ca18a120c042384c9f87da327607583ae941713dc28884d91415326e56983be99330e0419c4c9785020a9264ac33707a117e65bb85f916a9324e12f8a2a992309f430046b989ea09f41f786b8991f17c4320840d0986148a4e9c449088a274a5d7c1fd175d0eae50e83aa94a3058c03d8a50991b03241c94a4182ce2902645c143025929e60298a7898df00d40678133017e045c637806499130dac643c2c705e5321615a85209333058407f496d821604244b6498f883a12424c0c54500c925c62118af89233017448c898f130204244b8498f820e042c4c7493989e209ca491c999124624e2641c323091d2ed61f38bb4971b12c45c6463f87ca18fa29ec3fb0a7932060838105126131fe02f805d09de139c12d49379266112449b4c7d818202fc153452f8a5e019a29cc5390a1d317e113824497f32be40eb8bf895f312ac57c421788ca085a09dc28102751c3e1b2870e967707fc59d4609820a182261fc3f318bd2b5e0488ad695e30fcc61f466b895219aa55ac3e715e1292e1f98ab488df0154525435980aa11ba1abc3590a3e0d5a304c15918b1161e2c3854500ca00140dd44dd82121c3c2b486090022000c26e466789ee199a63dc40d1652149a63cc18507d2103a63bc3fb144131d6024804d029527ce24889f308e1311e03c807f06b931166228c4698e713a427580e4923b042c082891c98e313bc273825898df15c42a0446388c613ca636c50b08d931ae017811f180d308e2868c2298d3298c1534c4d8362313259fc229167d2f3e2848bce91bf01ec03e8276919f237c47b83e7119d237e1f283eb11bd316e03f8c5a98cf05cc1394c65823e03c40a8483d90720f9441e4c6387ca1042630c3f7164d317e078812102a12ad60908ab48d970e7c3654207840e08342484aa380762a8a62ec22b047d316e164802e98b3033407d4c2798a2311c6134c5789ea1ae262ac2790549314e13c8a5698a308a43654c4f84f6295a08ec11d07a531364fd822d01e208fa625c03500c9312612d80df09e5311e2868bce845f03c4017422d845a08bc0174c45846631121ddc3bb076213ca622c235005d085e10b81c693d313f44f44b8d89fa2e325b8c05716e1310e26d83aa988304841eb4b5d8a1a0e8c11a84f292170fdc57049078a522d7448383fb121519be048866e8aab))) (q (q (ReplayFast.packedGroup 6 0x260148009128a253410a8209001225144a6821501b624fc0b0800112a2002c4a080e301c202840658029133215ac2df8055149a01d403b800d128e254c17c84410396123412884f280ab00a407e8441038d002600481011299002602a894900022544072895b089233ac06d893f02c2028406580fd00122932080c055129233ac00182411712252a072c0551292036c49f81610016250405080cb0006083422e81ed149a03941208943129a0ac414a811f0321039602a8949041a117406d893f02c2028406585b9149a083c12089871299015606d893f02c200044a88055014211bc07289110202256c0f6855b0b7e0552080c46f01b624fc0b0800112a2028407fc4490055039623780db127e05840008951014200ac224895b03da036c49f80a102c2252c06585b9149a04241208baa80572bac31582f88017002c07f895b0042008c001820d08ba02dc07f895b01b624fc0ae80730002254402a80a106c20e0c2ad89530b7e321a005c0db0006044463980ff12b606ec0058241129a008c010802b003600a45d18100801706ec01080230006002c4a4846f01c906fe54e89568377037c07fc0fb128a036c49f815d00022544050844906e606ec07f894c837700044a880fb128a112406580210046000c0dd81bf042e11bc05b895512920dec1bb894d1296255c4a982ab14f6184a0dfc00112a20dcc07d89450892036c49f815d00e6015405085590ab628e42df8328837700044a8837301f6251422480db127e057403980a1048206fc07ec00112a2036c49f80cb0042008c0018217016e25541bd837712ae2b7c4a940fb8052253410a8b3b0389039606d893f00e6057406580a11499002e1b080b68003036c49f824f01fa03944a2894b129a002c00084410482028400180ff01f62e244a440fb81b624fc4a5894d061e244400084410142032c23780fb055a250c0848cd90b0d03ee00081bb08b61184050800b088203f44a680ff048200ac00d8021004600a400180fa83770284237800b000211044a680ff12b606ec4ac800108ae113c07e82410056006c01080230052000c080cbd1053d03fe10582111292251c2378ad481cb03f4120802919520712005c0e5000203f412080db127e00ac00d8021004600a4001800b021233dc4a5894312b6118422d894d04320ab407dcbd10529002e04e809f0002110406d893f0142032c07d85690b0e25142328100800333a4005821701b624fc0b083670002039618789108003036c49f80a10196039407d85b90ad200044c040e5874603f412080db127e02840018109060a252c4a1894f006e07244a280ff129a256c53c82ad1682086403a829501ca09bc4a341c98052072207fc30f12221134186895881fb036c49f80a1019603f41b0838506fe0de44ab895312aa058403b8217149903f607f85690a8a0c3c48880fd12920c1456e894e80cf019c00281b881ff036c49f80ff049f058400540ff81b624fc06580fe81fb33ac07e424d870a0dfc4ab83c312a5040667b895a81fb00840118003016d036e12680db01bf256c06ec2191299036e12680db19d6252206dc0df01ba00a41ec894501b6254414d81010391036e1ec894508de2a94488894b01b6250406e80df014200a412780fd03910f6623783b712ae0dd41ec805701b6250403980a114ba296c2ac8a3907722544224832986521c1a1ecc0db04a725040af82528653004c17c424d80460084001824d016d094e1db8956849b09344a6825301b6037c001821708ba25541bd837707b20ca448880c1017e25244a182b103290ca64a0821712aa0ddc4a9837b12ae0f0c1bc895b06520c742354329928a085c4aa837912a21124402424d929a0ca44a5824d19c10ca61b08253128a015c06d894100e602842ac8a5d0ab628e452d85c708be256c194837f12a21124527836105f10ca606d894100e602841b08253128a015c2ad85c708be254c4ad836100e6028402b855b0b8e297452d83290786255c1c28b6312a10ca61b08329058e0b144a88305129d117e1b0838707120e0c4a8895712a60f0c30c445d8042008c0018217016e0df44aa4253977a094a14dc45f08ce13ca07ec0f912b60dcc22080730b8214c2050c0a101fa02840fc82538052071207cc45d08c50286001802303f2028401080b6814300844a28a3d12aa08044a381fd12922534102895b013607e406580030712255c050829f14820a6c120823512860a8415584890816312412980f9127d0286102895b0706254c1c38951058e0e244ab8201128e253405080cb04c609bc4a083c30dfa15dc2e38328947b08144ad800306fa29fa301c16102be24fc4a086031299261e10c8003171118ce4a68ce5156d0d661ac82f280d70ecc4a8400380d62444001830f12a1085e061821683db01d403b8633128d000e0018cf882ab0c7c18b895914ee253a001c1ed12aa33cc4a180c706ca000c4a2805702aa25340b6894100e628f44c38a5d14b60bda4c3ca3d03da25546798943129a05cc4ab840b06ca031c26e891100062514102820112b6251c18b82f7129e296c2e883910916261a51ec1ed12aa33cc4a18365018e13744888003128a111c67341ed80d60c6c488406b80d602fc67a406b929a2d140f68a3d00d52d160b381711286042449f444d840a1132319c48b12a511be06082178086) (ReplayFast.packedGroup 6 0x16da2e3c41d0b0e0d822e0c0dd07062be20e7c1990402073a2dec4ab08560754248426d82da09b466645b9942a305c58645a193c2279c5f1435b93ae274c4e141fb80ea07ec52e4069955e00dc034409386b6024c1aa45958946164e25087aa8b230ccc00145858a060fec29342678b3a169c13384e313d915ce2c2861e87f3089c4f08bc7133e187c314810502b60334304859d0b62159c4ee8a57054615f403a81fb026615cc0628b8b07f2062a2c6c3830671161e25e8ada8b0b1764573457787d22fca0f6c4b303d915860c28c54846b13bc11a8c1c8ab31fb424d87f08aaf044458840bb82ae02ea268c49f09a110be250842e8aa7061c22d42f982ae0be229cc32f122914d624d860c86d30da46464531867a070228dc365155d141e2578a1889bb07c4511402b80fe00aa263c0b9123911f60198cb688eb129c55e446f89ea146a235c4a10bbd0d261f3834888cf0f7c590446584662fea1c3c48f092a0e1c5db44638096289a05dc0bb150503460ae80d0810b078c042446189d22eb222fc3e705b62c7222eca11145d116e62a8a6316090f1620683c507160c8c66d445989fe286a22bc185170d11561f3895e88a30fec63d444f81ee0efa226c5610aad07b624e81ec88832d3c287442f87d62fb2202c0eb0a710f6626082a2874703ac0864385932a24d21bdc9b1133a042449e425d84ba040a08ec4050239020e141808307de16440f54373894a33221b7c333174e0e9c07a804d008a19aa1b0c495091e084c25f4119896604621a6c0750b190d2e20d8bf68653269c4c9810912650c961148c26861b104c26c86c109210c2606d84ed19490bfe1b284dc85f3042c63742f5883a036c33582f1808e2dfa156c2ad0ed609e43b442ad84fe09ec3bd429b81e603c4212409d8b6e1504179809d00c9094e1b6832484a3338c1b28916849f053c022814c849b012c023815081b303645f2422584522cfc61d421f81aa04b204ac045012908761d383a513f5085e2548a3a842b00b40ef82131741084621580da841f11ec14c420d8052006c0d9420984fa2bba0f6c38f099d07260bf86ce838f136c1f685da838b0fbc24e85a0837f0c0438841bb850209e43bf41b9843632e20b1c07f07022d620aac8d7094224120a5c1630325046624d8475082a133c283842e8203080456a40ff850612941a540fd8506129404183ef0b9903ee258898e81cb129c0ee860f1579038e627811116222cd2070ca350295037e00d80f1012d037625581d70929036e1998ac08143240c47788f680d712bc337406784322d6a02ac0d51915003e28e8152801712fc1c18494800f0cb4001c4a915b50006001800100ce2542001c0a1128e002c000895100c20154003894503fa010c488846f00a6000c0078a5d00ee254c1bf806a801f02844a3800112a20184001800f00d72d244a6400f8b0a010c488805300aa11bc0058007128a07f4000895106fe254c03b85530ae20e144ab8b610b2601ac4aa838712b6131c10f82a1016a02844a38003129a0a74581824104c609bc0dc8941001e093408c40a180160154003894503fa010c488846f00a601d452e8043122201ac4aa85430142253c000830512a1028601b8ce280d70004183895080cf0ee41d9893f02c2255a005c00112a201840018cf712b6002c4ab836706da25544a980dd14a5002e03580018002027c033400180022554021891100aa11bc003894503fa1c34223800a80cf0154003894503fa11bc033895b06e603fa033c00112aa0154003894503fa010c488800b088e188c4a9848b128e14d4522853f15ba0c444a7400185e20154003894503fa010c488846f000628dc000836512b61c342208067128e01f410980b700ba24fc050864b00610286050894c80cf001c4a28043122201540fe836508de1c342208a3712b60bc4000894d0432019c050893f158e01ec12940a182c206fa033c007128a01d41b28043122201540fe846f0063014c53e40079952017c001800712aa294c4a9806700622542033c00712aa017c0018379016e1aac18489588063001c4aa805f000600c44ab837b016e1aac0054031800e255402f800b00aa010c48880030d5602dc1be895b088607fc3018622800f017c001800712b21aac05b8b6512b200c417f89508063015423e84bb12b5001e02a845912a22d94220845512b607fc263806708de010c4888ce30062001c01b82f5129e16f421e819b0b2a06cc0f0821c80cf14fc2da8b6a80ab18cc4a4402b870608345a1402386ca29ca000c951128a07f402c821706c22ab44ad83830712254c4ab8077058e00045cf8a5c800300040018161127e010c4888c890b7a16fc51c854700ce0904081400b86322562004c15b16c10006000895100162504004837106d6255c4d689528013008401180030012255c06f802b140e256a015c00912ae037c02a800b128200044a880db127e006c0108a8d12aa00ac4a184dd140a2442015c0df005608944a4402b8002254407d8945089200244ab80df00aa036c49f80a10042008c01581591286010c5448911146e255206fc0fb128a00044a880df01ba256c224894d041608444a4894719da14d44aa858b0b7e0dbc2288953069a253a06fc0df001625040048957079e254c1e080fb128a00044a884491501015601080230006085c05b837b12a9)) (q (ReplayFast.packedGroup 6 0x14144422d800a08b2160c005185108de0028236857f001430742b9800a19ea15bc00516910ace0028ae885570014555429f800a2a32117c00513f502de00280b6805f00140174223800a278a102c05b15f105460028091166625dc56b8a5102a1074e1b38390831b11ec28c82db02f6136426d85ff176105f64b984db15dd05861f582db02c2136426d85ff173905ee2178bc0828f024456b815106462ffa097c42313e503ee0e6849081df10bc35a40af815609bc65240ad87122a4a055c4a90666036c2498423153901865868bbb09da0fc419980db025e0f5202fc0050c063254017405d89e6016e0028a96804306b40104051839a03ea01bca290821008600287911616074c3014017800a03cc117400580c2193c35382050cf2140402f80e700a2001402e805b0042005c07a86890a261a341f9803704460acc1c240378d4e081433c850100be039c34989e10d12144c3468021002e03d41f9861f0bb20f941d6839b0b3a01440028037159619f407184ab0ce5018634986a7040a19e4280805f01ce02ac0ba8193028e04fc34485130c7e3184346405f8d4e193c02880050d261a2402f82b9056e0aac0308509076a24641fd868d015a197c0c080eb12f102b635383f302fa148421d848080c3081433c89e10a02018402e80ad015e0fdc1df839f031902be02e805b0c7e042c0828920815b278430f85d907ca018402e83ad07360efc1fb8b3680bf1a4c35380510c9e1a24002805f00ba18b40ba82b104aa19e428082c080a31a4c35380510716001418c80ad04be19e4280868907ca239c1fb817c815b014434986a70c9e0e2c34483e5040a19e428089e10c3e189c47385d90bea0fdc208891f075a144c1cd80ac81470fdc59840518d4e02bc18a800501de193c12f867913c2189c2fa861d13ca187c2ec85010c960b5c34982a100ba016c028868907ca0ebc073817d07ee18fc206852302f6028a0becb7b16fa0fe2077c0af05ae1a4c35382050c9e1a2433c83e513c2187c31385d90bea0ebc073891f047e103c1fb817c815f1a9c02d8061015e0c82056c17d040a001405680ab0042005c11f80f50d1a0fcc5858b27053e2b4415f40af840a11cc030805d015e0e7c07783f7077e14241fcc69b17ba1a82102c00504be0812077cb370cf102be34980af0156101c5bd80ef0bca0636346861d13ca31dc33c40a3994e028c0c642c18c7e0fdc0be823e84470014056852104460b02157c5690e1d05f6030805d16e903be002805f00ba097c0be4037800a08ac0918af104ee17bc2438031855e1482002c64f0c56155434186a708c202ac3498195030e00141c583190062039c01b84110be62c0431084590dfd00de1f286888063016c01b80ef08220f9437f8447006103be2f986211722179201bc06100b62ac449540319902260a002c0370d061a4c0c380ab032a18ac230806100b600144958929062a2e44498401386ca0bca002c555020e1a0c34981870156065401880ef07f2004c0028251047a25fa1fcc62b0d2602ac0ca8683030e00dc2aa810701de00c411e897f12f60d9418a83f9088e260a1fcc6a708c229641fc86fe81df00c403080ee806f1a0c3498187015606542aa803100c2016c01b892b020e03be11e897c806f1a0c353803100b6018416b832108e6179431385f50ada1a4c0c380ab032a15542968131006e24b408780cd007a146c2db85bb0ad203bc4b78b83133103be2ae80ee806f00dc16186830d4e016c03082d7064211cc2f286290b62189c2fa8693030e09442088519054918ae2aa86830156017c02d8693032a061c492810712ea08f4018455580be017402d8555123600c4315810b047a25aa315c05f00ba1554055819513111556230869b0d0615540c386928aab02ac030805d0aaa06544c64555815611240ca8461015e02b402e84bf132114b635386930cbe1a0c0c2828108c214b42aa84ff15fa286a2aac65b01d61bfa296c6930cbe0fa434181850502008400b80f501560644030805f00b6244c4ba897d0d122c0463c841106e2030c2aa8baf0a5a24bc5378501037915560c28281088e1b3a230c6a70062018402f82610a16108c4f5445f8956148204cc09900c90fe65b68c0a82c3128422f403180621964018865d0d260584102c05d00be31fc0bec46118a105860be8683006202ac030805f00ba016c32481950ca6262c4d589a7124e14044f0863f0c520dc40b085b116e20a9a0bec683006206240be865313c2187c30e85d913ca165c10280e718ba195c13c83f916690816018865307ca02b4055806100b60eb4271829d14422f8c1fe89ff126a08142aa89cc83fb056c0c5403183fa2cd401845ef845630e20fec3f703fa018402f805d08c22c620fec05b1566017405680ab0c5500c6559862d01ce017402d871900be0ca434180ad01561c0c34983e5030e262c49385ef07ee0dc40b08b7b0062314431540318c9a0e6c1d685e10b620a9c63e81fd006117be02e805b124625bc1da85ef0e2a279451086d68c570a741c2446d842e13b4586446983ae2c4c13a84ef046205cc3188af8834b13bc27584f108da0694234435985ce10fa006ccd7001a0d62311c07b13de183410f461989ee13e447d461398463112306c4f30c070e9c1d2802e85a30b4459f45df85020b322edc81d0f72086c3f245cd9702) (q (ReplayFast.packedGroup 6 0x2d5c24a448380b6120c03e87748c2f185c28983d28e33235452f88d2897f048c1f983a5066e0f5a244c0b517cd085610a851c8907016c2448483014e12fa38ac7190e2920de23d8160845b08ac116821509de1474116482b92ba121a25fc4290eea283425f451d86622b0207fc2db01fd0a2e08d828a857b147415e814e821324ec4d78109133520a6414849f093a126c42448299052218425288e290531284251884c85170a2c59747a98e9e1cfa005c49900151e8e24f84a3121d166627584f10b311d3e24f84a30e9d096e27683bb04b51e5e0d481ad0cf91df613d8aa1189d1d0e3a181810ef91e363fb83fb0fe91e2e2fe844788460e865e783a1005d11161418c568033299c00c44438886111422389d4888726ec22189c48017002c24847838426077a3bdc00b0eeb1244249807f00b5082624f820889d3299c1158522800300d40198000844713b427482228ee308fc0258a028ed71d741ef875a838f071c28843e1987a0f82383c82107ca2092324c6490e0d1da60948276828f2b9c5c980e7028d1a6e23f869a8d831b0447483df11fd1d5647f83e30f3d155e1f58846827731e42ab813a843f09dc669821e82a7054c117461182f61c920e4c2810391068e30881a315e50e164bb838500d51d4e27f87108e3309e413f882a8e2b20dc13d88868c930a0413c87748c33299c32440218c2e0082042c0b901090bfe05f82fe8a7311fc60a41bf88fe06fa20fc3f10a71054e20f81528a5f13d430c43c587ba0f121f7c0530a5d0dbe1f8836e81ff0fbc07f41c789aa071a388c3e50a21039603e80e488b3301422c4407980a101a386c70d107209ec444470d84fe09e4416470790d209f43bb47038f1609f444646ff87ba0fa43ce46fd90fe0f9444146d7843629a2360c8e911e11ad63ad82830f59196632c875505061e9a0a3c2d7028d1a8635087830502223a353cae7163e2a6423346a184f209f43c6410d89ea0434651469b837e304c60a42fb85f61eb2181c6ab08e60c0a349c0d50f850a765798cd305391a365978af30236076c05b4127824e1a341ea84f118cd1a3609383d68d1323041f288b68d07196c3ab827f0ea109b63a982830f4905b6136816d164a08fa08ec11d073e292c5fe467d802e08b411f44098a32102233dc23f041a3372111cad9044506fe28481be8cbb197466887f68cf31e841f788e08ce712c4530466f89fa149232fc76505061eda1f0c87b07c221c232ec3ed07ca1d7a32dc28305021ea2092c513024a2b9232cc27d04f61d42080c27902010c0e0d28303045910fe0698c7085cb30bc5fa83df10a9054e172843e808f011c02581528caf0f9460c40d581aa1aac29d4653901e0f943fe453b864210745ae446188c20f941f387e688c3194c3fb425989de139c12c4321845e107c190425984b614ec12c42ad84fe0a043b8402d855a118413e828310510076016801d036504761cf811c8ca70f941f587ea8c9f0a4414980b688df0fdc5c6446185020ab2086c2810219116e27e83dd07f6239a06ac0d51965043607581c681ab035423d87fd01aa11ec407810d0e620c041f2845b0eca060412f8cdf09fa2f341fb8b2a88b70434180845a821b143406a847b08c2203c3f1876506021cc43fe818507d203ac5808c7907ee13f40758bc91436201c313839f0ada04341df446181aa11ec40787e30ffa13f406a847b0e62061c31f83f70aa60fec3e98b09100d115e118828717b618ba212c7d30c461eda041c4a50105043607b810c81ab202c659842501aa0c0447c8457118a116e22d8c9288af115c3a7445b84521aac23980f3053611840e1c1c318d9115e0c384fd0aa618fc45683f707f62c24482442581aa1aac1148cb1084a1f7c64980e7053613f43fc83e50d96200c1fd8ae70bb2323a212c72d030e27a458284c518d1035640588150ec2035412f842481ab116c65886ab18ba0354212c7df08ae11ba06ac04b0a1608c4143862f1672096406a819d17b21094291464d8a26089222dc45b0c9a202c3278c9301ce1ecc3fc87cf04f6127c57f464f8f2e22b43d188f910c213f41048b051926129430f862701ce238c2ec85f5075a2b9c605839b120a0b5c2dc464d88b61aac1148cab192632c40d4842308c1116e40587610fbe1f3c0c2845a88df11bc3ef464b850232d2230c0d917ed0e861d0846082a30fd40a84649845606b4589811f040918ce2958abe8c6308ac61a462d824608ac2f7802102e62c8a133c27d18ee0fec08982670c8118ae14186668c4709ec3334613866e123a307c09107ea053a306c52b13f1180e0d185ff89623282080c22709fa16844f08bc70c3e18743148b3702b616742cb85b106ea09941228a69018a0402184c111039a0c222f9c423168d051e1fa81468b6f09844e74555897612f405b44c987d2144222bc4cb0992115a237c3e9030a13d4140846f169616c426682a88a5b06a4017412d841a04b2002c0050c45148e002860c8a2700143014487800a184a231c00508c50e1e0028386846b001411a40e5800a039210ec0050439058e002816281b3001406c4425800a1092230c00517490a6e002829a844b001411242cb800a0b2a033c00500cd11660028c0688430014210443b800a333a203c00518110fe60028a42871700146354385800a316a192c00518990c8600283248513) (ReplayFast.packedGroup 6 0x108c23d869301ee089c3fe86410fa60fb4030866711e504960018183085a0a5c092822b08aa099c211824501b5049600182970846060c25485e50c3e18742d389e5080a14ac29083db0746107c0dd87870e06049413e888b073a18fa20fc5e50c3e169c2ec8c570606126c2ca880e880b0a5c21186b903050e8e001864908b10a5e001866903060a5c115806107450a5e001842d09020a5c2db41bb8c920a0413c81bb18ee1e021d1c8631865099e096824584c232ea113c309042e167c2588646824b1e2463b877681ef2f8c4248a208157075c14e408f83ba101a001c183085a02ac355847b09fa1a4c3b28cb3101e108c1f48a1b0c3e18ac47980030c5a099c4034003884601840478333083e000c06d81d5005e04942aa40ab8bca187c2fd80ab0a2e1b4c39c80ab0e6e09f40c185170cd2111425485e50c3a279422e85fd0c5a1d2412284a90bfa18b413e8517044e1794313856d0c4a14dc27e8ae1099e0fdc2058509113610142cc80f707461d12202c4f3073610143a2445d8e7202ac39b827d0306145c33484450bca18744f2895d0c5a1d243e58a6107f612cc22e87468e7302ac28b85e50c3e17ec36980ab0e6e09f43348739044e0a6239cc95d0f9a18b6115862c8e6f1d7c0c180ab0a2e19a422287410bc9091653082278962330c65f41b58532089c25881b5048911162f2861f0bf60fc4548808f0da6036c22281d50a25023e04782e90cd519a605585e50c4219a43ac828304fa1ce439e8643084613f4417822b0e6e142442784f30736101239ec5e5015619a43ac82830e7218744f287af14c20fec22e873d09661cfa39cc4fd10aa1ce45e488508eb317943af87418c42190c3ae46d3882610c2334c183015614642f286270bea187c2fd866905061b4c3d846698bca189c2fa861f0bf61b4c3af463f94c2238c334462d95ee17062e082888157197462b849b0156116440785e50c3a279463b88068b2b13f4453878511420fec5738467026618fa22ccc5709361652055cc570936060c22c874100c2203c62b849b0bca189c2fa861f0bf61f4c316830280c3075c57a80ab00c11d060c185e50c4e17d430f85fb110a1b4e31686b9873e1112316c4ed082616e416b843288b3315c24d85e50c3e199c3db40af89da10a421585b9015e0ba422c46038c060f741f1876e8c0721541f4876c84cf099c3e9459591021de444283fb08ba1d02222c217161a12c448543038bca187c2ce829904ca12c40e68b46830710b4181818309ee10b418185950bca187c222851709fa27c430e89e5106a146452f86d30956180a2cac42d088a0c0c31684fd0b2a12ac30189f08c5b10b42ac4445885a0c0c0c1842d060611122cacc5714be18b2222c7590f1e1eac2ca844488ab075c4b884bd05390c0e22a86b9035206b43558cb308460c0c1d046b988aa11ec32f878f09422dca22ac4a10bca187c2fd843705b618744f284fd17361e4c41a85e50c4e17d43ad86b908a920d625581d706191e4e25085e50c3e17ec21b82db0bca187c27a86b51069180e2f2861d13ca104c14c860306191b4e3c98c91112d087e62e8cbb0456087a323c64717c515ce2b985e48bbf07344ed418388f61fc20bbc4f50bbe27f40bb818311a629240ff83750da51dd624d87748c5b236c1f487928c2f0b6c46c45c787e6185a181c2290605049600d8124846b129c11a451d88521472002c4f10009113e533862c880b0fb42024125814a049202fc8e900bd02be0578060846b02d42e34233846608d20d3cb37034e0fdc2274749914e0fec3a448f987ee219a051c0a3004123de1f582db188605ea479c7b308f61eda0dac1b5194123c616d843691df1eac0bd87ac91d301ec03f83d491c712c464148d989ea180430f8c0d0a1d095659c862f16d22f6412a48d389ea13f431e42eb85d60b8c1c54705901e0f9c3f840938666085c1b0837d0125092e12589ea8b2713f42f285110c3e1c1433385928e0b1ecc25287ec83bf263c58781df016a1c12462c0f1045206a400b82cb05a22b5a460c7b107ca1eb245bc4ab0f15160e356822e839f160c0e748ad8e620e3c3924577850215da441c32d016d04b6115827719a604b204bc24d012d037e1f9812101bd20de3e987c90f9e1f3441b87c690870f9c1f288428fd71fdc0c687ea90eb21d444148ab91e605ec46d487590fa05ec43a48878eea127446c47538f6e09ec3a9416182c21f7a2cdc2790b3505863eb87dd02c21f622acc8870ab220523a4c8ab0f0a11743a441a78a02089c0d3481991562264456816111411d4e40c880f0ea61ff22acc49d0ab1223e24f849b0f65223625088cc8e8713b424744559122228444e874308a922261608356910f12842ac486990d21edc25287f090ff21140bd884e8ed71dac1f183ed0fe91d5623984748dff1bfc3aa4869893e12743d548678a120c0408e486383ae087a3bdc4830ef5218619882e105a91dd648484a111b9085602d8215005d184e3ba807d00b6184c017484181aa315a41ac8290f1e1802413c4a3104d20ce419849b094620d2184cc5306122772419c833093e22b23d4cc2d12020f7c47a473b8e761ea241fc83f093e128c462483f9082126c41f484d88462faa424c3f7107312c423647a387ee2c223a7c7a310ce126c43144838856120a39dc74f09361cea2c3c4230b0e))))) (q (q (q (ReplayFast.packedGroup 6 0x197403581e1015a048404681ba81430ccc11a406b8cba03dc23088c1035e07c403580a10d82097c27e87a90c6e0b5c051406b8cba07c423088c1012212bc1ed8333024219ac0358a91042a0df410b80db06c20754027864c83e31184460865d07b608441998a91012219ac090821701b6075402782e103e1085e27784e708560b2a10ac333095e085c24984ed03a20a7c652421181ee23040d780a1002a1b020ddc215033a084207bc1bb044e03dc46488cf0cba2cc414c83f7096216f40d6801885cb048c0eb8416844f06ec257860d0cb903de32e80f7119e12bc30641f18a26310401740f781ee06bc344847b03e103de06a80f7119206bc07486c081ef118406a81af01d2197405686fd081203dc45486410b3a0c220ddc3e50cba0b940dd80ad083220f421283f7044e1c1c41c834c844f2c342768226884b0f9427e865d05ca06ec0568419107a149c320859d083e0c24383441f81aa2cc21f2c85307ca217a090c121074e329220cc82d07ca20c2176cbef05ea107406d81dd05da017a14fc3f500d60a7c1e8441788d21e42181c181060510161ee845082a704a40a940ab81562bdc10c8618879f04442cd43418a2e0f642d042c5879e3262129c2c50682094c2a4808687d706041f4841081c331d40704287967208c446f825f0a7632ea122c28704be09121b7c06106dd00060008064878b016403b836b14b909361268ba886af2c4c27780dc861b13842ef830c846b2aa411a8b5685e30b9c20e8bdf095a0d845548b0f072e0e8c17883568757187c30e85a713ca18fa1d4c30508e90e2e1b1833d0c350dc62b185b506e233545c2438793760dc44e0434d81aa0a62100c4db075506660cc820106990d7e1fd8a1f15cd0c0e58f8a1d15cd024e256841d01250ba640e849f0f710b7e16b83c485ab02b417a4297883a085a142c40d16522f5212bc37f070d09563b3827d0fa9091612a850b08ad08e611c87f707be200211cc3dd186d07c646183e511710236174808d0cd504ee1f8813a8377210c2ab8850834f15545a3418f85c2028a0c6c2e10a3a0cc40f881d1111105de03e807903ed04be24d83eb0319049e1438256824b12a419882e119b504761fa808d06bd03a600a84a90c1a000a056c38b09da02b2051c4a907ea311c56b83310f2d005600a847b085a203c582861f0bf6176405185590fe21c143fe80af85b60ea460540a3802a2c1430f800308f6203c2168cb308461aac3298125084a02b46108806802b00540d681a90006179430e89e5015e028c30c822b096222dc48340af815e10b42ac8015095606b40d480031786104c074801907ee2b8425884910c2607c461f40e9815e2f0c26f841314be13f400a84ab0bca18744f2861f0b4e17640d681a9085a047447b81270c7e1bb4455829701d221d2093c6e7112621cc0748718823b02bc5e184df0826297c27e80150956179430e89e50c3e169c0d681a9023a18fc37c88ab10fa03a444e411d8dee226c43d88eb01d30c04284844709e2069a00cc3f31496017a00ac0af003210b44148a5f1786104c2f2861f000603a40c785d9023a23dc26c84df082e10642fd843705be005421684610fde188c18085090aaa20dc0d1847081d302bc21680031052179430f85fb086e17645e18419082e137c26c8a5f023a23dc16f801501d2091432b8623075a20640738c2113a2235a074c0af085a20a45e184d909be000c093811c802b23dc00182a1026206ec39a884b103e1ac435988430e220c0428483ad01d200541428b37034e0e7c11c41278bca187c2ec88f7085a118447785930fd6188c1d6883701ce30844e887e8823b02bc216882914be179400186270bea1fdc3fe87fb0fce2ed4180850907ee04743c640af80060fd4057809113b2049403d82bd16f1049609783f513b2049c0928796825f0cc4170842905a9049e07880f3047a016c4308796824b0aec59940af8032000c05784a3024a0a2c0978127000602b42f28177101e14f4403417782ee2034259829882ef128c6108a5f100904be2098bc2824b02bc092842302ee108c25485e50c3a279430f8003025e188c13d83e506061efa097c7cd0602142409784b115c229841fb88670f9505de3dd87c904f60c0a092c0af0946049420285e50c3e05dc31183e5036b2f7440641778946297c3e84125894610145ee87fa815f179431385f5024a1eb43d8800307ca30843d780af0159049625485e50c4e17d430e859713ca187c2d385d900060a840988125083e108c0bb8455036a20941808509025e12c45708a6107ee219c41141b5884613f40da445589fa20c41f2871117e214cc16b85750d4e20bc222c39f0b71107e20f85150936109220fc40517ba1ed2092c85110422cdc1fd8125109d10163a987d2831b063430b43a389520cb41be8cda824f15540934355865a0a2218ec31d06a90e2e1998af0824f12a45a3848f03b6220a056c3f50666085c5dd8123024e02b20bbc42d0a2e20cc1818176852f179430e89e5085a1dd444a8267906a2f0a122c8dd085e23d211cc4fd03760fec43f41bb90a205ec423408f811e0e2a081cad3020608e413941838226119a0bbc49b104d049614c88491661000e0c1842d0006049423d84770d2632cc3f1869f0d461d9414081bb100e0f8c0bb84a311e604043e9822b08a906ee140842d1966) (ReplayFast.packedGroup 6 0xecc4e080950ad215145384001926600444dc801b130a00ac4dd80010a7e16d42b18aaf013e0e1c62c81d480cf2e142b585bf155d0046033801112c1013e542806480732a9c4d040338036261401589bf0176032c06789a100f6013c0608933006626d401c89c3099a182c3b281e1159e0b8c1924039806626d406089330176013c015843d0c1607840f182108067030406881e1126602ec00d89850196033c4d089bf007200ac044833b067e26f416482c5138200cc4d38221136d0346499802b0c15032e4df80bd0036261401c802b018224cc06589bd0c6a2d32065c0110175030618b80bb937e26e4551854d0abe296c015801b130a00e4076801b130a03344c983b90a3626ea04ac01b130a00ac1dc8cc51325019e1a88ae300fe0b243cb8b6680230b2403f802b060a0c5c1888315137624cc4df89c30186131c1b280790a7e17442da82f305ee004422180950706264c1db89c10066019c4d340338036261409c840b0065019e03389b6812b00ac387856906ca01fc17f80d1170a269c4d089b71382058c16282ab04160cec4e283931369021e05f801b130a00d4015806480d3330453a838a809b0c4c499404586760d441b08390806702e401584c7006615144e0857f03f900ee0ae802b0ac615bc2fb8a47022a07e41208263052a26da00dc02b009a021c4dc8069003604c4022833b069e258401d806380c6022626380b915850116026804300d1006e034804d00360d3c04a401b808a006c18c804c8037258466e801b005200ac043804d00d20ddc1cc833b14d6078423a81b280d326f404389b9009a00ac18d8307126626ec1b58068810f0c440264033818e00ac01984c70a8215142a5857f010e2d3405d833b053d01e6499802b06a501364df804d008a01e44dc89a7018e00ac66085470baa022406082391382102c0e940c186760d1404a8960811300ac03c89b9198215142bf89a7018e04c45628961028626840ab818b081608e44e04079934e00ac03c8993076e2704205872a80f30c144dd831705fe24ca026c9bf005601e44dc804d062e0c1418a89331376022454a80f5140627040658993055e2e12044c9c30d5626fc49980c3005604c40a289610066131c2a0854b010e2d3419d89bd05920c943704079808a00ac660853f0b6a158c28d89bb0772264c06889a1027e052a022ca651265010e1bb839880832a14263402b808a25840218933008226fc01589a700f22a54183831113760e1c20b89b880f301044df831113720c1c4dd82c30632270c098804512c2010c499847d008a25840218933006602e402089bf0a7e15042da854b167a021c4e2833b06fa0e62031c31b1265011601589a7020a05144c280431266041c4c98acd008a0ac44db4045808226fc01589a7020a05144c2804312660c1c4dd831113720b0c18c89c3020e264c1db8387028226840858165006a01cc0678079136a03041f78a79125e07e41fc84428087018c020c02b134e022402189bb008200ac4d38145029226140228933020e264c0b28195010a26e4161803504a1042e0af83b7138102160fa8c85136d011654580408087010454580410056269c0218985028a0222021c933020e1022020c043020a04c44b0804113720c5c49989b5009e01144de807f059211f42a0854b010a042c4d940458056269c090899302ca258402089b9062e24cc19f8044824304140988961008226e418b8933006626d405e8107130a013418a89c30d56338c2a0854b169a02144de89b30592042e0ce867c820b00ac4d380898326059c4db40458066338c2a0854b017a021c098819280830104021c02b134e2aec4db4041808624cc4da8961044e0d142a685c50ba202241b481e3138a26cc24581c1137900ae02289330056264c0828a65130900ae022893300560c7c4e1402b80820114499802b00c70c6c4df402b818e05ac1dc8317076e26ec4dc89c1070e146c2058a5b0ba20e542c08391136a130c19e89c5005626f2020c0451266010418b89b91342261409983b713820c6c18789bf070e031c20583e500ab2a2c4b04041808a0104499404582ea018c19483b900c605d4194804502e226da022c05500c605d40f88387047627040ad810b130a0ca406980bf00a6048428683b1077604ac4b08079008a108403c89bb1412137454f81f3059626cc4da89b9083207ea095c0d307760ec428689a1138202fc0ba8033026a1dc404089a101e604ac0a7802700fe1aac1fa89bd1386094c21c82ef137104ae504846305960b4c4dc825313790156031817503e20e1c11d89c102b6042c4c2832901a602fc029807b02d62b4c12e805512c201c4212813103022f640958b5f0782193c4d985eb0802080c2f489c50ba62a6c1c189bf137a0cfc1c8405580f61b540a180550c9e100c04a442587622b4c06980330a1a01ec4dd8a0900960c841658a9f137207842e68aae8833296c557441785860bcc2df854708f908ee085823b130910261dc899287cb0d142a78aa287b70ecc4dd4363862e24ca11cc3b3047226ea1b0c36313790c261c88a010a350a7e4d08caf137908e61db82ff1325089e2a1847c842f16cc2984211975226ca0f8c3b7065107561db89928243269c4998329021628fc4c240f789ee126c2d1408d889e008601083f7083d01761cf805c80d711841ed82391522)) (q (ReplayFast.packedGroup 6 0x13f422d86cd16e6239c394872f07ee106c1cf8509141206bc0d88c5109d2219c32c404d8e6601ac395803717be0b9c3978b050c4e17d45e283fb088a1ca201bc81d00da00dc3f1805d0f86005440a8b050c3a279404d8807073e013204dcc77101d01360d78b050c3e16743db83f301c61f4c2f784a70062013202ec0370fc61ff435282290a1a324c06a8cab01ce03c42b9805d100d00de40782a10a5600dc3e1822900d2189c2fa806d0e62061c2a987d3163e201c1cf86cb12ca1214578403d91be00f204cc0eb0605025623d8b8e810f09fc043408b87be2b22044c4270385001e25d8006810f127c0f340858846120a040ca670d1901e6140810c80db01b43984037806e1cc2036c81d0eca13f43fe80eb07da2f2403c8b05100e187c2ec8c9d05ae01b440a862b05b61edc1b787f080f313f43b280eb07da2f2458288070c3e176464e82d700da205400180d5192607243f1406d8eca0fb40d787550cbe071c17a8868806f1ff428284f90d461a7c407806b030e2cac1fb83fb100e0e7c03680790eca03ac2bb8281192e327401b85a90b5e0d0c2bc85f502761fc203cc3f316122c9c1e787d280db141459583ff07fa175c2f085d913ca16c42f88be3054e2d4c20881ff177d01a606a85e480cf154412d8a9e803717642d3801a80cb03140cc40638a1e187c312858f0a6e0146302805109a10166171861480ab1dd44434053816a0ce2027c3330952161c1f88591036208b410e824702a60f5a026ca67097e0c92024c4b308f2300a022c0bd07c9010e3c181de80830a1c00a403f88860d6a01ec28904e100ee21180fa8073062463180c9055100ce16b875480570e741d54013911e156424d87f900261454582861f0bb2169c00d802b006500d611e80a28057187c2ec80910a2a19ac5ca821508de2c3200dc39d028d004e009802b003613f4019849b17921d82019c49b100500ae24d87f88027126c00d80130ff1006e24d872c8027145400d8b050c3e17641d684db0025006e24d801a8027286c30f85d90936145400982d7075e006e075876080270e6c50d86270bea126c28a801301d616e43cf40139436126c31385f50c3e15e428a8517194a19ac2dc8111010204f43cf4011811607da006ca910c99002649b893c800300344998009000226f40158307060a26fc4dc8cc1042e14fa006c30f0013003418d89330036261401a8011026200044de89bb058e00244d3802b008202744b0855d028200e2006c011026200cc4b089bf001a00ec0618012807700044de89bb191216fc2a38011026200cc4b0800d003626140158c4b002701b44994011801a004400489a702ca006c31d40118012269c00681650322006c649400d800226f44dd800d191200044de82c706d6170a006c01b130a264c00089bd13760dac015800d137e00444dc831b126600f455785bb0b7e15a42a3809918b100464c9800d062226fa006c33b000226f400489a7067e0cf44b089b900922b8c5b38b97026205244d0800d01860d8a006c15d0036261406689bb0012269c00089bd001a15942b38571078a045c0fc83c3138205a41598389138a07fc10189b503de26ca006c01b130a033400089bd13760dac02c8009134e01dc0158b85138205a418b8933006a0194042803b0a7d00260068009137e102c00089bd0056004c4dd8011137201a418789328027004c00889b8802700044de82c7001a00244df840b018e0db419e83910ba2296c0094011801200444b0800d137e102c063815b00560c5c03c857d0ba200fc0c54009801a056c00089bd003626140158009137200f4021831b060e24cc4dd80bf00ca150c1e240438136006c4c28009137200f400089bd0056010c4c9831b12660ee402789ba808700244dc801b130a003430480431266006c4c280cd000226f41b6802b0616019c4dd40438ad2151404340098086268403d804502d6013400089bd001a006c4c2802b00a600d405f80650a7e16d400481f9016e0de464489ba808b006c4c2802b13260c4c4998035017e019429f85630c11010e0068001137a006c4c283c305f2013201fc131008a2b8a006c00d1381004600d8985027200ca006c3b3137600044de801b130a0edc64480951325000600689610002269c00d8985027200cc00889b9007a00ac021833b00c5003601f834f137e00044d3800d1382102c1b380c7067602242e78390801b0f6c00089a7007e0d3c4df801b130a00444dc802b001a268403980cf02ae04cc05c809f00aa01fc0fc80b702e626da05cc36500b2031c01e844c801b027c02a803f069e26fc1b28001134e031c03f802b02de02dc0fc83b713260564006409f807e0d3c4df801113720d9400089a7018e0cec4e0840b0611015601f834f137e0d9400089a7018e0cec00d898500560e0419589c100aa056c205818b072204c409985cf13420dc45ec8992807f010c4df8001134e00444dc801b130a00fc1d983b71376264c1b28aaf012b283c304403f8002269c02189bf018e00444dc802b1382056c2058055031604c401f89331982022429f4055811215ea000c00112c201541bb834f073101564df8011137200ac044853f198201544994089802226e42da85630a3626ec1d980951381015602a800180362614000831b006604c409b814b134100060408011137200ac49980b90002) (ReplayFast.packedGroup 6 0xe8420d81b280e732f440d407186620bc2037c06f030205fc45d406f8e9606143a640558fd20b6c3fa4041984a1eba014c3e902f20ffc20740058d52001430f8054800b001403980750b3a00a4134867e805301bc00282a1005202ac038402980520102038c6a900de06bc001869680df163c002807100ea00dc0438674809f12a419683a3091d00a6354800500de00a430e89e5009e1674039807509fa09a436d81d701921c02037c61d13ca00a402785a700e601dc576806f0d1e0014150852b0a0d01be2ce80050d5201cc03a84fd04d21b640eb80c90de5013e2d3806f00e601dc061841d0d162bb404686b30d760fc414b80db04262d5c056804f012502362c7800500e201d404640c38d16030c2c7800500e201d4046807700e6169c576859d000a01d435986bb04d21abc05686c70cca126c32540c38b1e001403880750d86021c38940298c3a279401480c70196163c06186c300ee01cc2d38aed0b1e030c35d833b0b3a001403a82690d5e0334332864b093a1b1a066c06f01a1032e03b80730b4e031c576859d000a1aa4037807300ea06bc0d687090cde09a425886dd040a075c1158768818f163c37d80c3035e1ada061c00500e201d413f8cca80531724014868a800b1aa40028055943613f4354404180d21aa2002c6850c3e17ec2bc858f0b4e030c0638004805301dc03884a1163500160398077000a032c38540058d521c4c00a8cab00821b7c037807100ea001401481a9037620a4363827b03d100163548713002a324c0738cab00de01cc03881b30a26001428b8515094204f437980550ce1031e30e89e50c3e169c35484f500de01d406381af0d8e0334385821d162e1bcc07e867101a3037c067c4bf045d0336039807701972bb438040c78dbe187c2d3859d0b1e01cc03b807100ea06bc363827b04d607a42718515094a0f2c37980a10e15030e34280c30d5200540638696819314945bb84b1197e1a72063c1af0d52005406386c30c3e169c039807701921aec57686b6819318744f2861f0b9203243598ab50d7d032620e86a9052e0fc406d84b104262d5c0568c1105d9031e354861f0b92163c310807700e201d424f81e9050609ec330867f0d2a0d243218687015a1a3a061c6850c3e17ec061849b018e001635480d500de01cc03b80711956097c1148c9303522cb4218869d0826142c27980c9134a259c0a180048193142c06b82d1005d031e21686a900e601c403a80411956097c6498ba912c6268c36a81431461030e037853b0d2d02fe0bf804c815f075c2558b13079a1b12046c087006d021604280dc80ab01bc0388091035e03546558c9304be03c44b482250901008640d80210f6a015403486290b6209fc151821b006d008606a80af004213f4287861d13ca023441a89f109362392046c0d5004213f4287861d13ca20d45cd4021804202bc0d7805501aa0232057c4af1572075c5f48a25069a12c44418492804302bc0108069100a1fec30f83df003502be0d7881301aa01a430f8021015e235461088da815f10bc3fd408d8f42238433c828118ae12744864055850e1f82023c9dd0b12317a01cc003002a02ec01c84a1008e01ac295809b0bca315c30f861d13ca10bc3fb82790f5a12ac055896510da31dc44d4047802a1f6401c801500d6011c461847b025d011e2508b050c3e17ec2ec80ae807300540748003085a00e4458886f160a18744f28a2118ee0fdc4578867116611dc0b0403980aa02ec035808d002a000c07487ab0072232c43884770f2a187c598859d07ee0fec46383f305ca2c9c448811118a500e60748003002a2c1430e89e5007221dc23b80470b0a21ca023cb050c5216c4172886b05322cd462a84b107ee05d42de801880732c1430e89e5000603a400a8c77007209e402382e5112e2f7444c40478156224a01cc5a1096216f4582861d13ca28841ff83f70c4e17d46538c770c5216c430f80e9000601745e38039054605d40ff80190dca1b8c4fa401987e6011c00c408d81d202ec3d5842300aa03a400184ab011a126c4668b0500562cd447c88d6811b0234035809b18ad023602a801501d2000c04d808c815708ac055408d8956108c2f2861d13ca02341fd802b1835023613c80bf10d6023443940bf94422f8c1fb84b110ce25c4449405581d202ec216884700d602fc02a88dd08f6083c62b84b104f225c43e640bf81d202ec37486eb11b611dc3ca8b31053218a41ba84b3096e16c452f851705461b3c062815b13e902f610c8248817701ac25181e1085a02fc06a850d0176324c12f8cab195a039c09381b3034202f452f827b0bca2f0c30f84df0bb20eb444f80c1860227aa05dc0bf017602f413f8757017e02f413f852b01aa10b455f8160817b035405e40bf802a10b401b847b01d202fc13f8160817f11ec05ec06b0946315a05dc1310506128c00180d500d6282a05cc4910b1a125204fc2790599017627b8a54809b1ccc0358037009a1cb424d805d08f6315a04ec49b006d0176393805d0e660134396809b88f600da02ec04d0e5a1ccc27e86110e66013439680e900ba1c7c13f827b0e460a1c390405d8e66013439680e90ca20174390827904fa1c8c38d825f00db063c3cb405d8e66013439680e900d218744f2861f0bf6145c41a8430809b1ccc395806b009a1c9401b88ad093a))) (q (q (ReplayFast.packedGroup 6 0x6b400e402d80460104034861f0bf60354005802d045206b40d48431082620aa016c00b035208a40d688b68047002c0d4800b01d20354034861f0bf612bc5b781ad0452121c209809d086100760d4844680370f7400d400b8016126c05d801d002a01a430f85fb01aa09042168cab04be32b40d98ba916aa10dc00081970342032c4e48481005a162c2df85ff01aa272403486250a6e02544e5802308a6271a016c0690c3e17ec5aa82410379002e05d801d002a01a430f85fb01aa10b43648cab04be08345d4805b005a12044328b2d00160a344e7402d8d9232ac106805b00b100861e88034803b01ac01c80d5085a0074010802d107e1b4439d402d8042126c05d885c804300e406a8c57003b0084386801d00d2187c06a842f0e2a18cc01640218d0600740258a2b003a0354034861f0bf6145c218841304521b2c01a8a5f00420c0426f85a70a3202345978111078e02ec2958abf07f61fdc2178846811b0074285824a809708f4079801d0452145c21681b30342066c52f80210a1611945dc83bd13d50076216800304c20234115863118ba32ec00e804b0366068414e8407016a02f2046c09b01d21c54077870c80871284478401785c6107435684a7035608bc00b80df0172010c06e82ea810b06bc3da405797f2075c25583550925015607187968023047c0eb808509262a1c008405385061392028c09101c630fc296403d83b600f2024c3f1006900ae3d6802b0f61011610e8b168083126c44640359012014c3ed8037006a13d40d780410f5e32e44d485a90b5a1fd42c7853700a2234201ac0371006014c0228041184a202401a847b09fa143c30f861d0b3a27942cb87db0f7a2f8c5bb84b1008e015a022c809100611ec404880309fa126c220850f096218a42d880450092015453480578f9625c44024055806a202427e80e900a622bc0bd87d8808b014c3ed880909fa143c31485b119721eba01ac035008a06bc4014045806a014c0208045101201a431485b119721f6a022c8570d7a14ea01ac05300ae2024034861f01aa00d402284ab11da10bc30688d6808b014c45f86290b62010465c885a806b202427e805300ae01a431485b10c4a14dc30f858f01aa04c424d8637006a01045eb84d3096a1ebc02687db142609fc02281ea806b2024034861f0bf6035424d84fd0c6e015c01a805480a7014c04684151012005406480690c3e17ec06a842d14be10cc25182d710b6097c02b80a302a902364048053002a10b402b8691100a0234649829b00b102364048053002a142c34880d509fa015c64988c50fea05ec3f440598a1632ac2a880c080a7014c02c82870f95016602c8803100a020e0d5869a80b303ec40440539012015c40181af04c6020c2f2861f0d5a014c1fa80710c7206ac2ce805709ea0c9400b806b0576097c0a6811100b2180452b8823093e220202cc27b0f5d014e4018809035e098c04185e50c4a14dc30f84a700a60164035808d04f6215442d884503da2162046c4f510d21802029c41d094e02e45ab80530469020e20e84a70eaa0b9c17180b9008607645ab4035812212a4218843708260b5c072803502a101ce25884b300e501be27a861f0c3a18a430089e50b620f6433740418082201a02bc8090ed6015c066875d006e1ebc24f884118ae000c07680831005015e0d780570006200a02bc1af00ae13d4034861f0c5216c403788a50f3a1bfc47f8c910ac201dc45e406f811a0a8403486290b62015c07e806f18aa034c3e640fd8efe1e6c2a9871c81a701a431485b10ac21f2a046c0cd011a01ac420408d893601dc45f405789fa299c02b842d00060354034861d13ca034c2558af503ae20d41498291069a12c44f8849311060232069c057000601a430f858f048a10b4066812d039a034c28a860303ca309440340d380ae000c034861f019a0174333885a80af00dc02b8803048a068c0df8bdd1009020e0d787af093e13d404180490fd22f7c4024057806e13d40698057035e1f6c3d7876b1351034e01b880309fa06bc3ed87af0f7a035403140cd819a200c40480d3019a087c001806901aa1d74140828301a6145c12f883b0c3a279413340d38eba09f43e540cd8eba06bc14187ae80ef097c6498cab09322dbc03b842300b6034c12c407789322dbc0d48cab00ed024e5b781a904be324c6558229090e10fc02d408d905206b453384990452075c589841f069a0fdc2588493040a04a41678bcc80af090400187df00ae023401b84c513d10236120808d05020a8c57d85aa811b000c3b0405781f60904001850109ea143c14c8b310c3e187431486210962165c2d8805705460ab4350828112e21e8202bc76103fe0fdc1ba84b10502325c0ad80c500ae12e426081c5019a1fb4236880280af1694303808d0126015c12140fb97ba00da07ac4f90ffd03b626284cb11a503960e88207151d038e1f984af01220cbc170835c81c3129c23f861500b20394175801701bb047c24482b901c1036e10d89de81a30e741fd82df172501f603e807f158103361f1860080a310741ac847300a1032e0e786ee8193126c52f40c787f614d2061c49d15dd001600283268127001437a408d800a156a044c00513e9021e043847f0836022428584a70d5a11d411982bf01ae08fa043c47f0751019e286822900cd01de114848680eb) (ReplayFast.packedGroup 6 0x185402d409d811201e404e4081810201140258063003d0206533822b07ea02440d68c6503520e141cb8081014602dc15b820b0ca9028e08d8cd30572183a050c0b30152095a010c3f7004100d61e98034813b0f5401a409b87ae00d204ac3330069023e19a8034811b0cdc01a4089824600d2042c3a5006901f61d3803480f30fcc01a4077873e00d203ac4ab16dd01ce1ef835e804f009c0c6406f94ce18b2034c3eb143a327a032cadb00b5018e04c804c8007000c40b4061800603d202fc00300e5016e001881a80b3000c17440578006095202ac0030e9d014600185da8097000c3b3404780061dca022c0031021010e00188528083000c42f403d8006228a01cc0030fa900ce00187f2805b000c3dc402b80061f92014c0030f89007e00187fe8037000c3cc4019800623f200bca4b0069005602d85c0802702d401e400d8602108c4268c0f034a088c07c4005884601f40038005016d002e254811d024a023a002c42300fa02c40ed81a68007000c0d78003001a001400a800b006a02b433180130bca18744f28044801730840054015801600546108034802b000c002800d002a198c115821d069603ec3b1401581be1ab40674005800a21a400284990006003400985e505ce00dc24f841d00560b5401a401385ce1d52002c00b09fa007c002800305062f7c07d8084800b13f4005801305061eac582861f0c4a189c2ec85ed0ada17d401481310d6a0a0c00181ab001a08ac0d886770cb6002c1f4804d050e06041f580eb193e09b403a838d075a043c16b82dd05b2021426f82510eaa00140db844a8027002c1f48b728007002c00180130fda0f9c00b876100321ecc414801480330064006822b035206b445b8cb08033000c27e8013002e1d843f68699001a002c27a85e50c3e18741b989e50f6608ac0d68b130a4a2f2c25880350252081200bc00d002e00d43d18b34802f2c1431385f50006004c3f6800b07f62ed401b40138016000c582861f0c4e17642d385f500261d842548017006a03443fc40178006004c3b080ad0019004e0018b050c3e004c006800b09ea33243d98c2100c200d2009cb05000618a42d880130fbe00dc28a851700060d0400b87c0802718744f280030d3200340058037111e018402b867300690036005800300d6006401686990ec21f3c3fc84fd1436187c0068037002609e413d87df0f66006c5a8803500aa014415d8b98802701ac009400d80061fb400584fd1436189c2fa86250a6e00dc2ac80c3071e2ed413d8c0108b60fdc3d98813006a06a4284830107e6292c1cf81ad0b8e0efc0068ad2805b01ac0d780390f921e9c016803900161f2458286270bea18744f2861f0b4e176434080190066145c020800b160a189c2fa86250a6e06ac0d887c7006e0e3c5da8c0108b60fdc02387d08073006401981af0072145c13d87ad00861eac01b8b050c4e17d43128537035606c4005838f176a300422d83f7010a011e01a8a4b0d360fcc006404380162c1431385f50c3a279430f85a70bb206bc33b8041895a03440228034807300e40d7806b10d22dca01cc4fd035e01ac25682e70eaa14442f280370142127c20e802b006900ce0d7806b0eb619643a8802d804600b200cc0030262006432c827d035e1f3a00cc06b000600643e781af16e61e9c011c49f006d006601b800b0006006401187f9035e13f45ef81ab10d21a6c06a84c8804701ac011801380262dca011c01900d600b424e8bdf004500b662b803302f9006603580030032204c04284fd04110066005800309fe11e4264849d093e008c00c87f9035e1eb2011c0030fda06bc434401989fe11e4287861f0b4e004c098800b05ce0bd40c18034802f01bc034400b8006002c40581af002e035401b87b109fa000c40580630fb9005e00587dd0006202c026803717ba129c0d784f500320bec3d687fb04fe127c5ef861513fa005c3c74019835e2c1431485b1003206e43d24019960a18a42d886ad035606bc08085a1068206e42588079010a1e9c4c780e10ea100561418b72801700dc001880b035e1ec424f81ab00d62dcc13d87cd050e1a6c0da4003813600e401680030016005401181e1003213f443c86f1116a143c30f861d0c520a64598859d0b2e16c41ba80ab1132314c62f8c5513ba29a40ab8064803300e4011802d002a1f5c01680030016005405585e50c5216c430e859713ca187c2ce849b007200b4001800b004613d43378b3109620fdc2de804110d609e462a860102ea00641f040418072008c5ee84fd0016078402387c6807300b4001800b002a02ac01c8041013600b400a87d90bca187c30e859d13ca002c25584fd061a2e6a020c7c90073026c077402d81aa00b40778039005a010401187c6808313f400584ab00d218744f2861f0b4e08c40eb8b1302220d3420f84b107ee16f4249832315da00d40578129035a017a01cc039005a002c03580690c3e17ec06a8c9301ce010403b8430808301a430f85d9086900e601680690c3e17ec06a8043001612ac5b7802d004600e428a83df006a010445a80c91166142c2118229035206b42914041801612ac034861d13ca187c2ce85fb01aa0c34218403980d2187c011803904f201743788069069a18a42d88a6903fe18744f28a2d06ea002c0f08c55018a056c0444039801622d406488b30452)) (q (ReplayFast.packedGroup 5 0xf41fd827d13ee0032003c00704fa002a003c0170b46013c2f18113000d003e257800116a20244007806d00f60af40bb4011881a080463d400f857608f4007400999560042000c01f0002012c01580170c9616a414080bf054900063198461005600040048017003e013427c8039013e061c022401184520072000c02b006e0004253852f135218cc2304001800218cc01b803904fe005c36b85a90b3a118430084d509ae036c00889da80631414011807f0c79008e28285a30c7a28cc2588265039a17ca00dcc9b0069005e01b849b000606bc02c4015802a026c03e802e802714140144005800a005c0168013006e127c02d807f0a06197400f801989f218f2009c22b0032106c1a58bcf00ee004c11584a7036207743c5401980aa14bc1158509084613cc03b804d0032011432e804b07f6014c0264019808e010c04c8040802708ac0094017805a0a0c025401399a625b413b4011839a017a006c08b0792044c00d400b80c61f32003c7cd17a600f2002c001094e0012000c0050016001c1fa8001023e01c42c14007800e007c1ef8005006e0114019838f002d002e004803100560024011801100a2001c618801e800b0044002805100d6002400184a309ee30ac0154005801a0fd4254800116de046c08f80050456004c160800b023a09bc3bd4005801a0fd4254800102360012006c011050e022401f80190066003400f40198006016c01980850fee00641c780c6801b08ac211850909e6003403b4085810a000a044c287000601e400f8033001a0216659846a801b000c006847308d501fe259805a809f0f7c5f0403f811208ac1268276806309fc015401787f6307c14282d701450026008802c800f022400b40018c5e0044042819f16de148403f8009011a0534127866d000e072c11582730062001c0268a6d0002139c02782f1062a0c5c65981088003013453680d9000e016c05984f317460bf4000803f062e0c72046c521001202cc31782b504e6040c27884eb09de02842478389077d0026059862f00220cb41bf83810cda0ad4139810316e900061bd80010012112438b899680ff2dbc042828b016d005e03c801700fe029405380a90876027200bc079010a005c047809d01360e243a1408583b609dc13a84ef198d005e03c8015033e02140a6824f046e00bc13b801700fa026c24683b501ad021603c8085013a05a4549408580f202dc0b18167127200d200ac085011a026a008c01100f202240eb835708be09d403f808f051214aa008cb15008a004408f807b045606b4055801515ed00461fd80110bce191430c84b10a5100460888b07064612ac14380108147) (q (ReplayFast.packedGroup 4 0xb400f804b01fe00ca006c00b0106016a005c03709660032004c007001203cc078800b001e00943568a16801f000412f80070642019a005c00901e600dc003800b096212cc02d85390aa2004a004c0011926002c25880370966016c0098539000e003c004400b80521414005400f801e0042009c423194100460008c93000a00dc0358007002e00b400f802904f613e4282877d0b4600c40058111146612cc04b826500b6147c01d400f896212f402d800d8a06002e002806b000e005c016801f04f60062004ccad1765001601c8005000f001c0d78002800f011400f800700660b6c01b8461071e002402683af00e601a42ee85d900ee012c2e585f100f20d1c5da83230041002600f800700660b6c01b838f0232016c0048461009a142418080290a0a03ac0258405002201dc03c83f7003500260008075035e000c01b80090015001e0308007000201d40d484af09f6140c02d84230026324c6558093051e035c013802e800f00dc257800706460054007800d0cba005c02b863c802b12c42598064800f001c006c1af0006000401b800b084601ba005c5f900b5001e0068001095e001c024800f0352197403a8095001600a401c8037002e09f4018400d801e012a005c25f1956024c0b68014800f003c040804b001e197400b80070fee) (ReplayFast.packedGroup 2 0xc200dc001800104be002c043805b0966140c0028263000e002432c806b002e18f2005c001000608a412f8007001219ea001c029006e0014131800700121964035800d000603dc519805d0c8214bc005805b002e2f8c0118265096207342118497064614bc0018009000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18723 : (runProg 6 (evenMask 217) (s18723,get4 s18723 0) p18723).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1.H2 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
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
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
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
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4209 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4521 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4525 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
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
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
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
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h31 h63 h64 h72 h76 h82 h84 h90 h94 h100 h107 h108 h117 h120 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u18 := (R u82 Z864 82)
  have u26 := (R u90 Z1288 90)
  have u36 := (R u100 Z1818 100)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u106 := (R u108 (R u107 (R u100 Z2270 100) 107) 108)
  have u112 := (R u108 (R u107 (R u100 Z2273 100) 107) 108)
  have u124 := (R u108 (R u107 (R u100 Z2276 100) 107) 108)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s18723 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z5165 u20 20) u84 84) u112 112),(R u1 Z4 1),(R u1 Z4 1)⟩,(R u7 Z1141 7),(R Z2423 u43 43),Z3789⟩,⟨⟨Z247,(R Z5485 u120 120),Z247,Z247⟩,(R u62 Z1516 62),(R (R (R Z2714 u84 84) u120 120) u124 124),(R (R Z4136 u20 20) u84 84)⟩,⟨⟨(R u107 Z535 107),(R (R Z5820 u112 112) u120 120),(R u107 Z535 107),(R u107 Z535 107)⟩,(R u107 (R u100 Z1799 100) 107),(R u57 Z3022 57),(R (R Z4579 u106 106) u120 120)⟩,⟨⟨Z771,Z7079,Z771,Z771⟩,(R u71 Z2018 71),Z3498,(R Z4972 u112 112)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z5212 u106 106),(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R Z1229 u72 72) u84 84),(R u121 Z2542 121),Z3860⟩,⟨⟨(R u7 Z316 7),(R (R Z5548 u106 106) u120 120),(R u7 Z316 7),(R u7 Z316 7)⟩,Z1606,(R u62 Z2789 62),(R (R (R Z4178 u20 20) u84 84) u120 120)⟩,⟨⟨Z632,(R Z6755 u31 31),Z632,Z632⟩,(R u100 Z1867 100),(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),(R (R (R Z4754 u20 20) u76 76) u84 84)⟩,⟨⟨(R u82 (R u65 Z847 65) 82),(R Z7322 u28 28),(R u82 (R u65 Z847 65) 82),(R u82 (R u65 Z847 65) 82)⟩,(R u121 (R u107 Z2123 107) 121),Z3602,Z5042⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5244 u120 120),(R u65 Z63 65),(R u65 Z63 65)⟩,Z1341,Z2613,Z3882⟩,⟨⟨(R u7 Z340 7),(R Z5632 u112 112),(R u7 Z340 7),(R u7 Z340 7)⟩,(R Z1658 u94 94),Z2882,(R Z4228 u112 112)⟩,⟨⟨Z680,Z6885,Z680,Z680⟩,Z1931,Z3352,(R (R Z4810 u76 76) u120 120)⟩,⟨⟨Z943,(R Z7594 u28 28),Z943,Z943⟩,Z2295,Z3661,(R (R Z5096 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z5300 u120 120),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R (R (R Z1445 u76 76) u84 84) u124 124),Z2656,(R (R Z4051 u20 20) u84 84)⟩,⟨⟨(R u65 Z430 65),Z5738,(R u65 Z430 65),(R u65 Z430 65)⟩,(R u100 Z1739 100),(R u57 Z2946 57),(R Z4516 u106 106)⟩,⟨⟨(R u7 Z723 7),(R Z6961 u28 28),(R u7 Z723 7),(R u7 Z723 7)⟩,Z1977,Z3417,(R (R Z4915 u20 20) u84 84)⟩,⟨Z1076,(R u62 Z2356 62),Z3715,(R (R Z5122 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z5170 u20 20) u84 84) u124 124),(R u1 Z12 1),(R u1 Z12 1)⟩,(R u71 Z1161 71),Z2458,Z3824⟩,⟨⟨Z270,(R Z5511 u106 106),Z270,Z270⟩,Z1581,(R u117 Z2758 117),(R (R (R Z4150 u20 20) u84 84) u106 106)⟩,⟨⟨Z551,(R (R Z5840 u112 112) u120 120),Z551,Z551⟩,(R u100 Z1850 100),(R u121 (R u107 Z3058 107) 121),Z4627⟩,⟨⟨Z778,Z7189,Z778,Z778⟩,(R u71 Z2023 71),Z3505,Z4983⟩⟩,⟨⟨⟨(R u65 Z31 65),Z5222,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u121 (R u90 Z1265 90) 121),(R u121 (R u117 Z2550 117) 121),Z3864⟩,⟨⟨(R u71 Z326 71),(R Z5566 u112 112),(R u71 Z326 71),(R u71 Z326 71)⟩,(R (R Z1632 u28 28) u64 64),(R u126 (R u117 Z2806 117) 126),(R (R (R Z4183 u20 20) u84 84) u124 124)⟩,⟨⟨Z644,Z6785,Z644,Z644⟩,(R Z1897 u53 53),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R (R (R Z4760 u20 20) u76 76) u84 84)⟩,⟨⟨(R u90 (R u82 Z895 82) 90),(R (R Z7444 u28 28) u31 31),(R u90 (R u82 Z895 82) 90),(R u90 (R u82 Z895 82) 90)⟩,Z2145,Z3615,(R (R Z5060 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5262,(R u65 Z68 65),(R u65 Z68 65)⟩,(R (R Z1366 u28 28) u31 31),Z2632,(R Z3895 u76 76)⟩,⟨⟨(R u7 Z344 7),(R (R Z5710 u106 106) u112 112),(R u7 Z344 7),(R u7 Z344 7)⟩,(R u65 Z1692 65),Z2890,(R Z4244 u120 120)⟩,⟨⟨Z693,Z6890,Z693,Z693⟩,Z1948,Z3372,(R (R Z4823 u76 76) u120 120)⟩,⟨⟨(R Z967 u84 84),(R Z7650 u28 28),(R Z967 u84 84),(R Z967 u84 84)⟩,(R Z2319 u61 61),Z3672,(R (R (R Z5105 u20 20) u84 84) u106 106)⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z5418,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,(R (R Z1471 u31 31) u61 61),Z2660,Z4064⟩,⟨⟨Z444,(R Z5762 u106 106),Z444,Z444⟩,(R u100 Z1751 100),(R u121 Z2956 121),(R Z4525 u112 112)⟩,⟨⟨(R u71 Z740 71),(R Z6999 u28 28),(R u71 Z740 71),(R u71 Z740 71)⟩,(R u7 Z1987 7),Z3427,Z4923⟩,⟨(R Z1101 u18 18),(R u62 Z2364 62),Z3754,(R (R Z5140 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R (R Z5176 u20 20) u84 84) u112 112) u124 124),(R u1 Z16 1),(R u1 Z16 1)⟩,(R u71 Z1169 71),(R (R Z2480 u44 44) u64 64),Z3829⟩,⟨⟨Z293,(R Z5532 u106 106),Z293,Z293⟩,Z1590,(R (R u117 Z2767 117) u125 125),(R (R Z4160 u20 20) u84 84)⟩,⟨⟨Z599,Z6713,Z599,Z599⟩,(R u108 (R u100 Z1855 100) 108),(R (R Z3093 u28 28) u64 64),(R (R Z4668 u112 112) u124 124)⟩,⟨⟨(R (R Z805 u72 72) u76 76),Z7201,(R (R Z805 u72 72) u76 76),(R (R Z805 u72 72) u76 76)⟩,(R Z2052 u36 36),Z3531,(R Z5005 u112 112)⟩⟩,⟨⟨⟨Z35,(R Z5228 u112 112),Z35,Z35⟩,(R u121 Z1274 121),(R Z2582 u18 18),Z3874⟩,⟨⟨(R u71 Z330 71),(R Z5601 u112 112),(R u71 Z330 71),(R u71 Z330 71)⟩,Z1640,Z2825,Z4209⟩,⟨⟨Z652,Z6791,Z652,Z652⟩,(R u117 Z1903 117),Z3322,(R (R (R (R Z4765 u20 20) u76 76) u84 84) u120 120)⟩,⟨⟨(R u90 (R u82 Z910 82) 90),(R Z7452 u28 28),(R u90 (R u82 Z910 82) 90),(R u90 (R u82 Z910 82) 90)⟩,(R u108 (R u107 Z2219 107) 108),Z3619,(R (R (R Z5066 u20 20) u84 84) u112 112)⟩⟩,⟨⟨⟨Z88,(R (R Z5270 u106 106) u112 112),Z88,Z88⟩,Z1385,Z2644,(R (R (R Z3980 u20 20) u76 76) u84 84)⟩,⟨⟨(R u1 Z398 1),(R Z5725 u112 112),(R u1 Z398 1),(R u1 Z398 1)⟩,(R u65 Z1703 65),(R Z2900 u64 64),Z4340⟩,⟨⟨(R Z703 u94 94),Z6894,(R Z703 u94 94),(R Z703 u94 94)⟩,Z1957,Z3382,(R (R Z4904 u20 20) u84 84)⟩,⟨⟨(R u117 Z1053 117),(R Z7743 u28 28),(R u117 Z1053 117),(R u117 Z1053 117)⟩,(R Z2342 u125 125),Z3691,(R (R Z5110 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5454 u106 106),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,(R (R Z1495 u94 94) u125 125),Z2665,(R Z4111 u120 120)⟩,⟨⟨(R u90 Z472 90),(R (R Z5768 u106 106) u112 112),(R u90 Z472 90),(R u90 Z472 90)⟩,Z1765,(R u121 Z2963 121),(R Z4541 u120 120)⟩,⟨⟨(R u71 Z748 71),Z7050,(R u71 Z748 71),(R u71 Z748 71)⟩,(R u7 Z1995 7),Z3443,Z4931⟩,⟨(R u82 Z1108 82),(R u126 Z2382 126),Z3759,(R (R (R Z5145 u20 20) u84 84) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z5184 u20 20) u84 84) u120 120),(R u65 Z20 65),(R u65 Z20 65)⟩,(R u71 Z1175 71),(R u57 Z2516 57),Z3840⟩,⟨⟨(R u7 Z304 7),(R Z5539 u120 120),(R u7 Z304 7),(R u7 Z304 7)⟩,(R Z1602 u127 127),Z2772,(R (R Z4168 u20 20) u84 84)⟩,⟨⟨Z625,Z6745,Z625,Z625⟩,(R u108 (R u100 Z1861 100) 108),(R u62 Z3193 62),(R (R Z4724 u120 120) u124 124)⟩,⟨⟨(R u1 Z823 1),(R Z7254 u28 28),(R u1 Z823 1),(R u1 Z823 1)⟩,(R (R (R Z2080 u72 72) u112 112) u120 120),Z3579,(R (R Z5019 u106 106) u124 124)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5237 u106 106),(R u1 Z40 1),(R u1 Z40 1)⟩,(R u121 Z1280 121),(R u82 Z2590 82),Z3878⟩,⟨⟨(R u7 Z335 7),(R (R Z5614 u106 106) u120 120),(R u7 Z335 7),(R u7 Z335 7)⟩,Z1650,(R Z2848 u53 53),(R Z4216 u106 106)⟩,⟨⟨Z663,(R Z6845 u28 28),Z663,Z663⟩,Z1919,Z3337,(R (R Z4777 u76 76) u112 112)⟩,⟨⟨(R Z938 u20 20),(R Z7589 u28 28),(R Z938 u20 20),(R Z938 u20 20)⟩,(R u108 (R u107 Z2224 107) 108),Z3645,(R (R (R Z5071 u20 20) u84 84) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5287,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1390,Z2649,(R (R Z4010 u76 76) u106 106)⟩,⟨⟨(R u65 Z422 65),(R Z5732 u112 112),(R u65 Z422 65),(R u65 Z422 65)⟩,Z1717,(R u57 Z2939 57),Z4379⟩,⟨⟨(R u7 Z710 7),Z6899,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1973,Z3388,(R (R Z4910 u20 20) u84 84)⟩,⟨(R u117 Z1062 117),(R Z2347 u125 125),Z3708,(R (R (R Z5117 u20 20) u84 84) u106 106)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5461 u120 120),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,(R u62 Z1504 62),Z2671,(R (R Z4130 u20 20) u84 84)⟩,⟨⟨Z514,(R (R Z5776 u106 106) u120 120),Z514,Z514⟩,(R Z1791 u43 43),(R u62 (R u57 Z2971 57) 62),(R (R Z4564 u106 106) u112 112)⟩,⟨⟨Z762,(R Z7073 u31 31),Z762,Z762⟩,(R u71 Z2010 71),Z3452,(R Z4963 u120 120)⟩,⟨Z1129,Z2403,Z3775,(R (R (R Z5151 u20 20) u84 84) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5166 u20 20) u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,(R u7 Z1145 7),(R u107 Z2438 107),Z3799⟩,⟨⟨Z267,(R Z5488 u112 112),Z267,Z267⟩,(R u62 Z1520 62),(R u117 Z2746 117),(R (R Z4138 u20 20) u84 84)⟩,⟨⟨(R Z540 u76 76),(R (R Z5821 u112 112) u124 124),(R Z540 u76 76),(R Z540 u76 76)⟩,(R u107 Z1805 107),(R u63 (R u57 Z3029 57) 63),(R (R Z4582 u106 106) u124 124)⟩,⟨⟨Z772,Z7080,Z772,Z772⟩,(R u71 Z2019 71),Z3500,Z4973⟩⟩,⟨⟨⟨(R u65 Z28 65),Z5214,(R u65 Z28 65),(R u65 Z28 65)⟩,(R (R (R Z1231 u72 72) u84 84) u120 120),(R u121 (R u117 Z2544 117) 121),Z3861⟩,⟨⟨(R u7 Z317 7),(R (R Z5549 u106 106) u124 124),(R u7 Z317 7),(R u7 Z317 7)⟩,(R (R (R Z1628 u28 28) u31 31) u64 64),(R u62 Z2790 62),(R (R (R Z4179 u20 20) u84 84) u120 120)⟩,⟨⟨Z635,Z6761,Z635,Z635⟩,Z1871,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R (R Z4755 u20 20) u76 76) u84 84)⟩,⟨⟨(R u65 Z849 65),(R Z7333 u28 28),(R u65 Z849 65),(R u65 Z849 65)⟩,(R u121 (R u107 Z2125 107) 121),Z3603,(R Z5044 u120 120)⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),(R Z5258 u106 106),(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,(R (R Z1362 u28 28) u31 31),Z2619,Z3883⟩,⟨⟨(R u7 Z341 7),(R (R Z5635 u112 112) u120 120),(R u7 Z341 7),(R u7 Z341 7)⟩,(R u1 Z1663 1),Z2884,Z4231⟩,⟨⟨Z683,Z6886,Z683,Z683⟩,Z1936,Z3353,(R (R Z4816 u76 76) u106 106)⟩,⟨⟨Z958,(R Z7595 u28 28),Z958,Z958⟩,Z2310,Z3663,(R (R (R Z5099 u20 20) u84 84) u120 120)⟩⟩,⟨⟨⟨Z141,(R Z5301 u124 124),Z141,Z141⟩,Z1447,Z2657,(R (R Z4052 u20 20) u84 84)⟩,⟨⟨(R u65 Z431 65),(R Z5740 u120 120),(R u65 Z431 65),(R u65 Z431 65)⟩,(R u100 Z1741 100),(R u57 Z2947 57),Z4521⟩,⟨⟨(R u71 Z733 71),(R Z6972 u28 28),(R u71 Z733 71),(R u71 Z733 71)⟩,(R u7 Z1981 7),Z3422,(R (R Z4916 u20 20) u84 84)⟩,⟨Z1079,(R u62 Z2358 62),Z3733,(R (R (R Z5124 u20 20) u84 84) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R (R Z5172 u20 20) u84 84) u112 112),(R u1 Z13 1),(R u1 Z13 1)⟩,(R u71 Z1163 71),Z2463,Z3825⟩,⟨⟨Z290,Z5513,Z290,Z290⟩,Z1582,(R u117 Z2761 117),(R (R (R Z4151 u20 20) u84 84) u106 106)⟩,⟨⟨Z557,(R (R Z5845 u112 112) u124 124),Z557,Z557⟩,(R u100 Z1851 100),(R u121 Z3059 121),(R Z4639 u120 120)⟩,⟨⟨Z780,(R Z7192 u28 28),Z780,Z780⟩,Z2030,Z3506,(R Z4984 u112 112)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z5224,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u121 (R u90 Z1268 90) 121),(R u121 (R u117 Z2551 117) 121),Z3866⟩,⟨⟨(R u71 Z327 71),(R (R Z5569 u112 112) u120 120),(R u71 Z327 71),(R u71 Z327 71)⟩,Z1637,(R u126 (R u117 Z2807 117) 126),(R (R (R Z4184 u20 20) u84 84) u124 124)⟩,⟨⟨Z646,Z6786,Z646,Z646⟩,Z1899,(R (R (R (R Z3315 u112 112) u120 120) u124 124) u127 127),(R (R (R (R Z4761 u20 20) u76 76) u84 84) u112 112)⟩,⟨⟨(R u90 (R u82 Z899 82) 90),(R Z7446 u28 28),(R u90 (R u82 Z899 82) 90),(R u90 (R u82 Z899 82) 90)⟩,(R Z2157 u44 44),Z3616,(R (R Z5062 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z5263,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,Z1372,Z2637,(R (R Z3903 u20 20) u84 84)⟩,⟨⟨Z387,(R Z5712 u106 106),Z387,Z387⟩,(R u65 Z1694 65),Z2891,(R Z4248 u124 124)⟩,⟨⟨(R Z699 u94 94),(R Z6891 u28 28),(R Z699 u94 94),(R Z699 u94 94)⟩,Z1949,Z3373,(R Z4830 u76 76)⟩,⟨⟨Z969,(R Z7651 u28 28),Z969,Z969⟩,(R Z2320 u61 61),Z3675,(R (R Z5107 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z5420,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,(R Z1472 u61 61),Z2662,(R Z4084 u106 106)⟩,⟨⟨Z453,(R Z5763 u106 106),Z453,Z453⟩,(R u100 Z1754 100),(R u121 Z2957 121),(R Z4527 u112 112)⟩,⟨⟨(R u71 Z742 71),Z7040,(R u71 Z742 71),(R u71 Z742 71)⟩,(R u7 Z1990 7),Z3430,Z4924⟩,⟨(R Z1102 u18 18),(R u62 Z2365 62),Z3756,(R (R (R Z5141 u20 20) u84 84) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z5178 u20 20) u84 84),(R u1 Z17 1),(R u1 Z17 1)⟩,(R u71 Z1171 71),Z2507,Z3830⟩,⟨⟨(R Z294 u72 72),Z5534,(R Z294 u72 72),(R Z294 u72 72)⟩,Z1591,(R (R u117 Z2769 117) u125 125),(R (R (R Z4162 u20 20) u84 84) u112 112)⟩,⟨⟨Z609,Z6733,Z609,Z609⟩,(R u100 Z1857 100),(R (R (R Z3094 u28 28) u44 44) u64 64),(R Z4683 u120 120)⟩,⟨⟨(R (R (R Z806 u72 72) u76 76) u112 112),(R Z7217 u28 28),(R (R (R Z806 u72 72) u76 76) u112 112),(R (R (R Z806 u72 72) u76 76) u112 112)⟩,(R Z2053 u36 36),Z3545,Z5007⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5229,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u121 Z1276 121),(R Z2584 u18 18),Z3875⟩,⟨⟨(R u71 Z331 71),Z5603,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1641,(R u63 Z2830 63),Z4211⟩,⟨⟨Z653,(R Z6808 u28 28),Z653,Z653⟩,(R u117 Z1905 117),Z3323,(R (R (R (R Z4766 u20 20) u76 76) u84 84) u124 124)⟩,⟨⟨(R (R u82 Z913 82) u84 84),(R Z7568 u28 28),(R (R u82 Z913 82) u84 84),(R (R u82 Z913 82) u84 84)⟩,(R u108 (R u107 Z2220 107) 108),Z3620,(R (R Z5067 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z5275 u106 106) u124 124),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1386,Z2645,(R Z3990 u76 76)⟩,⟨⟨(R u65 Z415 65),Z5726,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u65 Z1704 65),(R Z2904 u64 64),(R Z4344 u112 112)⟩,⟨⟨(R Z704 u94 94),Z6895,(R Z704 u94 94),(R Z704 u94 94)⟩,Z1969,Z3384,(R (R Z4906 u20 20) u84 84)⟩,⟨⟨Z1054,(R Z7752 u28 28),Z1054,Z1054⟩,(R Z2344 u125 125),Z3692,(R (R (R Z5112 u20 20) u84 84) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5456,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R (R Z1496 u94 94) u125 125),Z2666,(R (R Z4122 u20 20) u84 84)⟩,⟨⟨(R u90 Z483 90),(R (R Z5769 u106 106) u112 112),(R u90 Z483 90),(R u90 Z483 90)⟩,(R (R Z1787 u36 36) u43 43),(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z4543 u120 120)⟩,⟨⟨(R u71 Z751 71),(R Z7059 u31 31),(R u71 Z751 71),(R u71 Z751 71)⟩,(R u7 Z1996 7),Z3445,(R Z4935 u124 124)⟩,⟨(R u82 Z1114 82),(R u126 Z2384 126),Z3760,(R (R (R Z5146 u20 20) u84 84) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z5185 u20 20) u84 84) u124 124),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1197,(R u121 Z2535 121),Z3854⟩,⟨⟨(R u7 Z305 7),(R Z5543 u106 106),(R u7 Z305 7),(R u7 Z305 7)⟩,(R Z1603 u127 127),(R u62 Z2783 62),(R (R Z4170 u20 20) u84 84)⟩,⟨⟨Z628,Z6751,Z628,Z628⟩,(R u108 (R u100 Z1862 100) 108),(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R (R Z4733 u20 20) u76 76) u84 84)⟩,⟨⟨(R u82 (R u65 Z840 65) 82),(R Z7255 u28 28),(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,Z2083,Z3589,(R Z5029 u112 112)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5239,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u90 (R u82 Z1322 82) 90),(R u82 Z2599 82),Z3879⟩,⟨⟨(R u7 Z336 7),(R Z5625 u112 112),(R u7 Z336 7),(R u7 Z336 7)⟩,Z1651,(R u117 Z2863 117),Z4223⟩,⟨⟨Z675,(R Z6846 u28 28),Z675,Z675⟩,Z1924,Z3339,(R Z4778 u76 76)⟩,⟨⟨(R Z940 u20 20),(R Z7590 u28 28),(R Z940 u20 20),(R Z940 u20 20)⟩,(R u108 (R u107 Z2225 107) 108),Z3647,(R (R (R Z5092 u20 20) u84 84) u106 106)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5289 u120 120),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1391,Z2651,(R Z4030 u76 76)⟩,⟨⟨(R u65 Z424 65),(R Z5733 u112 112),(R u65 Z424 65),(R u65 Z424 65)⟩,Z1729,(R u57 Z2940 57),(R Z4383 u106 106)⟩,⟨⟨(R u7 Z714 7),Z6900,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1974,Z3390,(R (R (R Z4911 u20 20) u84 84) u106 106)⟩,⟨(R u117 Z1064 117),Z2348,Z3710,(R (R Z5119 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5465 u106 106),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,(R u62 Z1509 62),Z2677,(R (R Z4132 u20 20) u84 84)⟩,⟨⟨(R Z515 u43 43),(R (R Z5777 u106 106) u124 124),(R Z515 u43 43),(R Z515 u43 43)⟩,(R u107 (R u100 Z1793 100) 107),Z3018,(R Z4567 u106 106)⟩,⟨⟨Z765,Z7074,Z765,Z765⟩,(R u71 Z2012 71),Z3469,Z4966⟩,⟨(R u7 Z1132 7),(R u63 Z2404 63),Z3776,(R (R (R Z5152 u20 20) u84 84) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5167 u20 20) u84 84),(R u1 Z6 1),(R u1 Z6 1)⟩,(R u7 Z1148 7),(R u107 Z2440 107),Z3818⟩,⟨⟨Z268,(R (R Z5491 u112 112) u120 120),Z268,Z268⟩,(R Z1521 u26 26),(R u117 Z2751 117),(R (R Z4139 u20 20) u84 84)⟩,⟨⟨Z547,(R Z5825 u120 120),Z547,Z547⟩,(R u108 (R u100 Z1846 100) 108),(R u63 (R u57 Z3031 57) 63),(R (R Z4584 u106 106) u124 124)⟩,⟨⟨Z774,(R Z7097 u28 28),Z774,Z774⟩,(R u71 Z2021 71),Z3501,(R Z4976 u120 120)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z5215 u112 112),(R u65 Z29 65),(R u65 Z29 65)⟩,(R (R (R Z1233 u72 72) u84 84) u120 120),(R u121 Z2547 121),Z3862⟩,⟨⟨(R u71 Z324 71),Z5560,(R u71 Z324 71),(R u71 Z324 71)⟩,(R (R (R Z1629 u28 28) u31 31) u64 64),(R u62 Z2792 62),(R (R (R Z4180 u20 20) u84 84) u120 120)⟩,⟨⟨Z638,Z6780,Z638,Z638⟩,Z1893,(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R (R (R Z4757 u20 20) u76 76) u84 84)⟩,⟨⟨(R u65 Z851 65),(R Z7356 u28 28),(R u65 Z851 65),(R u65 Z851 65)⟩,(R u121 Z2126 121),Z3613,(R (R Z5058 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5260,(R u65 Z66 65),(R u65 Z66 65)⟩,(R (R Z1363 u28 28) u31 31),Z2620,Z3885⟩,⟨⟨(R u7 Z342 7),(R Z5640 u120 120),(R u7 Z342 7),(R u7 Z342 7)⟩,(R u1 Z1666 1),Z2885,Z4232⟩,⟨⟨Z689,Z6888,Z689,Z689⟩,Z1937,Z3355,(R Z4818 u76 76)⟩,⟨⟨(R Z964 u84 84),(R Z7596 u28 28),(R Z964 u84 84),(R Z964 u84 84)⟩,(R Z2316 u61 61),Z3665,(R (R (R Z5100 u20 20) u84 84) u124 124)⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z5304 u120 120),(R Z163 u36 36),(R Z163 u36 36)⟩,(R (R Z1469 u31 31) u61 61),Z2658,Z4055⟩,⟨⟨Z436,(R Z5744 u120 120),Z436,Z436⟩,Z1744,(R (R u57 Z2948 57) u61 61),Z4523⟩,⟨⟨(R u71 Z736 71),(R Z6993 u28 28),(R u71 Z736 71),(R u71 Z736 71)⟩,(R u7 Z1984 7),Z3424,(R (R (R Z4918 u20 20) u84 84) u120 120)⟩,⟨(R Z1098 u18 18),(R u62 Z2360 62),Z3735,(R (R (R Z5125 u20 20) u84 84) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R (R Z5173 u20 20) u84 84) u112 112),(R u1 Z14 1),(R u1 Z14 1)⟩,(R u71 Z1165 71),(R (R Z2475 u44 44) u64 64),Z3826⟩,⟨⟨Z291,(R Z5514 u112 112),Z291,Z291⟩,Z1584,(R u117 Z2764 117),(R (R Z4158 u20 20) u84 84)⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R Z5854 u120 120),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,(R u108 (R u100 Z1852 100) 108),(R u121 (R u107 Z3060 107) 121),(R Z4644 u124 124)⟩,⟨⟨Z783,Z7195,Z783,Z783⟩,Z2032,Z3519,Z4985⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5225 u106 106),(R u65 Z33 65),(R u65 Z33 65)⟩,(R u121 (R u90 Z1270 90) 121),Z2560,Z3868⟩,⟨⟨(R u71 Z328 71),(R Z5574 u120 120),(R u71 Z328 71),(R u71 Z328 71)⟩,Z1638,(R u126 Z2815 126),Z4196⟩,⟨⟨Z647,Z6788,Z647,Z647⟩,(R u117 Z1900 117),Z3318,(R (R (R Z4762 u20 20) u76 76) u84 84)⟩,⟨⟨(R u90 (R u82 Z907 82) 90),(R Z7450 u28 28),(R u90 (R u82 Z907 82) 90),(R u90 (R u82 Z907 82) 90)⟩,(R Z2159 u44 44),Z3617,(R (R (R Z5063 u20 20) u84 84) u106 106)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5265 u120 120),(R u65 Z70 65),(R u65 Z70 65)⟩,Z1373,Z2640,(R Z3967 u124 124)⟩,⟨⟨(R u1 Z389 1),(R (R Z5714 u106 106) u120 120),(R u1 Z389 1),(R u1 Z389 1)⟩,(R u65 Z1695 65),Z2897,Z4328⟩,⟨⟨(R Z701 u94 94),(R Z6892 u31 31),(R Z701 u94 94),(R Z701 u94 94)⟩,Z1951,Z3375,(R (R Z4876 u76 76) u112 112)⟩,⟨⟨Z1023,(R (R Z7734 u28 28) u31 31),Z1023,Z1023⟩,Z2330,Z3677,(R (R (R Z5108 u20 20) u84 84) u112 112)⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),(R Z5421 u106 106),(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,Z1485,Z2663,(R Z4096 u112 112)⟩,⟨⟨(R Z461 u26 26),(R (R Z5765 u106 106) u120 120),(R Z461 u26 26),(R Z461 u26 26)⟩,Z1757,(R u121 Z2961 121),(R Z4528 u112 112)⟩,⟨⟨(R u71 Z745 71),Z7042,(R u71 Z745 71),(R u71 Z745 71)⟩,(R u7 Z1992 7),Z3437,Z4929⟩,⟨(R u82 Z1103 82),(R u62 Z2367 62),Z3757,(R (R Z5142 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z5180 u20 20) u84 84) u120 120),(R u1 Z18 1),(R u1 Z18 1)⟩,(R u71 Z1172 71),(R u57 Z2509 57),Z3833⟩,⟨⟨(R Z295 u72 72),(R Z5535 u112 112),(R Z295 u72 72),(R Z295 u72 72)⟩,Z1600,(R (R u117 Z2770 117) u125 125),(R (R (R Z4163 u20 20) u84 84) u112 112)⟩,⟨⟨Z620,Z6737,Z620,Z620⟩,(R u108 (R u100 Z1858 100) 108),(R u62 Z3191 62),(R Z4688 u124 124)⟩,⟨⟨(R (R (R Z809 u72 72) u76 76) u112 112),(R (R Z7248 u28 28) u31 31),(R (R (R Z809 u72 72) u76 76) u112 112),(R (R (R Z809 u72 72) u76 76) u112 112)⟩,(R Z2055 u36 36),Z3550,(R (R Z5014 u106 106) u112 112)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5232 u120 120),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u121 Z1277 121),(R Z2585 u18 18),Z3876⟩,⟨⟨(R u71 Z332 71),(R Z5605 u120 120),(R u71 Z332 71),(R u71 Z332 71)⟩,Z1642,(R u63 Z2833 63),Z4212⟩,⟨⟨Z654,(R (R Z6839 u28 28) u31 31),Z654,Z654⟩,(R u117 Z1911 117),Z3326,(R Z4773 u76 76)⟩,⟨⟨Z917,(R Z7578 u28 28),Z917,Z917⟩,(R u108 (R u107 Z2221 107) 108),Z3642,(R (R Z5068 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5285 u112 112),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1388,Z2646,(R Z3992 u76 76)⟩,⟨⟨(R u65 Z418 65),Z5727,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1706,(R u57 Z2933 57),Z4348⟩,⟨⟨Z705,Z6896,Z705,Z705⟩,Z1971,Z3385,(R (R Z4907 u20 20) u84 84)⟩,⟨⟨(R u117 Z1056 117),(R Z7753 u28 28),(R u117 Z1056 117),(R u117 Z1056 117)⟩,(R Z2345 u125 125),Z3696,(R (R (R Z5113 u20 20) u84 84) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5457 u112 112),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R (R Z1497 u94 94) u125 125),Z2667,(R (R Z4123 u20 20) u84 84)⟩,⟨⟨(R (R Z488 u76 76) u106 106),(R (R (R Z5771 u106 106) u112 112) u120 120),(R (R Z488 u76 76) u106 106),(R (R Z488 u76 76) u106 106)⟩,(R Z1788 u36 36),(R u62 (R u57 Z2966 57) 62),(R Z4548 u124 124)⟩,⟨⟨Z758,Z7069,Z758,Z758⟩,(R u7 Z1997 7),Z3447,Z4952⟩,⟨(R u82 Z1121 82),(R u126 Z2394 126),Z3762,(R (R (R Z5149 u20 20) u84 84) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R (R Z5190 u20 20) u84 84) u120 120) u124 124),(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1205 u20 20),(R u121 (R u117 Z2538 117) 121),Z3858⟩,⟨⟨(R u7 Z306 7),(R (R Z5544 u106 106) u112 112),(R u7 Z306 7),(R u7 Z306 7)⟩,(R Z1604 u127 127),(R u62 Z2786 62),(R (R Z4171 u20 20) u84 84)⟩,⟨⟨Z629,Z6753,Z629,Z629⟩,(R u100 Z1863 100),(R u126 Z3202 126),(R Z4743 u76 76)⟩,⟨⟨(R u82 (R u65 Z843 65) 82),(R Z7256 u28 28),(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,(R u57 Z2089 57),Z3591,Z5030⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5240 u112 112),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u90 (R u82 Z1328 82) 90),(R u82 Z2602 82),Z3880⟩,⟨⟨(R u7 Z338 7),Z5626,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1652,(R u117 Z2864 117),Z4224⟩,⟨⟨Z677,(R Z6847 u28 28),Z677,Z677⟩,Z1925,Z3341,(R Z4779 u76 76)⟩,⟨⟨(R Z941 u20 20),(R Z7591 u28 28),(R Z941 u20 20),(R Z941 u20 20)⟩,(R u107 Z2230 107),Z3649,(R (R Z5094 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z5295 u112 112) u120 120),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1392,Z2652,(R (R Z4042 u76 76) u124 124)⟩,⟨⟨(R u65 Z427 65),(R (R Z5735 u112 112) u120 120),(R u65 Z427 65),(R u65 Z427 65)⟩,Z1730,(R u57 Z2941 57),Z4399⟩,⟨⟨(R u7 Z716 7),(R Z6923 u31 31),(R u7 Z716 7),(R u7 Z716 7)⟩,Z1975,Z3413,(R (R Z4913 u20 20) u84 84)⟩,⟨(R u117 Z1067 117),(R u62 Z2351 62),Z3712,(R (R (R Z5120 u20 20) u84 84) u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z5466 u106 106) u112 112),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,(R u62 Z1510 62),(R (R Z2691 u20 20) u36 36),(R (R Z4134 u20 20) u84 84)⟩,⟨⟨(R Z518 u43 43),(R (R (R Z5786 u106 106) u120 120) u124 124),(R Z518 u43 43),(R Z518 u43 43)⟩,(R u107 (R u100 Z1796 100) 107),(R u63 (R u57 Z3019 57) 63),(R Z4568 u106 106)⟩,⟨⟨Z768,Z7075,Z768,Z768⟩,(R u71 Z2013 71),Z3471,(R Z4969 u106 106)⟩,⟨(R u7 Z1135 7),(R u63 Z2409 63),Z3778,(R (R (R (R Z5154 u20 20) u84 84) u106 106) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z5169 u20 20) u84 84) u120 120),(R u1 Z7 1),(R u1 Z7 1)⟩,(R u71 Z1158 71),(R (R Z2451 u112 112) u127 127),Z3823⟩,⟨⟨Z269,Z5510,Z269,Z269⟩,Z1580,(R u117 Z2755 117),(R (R Z4147 u20 20) u84 84)⟩,⟨⟨Z548,(R Z5830 u124 124),Z548,Z548⟩,(R u108 (R u100 Z1849 100) 108),(R u57 Z3033 57),(R Z4624 u112 112)⟩,⟨⟨Z777,Z7158,Z777,Z777⟩,(R u71 Z2022 71),Z3503,(R Z4981 u106 106)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z5219 u120 120),(R u65 Z30 65),(R u65 Z30 65)⟩,(R u57 Z1248 57),(R u121 Z2548 121),Z3863⟩,⟨⟨(R u71 Z325 71),(R Z5563 u120 120),(R u71 Z325 71),(R u71 Z325 71)⟩,(R (R (R Z1631 u28 28) u31 31) u64 64),(R u126 (R u117 Z2803 117) 126),(R (R (R Z4182 u20 20) u84 84) u124 124)⟩,⟨⟨Z641,(R Z6783 u28 28),Z641,Z641⟩,(R Z1894 u53 53),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R (R (R (R Z4758 u20 20) u76 76) u84 84) u106 106)⟩,⟨⟨(R u65 Z853 65),(R Z7413 u28 28),(R u65 Z853 65),(R u65 Z853 65)⟩,(R u121 Z2128 121),Z3614,(R (R Z5059 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),(R Z5261 u112 112),(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,(R (R Z1364 u28 28) u31 31),Z2623,Z3886⟩,⟨⟨(R u7 Z343 7),(R Z5709 u106 106),(R u7 Z343 7),(R u7 Z343 7)⟩,(R u1 Z1672 1),Z2888,(R Z4243 u120 120)⟩,⟨⟨Z691,Z6889,Z691,Z691⟩,Z1945,Z3359,(R Z4821 u76 76)⟩,⟨⟨(R Z966 u84 84),(R Z7645 u28 28),(R Z966 u84 84),(R Z966 u84 84)⟩,(R Z2318 u61 61),Z3670,(R (R Z5104 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R (R Z5310 u120 120) u124 124),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,(R (R Z1470 u31 31) u61 61),Z2659,Z4056⟩,⟨⟨Z440,(R (R Z5761 u106 106) u112 112),Z440,Z440⟩,(R u100 Z1750 100),(R u121 Z2955 121),Z4524⟩,⟨⟨(R u71 Z739 71),(R Z6995 u28 28),(R u71 Z739 71),(R u71 Z739 71)⟩,(R u7 Z1986 7),Z3425,(R (R (R Z4919 u20 20) u84 84) u124 124)⟩,⟨Z1100,(R u62 Z2362 62),Z3739,(R (R (R Z5138 u20 20) u84 84) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R (R Z5175 u20 20) u84 84) u112 112) u120 120),(R u1 Z15 1),(R u1 Z15 1)⟩,(R u71 Z1167 71),(R (R Z2477 u44 44) u64 64),Z3828⟩,⟨⟨Z292,Z5515,Z292,Z292⟩,Z1585,(R (R u117 Z2766 117) u125 125),(R (R Z4159 u20 20) u84 84)⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R (R Z5860 u120 120) u124 124),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,(R u108 (R u100 Z1853 100) 108),(R (R Z3092 u44 44) u64 64),(R Z4652 u112 112)⟩,⟨⟨Z787,Z7199,Z787,Z787⟩,Z2044,Z3528,(R Z5002 u106 106)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z5227,(R u65 Z34 65),(R u65 Z34 65)⟩,(R u121 (R u90 Z1271 90) 121),Z2581,Z3873⟩,⟨⟨(R u71 Z329 71),Z5600,(R u71 Z329 71),(R u71 Z329 71)⟩,Z1639,(R u126 Z2818 126),Z4199⟩,⟨⟨Z649,Z6790,Z649,Z649⟩,Z1902,Z3319,(R (R (R Z4763 u20 20) u76 76) u84 84)⟩,⟨⟨(R u90 (R u82 Z908 82) 90),(R Z7451 u28 28),(R u90 (R u82 Z908 82) 90),(R u90 (R u82 Z908 82) 90)⟩,(R Z2162 u44 44),Z3618,(R (R Z5065 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),(R Z5269 u106 106),(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,Z1375,Z2642,(R (R (R Z3978 u20 20) u76 76) u84 84)⟩,⟨⟨(R u1 Z392 1),(R (R Z5715 u106 106) u124 124),(R u1 Z392 1),(R u1 Z392 1)⟩,(R u65 Z1698 65),(R Z2899 u64 64),(R Z4332 u106 106)⟩,⟨⟨(R Z702 u94 94),Z6893,(R Z702 u94 94),(R Z702 u94 94)⟩,Z1954,Z3380,(R (R Z4891 u76 76) u120 120)⟩,⟨⟨(R Z1046 u53 53),(R (R Z7739 u28 28) u31 31),(R Z1046 u53 53),(R Z1046 u53 53)⟩,Z2336,Z3689,(R (R Z5109 u20 20) u84 84)⟩⟩,⟨⟨⟨Z194,Z5432,Z194,Z194⟩,Z1487,Z2664,Z4100⟩,⟨⟨(R Z465 u26 26),(R (R Z5766 u106 106) u124 124),(R Z465 u26 26),(R Z465 u26 26)⟩,(R Z1763 u106 106),(R u121 Z2962 121),Z4532⟩,⟨⟨(R u71 Z746 71),(R Z7043 u28 28),(R u71 Z746 71),(R u71 Z746 71)⟩,(R u7 Z1993 7),Z3441,(R Z4930 u112 112)⟩,⟨Z1105,(R u62 Z2368 62),Z3758,(R (R Z5143 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z5181 u20 20) u84 84) u124 124),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u71 Z1174 71),(R u57 Z2515 57),Z3835⟩,⟨⟨(R Z296 u72 72),Z5537,(R Z296 u72 72),(R Z296 u72 72)⟩,(R Z1601 u127 127),(R (R u117 Z2771 117) u125 125),(R (R Z4167 u20 20) u84 84)⟩,⟨⟨Z621,(R Z6738 u28 28),Z621,Z621⟩,(R u108 (R u100 Z1859 100) 108),(R u62 Z3192 62),(R Z4704 u124 124)⟩,⟨⟨Z811,(R Z7250 u28 28),Z811,Z811⟩,(R u100 Z2057 100),Z3572,(R Z5015 u106 106)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5236,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u121 Z1279 121),(R Z2586 u18 18),Z3877⟩,⟨⟨(R (R u71 Z333 71) u72 72),(R Z5611 u106 106),(R (R u71 Z333 71) u72 72),(R (R u71 Z333 71) u72 72)⟩,Z1649,(R u63 Z2843 63),(R Z4215 u106 106)⟩,⟨⟨Z657,(R Z6841 u28 28),Z657,Z657⟩,(R u117 Z1914 117),Z3335,(R Z4776 u76 76)⟩,⟨⟨Z935,(R (R Z7588 u28 28) u31 31),Z935,Z935⟩,(R u108 (R u107 Z2222 107) 108),Z3644,(R (R (R Z5070 u20 20) u84 84) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5286,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1389,Z2647,(R Z3994 u76 76)⟩,⟨⟨(R u65 Z421 65),(R Z5729 u120 120),(R u65 Z421 65),(R u65 Z421 65)⟩,Z1712,(R u57 Z2937 57),(R Z4362 u124 124)⟩,⟨⟨(R u7 Z707 7),Z6898,(R u7 Z707 7),(R u7 Z707 7)⟩,Z1972,Z3386,(R (R Z4908 u20 20) u84 84)⟩,⟨⟨(R u117 Z1058 117),(R Z7768 u28 28),(R u117 Z1058 117),(R u117 Z1058 117)⟩,(R Z2346 u125 125),Z3707,(R (R Z5116 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5459,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R (R Z1498 u94 94) u125 125),Z2668,(R (R Z4124 u20 20) u84 84)⟩,⟨⟨Z493,(R (R (R Z5772 u106 106) u112 112) u124 124),Z493,Z493⟩,(R (R Z1790 u36 36) u43 43),(R u62 (R u57 Z2970 57) 62),(R Z4560 u106 106)⟩,⟨⟨Z761,(R Z7072 u28 28),Z761,Z761⟩,(R u71 Z2007 71),Z3449,Z4953⟩,⟨(R Z1126 u94 94),Z2401,Z3763,(R (R (R (R Z5150 u20 20) u84 84) u106 106) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5211,(R u65 Z24 65),(R u65 Z24 65)⟩,(R Z1207 u20 20),(R u121 Z2541 121),Z3859⟩,⟨⟨(R u7 Z315 7),(R Z5546 u106 106),(R u7 Z315 7),(R u7 Z315 7)⟩,(R Z1605 u127 127),(R u62 Z2787 62),(R (R (R Z4177 u20 20) u84 84) u120 120)⟩,⟨⟨Z631,(R Z6754 u28 28),Z631,Z631⟩,(R u108 (R u100 Z1864 100) 108),(R u126 Z3207 126),(R (R (R Z4751 u20 20) u76 76) u84 84)⟩,⟨⟨(R u82 (R u65 Z845 65) 82),(R Z7298 u31 31),(R u82 (R u65 Z845 65) 82),(R u82 (R u65 Z845 65) 82)⟩,(R u121 (R u107 Z2121 107) 121),Z3596,(R Z5036 u112 112)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5241,(R u65 Z62 65),(R u65 Z62 65)⟩,(R (R (R u90 Z1337 90) u94 94) u122 122),(R Z2607 u122 122),Z3881⟩,⟨⟨(R u7 Z339 7),(R Z5629 u120 120),(R u7 Z339 7),(R u7 Z339 7)⟩,(R Z1653 u94 94),(R (R Z2876 u120 120) u127 127),(R Z4227 u112 112)⟩,⟨⟨Z679,Z6884,Z679,Z679⟩,Z1928,Z3351,(R (R Z4781 u76 76) u120 120)⟩,⟨⟨(R Z942 u20 20),(R Z7592 u28 28),(R Z942 u20 20),(R Z942 u20 20)⟩,(R u107 Z2241 107),Z3651,(R (R (R Z5095 u20 20) u84 84) u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z5296 u112 112) u124 124),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u90 Z1421 90),Z2655,(R (R Z4050 u20 20) u84 84)⟩,⟨⟨(R u65 Z428 65),(R (R Z5736 u112 112) u124 124),(R u65 Z428 65),(R u65 Z428 65)⟩,Z1732,(R u57 Z2945 57),(R Z4411 u120 120)⟩,⟨⟨(R u7 Z720 7),(R Z6937 u31 31),(R u7 Z720 7),(R u7 Z720 7)⟩,Z1976,Z3415,(R (R (R Z4914 u20 20) u84 84) u112 112)⟩,⟨Z1070,(R u62 Z2354 62),Z3713,(R (R Z5121 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5467 u106 106),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,(R u62 Z1515 62),(R u100 Z2695 100),(R (R Z4135 u20 20) u84 84)⟩,⟨⟨(R Z519 u43 43),(R Z5817 u112 112),(R Z519 u43 43),(R Z519 u43 43)⟩,(R u100 Z1797 100),(R u57 Z3020 57),(R Z4570 u106 106)⟩,⟨⟨Z770,Z7077,Z770,Z770⟩,(R u71 Z2016 71),Z3472,Z4971⟩,⟨(R u7 Z1139 7),(R u63 Z2411 63),Z3782,(R (R (R (R Z5155 u20 20) u84 84) u106 106) u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18723 ok18723)
