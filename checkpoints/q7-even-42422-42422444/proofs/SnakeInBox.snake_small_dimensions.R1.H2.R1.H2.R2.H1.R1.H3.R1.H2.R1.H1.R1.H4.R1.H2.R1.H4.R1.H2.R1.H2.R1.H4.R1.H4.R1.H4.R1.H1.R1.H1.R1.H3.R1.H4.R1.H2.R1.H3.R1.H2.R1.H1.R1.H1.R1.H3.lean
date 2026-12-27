import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s34990 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539301) (lf 999880487445200916) (lf 57349)) (node (lf 1515685) (lf 8265105209906579554348) (lf 1515685) (lf 1515685)) (node (lf 114362766885004) (lf 123151745450056) (lf 114362766885004) (lf 114362766885004)) (node (lf 62129856929839) (lf 1130500274633703462) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 352267) (lf 1026915282100977708) (lf 936857579513495574) (lf 352267)) (node (lf 62125695672337) (lf 1008905279020630068) (lf 62125695672337) (lf 62125695672337)) (node (lf 48934106488855) (lf 8855419057754612645974) (lf 48934106488855) (lf 48934106488855)) (node (lf 9224480056518695862450) (lf 1103503967650562116) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 12013707411) (lf 117653516124167) (lf 972881984257458214) (lf 12013707411)) (node (lf 136902151184567) (lf 1080963973643927606) (lf 136902151184567) (lf 136902151184567)) (node (lf 794709) (lf 1130496974085505032) (lf 794709) (lf 794709)) (node (lf 3260675) (lf 999873890375352328) (lf 3260675) (lf 3260675))) (node (node (lf 2885984291) (lf 1117024658043895920) (lf 8781623065464292442182) (lf 2885984291)) (node (lf 55530236715075) (lf 1035947767908483130) (lf 55530236715075) (lf 55530236715075)) (node (lf 1603336999258325028) (lf 134703328296982) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3424565) (lf 8191237149027105013768) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1597573) (lf 3408241) (lf 891813891221798932) (lf 1597573)) (node (lf 783720904639398026) (lf 9150593961442522431532) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14027448519) (lf 1053962166686400584) (lf 14027448519) (lf 14027448519)) (node (lf 131407411994831) (lf 138001058709546) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1417357) (lf 963869282075574283) (lf 972868784883023904) (lf 1417357)) (node (lf 132504104607917) (lf 9150566944242804670516) (lf 132504104607917) (lf 132504104607917)) (node (lf 1108004270019068102) (lf 8486511200076538052698) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 16712130775) (lf 1130534361910591562) (lf 16712130775) (lf 16712130775))) (node (node (lf 84023517546408279781031942) (lf 126452897726548) (lf 972881984928546864) (lf 84023517546408279781031942)) (node (lf 12685058221) (lf 8634085132875273601078) (lf 12685058221) (lf 12685058221)) (node (lf 122610245099727) (lf 1130522262853320712) (lf 122610245099727) (lf 122610245099727)) (node (lf 3195149) (lf 6493992579054663139336) (lf 3195149) (lf 3195149))) (node (node (lf 55528894341157) (lf 819749695013699628) (lf 55528894341157) (lf 55528894341157)) (node (lf 98531217821732469624815622) (lf 1117021358502264890) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040911047) (lf 1130500273828397082) (lf 16040911047) (lf 16040911047)) (node (lf 3408193) (lf 828743704692031500) (lf 3408193) (lf 3408193)))) (node (node (node (lf 2483134469) (lf 3187075) (lf 108856349032470) (lf 2483134469)) (node (lf 95119232770189) (lf 8633895980591412068404) (lf 95119232770189) (lf 95119232770189)) (node (lf 101553901350691461298454544) (lf 1117024657037197384) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 132507192107185) (lf 1130517867491098672) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1433735) (lf 1026920777309929479) (lf 909834881834975264) (lf 1433735)) (node (lf 12282388627) (lf 864791188308705334) (lf 12282388627) (lf 12282388627)) (node (lf 66526426865737) (lf 8855464099248444571744) (lf 66526426865737) (lf 66526426865737)) (node (lf 16711884985) (lf 7453115184498247565320) (lf 16711884985) (lf 16711884985))) (node (node (lf 10404368998033136959498) (lf 1035947767908483083) (lf 891820490707484740) (lf 10404368998033136959498)) (node (lf 106115691421881) (lf 981890277923356730) (lf 106115691421881) (lf 106115691421881)) (node (lf 53332287299617) (lf 1130511268005314572) (lf 53332287299617) (lf 53332287299617)) (node (lf 3195163) (lf 6494019600652427411464) (lf 3195163) (lf 3195163))) (node (node (lf 12148056197) (lf 1035922479140782124) (lf 12148056197) (lf 12148056197)) (node (lf 48933166964745) (lf 1053947873035190336) (lf 48933166964745) (lf 48933166964745)) (node (lf 2040049) (lf 16443179040) (lf 2040049) (lf 2040049)) (node (lf 3244363) (lf 828759097855049740) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1105927) (lf 126452897726475) (lf 891809487940616214) (lf 1105927)) (node (lf 7449468967) (lf 8412580087702768582708) (lf 7449468967) (lf 7449468967)) (node (lf 102157552558725185994768402) (lf 1080987063388209236) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 1666396739890462770) (lf 138003608961118) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 5436219409) (lf 131950455947322) (lf 855780697229885476) (lf 5436219409)) (node (lf 65424633159703) (lf 8855301946572114755638) (lf 65424633159703) (lf 65424633159703)) (node (lf 6376087579) (lf 9150666050922397696102) (lf 6376087579) (lf 6376087579)) (node (lf 25636552814) (lf 7969660047360073564168) (lf 25636552814) (lf 25636552814))) (node (node (lf 1302559) (lf 1080989262411497483) (lf 972886383914582086) (lf 1302559)) (node (lf 5570601027) (lf 117653516222522) (lf 5570601027) (lf 5570601027)) (node (lf 7181492323) (lf 1103489670777962516) (lf 7181492323) (lf 7181492323)) (node (lf 3244331) (lf 891813890416492552) (lf 3244331) (lf 3244331))) (node (node (lf 12282355879) (lf 981879282807144492) (lf 12282355879) (lf 12282355879)) (node (lf 14698504387) (lf 8486511185782886891584) (lf 14698504387) (lf 14698504387)) (node (lf 9224435015574619766954) (lf 1103478676735262756) (lf 9224435015574619766954) (lf 9224435015574619766954)) (node (lf 3424599) (lf 891794094777614356) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 286727) (lf 3457383) (lf 6494001592850987663380) (lf 286727)) (node (lf 1450121) (lf 8855401020266358947884) (lf 1450121) (lf 1450121)) (node (lf 1695823) (lf 131948912214088) (lf 1695823) (lf 1695823)) (node (lf 7584210991) (lf 1103489671985922086) (lf 7584210991) (lf 7584210991))) (node (node (lf 1400971) (lf 1053936879865249836) (lf 972891874627551254) (lf 1400971)) (node (lf 91882494649641645491191824) (lf 1080962874132299828) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 65426780905495) (lf 8634085150467459645526) (lf 65426780905495) (lf 65426780905495)) (node (lf 2023543) (lf 1103492972668338246) (lf 2023543) (lf 2023543))) (node (node (lf 945853788618653843) (lf 123154362794056) (lf 828759099868315690) (lf 945853788618653843)) (node (lf 16711622837) (lf 8486466144289054965814) (lf 16711622837) (lf 16711622837)) (node (lf 6510338139) (lf 138001058430984) (lf 6510338139) (lf 6510338139)) (node (lf 3326211) (lf 747672307484590088) (lf 3326211) (lf 3326211))) (node (node (lf 6644097059) (lf 7084360466799689891884) (lf 6644097059) (lf 6644097059)) (node (lf 55531042021381) (lf 1026943867054456890) (lf 55531042021381) (lf 55531042021381)) (node (lf 15906676933) (lf 138002265882646) (lf 15906676933) (lf 15906676933)) (node (lf 3359031) (lf 8191246156226359771144) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1204363) (lf 3539313) (lf 7305793440084505690132) (lf 1204363)) (node (lf 1053937981793255562) (lf 8634112148975479734316) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 14966972619) (lf 1053965465221333064) (lf 14966972619) (lf 14966972619)) (node (lf 8855513644349823500462) (lf 1130517867088445482) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 385055) (lf 1053941275965161479) (lf 936845484885409824) (lf 385055)) (node (lf 8855301943827497320592) (lf 8855446060660679245876) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 53332287348821) (lf 8486529214475047567450) (lf 53332287348821) (lf 53332287348821)) (node (lf 16577650871) (lf 1103512765085892696) (lf 16577650871) (lf 16577650871))) (node (node (lf 2214780937) (lf 131950455947348) (lf 7674737344151785357360) (lf 2214780937)) (node (lf 106115691372703) (lf 8634103147273783115830) (lf 106115691372703) (lf 106115691372703)) (node (lf 1008928926708908190) (lf 1130534357481406472) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3162383) (lf 7674584199774221926408) (lf 3162383) (lf 3162383))) (node (node (lf 10773348927599370608674) (lf 8412535047308448284716) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 127008023044291) (lf 981890277923422272) (lf 127008023044291) (lf 127008023044291)) (node (lf 131407143526599) (lf 1130512368456482842) (lf 131407143526599) (lf 131407143526599)) (node (lf 3547567) (lf 882782497342144524) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630814725) (lf 3383707) (lf 882795691481792534) (lf 4630814725)) (node (lf 6936768500368374268044) (lf 98960878813236) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 15101206673) (lf 1053959967663112276) (lf 15101206673) (lf 15101206673)) (node (lf 141303419363537) (lf 1130534360165761072) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 1695919) (lf 1116992771199516683) (lf 909835981346619424) (lf 1695919)) (node (lf 169328347856916) (lf 1026920777309962294) (lf 169328347856916) (lf 169328347856916)) (node (lf 6510288969) (lf 9150621011627589025888) (lf 6510288969) (lf 6510288969)) (node (lf 2105595) (lf 5682263782215928414216) (lf 2105595) (lf 2105595))) (node (node (lf 14698111123) (lf 1117012562409111563) (lf 936857586492899398) (lf 14698111123)) (node (lf 141300197744817) (lf 1053947873035026490) (lf 141300197744817) (lf 141300197744817)) (node (lf 141302345490641) (lf 1130517865075179532) (lf 141302345490641) (lf 141302345490641)) (node (lf 3277089) (lf 7674611221371986198536) (lf 3277089) (lf 3277089))) (node (node (lf 125906229502117) (lf 864785691287486508) (lf 125906229502117) (lf 125906229502117)) (node (lf 48933703852041) (lf 8412679173491640680512) (lf 48933703852041) (lf 48933703852041)) (node (lf 61030076604459) (lf 138001997414432) (lf 61030076604459) (lf 61030076604459)) (node (lf 3178833) (lf 909831587729326092) (lf 3178833) (lf 3178833)))) (node (node (node (lf 581639) (lf 810742494416699403) (lf 107764488110102) (lf 581639)) (node (lf 16040468655) (lf 9150449850652492824628) (lf 16040468655) (lf 16040468655)) (node (lf 14698569923) (lf 1080989262411497556) (lf 14698569923) (lf 14698569923)) (node (lf 2007251) (lf 134703463514182) (lf 2007251) (lf 2007251))) (node (node (lf 11879456905) (lf 136348502523962) (lf 8191327236412815376420) (lf 11879456905)) (node (lf 105015777091763) (lf 1008906378532159542) (lf 105015777091763) (lf 105015777091763)) (node (lf 52232909905947) (lf 1103463281693196296) (lf 52232909905947) (lf 52232909905947)) (node (lf 17249018081) (lf 74768938352648) (lf 17249018081) (lf 17249018081))) (node (node (lf 2080595991) (lf 1053968765702455398) (lf 1071971073275052112) (lf 2080595991)) (node (lf 5570650179) (lf 126450682986554) (lf 5570650179) (lf 5570650179)) (node (lf 15369789635) (lf 16441933846) (lf 15369789635) (lf 15369789635)) (node (lf 3391789) (lf 999900281473581064) (lf 3391789) (lf 3391789))) (node (node (lf 12416508069) (lf 1053936877918814252) (lf 12416508069) (lf 12416508069)) (node (lf 129207314768067) (lf 8486529200181396406336) (lf 129207314768067) (lf 129207314768067)) (node (lf 1941739) (lf 138001461313572) (lf 1941739) (lf 1941739)) (node (lf 3211615) (lf 999880487445118996) (lf 3211615) (lf 3211615))))) (node (node (node (node (lf 286739) (lf 3441003) (lf 7674593213570546450452) (lf 286739)) (node (lf 32438747504683) (lf 8486484153190006341676) (lf 32438747504683) (lf 32438747504683)) (node (lf 7449747535) (lf 1026938369496236104) (lf 7449747535) (lf 7449747535)) (node (lf 7449960527) (lf 1130517866820010022) (lf 7449960527) (lf 7449960527))) (node (node (lf 1206973497100812292) (lf 1116987274916986924) (lf 828753601236353050) (lf 1206973497100812292)) (node (lf 106114751783085) (lf 8634040095779488186420) (lf 106114751783085) (lf 106114751783085)) (node (lf 122610110882003) (lf 8855464093750886432854) (lf 122610110882003) (lf 122610110882003)) (node (lf 8121147447) (lf 1103500669249847366) (lf 8121147447) (lf 8121147447))) (node (node (lf 12147925125) (lf 131950455947336) (lf 972881984525893674) (lf 12147925125)) (node (lf 172627285393450) (lf 8265123229802647207990) (lf 172627285393450) (lf 172627285393450)) (node (lf 6376054863) (lf 1130511267736879112) (lf 6376054863) (lf 6376054863)) (node (lf 3514795) (lf 891787497707929608) (lf 3514795) (lf 3514795))) (node (node (lf 11476983971) (lf 8043591158634331406380) (lf 11476983971) (lf 11476983971)) (node (lf 15369543813) (lf 1035953265466703930) (lf 15369543813) (lf 15369543813)) (node (lf 61029808365607) (lf 138003205521430) (lf 61029808365607) (lf 61029808365607)) (node (lf 3522871) (lf 7969930263337716285448) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1597587) (lf 3252619) (lf 7674755343157132083220) (lf 1597587)) (node (lf 24741897609229) (lf 9150638997438796218412) (lf 24741897609229) (lf 24741897609229)) (node (lf 16040845519) (lf 1053967664244621384) (lf 16040845519) (lf 16040845519)) (node (lf 1974385) (lf 134702523875376) (lf 1974385) (lf 1974385))) (node (node (lf 1187975) (lf 1080962875944468532) (lf 108863999754272) (lf 1187975)) (node (lf 3959873587) (lf 8855464075059188760628) (lf 3959873587) (lf 3959873587)) (node (lf 66526963769431) (lf 8634112174264247173210) (lf 66526963769431) (lf 66526963769431)) (node (lf 25233924214) (lf 630578716770140168) (lf 25233924214) (lf 25233924214))) (node (node (lf 5972959253) (lf 1008923973335646294) (lf 8191327243009885143088) (lf 5972959253)) (node (lf 105565935485086) (lf 8855473083357955145782) (lf 105565935485086) (lf 105565935485086)) (node (lf 6510338129) (lf 1130493675819008012) (lf 6510338129) (lf 6510338129)) (node (lf 3293455) (lf 6494001586253917896712) (lf 3293455) (lf 3293455))) (node (node (lf 12148056227) (lf 9150404810258172526636) (lf 12148056227) (lf 12148056227)) (node (lf 1035945575395639430) (lf 1053947873035092032) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16711999717) (lf 1130534358689366042) (lf 16711999717) (lf 16711999717)) (node (lf 3162439) (lf 936825693675978764) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13221568645) (lf 3506559) (lf 101166210138134) (lf 13221568645)) (node (lf 8707709974640019669132) (lf 1053941275965210676) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1728595) (lf 1026940568519524436) (lf 1728595) (lf 1728595)) (node (lf 16174948529) (lf 134703463465030) (lf 16174948529) (lf 16174948529))) (node (node (lf 2214731789) (lf 9060286522) (lf 936859778536783904) (lf 2214731789)) (node (lf 103916265447573) (lf 864791188845625398) (lf 103916265447573) (lf 103916265447573)) (node (lf 136354476007638) (lf 8634112179761805312100) (lf 136354476007638) (lf 136354476007638)) (node (lf 2105581) (lf 6272559592575707807752) (lf 2105581) (lf 2105581))) (node (node (lf 12684845205) (lf 1035951066443415563) (lf 972891881070067792) (lf 12684845205)) (node (lf 9445602264933595545776) (lf 117653516124218) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 140752589668568) (lf 1130534357749841932) (lf 140752589668568) (lf 140752589668568)) (node (lf 3162407) (lf 855780695350837256) (lf 3162407) (lf 3162407))) (node (node (lf 1368103) (lf 8265006130714777223212) (lf 1368103) (lf 1368103)) (node (lf 12101460473106039078920) (lf 9150548936441364922432) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 1630361895557480490) (lf 134704670638112) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3162451) (lf 81366008119316) (lf 3162451) (lf 3162451)))) (node (node (node (lf 1122313) (lf 94567060275244) (lf 122058139484182) (lf 1122313)) (node (lf 12819226791) (lf 1008905279020531764) (lf 12819226791) (lf 12819226791)) (node (lf 5704933397) (lf 1117019159478976596) (lf 5704933397) (lf 5704933397)) (node (lf 2023635) (lf 134704671473752) (lf 2023635) (lf 2023635))) (node (node (lf 1204243) (lf 963875882433953856) (lf 104465954029606) (lf 1204243)) (node (lf 1107989974287311026) (lf 1080963973643829302) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 122610245001371) (lf 1130488177992351752) (lf 122610245001371) (lf 122610245001371)) (node (lf 17248821441) (lf 792708304429301768) (lf 17248821441) (lf 17248821441))) (node (node (lf 14966579355) (lf 1117019159478976523) (lf 7969885260326791331908) (lf 14966579355)) (node (lf 15235326147) (lf 981902372551442490) (lf 15235326147) (lf 15235326147)) (node (lf 15504007331) (lf 134701314785302) (lf 15504007331) (lf 15504007331)) (node (lf 3178801) (lf 936853185225162760) (lf 3178801) (lf 3178801))) (node (node (lf 1450151) (lf 981879282807242796) (lf 1450151) (lf 1450151)) (node (lf 14027415693) (lf 8634112159970596012096) (lf 14027415693) (lf 14027415693)) (node (lf 16175177901) (lf 1130512369127571492) (lf 16175177901) (lf 16175177901)) (node (lf 3440993) (lf 765693303332274196) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 1106053) (lf 3285391) (lf 7674638249566820237332) (lf 1106053)) (node (lf 90068884478223274941366282) (lf 8412724198492798189612) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6375989319) (lf 1117010363385823304) (lf 6375989319) (lf 6375989319)) (node (lf 110620845065368920025317422) (lf 1103512761730449446) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1187981) (lf 98965106786356) (lf 101166210138144) (lf 1187981)) (node (lf 12953460909) (lf 8412697181293080428596) (lf 12953460909) (lf 12953460909)) (node (lf 135804250415303) (lf 9150621006130030886998) (lf 135804250415303) (lf 135804250415303)) (node (lf 7986798679) (lf 1103500669518282826) (lf 7986798679) (lf 7986798679))) (node (node (lf 3691241495) (lf 117656804573268) (lf 891813893100847152) (lf 3691241495)) (node (lf 1414162721943142426) (lf 8855419040162426601526) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 123710025195727) (lf 1130514566271811592) (lf 123710025195727) (lf 123710025195727)) (node (lf 3211529) (lf 999873890375434248) (lf 3211529) (lf 3211529))) (node (node (lf 1351717) (lf 8633886968994110799916) (lf 1351717) (lf 1351717)) (node (lf 56630687899719) (lf 1053968763756265530) (lf 56630687899719) (lf 56630687899719)) (node (lf 13208400238163494748198) (lf 137999044313114) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3473723) (lf 8781623031379431981064) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1409359877) (lf 3449251) (lf 91262015504406) (lf 1409359877)) (node (lf 1351104630041640972) (lf 819754093865517108) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 62127843385361) (lf 1080990361923141704) (lf 62127843385361) (lf 62127843385361)) (node (lf 1657386792661942320) (lf 1103490772168654896) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 1302667) (lf 100061195714567) (lf 130854232637472) (lf 1302667)) (node (lf 12282405043) (lf 9150620987438333214772) (lf 12282405043) (lf 12282405043)) (node (lf 8120901719) (lf 9150639022727563657306) (lf 8120901719) (lf 8120901719)) (node (lf 16712130745) (lf 6493884492663606050824) (lf 16712130745) (lf 16712130745))) (node (node (lf 1261056275651919880) (lf 1080981567373705302) (lf 111063426596938) (lf 1261056275651919880)) (node (lf 21475369008) (lf 9150666024534118629430) (lf 21475369008) (lf 21475369008)) (node (lf 53332689952801) (lf 1103478675124649996) (lf 53332689952801) (lf 53332689952801)) (node (lf 3293463) (lf 7305658325498614562824) (lf 3293463) (lf 3293463))) (node (node (lf 125906229436579) (lf 963864884029112364) (lf 125906229436579) (lf 125906229436579)) (node (lf 48933166964805) (lf 981890277923520576) (lf 48933166964805) (lf 48933166964805)) (node (lf 2040039) (lf 137999849668640) (lf 2040039) (lf 2040039)) (node (lf 3424585) (lf 6272640659568023879692) (lf 3424585) (lf 3424585)))) (node (node (node (lf 11074183301) (lf 117656804573195) (lf 972868784883023894) (lf 11074183301)) (node (lf 3288719399) (lf 864790090139303988) (lf 3288719399) (lf 3288719399)) (node (lf 5704933395) (lf 1117012562409111636) (lf 5704933395) (lf 5704933395)) (node (lf 974899) (lf 134704134553680) (lf 974899) (lf 974899))) (node (node (lf 3288473609) (lf 126452897726522) (lf 828753601907441700) (lf 3288473609)) (node (lf 9002857884217955877012) (lf 8265006136212335362102) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 136354476007638) (lf 9150639028225121796196) (lf 136354476007638) (lf 136354476007638)) (node (lf 1941693) (lf 7231790284410349322248) (lf 1941693) (lf 1941693))) (node (node (lf 12617728148) (lf 1117015860944044043) (lf 936856487383924804) (lf 12617728148)) (node (lf 1153027620096901296) (lf 126450682888250) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 6913040483) (lf 1103473178103300116) (lf 6913040483) (lf 6913040483)) (node (lf 3309863) (lf 7969786148149640167432) (lf 3309863) (lf 3309863))) (node (node (lf 10847144907794593103878) (lf 8855301941074556616748) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12175328519692063694858) (lf 8634058116775067467840) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 129207851638955) (lf 138004682096672) (lf 129207851638955) (lf 129207851638955)) (node (lf 3473749) (lf 792714901499068436) (lf 3473749) (lf 3473749)))) (node (node (node (lf 79174032212100) (lf 94563637493771) (lf 891820483057057814) (lf 79174032212100)) (node (lf 35737416622125) (lf 1080962874132201524) (lf 35737416622125) (lf 35737416622125)) (node (lf 12544182333624451366932) (lf 8265123247394833252438) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 2056371) (lf 1103490773510832196) (lf 2056371) (lf 2056371))) (node (node (lf 5570207763) (lf 1080969471201902599) (lf 936849888703545382) (lf 5570207763)) (node (lf 106115288719541) (lf 1008906378532257846) (lf 106115288719541) (lf 106115288719541)) (node (lf 1126021967331803290) (lf 1130493675550572552) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3195139) (lf 891787497707847688) (lf 3195139) (lf 3195139))) (node (node (lf 6510092321) (lf 1117021359509012586) (lf 8781623064364780814404) (lf 6510092321)) (node (lf 14161633475) (lf 1053959967663112250) (lf 14161633475) (lf 14161633475)) (node (lf 1876069) (lf 138000520839190) (lf 1876069) (lf 1876069)) (node (lf 3309873) (lf 7305793433487435923464) (lf 3309873) (lf 3309873))) (node (node (lf 12416589989) (lf 1053936877918912556) (lf 12416589989) (lf 12416589989)) (node (lf 14027366541) (lf 9150639008433912496192) (lf 14027366541) (lf 14027366541)) (node (lf 1957999) (lf 1103500666968145956) (lf 1957999) (lf 1957999)) (node (lf 3391845) (lf 891794094777696276) (lf 3391845) (lf 3391845)))))) (node (node (node (node (node (lf 90117) (lf 3359079) (lf 1071938082556870676) (lf 90117)) (node (lf 1351817) (lf 8412679162496524402732) (lf 1351817) (lf 1351817)) (node (lf 129756332376204) (lf 125351037141064) (lf 129756332376204) (lf 129756332376204)) (node (lf 7584211047) (lf 134702523793446) (lf 7584211047) (lf 7584211047))) (node (node (lf 614411) (lf 1035922479140667399) (lf 972886377069330454) (lf 614411)) (node (lf 62126769446929) (lf 1026919677798547508) (lf 62126769446929) (lf 62126769446929)) (node (lf 52232641470487) (lf 9150566962934502342742) (lf 52232641470487) (lf 52232641470487)) (node (lf 2040053) (lf 1130525565414785092) (lf 2040053) (lf 2040053))) (node (node (lf 14161191059) (lf 117656804573256) (lf 7969876236634862157862) (lf 14161191059)) (node (lf 16711622839) (lf 1116992771199762486) (lf 16711622839) (lf 16711622839)) (node (lf 191321466421332) (lf 1103478674856214536) (lf 191321466421332) (lf 191321466421332)) (node (lf 3285391) (lf 1071931485487022088) (lf 3285391) (lf 3285391))) (node (node (lf 3422855203) (lf 1117024657037197323) (lf 8191327260602071187536) (lf 3422855203)) (node (lf 55531042021443) (lf 1053962166686400570) (lf 55531042021443) (lf 55531042021443)) (node (lf 195719848296484) (lf 138001863180310) (lf 195719848296484) (lf 195719848296484)) (node (lf 3473717) (lf 7453376393276635529224) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1204359) (lf 3441009) (lf 936849887495585812) (lf 1204359)) (node (lf 8633859947400709554314) (lf 8486529189186280128556) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14966989007) (lf 1080983764853276744) (lf 14966989007) (lf 14966989007)) (node (lf 131407411994799) (lf 138001461362730) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 139271) (lf 981883680853491723) (lf 972870983906312224) (lf 139271)) (node (lf 12953460881) (lf 8412724202890844700724) (lf 12953460881) (lf 12953460881)) (node (lf 1108007568621101254) (lf 8634085152666482901082) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 16712130743) (lf 1103500669920936016) (lf 16712130743) (lf 16712130743))) (node (node (lf 2214780949) (lf 126450682986507) (lf 7305793455477668479024) (lf 2214780949)) (node (lf 1548469) (lf 8855446061760190873654) (lf 1548469) (lf 1548469)) (node (lf 122610245099679) (lf 1103503963624030216) (lf 122610245099679) (lf 122610245099679)) (node (lf 3244301) (lf 828752500516749320) (lf 3244301) (lf 3244301))) (node (node (lf 55528357404677) (lf 819749695819005996) (lf 55528357404677) (lf 55528357404677)) (node (lf 98531217821735768226848774) (lf 1117024657037197370) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 16040911015) (lf 138001058578458) (lf 16040911015) (lf 16040911015)) (node (lf 3440961) (lf 7231790286609372577804) (lf 3440961) (lf 3440961)))) (node (node (node (lf 4630618117) (lf 3219847) (lf 114354578259990) (lf 4630618117)) (node (lf 103915460059277) (lf 8855256909476329340980) (lf 103915460059277) (lf 103915460059277)) (node (lf 15101206735) (lf 1008923970718318676) (lf 15101206735) (lf 15101206735)) (node (lf 17248952559) (lf 1103500667773452336) (lf 17248952559) (lf 17248952559))) (node (node (lf 1695879) (lf 1026920777309929483) (lf 936856480001851424) (lf 1695879)) (node (lf 819754100241744018) (lf 100060390441014) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 5973385289) (lf 9150612004428334268512) (lf 5973385289) (lf 5973385289)) (node (lf 9445854497302812229816) (lf 7969624018563054534664) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 10404369013426501148682) (lf 1053962168632688730) (lf 936856486981271620) (lf 10404369013426501148682)) (node (lf 106115691421873) (lf 1008911876090232890) (lf 106115691421873) (lf 106115691421873)) (node (lf 12986944728738332016672) (lf 1103490769752735756) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3244315) (lf 855777396815904776) (lf 3244315) (lf 3244315))) (node (node (lf 15369412773) (lf 1053936877918699564) (lf 15369412773) (lf 15369412773)) (node (lf 48933703852101) (lf 1080969471202066496) (lf 48933703852101) (lf 48933703852101)) (node (lf 136355549855972) (lf 16845832224) (lf 136355549855972) (lf 136355549855972)) (node (lf 3260747) (lf 855780695619272716) (lf 3260747) (lf 3260747)))) (node (node (node (lf 73735) (lf 128651921014795) (lf 936845484885409814) (lf 73735)) (node (lf 11879702699) (lf 8486367063997741006900) (lf 11879702699) (lf 11879702699)) (node (lf 14698602707) (lf 1117015860944044116) (lf 14698602707) (lf 14698602707)) (node (lf 2023669) (lf 134706147819630) (lf 2023669) (lf 2023669))) (node (node (lf 9731940489) (lf 131948912001035) (lf 891813892295540772) (lf 9731940489)) (node (lf 1396180759362289702) (lf 9150449851752004452406) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 6107586635) (lf 9150666053121420951658) (lf 6107586635) (lf 6107586635)) (node (lf 25636552798) (lf 8191020976244990836744) (lf 25636552798) (lf 25636552798))) (node (node (lf 2214846491) (lf 1117018059967332359) (lf 1071965575716913222) (lf 2214846491)) (node (lf 5033746499) (lf 119852807913530) (lf 5033746499) (lf 5033746499)) (node (lf 7181459523) (lf 1103490770289606676) (lf 7181459523) (lf 7181459523)) (node (lf 3260715) (lf 909828288926007304) (lf 3260715) (lf 3260715))) (node (node (lf 15503646887) (lf 1008900880974020652) (lf 15503646887) (lf 15503646887)) (node (lf 15772246211) (lf 8634085138372831739968) (lf 15772246211) (lf 15772246211)) (node (lf 9224444022773874507946) (lf 1130500274499485732) (lf 9224444022773874507946) (lf 9224444022773874507946)) (node (lf 3490135) (lf 909808493555531796) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 548871) (lf 3539303) (lf 828753600833699860) (lf 548871)) (node (lf 1515657) (lf 9150548925446248644652) (lf 1515657) (lf 1515657)) (node (lf 5436465227) (lf 136347495596104) (lf 5436465227) (lf 5436465227)) (node (lf 7449960551) (lf 1103490771497566246) (lf 7449960551) (lf 7449960551))) (node (node (lf 1663115) (lf 1080958477629521964) (lf 999913472794427414) (lf 1663115)) (node (lf 11216124835161333678096) (lf 1116991671688134708) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 103367511432038939215151174) (lf 9150593984532266614870) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 991351) (lf 1130514570432561222) (lf 991351) (lf 991351))) (node (node (lf 1220629) (lf 125353386082376) (lf 7305703380186586021930) (lf 1220629)) (node (lf 16711688377) (lf 8634040096878999814198) (lf 16711688377) (lf 16711688377)) (node (lf 6510338135) (lf 134702926200840) (lf 6510338135) (lf 6510338135)) (node (lf 3350935) (lf 792708304429383688) (lf 3350935) (lf 3350935))) (node (node (lf 11476967587) (lf 810742495758942252) (lf 11476967587) (lf 11476967587)) (node (lf 11953868501719538221060) (lf 1053965465221333050) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 15369543845) (lf 134704133701654) (lf 15369543845) (lf 15369543845)) (node (lf 3408183) (lf 7674755336560062316552) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1335435) (lf 3359091) (lf 7453367392674450538516) (lf 1335435)) (node (lf 1417261) (lf 8855473077860397006892) (lf 1417261) (lf 1417261)) (node (lf 16040714443) (lf 1080987063388209224) (lf 16040714443) (lf 16040714443)) (node (lf 1080995317913600174) (lf 1103500667370799146) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 647215) (lf 1053941275965161483) (lf 972874282441244704) (lf 647215)) (node (lf 3691421747) (lf 9150593965840568942644) (lf 3691421747) (lf 3691421747)) (node (lf 48934106603593) (lf 8634103167064992415834) (lf 48934106603593) (lf 48934106603593)) (node (lf 1117028512710705334) (lf 1130534363252768862) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 5972959255) (lf 136348502523988) (lf 7969885249331675054128) (lf 5972959255)) (node (lf 864796144030826654) (lf 8855464076158700388406) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1008928926440472734) (lf 134699569823756) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3211535) (lf 7969732104954111623176) (lf 3211535) (lf 3211535))) (node (node (lf 10773348923200854310916) (lf 8486322023603420708908) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 127008023109831) (lf 1008911876090298432) (lf 127008023109831) (lf 127008023109831)) (node (lf 131407143297191) (lf 1130514567479771162) (lf 131407143297191) (lf 131407143297191)) (node (lf 3178821) (lf 891789696731103244) (lf 3178821) (lf 3178821)))) (node (node (node (lf 9463472261) (lf 3408255) (lf 891802890870751254) (lf 9463472261)) (node (lf 8707709976289488486564) (lf 98961684119604) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 16174948497) (lf 1080981565829988436) (lf 16174948497) (lf 16174948497)) (node (lf 132507191877809) (lf 16443228344) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 7600842271574581133446) (lf 1116992772475125814) (lf 936857579513495584) (lf 7600842271574581133446)) (node (lf 1387137825643986964) (lf 1053942375476838454) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 8120967257) (lf 8855491120846208843872) (lf 8120967257) (lf 8120967257)) (node (lf 2056429) (lf 666607513789169672) (lf 2056429) (lf 2056429))) (node (node (lf 120407194820755) (lf 1117012563684425818) (lf 972886383511928902) (lf 120407194820755)) (node (lf 106115557171377) (lf 1080969471201902650) (lf 106115557171377) (lf 106115557171377)) (node (lf 141302345441489) (lf 1103500665357533196) (lf 141302345441489) (lf 141302345441489)) (node (lf 3178789) (lf 8191120055436793167880) (lf 3178789) (lf 3178789))) (node (node (lf 125905692565637) (lf 864785692092792876) (lf 125905692565637) (lf 125905692565637)) (node (lf 12101460473106039095364) (lf 8486466149786613104704) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 1630363545429098570) (lf 138002265882656) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3211601) (lf 972881982512627724) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1122439) (lf 94561892663303) (lf 108863999754262) (lf 1122439)) (node (lf 11745452199) (lf 98961684234292) (lf 11745452199) (lf 11745452199)) (node (lf 14698569875) (lf 1117018059967332436) (lf 14698569875) (lf 14698569875)) (node (lf 2007219) (lf 138001998397510) (lf 2007219) (lf 2007219))) (node (node (lf 14026940553) (lf 136347495383051) (lf 828755801064947750) (lf 14026940553)) (node (lf 105015777091751) (lf 1026920777310076982) (lf 105015777091751) (lf 105015777091751)) (node (lf 52232909840411) (lf 1130484879457419272) (lf 52232909840411) (lf 52232909840411)) (node (lf 17249018049) (lf 738665108095549448) (lf 17249018049) (lf 17249018049))) (node (node (lf 6375596059) (lf 1053968763756265483) (lf 999917877283504216) (lf 6375596059)) (node (lf 13356277955) (lf 128649974677562) (lf 13356277955) (lf 13356277955)) (node (lf 15369789603) (lf 16844587030) (lf 15369789603) (lf 15369789603)) (node (lf 3440941) (lf 1071957875511640072) (lf 3440941) (lf 3440941))) (node (node (lf 1368229) (lf 1080958476085690412) (lf 1368229) (lf 1368229)) (node (lf 8634058124478159274122) (lf 8634103152771341254720) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 15906726061) (lf 1103489671851704356) (lf 15906726061) (lf 15906726061)) (node (lf 3244383) (lf 1071938082556788756) (lf 3244383) (lf 3244383))))) (node (node (node (node (lf 548883) (lf 3457387) (lf 8781397857995132813332) (lf 548883)) (node (lf 58827831877675) (lf 8634058105779951190060) (lf 58827831877675) (lf 58827831877675)) (node (lf 5302214727) (lf 1035945568885194824) (lf 5302214727) (lf 5302214727)) (node (lf 7449960495) (lf 1103500667102363686) (lf 7449960495) (lf 7449960495))) (node (node (lf 9887652990688889487364) (lf 98959939239947) (lf 828755800259641370) (lf 9887652990688889487364)) (node (lf 12953460911) (lf 8855401024664405458996) (lf 12953460911) (lf 12953460911)) (node (lf 119311441748167) (lf 9150611998930776129622) (lf 119311441748167) (lf 119311441748167)) (node (lf 974951) (lf 1130525565549002822) (lf 974951) (lf 974951))) (node (node (lf 98966046916740) (lf 136347495497735) (lf 1071961176328224810) (lf 98966046916740)) (node (lf 172627285393434) (lf 8412697182392592056374) (lf 172627285393434) (lf 172627285393434)) (node (lf 6376054815) (lf 1103490769484300296) (lf 6376054815) (lf 6376054815)) (node (lf 3547567) (lf 909801896485847048) (lf 3547567) (lf 3547567))) (node (node (lf 12013887651) (lf 8264952087519248678956) (lf 12013887651) (lf 12013887651)) (node (lf 125357547602052) (lf 1053967664244621370) (lf 125357547602052) (lf 125357547602052)) (node (lf 61029808136231) (lf 134705073340438) (lf 61029808136231) (lf 61029808136231)) (node (lf 3359035) (lf 8191291192222633558024) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1597603) (lf 3375481) (lf 7969930269934786052116) (lf 1597603)) (node (lf 26941055082509) (lf 9150666019036560490540) (lf 26941055082509) (lf 26941055082509)) (node (lf 1712209) (lf 1080989262411497544) (lf 1712209) (lf 1712209)) (node (lf 62129856716849) (lf 138001058758704) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1302673) (lf 1116991671687872523) (lf 114361557975072) (lf 1302673)) (node (lf 3691405347) (lf 9150611980239078457396) (lf 3691405347) (lf 3691405347)) (node (lf 6510288983) (lf 8855473103149164445786) (lf 6510288983) (lf 6510288983)) (node (lf 206716307161176) (lf 6051162634893771505672) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 5972860937) (lf 1026938369496236043) (lf 8781623053369664536624) (lf 5972860937)) (node (lf 864796144030826654) (lf 9150620988537844842550) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 6510338081) (lf 1103473177566429196) (lf 6510338081) (lf 6510338081)) (node (lf 3326223) (lf 828753600028393480) (lf 3326223) (lf 3326223))) (node (node (lf 15369281699) (lf 864785690750566444) (lf 15369281699) (lf 15369281699)) (node (lf 1035945575865442438) (lf 1080969471201968192) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 1892581) (lf 134701180551200) (lf 1892581) (lf 1892581)) (node (lf 3227975) (lf 972854491231813644) (lf 3227975) (lf 3227975)))) (node (node (node (lf 10000375941) (lf 3539327) (lf 882796790993436694) (lf 10000375941)) (node (lf 8707709976289488437388) (lf 1080962874132086836) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5839167571) (lf 1035947767908483156) (lf 5839167571) (lf 5839167571)) (node (lf 9445818464107209818288) (lf 138001998348358) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 3288473613) (lf 5637619723) (lf 972891874627551264) (lf 3288473613)) (node (lf 101716973625493) (lf 864791189650931766) (lf 101716973625493) (lf 101716973625493)) (node (lf 15034163414) (lf 8855473108646722584676) (lf 15034163414) (lf 15034163414)) (node (lf 2105533) (lf 6493920521460625080328) (lf 2105533) (lf 2105533))) (node (node (lf 12684845197) (lf 1080987064931844192) (lf 999917876880851032) (lf 12684845197)) (node (lf 1153027620231151800) (lf 119852807815226) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 140752589668560) (lf 137998641578004) (lf 140752589668560) (lf 140752589668560)) (node (lf 3211559) (lf 7231916385199915925512) (lf 3211559) (lf 3211559))) (node (node (lf 56628540137507) (lf 8412580083304722071596) (lf 56628540137507) (lf 56628540137507)) (node (lf 1663051) (lf 8265123235300205346880) (lf 1663051) (lf 1663051)) (node (lf 130307900137643) (lf 138003205521440) (lf 130307900137643) (lf 130307900137643)) (node (lf 3277139) (lf 738671705165316116) (lf 3277139) (lf 3277139)))) (node (node (node (lf 4899020805) (lf 94567328710700) (lf 130854232637462) (lf 4899020805)) (node (lf 16040452263) (lf 1026919677798449204) (lf 16040452263) (lf 16040452263)) (node (lf 5973385285) (lf 1080992560946430036) (lf 5973385285) (lf 5973385285)) (node (lf 2023603) (lf 138003206357080) (lf 2023603) (lf 2023603))) (node (node (lf 1543675923) (lf 1008911878707740736) (lf 882806693175001126) (lf 1543675923)) (node (lf 1107986675685277862) (lf 1116992771199664182) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 120410684874907) (lf 134699301470216) (lf 120410684874907) (lf 120410684874907)) (node (lf 1157561459784024256) (lf 101164196741128) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 14966841503) (lf 1117019160754192486) (lf 7969903274725300846660) (lf 14966841503)) (node (lf 13624729795) (lf 1008923970718318650) (lf 13624729795) (lf 13624729795)) (node (lf 15772442819) (lf 137999849668630) (lf 15772442819) (lf 15772442819)) (node (lf 3211569) (lf 972881982244192264) (lf 3211569) (lf 3211569))) (node (node (lf 12416508041) (lf 1008900880974118956) (lf 12416508041) (lf 12416508041)) (node (lf 13624713357) (lf 8855473088855513284672) (lf 13624713357) (lf 13624713357)) (node (lf 1941733) (lf 1130514568150859812) (lf 1941733) (lf 1941733)) (node (lf 3490145) (lf 792714901499150356) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1138821) (lf 3309935) (lf 7969786154746709934100) (lf 1138821)) (node (lf 129204361732267) (lf 8486511174787770613804) (lf 129204361732267) (lf 129204361732267)) (node (lf 7449731143) (lf 1008926169741606984) (lf 7449731143) (lf 7449731143)) (node (lf 132507192090855) (lf 1130534359494672422) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 11611021453) (lf 98960878764043) (lf 882796790993436704) (lf 11611021453)) (node (lf 11879686289) (lf 8486484157588052852788) (lf 11879686289) (lf 11879686289)) (node (lf 122609976631495) (lf 8855491115348650704982) (lf 122609976631495) (lf 122609976631495)) (node (lf 7986798647) (lf 1130522267282505802) (lf 7986798647) (lf 7986798647))) (node (node (lf 5838921751) (lf 119855827861588) (lf 972878686393663536) (lf 5838921751)) (node (lf 12953559221) (lf 9150566945342316298294) (lf 12953559221) (lf 12953559221)) (node (lf 123710025195679) (lf 1103496267042521096) (lf 123710025195679) (lf 123710025195679)) (node (lf 3227913) (lf 1071931485487104008) (lf 3227913) (lf 3227913))) (node (node (lf 29140078338083) (lf 8855247897879028072492) (lf 29140078338083) (lf 29140078338083)) (node (lf 56630687948871) (lf 1080990361923141690) (lf 56630687948871) (lf 56630687948871)) (node (lf 16040911075) (lf 1130493676758532122) (lf 16040911075) (lf 16040911075)) (node (lf 3522875) (lf 666609712141336588) (lf 3522875) (lf 3522875)))) (node (node (node (lf 2483101701) (lf 3473785) (lf 96760244731926) (lf 2483101701)) (node (lf 1351106279510409228) (lf 8043600170231632674868) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 12396644407632502259728) (lf 1117019159478976584) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 202317723467824) (lf 1130512369932877872) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 1433739) (lf 100061195714571) (lf 114361960628256) (lf 1433739)) (node (lf 12148170915) (lf 8855491096656953032756) (lf 12148170915) (lf 12148170915)) (node (lf 53332287332425) (lf 9150666044325327929434) (lf 53332287332425) (lf 53332287332425)) (node (lf 17249018073) (lf 828739306377019400) (lf 17249018073) (lf 17249018073))) (node (node (lf 1261056276323024904) (lf 1117010364392734806) (lf 114361961480272) (lf 1261056276323024904)) (node (lf 21475368992) (lf 105557948629050) (lf 21475368992) (lf 21475368992)) (node (lf 6510288977) (lf 134702523580428) (lf 6510288977) (lf 6510288977)) (node (lf 3326231) (lf 7674593206973476683784) (lf 3326231) (lf 3326231))) (node (node (lf 12148121765) (lf 981879282807029804) (lf 12148121765) (lf 12148121765)) (node (lf 40136939708425) (lf 1008911876090396736) (lf 40136939708425) (lf 40136939708425)) (node (lf 16712081637) (lf 138000118136864) (lf 16712081637) (lf 16712081637)) (node (lf 3457353) (lf 828753600296828940) (lf 3457353) (lf 3457353)))) (node (node (node (lf 13221666949) (lf 119855827861515) (lf 972870983906312214) (lf 13221666949)) (node (lf 7449485359) (lf 7896071253637961613364) (lf 7449485359) (lf 7449485359)) (node (lf 6107619411) (lf 1026943867054456916) (lf 6107619411) (lf 6107619411)) (node (lf 811091) (lf 138002669437008) (lf 811091) (lf 811091))) (node (node (lf 5435957257) (lf 126450682773515) (lf 828755800930730020) (lf 5435957257)) (node (lf 9002857885867424645268) (lf 8412580088802280210486) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 16644833497) (lf 9150666049822886068324) (lf 16644833497) (lf 16644833497)) (node (lf 1153058959936815292) (lf 7305577260705321746440) (lf 1153058959936815292) (lf 1153058959936815292))) (node (node (lf 12617728140) (lf 1035953265466703879) (lf 972885284402954308) (lf 12617728140)) (node (lf 1597507) (lf 128649974579258) (lf 1597507) (lf 1597507)) (node (lf 7181475939) (lf 1130494775867523092) (lf 7181475939) (lf 7181475939)) (node (lf 3326247) (lf 8191147077034557440008) (lf 3326247) (lf 3326247))) (node (node (lf 10847144912193109417990) (lf 9150449846254446313516) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 99740291233317385788735498) (lf 8855419045659984740416) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 9224444023324234498250) (lf 1103473179177041956) (lf 9224444023324234498250) (lf 9224444023324234498250)) (node (lf 3490133) (lf 101165002047508) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1138699) (lf 963864887317676076) (lf 936856480001851414) (lf 1138699)) (node (lf 62126769446959) (lf 1116991671688036404) (lf 62126769446959) (lf 62126769446959)) (node (lf 1761367) (lf 8412697199984778100822) (lf 1761367) (lf 1761367)) (node (lf 1859795) (lf 1103496271069052996) (lf 1859795) (lf 1859795))) (node (node (lf 1812127763) (lf 1080969471201902603) (lf 972878685722574886) (lf 1812127763)) (node (lf 12416639157) (lf 1026920777310175286) (lf 12416639157) (lf 12416639157)) (node (lf 1126020317460381850) (lf 1103473177297993736) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3219847) (lf 909801896485765128) (lf 3219847) (lf 3219847))) (node (node (lf 10625756967207516225552) (lf 1117021358502264843) (lf 8781560015069509140550) (lf 10625756967207516225552)) (node (lf 15235375299) (lf 1080981565829988410) (lf 15235375299) (lf 15235375299)) (node (lf 195719848542276) (lf 16443179030) (lf 195719848542276) (lf 195719848542276)) (node (lf 3326257) (lf 7453367386077380771848) (lf 3326257) (lf 3326257))) (node (node (lf 11879620745) (lf 1080958476085788716) (lf 11879620745) (lf 11879620745)) (node (lf 15906513037) (lf 9150666030031676768320) (lf 15906513037) (lf 15906513037)) (node (lf 62129856929895) (lf 1130534359360454692) (lf 62129856929895) (lf 62129856929895)) (node (lf 3424613) (lf 909808493555613716) (lf 3424613) (lf 3424613)))))) (node (node (node (node (node (lf 286725) (lf 3408231) (lf 7674584206371291693076) (lf 286725)) (node (lf 12416589961) (lf 8486466138791496826924) (lf 12416589961) (lf 12416589961)) (node (lf 129755929673868) (lf 126450682986568) (lf 129755929673868) (lf 129755929673868)) (node (lf 62129856897071) (lf 138001058676774) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1155211) (lf 1035922481355735084) (lf 999907975236206614) (lf 1155211)) (node (lf 11215908654132681342992) (lf 1035926877187506228) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 47834326425623) (lf 8412724221582542372950) (lf 47834326425623) (lf 47834326425623)) (node (lf 2007269) (lf 1103512763743715396) (lf 2007269) (lf 2007269))) (node (node (lf 12013756563) (lf 117653516124171) (lf 7969930279830390702118) (lf 12013756563)) (node (lf 12953526453) (lf 8265105215404137693238) (lf 12953526453) (lf 12953526453)) (node (lf 1826911) (lf 1130500272620437512) (lf 1826911) (lf 1826911)) (node (lf 3293443) (lf 7453178234893030866952) (lf 3293443) (lf 3293443))) (node (node (lf 2886000675) (lf 1117024658312331376) (lf 2886000675) (lf 2886000675)) (node (lf 55531042054213) (lf 1080983764853276730) (lf 55531042054213) (lf 55531042054213)) (node (lf 15906676963) (lf 134703462531094) (lf 15906676963) (lf 15906676963)) (node (lf 3506485) (lf 7674737322161552801800) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1335431) (lf 3457393) (lf 1071957876316946452) (lf 1335431)) (node (lf 1053937981860438154) (lf 8855464070661142249516) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 16040730831) (lf 1117012562409111624) (lf 16040730831) (lf 16040730831)) (node (lf 1080995317913796814) (lf 1130512369530224682) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 253969) (lf 1026919677798285323) (lf 882802288551657504) (lf 253969)) (node (lf 16174817457) (lf 8486511179185817124916) (lf 16174817457) (lf 16174817457)) (node (lf 1108007568553951430) (lf 8855446081551400173658) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16577781975) (lf 1130525566220091472) (lf 16577781975) (lf 16577781975))) (node (node (lf 1543675913) (lf 128651921014868) (lf 7969876242132420296752) (lf 1543675913)) (node (lf 1548461) (lf 9150593966940080570422) (lf 1548461) (lf 1548461)) (node (lf 1008928926708973774) (lf 1130525561388253192) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3293453) (lf 7231862342004387381256) (lf 3293453) (lf 3293453))) (node (node (lf 55528894275589) (lf 7896026213243641315372) (lf 55528894275589) (lf 55528894275589)) (node (lf 98531217821735768159698950) (lf 105558754000960) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16577781959) (lf 138001461231642) (lf 16577781959) (lf 16577781959)) (node (lf 3473729) (lf 7674512144379207122956) (lf 3473729) (lf 3473729)))) (node (node (node (lf 2483200005) (lf 3416479) (lf 118753161642006) (lf 2483200005)) (node (lf 130303739125901) (lf 9150404814656219037748) (lf 130303739125901) (lf 130303739125901)) (node (lf 16174948559) (lf 1026938369496236116) (lf 16174948559) (lf 16174948559)) (node (lf 16175194321) (lf 1130525564072607792) (lf 16175194321) (lf 16175194321))) (node (node (lf 1433759) (lf 1035927978913873974) (lf 972885277557686304) (lf 1433759)) (node (lf 1482805) (lf 100061195747382) (lf 1482805) (lf 1482805)) (node (lf 8120901717) (lf 8634112177562782056544) (lf 8120901717) (lf 8120901717)) (node (lf 2056427) (lf 8190984947447971807240) (lf 2056427) (lf 2056427))) (node (node (lf 10671579283) (lf 1080983766396960858) (lf 972885284000301124) (lf 10671579283)) (node (lf 106115691389105) (lf 1026926274868150330) (lf 106115691389105) (lf 106115691389105)) (node (lf 123710025179345) (lf 1130512367516958732) (lf 123710025179345) (lf 123710025179345)) (node (lf 3277083) (lf 7231889363602151653384) (lf 3277083) (lf 3277083))) (node (node (lf 15369281669) (lf 1080958476085575724) (lf 15369281669) (lf 15369281669)) (node (lf 44535120437257) (lf 1116998268757901376) (lf 44535120437257) (lf 44535120437257)) (node (lf 1925227) (lf 16845881376) (lf 1925227) (lf 1925227)) (node (lf 3293515) (lf 909828289194442764) (lf 3293515) (lf 3293515)))) (node (node (node (lf 188423) (lf 131950455947275) (lf 972874282441244694) (lf 188423)) (node (lf 11879702695) (lf 8633941016587685855284) (lf 11879702695) (lf 11879702695)) (node (lf 14430134467) (lf 1035953265466703956) (lf 14430134467) (lf 14430134467)) (node (lf 2056437) (lf 138004682702958) (lf 2056437) (lf 2056437))) (node (node (lf 11879456909) (lf 131950724382778) (lf 972878685588357156) (lf 11879456909)) (node (lf 1396180759362289686) (lf 100061195862070) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 6107586587) (lf 1103458883646619656) (lf 6107586587) (lf 6107586587)) (node (lf 25636487262) (lf 8781316786604770230280) (lf 25636487262) (lf 25636487262))) (node (node (lf 2214846487) (lf 1117018060974129252) (lf 972888582937837642) (lf 2214846487)) (node (lf 5570617411) (lf 123151745450042) (lf 5570617411) (lf 5570617411)) (node (lf 15504023779) (lf 1103500665894404116) (lf 15504023779) (lf 15504023779)) (node (lf 3309867) (lf 936849886690279432) (lf 3309867) (lf 3309867))) (node (node (lf 8486322024707295297670) (lf 1026915279751938092) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15772377291) (lf 8855446067257749012544) (lf 15772377291) (lf 15772377291)) (node (lf 16175177963) (lf 134702523777060) (lf 16175177963) (lf 16175177963)) (node (lf 3178845) (lf 936830091722407956) (lf 3178845) (lf 3178845))))) (node (node (node (node (lf 155659) (lf 3359083) (lf 7231871355800711905300) (lf 155659)) (node (lf 828759099600830600) (lf 8265123224305089069100) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 5436465223) (lf 981902372551442504) (lf 5436465223) (lf 5436465223)) (node (lf 61030076833871) (lf 1130512369261789222) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 1155085) (lf 1116987274648551468) (lf 999917870841004054) (lf 1155085)) (node (lf 11216124835161333661712) (lf 8265105214304626065460) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 103367511432038939215151126) (lf 8486529212276024311894) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8121147495) (lf 1103496271203270726) (lf 8121147495) (lf 8121147495))) (node (node (lf 5704687637) (lf 126452897726536) (lf 972878685991010346) (lf 5704687637)) (node (lf 1116998273120780468) (lf 8855401025763917086774) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 6376087639) (lf 138001461084168) (lf 6376087639) (lf 6376087639)) (node (lf 3449251) (lf 101164196823048) (lf 3449251) (lf 3449251))) (node (node (lf 12013838499) (lf 810742496564248620) (lf 12013838499) (lf 12013838499)) (node (lf 11953940559313576148996) (lf 1080987063388209210) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 9003074083391570215076) (lf 138002668584982) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3424567) (lf 7969903241739952013320) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1597579) (lf 3391859) (lf 8781532965983954173972) (lf 1597579)) (node (lf 26941055131685) (lf 9150620983040286703660) (lf 26941055131685) (lf 26941055131685)) (node (lf 14966972615) (lf 1117015860944044104) (lf 14966972615) (lf 14966972615)) (node (lf 1080995317645164718) (lf 1130525563669954602) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 81605370723245044590002182) (lf 1080962874132037639) (lf 12752191520) (lf 81605370723245044590002182)) (node (lf 3959857203) (lf 8486529193584326639668) (lf 3959857203) (lf 3959857203)) (node (lf 66526426882133) (lf 8855464095949909688410) (lf 66526426882133) (lf 66526426882133)) (node (lf 2039929) (lf 5460866824533992112136) (lf 2039929) (lf 2039929))) (node (node (lf 5972877321) (lf 136347495596043) (lf 8191246178216592326704) (lf 5972877321)) (node (lf 105565935550638) (lf 9150611981338590085174) (lf 105565935550638) (lf 105565935550638)) (node (lf 1004422578034032798) (lf 137998104707084) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3244303) (lf 8191093033839028895752) (lf 3244303) (lf 3244303))) (node (node (lf 10773348927598900822020) (lf 8633895976193365557292) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 963883583311200390) (lf 1026926274868215872) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 9076870067985174806694) (lf 1130517866014703642) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3195205) (lf 972854491231731724) (lf 3195205) (lf 3195205)))) (node (node (node (lf 10000343173) (lf 3441023) (lf 936838887815544854) (lf 10000343173)) (node (lf 8707655931444491223180) (lf 981883680853540916) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 132506252353681) (lf 1117010363385823316) (lf 132506252353681) (lf 132506252353681)) (node (lf 16175177937) (lf 16845881528) (lf 16175177937) (lf 16175177937))) (node (node (lf 1187857) (lf 105562176487482) (lf 972886377069330464) (lf 1187857)) (node (lf 169328347742228) (lf 1080963973643714614) (lf 169328347742228) (lf 169328347742228)) (node (lf 8120901705) (lf 9150639026026098540640) (lf 8120901705) (lf 8120901705)) (node (lf 2056381) (lf 6051198663690790535176) (lf 2056381) (lf 2056381))) (node (node (lf 981871590588432522) (lf 1026943869403299936) (lf 999907981276201030) (lf 981871590588432522)) (node (lf 141300197695665) (lf 1116998268757737530) (lf 141300197695665) (lf 141300197695665)) (node (lf 1153045214564909264) (lf 1130525561656688652) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3195173) (lf 8781415865796572561416) (lf 3195173) (lf 3195173))) (node (node (lf 125906229436549) (lf 7896071249239915102252) (lf 125906229436549) (lf 125906229436549)) (node (lf 12101460469257547055112) (lf 8634040102376557953088) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 1630363545429098538) (lf 134704133701664) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3244369) (lf 7969876222341210996748) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1368199) (lf 94561892663307) (lf 114361557975062) (lf 1368199)) (node (lf 12819226795) (lf 963869282075738164) (lf 12819226795) (lf 12819226795)) (node (lf 5973385299) (lf 1053968763756265556) (lf 5973385299) (lf 5973385299)) (node (lf 2056439) (lf 138002266832970) (lf 2056439) (lf 2056439))) (node (node (lf 14027202705) (lf 136348770959418) (lf 828759099599880230) (lf 14027202705)) (node (lf 855785096552530086) (lf 1035927976699035702) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 122610245066955) (lf 134699301388296) (lf 122610245066955) (lf 122610245066955)) (node (lf 17248952545) (lf 747672307484508168) (lf 17248952545) (lf 17248952545))) (node (node (lf 6375596055) (lf 1080990361923141643) (lf 1071975471321563224) (lf 6375596055)) (node (lf 13624713411) (lf 131948912214074) (lf 13624713411) (lf 13624713411)) (node (lf 15772475619) (lf 134701180551190) (lf 15772475619) (lf 15772475619)) (node (lf 3457325) (lf 882809989696618504) (lf 3457325) (lf 3457325))) (node (node (lf 12416589991) (lf 1116987273641525292) (lf 12416589991) (lf 12416589991)) (node (lf 14027415749) (lf 8855464081656258527296) (lf 14027415749) (lf 14027415749)) (node (lf 16175177957) (lf 1130511269615927332) (lf 16175177957) (lf 16175177957)) (node (lf 3277151) (lf 738671705165398036) (lf 3277151) (lf 3277151))))) (node (node (node (node (lf 548899) (lf 3539307) (lf 7231889370199221420052) (lf 548899)) (node (lf 58827831894059) (lf 8855419034664868462636) (lf 58827831894059) (lf 58827831894059)) (node (lf 6375989323) (lf 1053959967663112264) (lf 6375989323) (lf 6375989323)) (node (lf 7449927759) (lf 1130522264866586662) (lf 7449927759) (lf 7449927759))) (node (node (lf 1206988890464952330) (lf 864790088797028363) (lf 909828290133966874) (lf 1206988890464952330)) (node (lf 16174686383) (lf 9150548929844295155764) (lf 16174686383) (lf 16174686383)) (node (lf 122610110881991) (lf 8634112172065223917654) (lf 122610110881991) (lf 122610110881991)) (node (lf 974935) (lf 1130534361642156102) (lf 974935) (lf 974935))) (node (node (lf 3691175955) (lf 136348502523976) (lf 7969876238833885413418) (lf 3691175955)) (node (lf 172627285327898) (lf 8486484158687564480566) (lf 172627285327898) (lf 172627285327898)) (node (lf 105784551419033653416149022) (lf 1130512367248523272) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3383707) (lf 936823494652723208) (lf 3383707) (lf 3383707))) (node (node (lf 15235113123) (lf 8412526040109193527340) (lf 15235113123) (lf 15235113123)) (node (lf 1630279) (lf 1080989262411497530) (lf 1630279) (lf 1630279)) (node (lf 13208400242012121219142) (lf 138003608223766) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3391803) (lf 8781587002582412951560) (lf 3391803) (lf 3391803)))) (node (node (node (lf 7158066364012550996100) (lf 3408249) (lf 882790193923571734) (lf 7158066364012550996100)) (node (lf 1351106279510458404) (lf 7084369478396991160372) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 62127843434569) (lf 1117018059967332424) (lf 62127843434569) (lf 62127843434569)) (node (lf 202317723713616) (lf 138001461411888) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 1433745) (lf 1116991672963498036) (lf 118759604551712) (lf 1433745)) (node (lf 3691405331) (lf 8634112153373526245428) (lf 3691405331) (lf 3691405331)) (node (lf 66526426882121) (lf 9150621008329054142554) (lf 66526426882121) (lf 66526426882121)) (node (lf 25233924184) (lf 6124949611188743929864) (lf 25233924184) (lf 25233924184))) (node (node (lf 5972959241) (lf 1035945568885194759) (lf 107764891713604) (lf 5972959241)) (node (lf 105015575691422) (lf 8855491097756464660534) (lf 105015575691422) (lf 105015575691422)) (node (lf 53332690018385) (lf 1130494775330652172) (lf 53332690018385) (lf 53332690018385)) (node (lf 3227927) (lf 855775197792616456) (lf 3227927) (lf 3227927))) (node (node (lf 99517413499043) (lf 94562832302124) (lf 99517413499043) (lf 99517413499043)) (node (lf 8486466157489704943750) (lf 1116998268757803072) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16712081639) (lf 137999715434528) (lf 16712081639) (lf 16712081639)) (node (lf 3293511) (lf 828752500785184780) (lf 3293511) (lf 3293511)))) (node (node (node (lf 11074117765) (lf 94567060045835) (lf 891803990382395414) (lf 11074117765)) (node (lf 1433647) (lf 1116991671687921716) (lf 1433647) (lf 1433647)) (node (lf 6107603027) (lf 1053962166686400596) (lf 6107603027) (lf 6107603027)) (node (lf 974947) (lf 134703731900490) (lf 974947) (lf 974947))) (node (node (lf 5435957261) (lf 119852807700491) (lf 999913472794427424) (lf 5435957261)) (node (lf 9002857885867424759972) (lf 7896071254737473241142) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 136354476007638) (lf 9150621013826612281444) (lf 136354476007638) (lf 136354476007638)) (node (lf 2007277) (lf 828743704423596040) (lf 2007277) (lf 2007277))) (node (node (lf 12684796045) (lf 1117015860944044039) (lf 1071975470918910040) (lf 12684796045)) (node (lf 1153027620231151792) (lf 123151745351738) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 140752589619408) (lf 137998641659924) (lf 140752589619408) (lf 140752589619408)) (node (lf 3227943) (lf 7305703361494888349704) (lf 3227943) (lf 3227943))) (node (node (lf 56628540203047) (lf 8486367059599694495788) (lf 56628540203047) (lf 56628540203047)) (node (lf 12175256455500754599946) (lf 8412697187890150195264) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 131407411962027) (lf 134705073340448) (lf 131407411962027) (lf 131407411962027)) (node (lf 3375445) (lf 747678904554274836) (lf 3375445) (lf 3375445)))) (node (node (node (lf 4899086345) (lf 94563637493767) (lf 114361960628246) (lf 4899086345)) (node (lf 16040583343) (lf 1035926877187407924) (lf 16040583343) (lf 16040583343)) (node (lf 5973385237) (lf 1117021358502264916) (lf 5973385237) (lf 5973385237)) (node (lf 2056419) (lf 138003609010270) (lf 2056419) (lf 2056419))) (node (node (lf 1812111379) (lf 1035933474257109003) (lf 891813892429758502) (lf 1812111379)) (node (lf 1107989974287311014) (lf 963870381587464246) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 1126021967331868874) (lf 137997836353544) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3162371) (lf 104462731624456) (lf 3162371) (lf 3162371))) (node (node (lf 4362346527) (lf 1080992562489983082) (lf 7969930296323065118788) (lf 4362346527)) (node (lf 14161600707) (lf 1026938369496236090) (lf 14161600707) (lf 14161600707)) (node (lf 15772442787) (lf 138000118136854) (lf 15772442787) (lf 15772442787)) (node (lf 3244337) (lf 999903580008464392) (lf 3244337) (lf 3244337))) (node (node (lf 1515687) (lf 1026915279752036396) (lf 1515687) (lf 1515687)) (node (lf 15906463885) (lf 9150620994035402981440) (lf 15906463885) (lf 15906463885)) (node (lf 15906676909) (lf 1103496268921569316) (lf 15906676909) (lf 15906676909)) (node (lf 3514795) (lf 101165002129428) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1204357) (lf 3342703) (lf 104465953882132) (lf 1204357)) (node (lf 129204227498147) (lf 8634085127377715462188) (lf 129204227498147) (lf 129204227498147)) (node (lf 7449862223) (lf 1026940568519524424) (lf 7449862223) (lf 7449862223)) (node (lf 132507192090831) (lf 1130500274902138922) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 11610988677) (lf 98965106884660) (lf 891803990382395424) (lf 11610988677)) (node (lf 16174686381) (lf 8634058110177997701172) (lf 16174686381) (lf 16174686381)) (node (lf 999917878962176198) (lf 9150639020528540401750) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 7986667575) (lf 1130525565817438282) (lf 7986667575) (lf 7986667575))) (node (node (lf 47832446984211) (lf 123154362794068) (lf 1071957878195994672) (lf 47832446984211)) (node (lf 12953559213) (lf 8412724203990356328502) (lf 12953559213) (lf 12953559213)) (node (lf 123710025162959) (lf 1130517864806744072) (lf 123710025162959) (lf 123710025162959)) (node (lf 3326217) (lf 6125057697579801018376) (lf 3326217) (lf 3326217))) (node (node (lf 55528357404707) (lf 9150395803058917769260) (lf 55528357404707) (lf 55528357404707)) (node (lf 98530627489893313900199942) (lf 1117019159478976570) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15504007367) (lf 1130494776270176282) (lf 15504007367) (lf 15504007367)) (node (lf 3350935) (lf 666609712812425228) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630585349) (lf 3506553) (lf 12348293142) (lf 4630585349)) (node (lf 97318390292645) (lf 8264961099116549947444) (lf 97318390292645) (lf 97318390292645)) (node (lf 12396716465226540187664) (lf 1080992560946430024) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 16175194349) (lf 1130514568956166192) (lf 16175194349) (lf 16175194349))) (node (node (lf 1695883) (lf 1008906378532012039) (lf 118760007204896) (lf 1695883)) (node (lf 12148170899) (lf 9150639001836842729524) (lf 12148170899) (lf 12148170899)) (node (lf 66526963769429) (lf 8486529217773582450784) (lf 66526963769429) (lf 66526963769429)) (node (lf 17249018041) (lf 7231754255613330292744) (lf 17249018041) (lf 17249018041))) (node (node (lf 1269787) (lf 1026940571136852058) (lf 118760007991384) (lf 1269787)) (node (lf 175926222913568) (lf 105558753935418) (lf 175926222913568) (lf 175926222913568)) (node (lf 6510288929) (lf 138001461116940) (lf 6510288929) (lf 6510288929)) (node (lf 3490073) (lf 7969741112153366380552) (lf 3490073) (lf 3490073))) (node (node (lf 11611185285) (lf 1008900880973905964) (lf 11611185285) (lf 11611185285)) (node (lf 48933703852103) (lf 1026926274868314176) (lf 48933703852103) (lf 48933703852103)) (node (lf 1974501) (lf 134701985955872) (lf 1974501) (lf 1974501)) (node (lf 3162443) (lf 7453232280287582666764) (lf 3162443) (lf 3162443)))) (node (node (node (lf 13221798021) (lf 123154362793995) (lf 101166881308694) (lf 13221798021)) (node (lf 3154468903) (lf 8043645206227906461748) (lf 3154468903) (lf 3154468903)) (node (lf 5839151171) (lf 1035951066443415636) (lf 5839151171) (lf 5839151171)) (node (lf 811059) (lf 134704671424600) (lf 811059) (lf 811059))) (node (node (lf 3288604689) (lf 128649974464523) (lf 7305676355290286866468) (lf 3288604689)) (node (lf 1499191) (lf 8486367065097252634678) (lf 1499191) (lf 1499191)) (node (lf 1794139) (lf 8855491124144743727206) (lf 1794139) (lf 1794139)) (node (lf 7986864223) (lf 7453151213295266594824) (lf 7986864223) (lf 7986864223))) (node (node (lf 103364428988556) (lf 1035953265466703883) (lf 1071964476205285444) (lf 103364428988556)) (node (lf 4765294659) (lf 131948912115770) (lf 4765294659) (lf 4765294659)) (node (lf 6778806339) (lf 1103478675661520916) (lf 6778806339) (lf 6778806339)) (node (lf 3162411) (lf 104465953783816) (lf 3162411) (lf 3162411))) (node (node (lf 88859811120685952352403462) (lf 94563637723180) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14698537163) (lf 9150566950839874437184) (lf 14698537163) (lf 14698537163)) (node (lf 9224444023324234498218) (lf 1130494776941264932) (lf 9224444023324234498218) (lf 9224444023324234498218)) (node (lf 3539285) (lf 104463536930836) (lf 3539285) (lf 3539285)))) (node (node (node (lf 106507) (lf 981879282806915079) (lf 972885277557686294) (lf 106507)) (node (lf 35737416605713) (lf 963869282075836468) (lf 35737416605713) (lf 35737416605713)) (node (lf 52232775721031) (lf 8486484176279750525014) (lf 52232775721031) (lf 52232775721031)) (node (lf 1859763) (lf 1130517868833275972) (lf 1859763) (lf 1859763))) (node (node (lf 5570256915) (lf 1116998268757737483) (lf 999900283486847014) (lf 5570256915)) (node (lf 136901614297269) (lf 1035927976699134006) (lf 136901614297269) (lf 136901614297269)) (node (lf 794715) (lf 1130494775062216712) (lf 794715) (lf 794715)) (node (lf 3227907) (lf 936823494652641288) (lf 3227907) (lf 3227907))) (node (node (lf 1335331) (lf 1117021359777448042) (lf 7969930297422576746566) (lf 1335331)) (node (lf 8338874188302428700867) (lf 1008926169741606970) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 195719848542244) (lf 16845832214) (lf 195719848542244) (lf 195719848542244)) (node (lf 3375413) (lf 7674728314962298044424) (lf 3375413) (lf 3375413))) (node (node (lf 1450149) (lf 1116987273641623596) (lf 1450149) (lf 1450149)) (node (lf 15906414733) (lf 117653516222536) (lf 15906414733) (lf 15906414733)) (node (lf 7584211051) (lf 1130496976098770982) (lf 7584211051) (lf 7584211051)) (node (lf 3457381) (lf 936830091722489876) (lf 3457381) (lf 3457381)))))) (node (node (node (node (node (lf 548869) (lf 3424615) (lf 6272640663966070390804) (lf 548869)) (node (lf 1515697) (lf 8634040091381441675308) (lf 1515697) (lf 1515697)) (node (lf 129756332327052) (lf 128649974677576) (lf 129756332327052) (lf 129756332327052)) (node (lf 7584211023) (lf 138001461329958) (lf 7584211023) (lf 7584211023))) (node (node (lf 1269899) (lf 1035922479140667403) (lf 972888576092618774) (lf 1269899)) (node (lf 11216124826914795126800) (lf 1053941275965423668) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 52232641372183) (lf 8486511197877514797142) (lf 52232641372183) (lf 52232641372183)) (node (lf 2007221) (lf 1130534361507938372) (lf 2007221) (lf 2007221))) (node (node (lf 14161240211) (lf 119855827861576) (lf 8191327237512327004198) (lf 14161240211)) (node (lf 136902151184565) (lf 8412679167994082541622) (lf 136902151184565) (lf 136902151184565)) (node (lf 53332690034775) (lf 134702523547656) (lf 53332690034775) (lf 53332690034775)) (node (lf 3318163) (lf 738665108095631368) (lf 3318163) (lf 3318163))) (node (node (lf 3422871587) (lf 810742494819418156) (lf 3422871587) (lf 3422871587)) (node (lf 55530236715013) (lf 1117012562409111610) (lf 55530236715013) (lf 55530236715013)) (node (lf 15369789637) (lf 138001997414422) (lf 15369789637) (lf 15369789637)) (node (lf 3522869) (lf 7969885227341442498568) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1597575) (lf 3482023) (lf 972881983049498644) (lf 1597575)) (node (lf 1053936882281627786) (lf 9150611975841031946284) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 13893198023) (lf 1026943867054456904) (lf 13893198023) (lf 13893198023)) (node (lf 1080995317913796782) (lf 1130514568553513002) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 647175) (lf 1035926877187244043) (lf 891809487940616224) (lf 647175)) (node (lf 132504104607889) (lf 8634085131775761973300) (lf 132504104607889) (lf 132504104607889)) (node (lf 1777753) (lf 9150593986731289870426) (lf 1777753) (lf 1777753)) (node (lf 16577781943) (lf 1130534362313244752) (lf 16577781943) (lf 16577781943))) (node (node (lf 5972877333) (lf 128649974677515) (lf 7453376415266868084784) (lf 5972877333)) (node (lf 106115691372719) (lf 8486529194683838267446) (lf 106115691372719) (lf 106115691372719)) (node (lf 1008928926708973726) (lf 1103512759717183496) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3326221) (lf 7305649318299359805448) (lf 3326221) (lf 3326221))) (node (node (lf 10773132750418740527108) (lf 8264961094718503436332) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 118211393151171) (lf 963875879145504832) (lf 118211393151171) (lf 118211393151171)) (node (lf 15503777959) (lf 1130511268944838682) (lf 15503777959) (lf 15503777959)) (node (lf 3522881) (lf 76967961608204) (lf 3522881) (lf 3522881)))) (node (node (node (lf 4630683653) (lf 3359103) (lf 122052099178518) (lf 4630683653)) (node (lf 103915728511117) (lf 864790088797077556) (lf 103915728511117) (lf 103915728511117)) (node (lf 16175079633) (lf 1035945568885194836) (lf 16175079633) (lf 16175079633)) (node (lf 16175194289) (lf 1103512762401538096) (lf 16175194289) (lf 16175194289))) (node (node (lf 1695903) (lf 1080963973643681799) (lf 999906875724562464) (lf 1695903)) (node (lf 169328347856932) (lf 1008906378532044854) (lf 169328347856932) (lf 169328347856932)) (node (lf 66526963769417) (lf 8855473106447699329120) (lf 66526963769417) (lf 66526963769417)) (node (lf 2056411) (lf 666607513118081032) (lf 2056411) (lf 2056411))) (node (node (lf 14698143899) (lf 1117012563415990362) (lf 1071964475802632260) (lf 14698143899)) (node (lf 141300197744825) (lf 1035933474257109050) (lf 141300197744825) (lf 141300197744825)) (node (lf 141302345490649) (lf 1130514566540247052) (lf 141302345490649) (lf 141302345490649)) (node (lf 3293467) (lf 7305676339897124077576) (lf 3293467) (lf 3293467))) (node (node (lf 99517413499013) (lf 1116987273641410604) (lf 99517413499013) (lf 99517413499013)) (node (lf 48933166948361) (lf 8043744292016778559552) (lf 48933166948361) (lf 48933166948361)) (node (lf 61030076801099) (lf 134703462531104) (lf 61030076801099) (lf 61030076801099)) (node (lf 3342667) (lf 972878683977744396) (lf 3342667) (lf 3342667)))) (node (node (node (lf 319495) (lf 136348502523915) (lf 12752191510) (lf 319495)) (node (lf 12819243183) (lf 8855301945472603127860) (lf 12819243183) (lf 12819243183)) (node (lf 14430134419) (lf 1053967664244621396) (lf 14430134419) (lf 14430134419)) (node (lf 2007267) (lf 138001864179780) (lf 2007267) (lf 2007267))) (node (node (lf 14026940557) (lf 136347495383047) (lf 972881984123240484) (lf 14026940557)) (node (lf 11437512780695877238806) (lf 981884780365283382) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 6107521051) (lf 1130480481410842632) (lf 6107521051) (lf 6107521051)) (node (lf 17249018097) (lf 693629111150755848) (lf 17249018097) (lf 17249018097))) (node (node (lf 6375612447) (lf 1117018059967332363) (lf 972891881472720976) (lf 6375612447)) (node (lf 6644359235) (lf 125351037141050) (lf 6644359235) (lf 6644359235)) (node (lf 15772459235) (lf 137999044263958) (lf 15772459235) (lf 15772459235)) (node (lf 3375405) (lf 972878683709308936) (lf 3375405) (lf 3375405))) (node (node (lf 11879637157) (lf 1035922479140896812) (lf 11879637157) (lf 11879637157)) (node (lf 129207314800843) (lf 9150593972437638709312) (lf 129207314800843) (lf 129207314800843)) (node (lf 15906726117) (lf 138001058660388) (lf 15906726117) (lf 15906726117)) (node (lf 3195229) (lf 972858889278242836) (lf 3195229) (lf 3195229))))) (node (node (node (node (lf 286731) (lf 3391851) (lf 7453232284685629177876) (lf 286731)) (node (lf 1400875) (lf 8412697176895033917484) (lf 1400875) (lf 1400875)) (node (lf 6376005711) (lf 1008923970718318664) (lf 6376005711) (lf 6376005711)) (node (lf 61030076833839) (lf 1130514568285077542) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 9887652990688889487364) (lf 1116987273641295883) (lf 1071975465952673814) (lf 9887652990688889487364)) (node (lf 11879702701) (lf 8486466143189543338036) (lf 11879702701) (lf 11879702701)) (node (lf 103367511405016791359471638) (lf 8634103164865969160278) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 8121147479) (lf 1130517868967493702) (lf 8121147479) (lf 8121147479))) (node (node (lf 12147925139) (lf 128651921014856) (lf 1071957877793341482) (lf 12147925139)) (node (lf 32439015923739) (lf 9150548930943806783542) (lf 32439015923739) (lf 32439015923739)) (node (lf 52232909938719) (lf 1103489669972656136) (lf 52232909938719) (lf 52232909938719)) (node (lf 3482023) (lf 882780298318970888) (lf 3482023) (lf 3482023))) (node (node (lf 15235063971) (lf 7896017206044386557996) (lf 15235063971) (lf 15235063971)) (node (lf 15369543875) (lf 1117015860944044090) (lf 15369543875) (lf 15369543875)) (node (lf 1892455) (lf 134704670638102) (lf 1892455) (lf 1892455)) (node (lf 3473719) (lf 8191264170624869285896) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1335443) (lf 3424627) (lf 7674737328758622568468) (lf 1335443)) (node (lf 26941055131661) (lf 8855491092258906521644) (lf 26941055131661) (lf 26941055131661)) (node (lf 16040714439) (lf 1035953265466703944) (lf 16040714439) (lf 16040714439)) (node (lf 1076488969238724782) (lf 1130534359763107882) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1187979) (lf 1080962874132037643) (lf 107764488110112) (lf 1187979)) (node (lf 3557187603) (lf 8634103146174271488052) (lf 3557187603) (lf 3557187603)) (node (lf 5973401685) (lf 9150612001129799385178) (lf 5973401685) (lf 5973401685)) (node (lf 206716307161176) (lf 630578716099051528) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 2214764553) (lf 981902375571374166) (lf 7969930285327948841008) (lf 2214764553)) (node (lf 105565935550622) (lf 8634112154473037873206) (lf 105565935550622) (lf 105565935550622)) (node (lf 1843297) (lf 137998104789004) (lf 1843297) (lf 1843297)) (node (lf 3260687) (lf 6272640657369000624136) (lf 3260687) (lf 3260687))) (node (node (lf 11611185315) (lf 8855256905078282829868) (lf 11611185315) (lf 11611185315)) (node (lf 1035941177349128326) (lf 1035933474257174592) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16175128805) (lf 1130525562596212762) (lf 16175128805) (lf 16175128805)) (node (lf 3227973) (lf 7453178237092054122508) (lf 3227973) (lf 3227973)))) (node (node (node (lf 11074084997) (lf 3473791) (lf 972867685371379734) (lf 11074084997)) (node (lf 8707709976289488486540) (lf 1008905279020417076) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1080987069898670224) (lf 1008926169741606996) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 17248952529) (lf 134703329247300) (lf 17248952529) (lf 17248952529))) (node (node (lf 1140957193) (lf 105557411708939) (lf 999907975236206624) (lf 1140957193)) (node (lf 101716973740181) (lf 1116992771199549494) (lf 101716973740181) (lf 101716973740181)) (node (lf 136904298930391) (lf 9150666047623862812768) (lf 136904298930391) (lf 136904298930391)) (node (lf 2105589) (lf 6124985639985762959368) (lf 2105589) (lf 2105589))) (node (node (lf 10403094669) (lf 1035951068658057312) (lf 1071965575314260038) (lf 10403094669)) (node (lf 869299194305118384) (lf 5637734458) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 123709958062288) (lf 1103512759985618956) (lf 123709958062288) (lf 123709958062288)) (node (lf 3227941) (lf 828759097586614280) (lf 3227941) (lf 3227941))) (node (node (lf 8412526040113556504708) (lf 8043645201829859950636) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12101460473106039095304) (lf 8855401031261475225664) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 1630363545428901930) (lf 138002668584992) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3342673) (lf 8191327223218675843084) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1630343) (lf 94562832187399) (lf 118759604551702) (lf 1630343)) (node (lf 16040452267) (lf 981883680853655604) (lf 16040452267) (lf 16040452267)) (node (lf 5704933445) (lf 1080990361923141716) (lf 5704933445) (lf 5704933445)) (node (lf 2023651) (lf 138002669486160) (lf 2023651) (lf 2023651))) (node (node (lf 936845489248239752) (lf 105562176553024) (lf 855780697364103206) (lf 936845489248239752)) (node (lf 9076653869361651925158) (lf 1053942375476953142) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 122610245066907) (lf 137997836271624) (lf 122610245066907) (lf 122610245066907)) (node (lf 17248952513) (lf 765686706262425608) (lf 17248952513) (lf 17248952513))) (node (node (lf 12819095707) (lf 1117019160485757030) (lf 7674737355146901635140) (lf 12819095707)) (node (lf 14161584323) (lf 136347495596090) (lf 14161584323) (lf 14161584323)) (node (lf 15504007363) (lf 137999715434518) (lf 15504007363) (lf 15504007363)) (node (lf 3522861) (lf 891817188951375880) (lf 3522861) (lf 3522861))) (node (node (lf 11879637129) (lf 963864884029325356) (lf 11879637129) (lf 11879637129)) (node (lf 15906513099) (lf 9150611986836148224064) (lf 15906513099) (lf 15906513099)) (node (lf 1974509) (lf 1103490771363348516) (lf 1974509) (lf 1974509)) (node (lf 3318163) (lf 747678904554356756) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244399) (lf 7231916391796985692180) (lf 77978150488493595035746308)) (node (lf 90067113590792198824411146) (lf 9150566939844758159404) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7449731147) (lf 1080981565829988424) (lf 7449731147) (lf 7449731147)) (node (lf 7449927727) (lf 1130525563401519142) (lf 7449927727) (lf 7449927727))) (node (node (lf 11611021453) (lf 98960878764039) (lf 936838887815544864) (lf 11611021453)) (node (lf 132504104607919) (lf 8265123228703135580212) (lf 132504104607919) (lf 132504104607919)) (node (lf 135804653084887) (lf 8855473100950141190230) (lf 135804653084887) (lf 135804653084887)) (node (lf 974903) (lf 1130517869235929162) (lf 974903) (lf 974903))) (node (node (lf 5838659603) (lf 136347495497739) (lf 104465954111536) (lf 5838659603)) (node (lf 1414162721943142426) (lf 8634058111277509328950) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 123710025195735) (lf 1103492968507588616) (lf 123710025195735) (lf 123710025195735)) (node (lf 3178761) (lf 972852292208558088) (lf 3178761) (lf 3178761))) (node (node (lf 8338730055520019054755) (lf 8486313016404165951532) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 56630151028807) (lf 1117018059967332410) (lf 56630151028807) (lf 56630151028807)) (node (lf 13208400242012121219110) (lf 138004682096662) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3440955) (lf 8191327221019652587528) (lf 3440955) (lf 3440955)))) (node (node (node (lf 872488965) (lf 3424633) (lf 90162369658902) (lf 872488965)) (node (lf 1351106279510458380) (lf 819754093060210740) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 62128917192777) (lf 1053968763756265544) (lf 62128917192777) (lf 62128917192777)) (node (lf 202317723713584) (lf 1103489672657010736) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 1695889) (lf 100064618414134) (lf 122058139484192) (lf 1695889)) (node (lf 3959840787) (lf 8855473082258443518004) (lf 3959840787) (lf 3959840787)) (node (lf 5973401673) (lf 8855491117547673960538) (lf 5973401673) (lf 5973401673)) (node (lf 16712130777) (lf 6272523563778688778248) (lf 16712130777) (lf 16712130777))) (node (node (lf 1261056276323024916) (lf 1035945571099918422) (lf 108864403341382) (lf 1261056276323024916)) (node (lf 1581121) (lf 9150639002936354357302) (lf 1581121) (lf 1581121)) (node (lf 53332690018337) (lf 1130496974353940492) (lf 53332690018337) (lf 53332690018337)) (node (lf 3277079) (lf 7231871349203642138632) (lf 3277079) (lf 3277079))) (node (node (lf 125905692565667) (lf 94563637608492) (lf 125905692565667) (lf 125905692565667)) (node (lf 44535120453701) (lf 963875879145603136) (lf 44535120453701) (lf 44535120453701)) (node (lf 1974503) (lf 134701314785312) (lf 1974503) (lf 1974503)) (node (lf 3342663) (lf 855774098549407756) (lf 3342663) (lf 3342663)))) (node (node (node (lf 13221601413) (lf 9060384779) (lf 936839987327189014) (lf 13221601413)) (node (lf 3288719403) (lf 864790089333997620) (lf 3288719403) (lf 3288719403)) (node (lf 5704933443) (lf 1080983764853276756) (lf 5704933443) (lf 5704933443)) (node (lf 974931) (lf 138002266783818) (lf 974931) (lf 974931))) (node (node (lf 2214731785) (lf 125351036928011) (lf 999917870841004064) (lf 2214731785)) (node (lf 9002857885867424759956) (lf 8043645207327418089526) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16644776150) (lf 8855491123045232099428) (lf 16644776150) (lf 16644776150)) (node (lf 2007229) (lf 855765302187819016) (lf 2007229) (lf 2007229))) (node (node (lf 10335977612) (lf 1117015861950873696) (lf 891820491110137924) (lf 10335977612)) (node (lf 1153027620231119024) (lf 125351037042746) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1859683) (lf 1103472078591655956) (lf 1859683) (lf 1859683)) (node (lf 3260711) (lf 7674638242969750470664) (lf 3260711) (lf 3260711))) (node (node (lf 10846928735012479320070) (lf 8633941012189639344172) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 12175328513094792527882) (lf 8486484164185122619456) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 131407411765419) (lf 138003608223776) (lf 131407411765419) (lf 131407411765419)) (node (lf 3391829) (lf 765693303332192276) (lf 3391829) (lf 3391829)))) (node (node (node (lf 9740205138888510980100) (lf 94567060373548) (lf 118760007204886) (lf 9740205138888510980100)) (node (lf 1450033) (lf 1053941275965325364) (lf 1450033) (lf 1450033)) (node (lf 5704818709) (lf 1117024657037197396) (lf 5704818709) (lf 5704818709)) (node (lf 2056403) (lf 138004682752110) (lf 2056403) (lf 2056403))) (node (node (lf 3422724115) (lf 1053947874981527616) (lf 909828290939273254) (lf 3422724115)) (node (lf 1107989974220161190) (lf 981884780365381686) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1126021967331868826) (lf 1103472077786349576) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3187075) (lf 882780298318888968) (lf 3187075) (lf 3187075))) (node (node (lf 4362346513) (lf 1080992560946429963) (lf 8191327254005001420868) (lf 4362346513)) (node (lf 15235342531) (lf 1035945568885194810) (lf 15235342531) (lf 15235342531)) (node (lf 8634112179769926238370) (lf 134701985955862) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3260721) (lf 1071961174046523400) (lf 3260721) (lf 3260721))) (node (node (lf 1368201) (lf 1035922479140995116) (lf 1368201) (lf 1368201)) (node (lf 15906513093) (lf 8855491103254022799424) (lf 15906513093) (lf 15906513093)) (node (lf 1941677) (lf 1130517866685792292) (lf 1941677) (lf 1941677)) (node (lf 3375461) (lf 882786895388737556) (lf 3375461) (lf 3375461))))) (node (node (node (node (lf 1335429) (lf 3375473) (lf 882806691967041556) (lf 1335429)) (node (lf 129204361715875) (lf 8855446056262632734764) (lf 129204361715875) (lf 129204361715875)) (node (lf 14027448523) (lf 1035947767908483144) (lf 14027448523) (lf 14027448523)) (node (lf 132507192090799) (lf 134702523826218) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1155205) (lf 98961684070411) (lf 936839987327189024) (lf 1155205)) (node (lf 106114751766673) (lf 8855419039062914973748) (lf 106114751766673) (lf 106114751766673)) (node (lf 1108007568621101266) (lf 8412724223781565628506) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 16712130791) (lf 1103512764146368586) (lf 16712130791) (lf 16712130791))) (node (node (lf 47832447049751) (lf 125351037141003) (lf 891817191635730480) (lf 47832447049751)) (node (lf 1581245) (lf 8486511180285328752694) (lf 1581245) (lf 1581245)) (node (lf 123710025162911) (lf 1103500665089097736) (lf 123710025162911) (lf 123710025162911)) (node (lf 3178765) (lf 6272631650169745866760) (lf 3178765) (lf 3178765))) (node (node (lf 55528894275619) (lf 819749694074175532) (lf 55528894275619) (lf 55528894275619)) (node (lf 98531217785703672605851654) (lf 1080992560946430010) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16577847527) (lf 1130496975293464602) (lf 16577847527) (lf 16577847527)) (node (lf 3375425) (lf 6124985642184786214924) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1409392645) (lf 3539321) (lf 107756703186966) (lf 1409392645)) (node (lf 97318390292621) (lf 8412535051706494795828) (lf 97318390292621) (lf 97318390292621)) (node (lf 12396716473473078771728) (lf 1117021358502264904) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 132507192107217) (lf 1103496269726875696) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1302663) (lf 1008906378532012043) (lf 891820483057057824) (lf 1302663)) (node (lf 12282388643) (lf 9150666023434607001652) (lf 12282388643) (lf 12282388643)) (node (lf 6510288981) (lf 8634103170363527299168) (lf 6510288981) (lf 6510288981)) (node (lf 141303956054201) (lf 7305541231908302716936) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 50031738740763) (lf 1035947770123173978) (lf 130854635896942) (lf 50031738740763)) (node (lf 175926222913568) (lf 963875879145439290) (lf 175926222913568) (lf 175926222913568)) (node (lf 6510223393) (lf 1103489670241091596) (lf 6510223393) (lf 6510223393)) (node (lf 3162395) (lf 8191102041038283653128) (lf 3162395) (lf 3162395))) (node (node (lf 15369347237) (lf 1026915279751823404) (lf 15369347237) (lf 15369347237)) (node (lf 44535120453641) (lf 1035933474257272896) (lf 44535120453641) (lf 44535120453641)) (node (lf 2040037) (lf 138000520839200) (lf 2040037) (lf 2040037)) (node (lf 3195211) (lf 828755799320117260) (lf 3195211) (lf 3195211)))) (node (node (node (lf 7231862348606289805445) (lf 125353386082315) (lf 882802288551657494) (lf 7231862348606289805445)) (node (lf 7449468971) (lf 8265006135112823734324) (lf 7449468971) (lf 7449468971)) (node (lf 5839151123) (lf 1053965465221333076) (lf 5839151123) (lf 5839151123)) (node (lf 679987) (lf 134705074077790) (lf 679987) (lf 679987))) (node (node (lf 5436088337) (lf 131948912001031) (lf 828759099465662500) (lf 5436088337)) (node (lf 30239992635415) (lf 8633941017687197483062) (lf 30239992635415) (lf 30239992635415)) (node (lf 6376087627) (lf 9150639029324633423974) (lf 6376087627) (lf 6376087627)) (node (lf 210014640652382) (lf 7674512142180183867400) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 12617678988) (lf 1080989262411497479) (lf 936857586895552582) (lf 12617678988)) (node (lf 5033730115) (lf 136347495497786) (lf 5033730115) (lf 5033730115)) (node (lf 6778806307) (lf 138001461182484) (lf 6778806307) (lf 6778806307)) (node (lf 3195179) (lf 882806691161735176) (lf 3195179) (lf 3195179))) (node (node (lf 12282290339) (lf 963864884029227052) (lf 12282290339) (lf 12282290339)) (node (lf 15772278987) (lf 8412724209487914467392) (lf 15772278987) (lf 15772278987)) (node (lf 9224444023324234301610) (lf 1130496975964553252) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3359063) (lf 882786895388655636) (lf 3359063) (lf 3359063)))) (node (node (node (lf 221195) (lf 1008900883591462956) (lf 999906875724562454) (lf 221195)) (node (lf 62126769446957) (lf 981883680853753908) (lf 62126769446957) (lf 62126769446957)) (node (lf 52232775720983) (lf 8634058128869695373398) (lf 52232775720983) (lf 52232775720983)) (node (lf 1728691) (lf 1103500669115629636) (lf 1728691) (lf 1728691))) (node (node (lf 10403094675) (lf 9060384840) (lf 1071957877524906022) (lf 10403094675)) (node (lf 12953526455) (lf 1053942375477051446) (lf 12953526455) (lf 12953526455)) (node (lf 745557) (lf 1103475376321282056) (lf 745557) (lf 745557)) (node (lf 3252619) (lf 972852292208476168) (lf 3252619) (lf 3252619))) (node (node (lf 2617548835) (lf 1117024657037197319) (lf 8191327255104513048646) (lf 2617548835)) (node (lf 1613893) (lf 1026940568519524410) (lf 1613893) (lf 1613893)) (node (lf 1603336999258325028) (lf 16845881366) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3391797) (lf 7969876220142187741192) (lf 3391797) (lf 3391797))) (node (node (lf 12416491657) (lf 8043744281021662281772) (lf 12416491657) (lf 12416491657)) (node (lf 129756332376260) (lf 119852807913544) (lf 129756332376260) (lf 129756332376260)) (node (lf 62129856929871) (lf 1103478676869480486) (lf 62129856929871) (lf 62129856929871)) (node (lf 3506533) (lf 972858889278324756) (lf 3506533) (lf 3506533)))))))
set_option maxRecDepth 524288 in
private def p34990 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3a9a6a8c6c5245505ee36686cb0d8a05ec6a880851d2a37ec1389225049648ae0c88228a44b37ec7328e49868a38be175832c9bf748ac6fd4e1ba3920a126fdce951bf6386c0bf80671aa20214920817b24a23924133823f1c5e020412e9253244a0cd419882dd068a075c3aa88311d0e1cb40658409015948960bd8d51047e38bc12e808100ce05cc7559225015a1cb437f8755244e0b7491b5253a4a239246ec80d71a52494c91bd2370659494e33c866d040a0bca928ce951bf6386c0bf8d51010a05ec11586cd0d961b1413b824b04da08a401791931b6201fc928924f01ba3762928c26d0d8a35440428229004a49042049225019605cc755524f84b2019c0568ea70e5a0cdc37f832d0eaa0b740eb524da44e0cdc16e832c8e731ce43a84e959bb23a5469481ff1cc9492e14291c903ad49264208750a45f1b343649229866a48bc1984d519aa202e49144d5182f6491c6ec86cd0d9635441288d9702524922914c17b248e099c914524983f634a2914d23706613a8642187409aa335440bd92471bb20344914826700fa08ac36386c5047a08a46fd802f006601048c98db1011e1c7c37b873f24920cc4063817307d63aac6cb8ea101f613ac0a0524982f648dc923c6cd0d961b14922c24f04a602241369242a48305ec36686cb0d8a02bc05980b506620a7c920824f04a6490e0c58228a483026c0bd47c390821ec2283c40d00d205ac05687290e5a1bdc37f87c90f6610ec283839c8e07210c395400b82821d043a286fb0e061cac3e180ad00160f520bdc17b1cc948fe3a288190f8548ee36686c9065a488619a826706b13a1e33c866d00da0bcc910417b9bb205ec7248d97040a04a4694417ba45a38bc743817aa32705bc90c4e958252365a743c22d1bf6365c0ff8d29025237624ffc8190ead1ce6420871682f71b1c0bd89ff1d2a0cc4138832d245648b471786790cda365c179873906061a5450b86e12326463a4ffc6c710fa48ac9168e2f0d8a19dc336817302de3aac6cb8db101f63a1c75091cd13fd3a5619b922d1c5e1b1c0bd89bb0d8a284c10a887d2456020491d923e93ff3a54252848713fd48ee064923aa47b21244155237868a3992917c2ff06b148b6362921b811248b2500c085010e056a0bdd23724561b1c6cb8a011d5605ec19880c904da14b4717847b0e731ce407880fb243505ee6cb8065246e48ac19b922f01920954133826d1c9238bc040817aa45f48dc91f4a019b2e019491b922b0d8e1434500808309d636c4043814d245e03c47178739066e48f491fc33505fe399291ed22b0192095491dc26702f6392239cc065065a0cc416e825504e2048470d8739030a075c91cc7070eb12806284850d0a0a48dc36486c70d8a19dc3368ea1011647342528a0109c236c40a6803107d6107c2a952378d9a1b2436386c50cee19b40b9816f1d5636c4286850909d63a848e684a51402056c91ac3f10aa548ce425880f908a203a918c759015a1c1c398522f8d8a48b61368224a4573764914c1651b2d489e0c281d682f705ec6ec4ea7850a1dde05687498ee22104394417b8d8e037414287710eee1bdc38187290e9202b49128eab0a5214bc0bd4e879b623764912807f0d9a1b1c36284eb142626ec10a814102b61d043a286fb0e061cac3e183d5015a0d7c06f8e8707f23a9a912c6c70d8a106420a92239d2a47347505221817e030419a4825816602d419a470f8e1e209290fc68b0e2a1b8290ec9e109fe277290dcdb124331b1c8cac08702990cbe3459194865b0cbc062832ca3e31b1413a862f0f23031c19847138e261e428f5d1f10f25478618f91e0943347ac50c47118e2220f290bd1fb0e2b1c5442352158d1a1aba909c68b0dc547a68f48792a4230ab4907c6b3241b0b24905c835241321143bf52038d0e480a386c8370e1a1e8c19c47158e2a20cc359520786461b6a902c6990732122a901c2b905ad480635186830dd60c0436151ff8d161aca8fec7150f3d47ee34b86e2a3f305e419d51f786760b948fac79f0f1321243c447818f020cec38687a2a3e7211c8f8c8490ef947be15582c8a3db046c17251eb8a0227d2417c82f0cc11cf6388873ca3d3212441951e78e1a1e3417247df90921f7a153c8390f010a5e1538297019518f631e86daa3cb00bc0188576a3c706541378222a3c302640ad51df823612328eec6750cce467a8edc26d044147661418177067d475e13582228f570e2c00b87ab10821bd28eac5e907ca0ffa8e9c6df0c6a47464238849103d473e34b82e2a39b022c213837307d5472e343830506360b528e4c75110821dc28e3c31d0db5471603783af0d4a0eb28e1c8190e6d063e2ce85a50d0106360c6818f0d011276352849d00de109c1d751c180de109c1d651bf8862032a8dec40b087d46ee211844ea3730e7421d91b78f6246d642087c88947128c338849ca367152436d51b19a3213ac69251af8842149e037836b075d149629380c70a4946b603580eb00f146ae21083aca3531194233867f0cd20b548d3c1cd037200d28d2c5f70cee19a48d1c3250db5468633b8669233f0c7c36d519d832208828cdc6b10afa466641a87f9908a1fe28cbc1e305e5465635886e1232720cc8c8c849108d463e34784b90d65463634886b2a31709fc31d518985620c428c3c19104d607928c2c27f0469) (ReplayFast.packedGroup 6 0x20c438d4d6f80ca02b492f812081274a6405392370402024a6a0c2c723d60c4a68cc8490f251bfe19882ff0669024e92686c70d8a082c04991cd0def34646c44093841649340bd81f304b6029c36586c90cea19b42d680931be637c467c86f70836164c37f86531bee18cc1df8c388dff33e46f8806707e20fb46988ded24f9024e0bd81f3249a1bfc0498d199a321bee0948dca812705ec0f9924d0dfe1bec30581f30dee05fc053866d0cea16b4033817b04b607640498d1502523722688c36d080d1bde06c80d3244a0fc4673409382f6106c3a886f70ee21c7c0f98d411ade0fc41f68ce71a2201f41198043012535be0bd81f304b61b2c36486531a3a18cc143926d045648b46804d418ea21bdc38f803b0e0e0efc1dd81291b9e0fc41f68d41102f01f411980928dff019c12d8d891ade33bc6c3817f01b2106c2c981d90e0e0efc1dd8d8d07da360a37dc0a70cda07cc9268db5065a19e417986fb02f61b1493886ff1c4e383c044826d044a08a4198822b02fa372c0b0817302de037474e8dab083a01fc92746ff80ca0cb416e817b04b61b1c36286750cda022c8e685ad251a032413683eb1bfa3894018841b0b26464c5f8896b03b6379c3aa86ff0e5a205c05682830c314a3636286c7239a022c33b866d0662031c0b983eb094a00cc11492971bf949c636386c51b1235d4045826d04520cc401980c707d536d692680a70d8e1b146da92711b1235d4045929ca4e336d492681f3014e05ec36386c50cea19b4946808b239a16b49388dfd253b09b41148033246e0fac17f9279818e0cd2938c6790cda49e41799271253949e636286c7239a022c032825b05fe4a74064826d07d638946dd803106b6106c2c980dd02ca464c597811b074a1ecc9209278a53b1b1436391cd011619dc3368335018e05cc1f584a5006608a494bce251c5a164c2438c94a51b1b147138e0f011209b41128229045600bc0be92371b96464c17f80dd02ca36ac19a807f02e6493c20e8e9c9b6b029c91b86fb814e1bec6b992971b711bee0f9820b24f60804040924d02f6096c36386c50df608b46b78df31b6a47340b28df108364a32926c1f3253a4a940bd92a70b924a8494e9299082e020c0f9825b251a059437d822d1b6b08046da46fb830a019c10c875d0ebe1bdc37d87710ea64934142528d80ce096c05687290e5a1bdc37f87710eaa496c9469226a553482c35852a7a5424a74953922d1b7604a41058d00a54f4a7436686cb254e080412552a7a48e021411592a1253a4a640bd8417010607cc362826d045200bc0be91932546493c952c0dd01b2082c67a52a382ca05a46cc52a1a53a4a640bd8417010607cc36292a11aea02241368225045208ac017817d1ad6464c06e8d6702c6493a950c08304b617240c2820b040233bc6b780d9045a4a2410c8603253f1d7c9308286a53b029c91b529b845a34c294cc0a71c0a029c94c8db8a41b48343585299814e35cc94bc20b025233f2745ce0f0b263a2a94ac8430e411dde3bb8286a5270b749135291a3221fda947c57d247b198491e87f6a51b0b7419683370c060a2a945c01507a94a260408067030a496c10c92878ea6210c3af525da4ba1d52942c06724b54a0e0b180ad01224a0639488410e3d49fe36285fd173149f601b870700ee076438b80150dee1ec41cf527b81ba036467a52558f6e1c2e056870b0e651c1e3a887590dee1c1c38b87b524a949e637f92778e5a02b293ad22504b61b1c9208d9f1c4a38a4680841b0c6632cc5cd813f015a1ca439686f70dfe1c5c3d99255a4aa01da939c8310f6549c61368e20a4df1d643f787b4a4db1b1466e8b9b04260a1a935c08104b61b1c362926b082218cc66e8cb31736084c14387710dee1ca43a880ad24b604fc6ce526b8d8e3844747925b08361d6438387b5073e0e8c1b1847b1d2e10a4296526982fa08a292dc18503b1494e06b8dbea46f1b3436486790cda0bcc74ac359065935461b18487074907ce719820b1a0907a603386c503ae489c0be8e1d04da08a2053c271014e058491740a782f648dc6a880a71afa07dc92d40a7a48e48b413881e905d607cc1968335066e05cc0538d051d2a34bc696812919cd34166df8d05025235e274ac081045e034c92940a78d8e1b140538417083a106c74a91cd1d2548de6a89247245a48da078c0f101f6464c6cf4289851202b2933c5c91cad4996047828524c71c84930c8430ee5497e39a925d90621cb292dcd0924b304a46e14d5183d63542144c73105121de638387789b5f495c6d7816d1acd495e0b4816b1b294956003839ea4a7096c36386c5050a3a9c3b8800900ca01a437b8d751b0e1d748e682190b923622920c07f0102367a912c0e101b234726a8c2710d9a1b246a88331066a0bac1ac4de79b3e05a46ba4d519aa235bc6da81291bce07cc67c4d519aa236fc6bc81291a0a07cc7194d5182f609c40428d51246e06040b7817302c21b34365824b045a07d492080a301ba03849128dcf07e2372a928c4870241490612f808124821dc437b87291afa3984032841d0159490612f82870c6635f472d8065244a0fc472b523783ea3882915c8190e89489612f80810d8e1b1420b85c9142608643af86fb0e5602b406e8d9909d6375a6f6cded19f20eec6f84e9584be020471e8df31b963a7411680dd083a)) (q (ReplayFast.packedGroup 6 0x48c67248e608b571b142d54d838e6e4bbc6c18737014e3712914c0a72451360e39b8d83014e4aaa6e4c7290159365e1f88e6c9b1b4bcc7114d83a5de1cda3a4c749051535ce2d08e3a9acf1b1c3628415083239b48e68e6a9a5b39dc1308e0693ff164c92d47379b921cdc95e8161018a02e403186c51ace35cc6ca807f13fe4bac6c18d75045200cc6c68d9704c248c48e480d9019e34b46bc5231818e02fc2c78593075e361a6c6c737257a359c6e48d950172031c36280c51b0635d46b9822525d627fc03f816100c618bc315858f1b1a472412c829d1af1472691881d89b071cdc6e48d9525d635cc4ff92bd1ace01fc0b080c7018a018c362825d1b06365c317862b0b1e07643ac87ef0e6202b46c6c0d901b635e43258d8c9b071cdc6b9825d1b92365497592bd1ace01fc0b080631b06362427585c91ad6035c056872b10861d043df83db002605026c1d2bd1ace01fc0b080c70172018c36386c5239a0fac6c3835b06da164c6c183bb073e1ecc418872d015a035c6b54dc98e6e05cc6bf49ff818a02e4362817d030a08a46ba41db93fe076a39bc737258127fe8e4828a8e6f03140948dc91bae27fc97e92bd018e1b146cc873724d2096412e82611b7e36ec6ec922d054218aa934c0c7018a02e403186c51b860d146df80d925da3764317862b0b1e18c4145877510621d540ec925b24d14bb62fc809293ff04a495e8dc913fe36626e4c1731b8927fe0948dd7066e1cdc6e2482d908a20b43304737a5fa04a406380c50d8a0cb416e873704b209741308dbf1b763764916829d0c551cde03180fb0e6e372c275807f02c24bb43ac87ef0e8e050239bc161018e031405c86c70d8a47341f58dc90066121c11481211b761cdc12e89ff244d4bfe04787258e4a1d6297ec1291b714bee23d852f0a494be601b808ea5ef163c31752f5811e34d2979c2571c6916ae2d5862ea5e314e422052ef818e031436285a38b4618ba976c0c501721b1491381d724d349a46dd525da4ba076a95ed2bd02de35fa696c23f1a594bae36386c5082a10646c491cd1b0d4af60b792c0a487099c95e4703802e02b438186f88ecb1fbc3b24de38d8a378c70e808924854b760c592dc8f5f20c43d752e98f3a1eda11fc0850d8a08fc11252e784d2191c3155281a50202b2972c72b01594b8e05691b5a36a10ea970c0ad088246d68da8728a5bf022496752dd8d8a022411e82269b23364469052db82de4b661338330a5af020410b52d581fe057a969c26304514b3e36292ce9aab212c3cac8450f291d8e40c87629aa7486407f8d551aa604bc6b547258fde1c92968c8370f451c2e38587cea59f064413582289ba71fbc3824d919b2235ac09a8cee9b2304b40958cf49a4336446e981291a414b36325862a8e231c443ed52cb868a0cb241bc839106d214639880ac8fc71f8c3fa88508faf21143eb52c982460b2295dc2ad059107ce0f992a39afe37140948e4d1a1b082c686522983ea39326cdc20104a51996050825283e707cc3328e951b4107ce0f986790cda1b1495392a51b364afc0b786ff06620bcc14c82a503c628bc31392a3145147f61a28da29b4b081c1794b17840e0bba3c9cb1709fe2bfa0ffc33923fa1e4a0f9c6790cda1b140f981ff1b4a4a9495d92bf02de1bfc19882f3054a078c5cf8b990c4e4a8a6cdcda31b3208146cd4da5a54e07fe9148da503fe38d26afd20b058d07fe726822b256a35fc711822d045e37a469e81ff029e357c6864da5a452369295cc4470ca54ade3188626a45308ac9168665257138ce6cc8d9ba56e359a332d2a502de48a437f8e3283e719e433686651b364b2495f922905e607c40f952c99b36368a963c6950a161b8a6cdc665254a08ac91686ff02de36646b38d9b1b3d19963328e35254f081c72646659b4a08ac95a8e23254e1e4c424877d045a1994962c2ad058d4b0e9568d0ca58304a46e252b5810e1b1495a4d5f824a357a95fd2a5257b05bc19a52bb8456369491692b99b3e359c6cc8da31b37366c95bc12919e14ad61138225005e031490c52b382fa089a958c68b0d614abe1038354a54f0c4c18a82ad0ccb4a9c957866519e2368c6cdc20503fe36841168d9aa55f36946868d7f255e34f40a78d5f02463712957c231045e37a40fd8e34a54f4a9c956cdc5255704a46bf52a78cca359c0948d988ccb4a940b792290cca0cc2952c27504ce024a332c16f23261b3433286790cda1b140f982a505260d1419a82d705e6078c55d8627156a4a8e301817aa45305bc36686c904ee024c13a9228a5430ac41894d55825204946aa529d8d8a09d4212929b8c8a18aa423c849108e484a94cc2ad06261e4c42488330d6149b66cf85c91b5546c68d88cf0a4a303ec6b74e95a4da09dc36686c91d2a49b49288679252f19b4179528d8b4218ba93ec6c524bd49c612b82591bf9494613b80930d9a1b241ac927081e301947168e2501e205b49285271865a078c8f8519381fe464a936d24f04ea1b1437f80c724bf18bc2db862a85131b14313862f0c621024144524f84ee024a926cdcb02ca36226a0c2ad1a8148de9518d6702c635aa912cdbb02ca35d26fbc219015a1c0c3af475d90821d726efcddf253634da6f9c08904da1b141128229045605f49274df1806e02426f6d25d244d379e41887549bbf08cc1178dde9b6b) (ReplayFast.packedGroup 6 0x14b423d852900c60e741d283c10b263852390c4e70e62353420d86c7042e1cdc294852f00fe018c1df8d451c521c842c98ea504be02b40b18db88e43018c27382170d8e1cdc296847b0a5214bc1ca87311a9a0efc714841b0cda19d42d6807f0e423a0a752c3950d8e1b14745859301160fac6fe803325a53a0e20d927f1cef0e8c8db84409c53106c8da4d45877e139c3988d4d08361b1c10b87370a5214bc296847b00c60d8c8dc4d318f9210ea390c13f015a09541308ea489cf085c216843109ce39ac04987370192085c216930509cf085c218842309ce39bc04987370192085c21184e71cde0cc41a28e5a89cf085c21884291a621c8405384e71cd91c8610b843108461b243658d310ca63534390825f077e10a4216840900fe04f403186750cda1b142d68e770b923514056813f1c52180c5cf4e778e6e018c71e8e8b24d5351639688310f661ca442087c9077e018c3638363261e0e742c9847b1c021494319928c9a6307c410b87210852032439b8d311a8a39b419883451cad351610b84310cda10b433a85ad1a9a032439b86c50b922e642c98e769a63085c2188d4d0e42097c2148409019201fc39b8063027e02b439688310f661d5475281850b264c3c0ee8e831cd91c8610b84310e4234c496f80a71c4534c610b843108461b2436587210ca60efc6a68429085a102406480bd027a19d433686c50b5a34c4112822b1a8a04fc71492318b2635247004e29a4fe2e6a6a2cd3500fe018c6a28e3d0c661dda69ac25b04c23802698c06300e238746fe859324e91c8639092df2606388a390c21708623534214842d0846102406480bd00fe1cdc03186750cda16b43908d35246234c411f8dfd04c238a491292549a6334c40b18d2ea4631b2c04684029a6b1b147138e8b1cda089493f833105422e6a390c2170812032403f8737027e48c43908d31047e388c19883451c4134c610b84311a9a102469b8d311a6948c610b84311a9a10a42048e271c1e34c61308d308e4300dc1b180910e461c8441888430f661f2c91852cf80da09940654dd9872a19d433686c50e6216b46e58dd91b72172496753099b7608fc6974eab8d8a104475592228b5709cc2d553078d8a3aaa97dc06326113a6e1e083bf1d36151474b52f58c6610f2973c00700ed4a362978440a463018c36383bf073a4bec21d4d5b87e2056a6a2c07f00c602b439688310f661cdc36383631a8a356c064852d0a5211ec1ce83c1077e385670a85451c21356e044872b10861be439488410e9601fc03186c5044a08a4115801f005e05f40c58ddd0076005c0d380f5058a044c6ad4d4586c6022403180ad0e5a20c43d987370d8e1b142c983a508f614b4064822902fa4722698c08900fe018c05682170e6e1b1413192dd047e0894114822b004a05f46988d450d8e1b24216852d0a52032c24a80ed0aa9351639488410e3e01fc97c8d449a6301fc03180ad0e52210438f8d3100764bd403193149a631ca4420871f00fe4be46984e298e6e018c36383630b260e94987847b1c52108c2964eab84e6168a74ec6c504de4a32398c6c525cd085e36386c5042e138474e91cd1d261cc49838e7526263aac918825f083601fc0318185262b164c8e45307819e036c9834d498d921b2c36284330c66194c3058b9e8e63085c2708eab0d8a1b1c74e91cd1d26106c7168d490e6239d26a4c4e11c5a3a7406c8d4904c63912967c593173108fe131823ea463385c91880a68e6301fc39b80630d8a0224967826d1c2e08a419a826102fa0b740eb87590fde1cc4056931382c6375a986c22f25f11bee37d8dcea60b39ac19883451ca53a9639b8e779c0e39dc1984e8385ba0cd237dc08b0d8e1b1420f80ed0df60faa73bc3451c0935360bd8e769a93022c39b86c5019a036406780db260a08a401280cb083e390411f8d488a0f018c913421780fe1cdc03186c70d8a141c2708e9d01164734215930b07d63a4c716835b06da3a0c01e83bb26263a941f88d4d019e4c3412a826904e6391470b822f030a085c03b8db50ec14c36045842b0d8e1b141f58027261a18aa989d313081a036c362862b0c5e18c42c7843d236e4c5274ec4e109ce3a72987c40b00c60d8c987531580c64c3e1df839e9b2f489c3a887070ee321042c787711b2e189a975c6c70d8a4baa977c6c5011208a401292eea61b022c98752ef8d9a1b2c3628089044a08a4065818b2619141e28392eea62709d473a52ef9b2a04a46eb4d978c620a2a283c13f00fe018c283843325de0954134827504de365c7118d671c6a033c01b822f26234a0404752eb81160fac22586fb804e032a283c07f0d8e1b2c36286fb011610ac1f5835b06da101c04692ef04aa09d46cb850725d54bbe37d842b24f91bee27586fb25dd4c3e22580caa61b039c129530b81121b14137822900661b1c21583eaa613163c8e4529b884a1b14137929a8a0f036c1df85069b0702b401d8d82a60f35341f88ea49b2f39d47378d3d09d6365a982ce2d1a6e38a427583f11c4d4c0e7248e20a603473473685c907b14bf639980aca5df36542758d88a5db4b7c71152238d8e1b1491152eb8d8e1b147358e75239a13ac73652e19c46097c73b4d838e52210438b80768e6f1cdc0f88d82a583121c6c4526d83e649b46d852bd8b920f6a955c53925c149a642087c90879))) (q (q (ReplayFast.packedGroup 6 0x2b4394872d108220c438b87b30eaa381c9138077000e0e7408d8d7e84cb03c413282591c0d0996054807f00c61b140568e23261609bc97b8d4881e307b471a40a9886607b409f86c70d921b2c36280a925be03c405386531c6a09946b98d4d1c4610a431982899cda172465b426583da02a496f80f1014e38d497081e9877e01fc03180ad0e5221043e492f51a9903c62189257085610c405492df01920efc1ca81ed027e1cdc03186c70cda1b1433b81e906620cd419b82dd05d61294078828904ae099463f821516e10a261df81ed00fe018c056872d10621ecc39a8d8904ca398414492c084cb35e472240f1872a38b47138d7506c603c4243873b25d20e720f4c42b01920efc0f6807f00c61b1421e92ed01530efc1ca843303da04fc33a866d0d921b2c05486530b5a09946a6828d0c6607a471a428d8d8e1b1465b860b196507a60318e0103d2164c38342659a5a34d46fd40a981920efc0f6873700c61b142188265015205ac6b98e171c8a0cc419a833705ba0a346cb8e2c851b032405e86c5045208940be822b2495099621880c903da01fc39b80631b060cd416e82651c2e391412c80ad1bda1dc2132c1ed04ca083c1468507a4e20f6e12e8e00851b099439b80c91b060cd416e8331066e10ac1df81ed00fe018c056872d10621ecc3aa828d0512141c707428980fe018c056872d10621ecc39588430f7e1ca442087c9077e04fc3628363261e0f6c1ce858f08f6189c1448631042611042978db8851b018c71e83631b75099606487371b060cc419b842b017a0efc0f6807f00c61b141328229044a062c11587711b9609647078ddd007601dc38b871b108220c43d88775261e0a342c792b69b9703240f680631c7a378c1b1803b00ee1c5c42087b11b770e746bcc4871af11dc636280c9017a0efc39b8331066e0994112822b00c602b439688310eaa3a9c0f4c73701920cd416e80bd03d23802132c0630d8a38746fe8259015a09943b887289b07032405e83bf03da01fc03186c51b76388c114818b1c0e38d46f482591b0536ee21580c9077e07b403f80630d8a10f697980ad0e523524420858f0f92189c318843c9afb36ec0948d7483db1cc40f68e4924b235f26e2c42f1ca5370e1b192bc9b130e740098363024236226dcc6c716fa142c5b84d879cd64c046a64d7382d639d20f6ce4d03da1cc26a4c72d10621ecc9878e6c8e631cdc33c866d0e624ab26a2c73704ce0cc41a28dc29a5f4974056464784ba489a273c6c504d24b3210bc6c5042d0fae42187be8743022413180ca84cb018c056872910821c5c03b80052391085e2c786470c4d04fe39b8217027e033406b80d9019e036c6e28dbf1a5e099c19880851b9e0d142118db8827f1b1427383eb027e0e8413885a3014d04fe1f58265027e1b1c10b873709ce14a4296813d0d9a35240768d45259d35263648e8f092a15526a2c08502b51ede6a6873384ea1cdc917426589ce0fac9838265014e0e82132c4e7042e1b1c39b852d0a5204fc1f593071a9a104496f843308f601fc364826507420cd416e8dd90aaa12547128d8704be49421f5c73707d60e8404986790cda1cc61338331066a1bee1a282f287d704fc27386c50e620fac12a862f0b4235cc12c8e0c87d7139c398813f0742076e39b80630d8a09d419883350c5618bc19b82dd0c62163c2d08d7303b638321d0c13f042e1b1c39b84e70a5a39ac24a8d7f025a39ca09fc2170d8e1cdc27385290df604fc1d09307014e352409a8dc4874304fc37d84e7042e01fc03183a11a9a106c6a28d350f6620c439680ad02c6024c6e243a1827e1bec36382170e6e139c29486c50f6e1ccc20983a107820eec74d8d4901160fac13a836d0c564bac73e43a189ce1bec09f87b70e66104c10b86c70e6e14b423d813d0d9a0e8413a8e6f0ef7356c73643a18f6e1cdc03186c50c5618bc318858f0c8a39bc7208dcb06620e8419b877a8f6f1b1412a862b0c8a384412c8e408e6704fc37d82170d8e1cdc273852d08f614a403186c50e660f046a48275066218ac31783370c62163c3228dcb1c820e943bdc7b705161e743bd4dcb86b60d8c7528e969a9339bc2a28e728e67085c363873709ce14b423d807f00c61ccc05687290e5a210441887170f664b9c1ce473382c649f413a8dc4827f1bec36382170e6e139c294852f0a5a11ec03f8063081a0efc70a92df1b9635340538e231c6a097c31984410f9a1f3c418879d0f661ccc1d180ad027e35226e5c2731b9538561df840d0df61b1c10b873709ce14a4297852d08f601fc0318df11a9a34d470a813f1c5202b270ac66d072a19d42d692311d0537c61df840d00c6372c12a827504de388c70381851be20e741ad83631d4a39b26f8c6c50f621ed442087ef0f921d6422081d90c62163c31246fb83e21bea6ecc13d246d372e20686c50c5618bc31887218b1e39da37dc4e7042e01fc39b80630e62353420d87211c2a35143d988310e5a02b40b18dd91b96371413386fa9bb3139c3988d4d083601fc39b87211c2a018c10b8d450f6620c439680ad027e058c3d888410e3e0f4c6ec8df12611351620d83950d8e1cdc296847b0a52018c6a2835b06c63a947458e9b07453a9636386c51d0f022c1f54e1584aa097c1308d2d066237f47088345011203b46dcce870195351620d86c70e6e) (ReplayFast.packedGroup 6 0x92a1a7c3210bee092a187d2610ebd0a3603783b4847f1d8c3a2417d86ae1b4c1a740aba54619e4336828d254602ac965817c840b1e743e340ab84120534951826701060d14198923702e6141c11f820505ba02ac0f985072546099c1a2833102e609dc00386c70d8a33d48d88d0117b22e0c18783390f4221143bf82fb25922a72055c5072546099c1a2833102e648dc04180ab047f4b7411f922d045608140038cf119ea46c467c8ce701f60104068808f02821c7c420873e81574a8c1338345066202e491b8205000e33f4680825d0b9202ac6944507800e081467744e7a44e084c70d443d84b2034c913822f25fd1026212840287b701f406982330082023a10bc0171ba61d620eec08702e207b20bec209029b001c68440ada4ce3992055c08300ce001c3628269015634740a6840b015a1cb44188755042e07740be81850452340210bc269042d0f661b58392867b01448d642eb84de18ba14ac0071a190a2605686330e91076603381d880f301ac03c42738e5e02b2132c04104ab034494141ed81da108c06541db8526032a0a6c00719ea037c68e4143840e0d4a003c737255a050c1328271000e053491b82550852076a0a6c00704ca05349564007a55a099439b8271066a0bac19886cd0d920d640f692ad04ca1cdc13892df03b6001c12a843102f507b613292df028636bc14481ec84cb1cc495682650125001e0a1800703e648942e4924c84cb4ab4398873284ab050c12a812902da375a12acd6b02ce36520a6c273014d050e14a8737255a095414a814d0e624ab40038d9d1b4209640a18092829b0a54956814d0e6e0956138833505d6001c6d1414da55a19e4336814d04aa0994146d2db0df6490a12ac0d7000e36620a6d2ad0e6e1b1c33c866d0d8a0a3412a8331066a0cf4043814d05e600bc1a282290a0e35f219ed2ad0e6e095419880071b3a09648fe8da0851b0a3414ac7371aa50a3639892ad000e36846d58d9d051a105c3db428d800e36ac04192ad0e6e018c0568df30e5a07b46cf883104ea1d549498334851310c4983427388564c1a0a1c6c50d8e4734003873700c610ac9858ea500620db490c8da71b4236a46ce92411b3e00f41dd80d900ee1c5c42087290ea202b492d840d0b1e050c6d6426581ae03646df41db8d9a1b1c0ed41ed800e49b20edc087029a008c07f81db019507a605692690e51076e072815e827f1f0c38b40ab884a139a054c063010649549874007800e035c06c8dbf0152001c06b8d448153001c06c80d71b7e07c40558737027e001c06c80cf01b602a473780d7019a1b1c3628d3d1a9a02141f88e6d0b92250c0ed842101960a3c14a8293142632dc5ec833d0f4e1ea4414918a83b7381c6a686c70cea19b436285ad1cd6164c65840f190521ea43d3833e8157001c06c9253000e033c06b9308815302a421284e7000e036471a40a9800e036c06c8e41040e396a003c1ed0152024c00380a90d8a102413a925e8153001c204873700e21b1c0548d671cea39ac29684951b2102a60558007027a1b34209877a800f07b40038093000e07b4399400783da04fc03f80630d8e1b140f480f125be3634056872b10861efc0ed82651b0e09940ed800703d201fc03180a903da03c496f8d8d015a1cac42187bf0e52210438f813f1cde35346e18e6d07e24c3469e4265a5da03c20edc00701e21b141398e6f084a168a078c1db000e07a403f806301e234b4056872b10861efc09f86c70d8a39bc7358e07239a39b413291af1cce0d7c1ea4265815a1cac42187bf0b1e4a2c8e441db83d201fc03180f11a5a02b439688310eaa076c70389ff1a99076e33680f10cea0e542d68d2d03d202a409f807f00c61b1c3628e071c4635340448593196247240be85fd044e08ac3bb40f183d203c405581ed25e601fc03180ad1c0e1cb44188755084a018c362925b0b1e050e322862481e302ac94d8e228157001c73740a983da03c404980f1000e07b494e8e40800f07b4003840901561034208840b24463aac0ed840b0d8e1b1405491cd1cd902a62068e6a800f07b40548093086607b436486cb0152194c003813f01e20a240f480a91a5a03c421981ed0d921b2c3298007027e01fc03186c51a9a381c0a1863304ca02242c78777239208ac9594289a5be050e36386c51a9a39ac7118633239a0a22054c0070e6e02a413a833502864c1c1758dc4828707b40a1828d03b649c412c8e9d1c190a3639b8275066a0b7403f8063086210bc7068e9304b205ac6f980ad1bda38920a1ce3b085e3a742d581db07b63872054c007028602a49834143828607a60b48d7e8287001c07880a9027e01fc03186c70d8a39ac70391cd1d3a09647368e23015a061439592fb108618943a087bf0c621ddc1ec8213028502a62178e6a800f10cc0f6813f0d8e19d433686c90d961b141ca80070ca602a40538dfb0b5a09941468e010b2617f465840a9886607b436486cb000e194c05483bf027e1cdc03186c71c6a07a46b98d4d0a5a14a4319826508f614bc39041e9800e10f496f92e103da07a471a443d886607b436486cb000e194c1ca813f0cea19b42d68d4d1c6a0996319828c800f02a41df813f0d8e1b142fc800704ea18ac31785b5065e3092003c0a9260e1cdc36380071ae614b4294847b0a5e37c2003c3bf03da01fc031826525e6)) (q (ReplayFast.packedGroup 6 0x46de65a91b589fe31c28d8c4ff1975211e4238832a35713fc612519d8b06461e8cc86b09f73156c2c04eab80ba347274ecda70b993a6e31b8e978e1e20ea749cdc923193a3e2f985c29d1701bc2514e8384ae09647dc4e7d8b920f5a73bc0d50c6639860208e609ceb022413680ca9ce717a42ee4105820a4652737c05d006939b62b786a70d010c3e12b8285061e4b5a735c257030208b410c4e618466023c72dd263050d394e24a842d076539262138e489c370ae419182d69bc70a9c3d14dc5842617f48894d358142057a4b8c267066925b61ac81ed0aa925ae2ac857c92bb1dec3fb49518ab24a3a491c29906b123d60dd82d491b71bac36d48a788c613da443c5fd0dc11dbe4918de312e21a0c36388db0ede254436d476f8ede25746f185bf12e11dbe2fb888712d61b4469a896d11b6378c4b8807d010220543b78239046e386c0d0827711ea229c18383589a6b236c3638de312e21b9e34186e71a69236e6f1897100fe01f404083250646221c45388db055a0c5c3cc83b51b8a08e44b681a10b762572726c5e50db5254637489509c930dcc1d74e458af639063df88109c7b1b9c36d4e3b859638d632e85809c5b1e1c1634e298cfa1632713c3e51afd389641a92b09c4719742bd4de3a56220d43ca8de29c3b0dfc8ea4de39bc6236a70dc07d0102370a70bc1c905b1385635484a49c231bb436d4e0f85560b92706c31b0db5381e18d82d69c031dfc3b34dfd87ca13ea6fdc797054e4aea6f9c50509ed37c62fe85ce9bdb026c2014de98ace176a6f1c07f01020c526eec3e509e9376637782a506b1375e13683309ba71a1437d4dcf8dde1b6a6e5c37f0af536b62b58569006925466d689509b934b4419d4dc580fa020418f832511ea221c6e1c27f046d250611b83b50f31248e4a084ff124536fe3b782389b770ab418b4db98316088a4b5c5e90be625ac4ae8daf810602043da4dad8a02248a6d3c8371021368e14c83508f6b156c2e8400f80ce1ed4939923924ee003c0ec4da18db20ffa6ccc36b075934466888e86827f0e7c09f80769b2336447a84d979dea05b47ba4d958ada176a6c8c25b1eed36361dd83c1224914862908d8988c613d26c3c5f70809360e05b80b516e215b43154d7f88c6145c27a4d098bce342210bc21703b135f6050815a9af300ec03b45ab8aea16aa1bbc37706ea1a026bac32305a91ce639c81d89ae7081c7e24d6b88420eba6b3c2b905a9354e20787bc9aa30d2c36d4d498bd217826a2c5590b0134f636084da83db099c0b981ec9a6b17bc36d4d2f82e6343240dc1810432206c0d54d2d8c5a18ac694c56d0bc134961ae839c8c3b18740654d1d904e0e4a68ac43116e1343613a91be9a13159c2f04d018bca178267ec58b07b133e6156831099eb0b1c678d2090f420ce2677c64f0c9a1b6a675c0b501660cc2673c6c109ad31fe01781ce96e309d431649ff85ba35ba0c6c18d039d250e6da8076909310bc29348458d0e1a0c186424d8bd6092a124c24d0db20922421c257253e0862420c31f02b120e613a8330906317a436d482f8b160e4a415c5eb049d20a63d3833a904f0dc41b78680903b1e243be481b8e9e1d8240cc2591027034c02082330ff52036169880980b2044a403c719252a0242401c0d304b201040bf823303ae1d4c94a808e85eb379c0eb42ed85da19cc17a47fda4de0e7a273c06709cd002e041800a8ff701f4932443d80fa10f23fac07d26211fce03391c88fdf019c69747ed8d224a62054c41301511c1e0348706893b127424f47e7881e4bc23f2c4151aa11f8603e92f88fb7097494447d3800e46c203bc06300ed075e03381d68433020410c414180fe05021cfc069073d023e03e808e87af020c1eb439d80d20e721d2c06907490e8e03483a28243019409043d581060f52048c07d0121025603e80948fa320e441747cf9072201a3e3c8390fc11ee641c87b88f1b20e43c647bf90721fea3b4c8450ed11bf641886fc8e9f20c43a7470990821c223dec8411b911bd642086f48f5321043de47a78f521e9a3cdc7a90f351e1e3d487868edf1ea43b747bb8fea1fca3dbc7f50fb51ece41388128f63209c40447ad904e1eea3cec8270ff9198642486608eff2124406477b9092200a3b8c79d10391db63ce87ce8ec71fbc40d4461903211823afc8190fd91d5642187548df3210c37c475990861eb23a6c8430e99198641586608a071f9428147558fce140a230c7d308c11c263e88460802f1c2400b47058e0a005a380c701002d1bf637e80168df31be400b46f58dea005a323c0670c8d1bfe95286fe8ea302248f147498112475a3a2c08923b51d0603791aa85b31a1c16c45dd8d8a17720f2c06d03c908a604482288443022411042238112088a112c08904491cfe044919c844f022411344f78d8e13da2f0c6c50bc113e636384f889f71b1c27d44f58d8e13d21d7c06f075d1636342858c8bbf1b142ef45e38d8a178a2edc6c50bb50b5e34382d685b71a1c16d42d58d0e0b52361c6830d850ec603783b0876701bc1d943ad80de0eb2055c3d301551cee1b991c08e6f01b48c34735800e3492399c0071a391cc60038d148e5f001c680472d800e33f2395c00719e91ca60038cee8e43001c675471b87f61b6a37dc5f30db516ae2b980348b4708e4283c783076b209c3b64357863a) (q (ReplayFast.packedGroup 6 0xf041dd9307027e009c00c85b712de3fc49828ffba2ea4a248bc4ff18782164c8504feb827e4d347f1c06f219a01bc09490829f3f482416647f1a60e04fc06180b100de3e7c817844f269a3fac2de89651fc61fc43dc83cb070a24aa7f1c06f1fc63f827f5c06f1fc21ad441e87bb1fc704a42a14f9fa60e3e7a7ebc20120093e8e10390189f3f0f0493783bb0fc218648198d61827e136a3f0c02700321a141c98d608c33030c058844f25124a0c7cf806d201a40b42c98261083618c406080250fc240ac1b186190b8a172411490148fc301b48068651202e03648168261018200941f88cef1f460c941109015045e4a1439287e09f3f194431883ed07f233bc7cf83251fad3e7e03690091f3e0c940369013201e030401282210bbe401c11785c911113f5e7eb8feb0252400a7ebcfd71ff604a47f14fd78b26098420d80c1004a0d8c30c85c50b92088c7eb81291fe14d6609f934ca6af04fc26484db26614d068348129215d450e1dd9142905f009c00c882ea60f4c1c1e4813f09b64d029aac129217d4d4e0379041024a3fe29a8c68b0dbd4d3e1f285daa69b131c25d892aa69713c4294530780de4c1c035853f1e214d1e2fb80a1080d4c1e21b9307268d3c962e182070402163c7a98f25269305fc97f53478a0224a27bac0c1017e0b741998f74a60f04fc983806b076e0efc1de84db1efd4d161b183d4a68702fc0119194a60f009c00c93058b7a0e4a980c0c1017e0d04199526f818602fc03586c70a521cd28bfc5590af53d8e93786b48eb306842c1471980d601f40418ebb07e63d8a09fd30722fe1b04982806f00d6009c00c813f1ec24c048a0413f80d6009c00c83bf076e4d0a00ad1411ec1001600a8005027d0e361c687590e314d0e9808f5ea05301bc9a183bf078a40a29a1c06f00d63b6c1db8ed8a64f01ac99353398b8224e299ac119022a1c0a8a0c3bf078a45022c4c027003216241c953338bea1b6a8bfd339260e4ccc99a806f00d63e5c1df917ea68301bc1df933fa10604a48665333a67201ac011801926660c2c1849315208a3c5c09281131ffd4c2635182fd261133d61558cf49c5b38b44b5533d80de01ac7cc85931f0d4c1e98380c3016201ac2e0844f26723e44869d0890252434a850c06d00d63cf482c812921414cee99d89310992240a99dc4b3096e242299cd339098612fc4845339923a132447f5337818602c42da844e890301bc0358f971e0212047c451d38d26180c8e95335818602fc037852b0a521a8423184a0a6674cb4999812d026a40f2999d32d266341bc997c12921694cb6992806b26573d9c0958ef2a64f3f6c9938ed500d64ca60918ef2a64f3f6c992c06b1e193fd601180190646044a7edcff5025204bc7ed4ff59fea049481e50b7825242da941c0c301624a0a991ccef089d4006092812920013dd60358f74a6431404490531f9262140448c531da3f64c6e19c93198f4e214a69ac3251a694c1e3609306a62f48241645315921205e44775313825204bc7f25259a4b24aea988c06f00d641ac7b0812921614c362fa81c91c5338a416a530980da0ae41795307804e00642e085bf0726030c058844f00de01ac8a48f6522860eec982c8ff0a022422981c06b20da3d9409490b2a60316fc1c95289818602c494452ff84b21fca383c70703b147de0b491f6a5f705fc4a1c26103b11ebe21d89430f99012e02580e300f10e2e20583d507161ebc3e0442f885e0eba84fd09d077e427a97cc0b7016a18ba3e2c35d07e63df23b1c25b01a649da277c4ef232918661eb86190ec61f1297bc06502da2142979c46506f70dec340477187ba1482140c0830b9206143f981d90fb61d6c14087710c314bc60bc92ed9b921ad2975c4630cb2195427b84f5027a0f4c18992550b954b9e09e83d309f14b8604c8402a5bb11242a952db8dda4b4e2238554a59f20d43fc857aa59b1aa434051c78de2471a71dc3851c7611e432d865f0b0249941644e3b8fb21f743ce87871c754b2e1c292c18ab615ea95ec46309ea392425252b78d8a05ec13a8626a5670f942024e239c460b22722c5fd0ab639142e552ad8bf615842e5424f864a17dc050824ea53f022c0448d28a53b451c7b583bb229d4a6e3df8822a533156c2be8e2d9c5a2002949c085011217d40e48250a51f06ec16d47398e7201da946c2331f7d4a2e045808709f14a26322844ea5071934227527f899e47f293ed1910dc149ae04580891a120214016801b0bd249aa93ac5e10bc6179431652718bf21b82937c83524124aea936c4c5021a483a92dc5ef24b549ae1c98404a4d315f4932c79d0f05498e41a86b0a4af0c7404280890542495a930c085010e057292fc31f1401497605e80b90116021c925852b09f13f0e118822d1f85438641a920925893ede7db822f21c1496e0458085088e100a8f6c69d23d949663c387dc8b37166c34052518642494292bc5f1049d49563d98798a4a7156c2be525183760942926c6912499479e8f3884ca49b0b943598713107d38363438e0ca497022c043923188c613ea917c31f02b5489e18f8352a44b1b640ad52238d0e481a8fec6a10d85248e18e8922a3c7064c0ca8680a3b7020412b88508deb019c0bf86f4a3af105c1b185930749472606980dd1d6147060bf81a6a37f1a4c37051b9885e0eca027c04f00f1) (ReplayFast.packedGroup 6 0x3040358025045608843ab8eb3045a3ada2e9c691255247ba168c28107ee0d94001812107da0b448d9820704020fe422385d28fe3009c00c83928eaf08bc1198f1e8ba7030c060806b004e00640128393064a08846968d090912120475c8f21092f08c47a04489818202fc198806b111622242fe8f768903030405f833100d612044ba88e104263d0a240c06b04fe233447b82130bfa3d32168c0c1017e0cc49514281804e00643428392824301bc0358f971ed23e247458481077a0ee47c98f810402154436886d30de21bb410388f112723d6c1fc827f04a621ea001c365030e01ac3f880030a8a152c7b48f1900d604841038f5a824301ac78081650e6a348c06e8281048a3e04090919e85031b04035806d1e7e1cd469180c100c200941228f8102421b6c168830d064a055416e8ec50442010c21e8f4a824301ac0368f3f04b201bc7c480c100c200941f785f70bd20fec7c782231d8a104c7a58043001b08bc3fa40038fe20d940c3806d00d6018477180030e6a3e4c7b48f3f1e020edc20686c11f02162410084d71fd63cb423d86f102fe3dd478c816501be081c7ad825903ae1d5c6f391c324ee00340904003830e0d943f88ee30a8e0a041db806b004e00642448003029a35847af448980da01ac01380190e5a358479b42458b123faa001c24500063fac2c292a31d2a125a001c003081a01ac2c48ef71e1e1b040b280df0ba5091603584890b123bdc787816501be1b04206806b048a3d1404085d38be617bc7924245818201ac0128245044617942f385d31e4a020c7bd42458bea17c41228f2500fa3af2244c0c100d600947f586c5045212243974f4980460064343811289131224103849689130614040840d018602fc03580270046038424487291d4a1bdc90c923706c62142244c7330d0e1222399c0230032044a2c2c0c300da01ac0138ea50aef02ac37b449780d6341468184919fea1b6a140c365030e1fc4771806b1eca01ac77e8f1502ca1b0468d87330a8e008c00c8ff50226135c36d82cf0a2e125c24886810b0a01b40358f3b0186030401380250bee17a42f78e870aee088c3158f8b0b1e3d247ca8207082609741408f569dc71fc477181869fcf211c3574ee380d601bc7b080c1017e008c00c8f6f02260bec18283328fe30d943f883bb078a01bc7708545210a04a48674ee180de420409490ca8fe30d943f881869ac30e4c2f98fea8fe3001c0378027004600643f8839302261a142f992070a96151c6b08129210a0efc8454d61a1aa0efc86747f180de1fc41df894fa6aa41e23f8c7f1129b41ec09490c28fe3151483f8129218d195e06e88508b5f17e490f448985a21b6a1b2cd6106ca1fc409f8957018602c4036806b123a13042448f3d0cae3dfc1db83851f2216bc4a646578fe204fc4ab891d09820dfc35a883510661f5c8c884790cae1b8a2d7c44f251216bc99e894e89131fc409f8957123a13041b283bf0912009c00c8393018602c403685bd089e254c88286b5107616cc387894f0b2618d2244c3bb077e030c058806d22ea440c7fd8489089d0d963f8813f12ae030c058806f00d60d9448e84c11ac23e1c8b883c5070a45f44b7894c9d930c9443f43658fe20d9409f8957018603040378027003224741c984c109b6452c2de85b3040e254c89586330c5a46021b2c7f1004e00641c980c3016204fc1b2896f8b7a113a3f0c835241247ba1b2c95700de136c1b2917c830f061c1b3c06f00d63b6c7f081291ff10d96260891c830f061c1dd836706ca1f8403587210c3112262c985b7129d0d961df836486cf061c1e083bf06ce0d942a28fe702523ffa242c3f902bd0d9e8008fe886cb4c4c7fe4265a686055a0c3c06b1daa3b8c0c38365027e133c77083bd077215fc76f82651db10d963f8806b1dc6061c0358ed506ca0ef41dc8edf1db215fc13284cd12ad099603580610a2e0fb44178ecb1dba3b341fc93430106104c75682651d910d9623d806b1d8e33a476a87211dc20d9428b85450a8e3b2c76f816501be40a4206857f0b124d0c36d8ec900fe03ec6b78ed705ba4c021b2c06b12dd061e0358ee3030e04fc99d84d91dc1061e035806d1d9e3b1c76a8ecb02ca04ac77085451dbe40a420683b701be1b041b28399090a12240c3857f06ce259603e80831d5a0fcc76e457f80d601b476782590313081c769418780d63b8476a86c100da3b3c0bf8189030e3b343fb88330b1615fc357896486cf05943f941878312061c330436580d601b47678ec700c2216449d82e1865e004e2c9826124ee49cc1d2801306ce0d946b782e105be403e357900d8cc220ca4b7c4db1dc11fc6806852f027e1fc4037806b12de136c7c3500d8a5e4d62802c67b0cde12824b7c13f09b625ba801c2330fe93fae01180192446044a4b7c0c301621fc44b7844f251204fc9a6806d00d63e6479e85930b6e4c824b7d307027e01ac6b0934d1f21214612c806110a248e499a81d68fe304fc26d87f0913b01fc12a47f18fe24d5c9838feb07760f044b785010d6a20d441e92090f76150c27e820124de40148019289201a37e41668cef05a22272806d0a1025241f484783ed0836164c84392fb06c60f54804c3eb0ea5401e0949064a00b030c058844f200704a48444ff1840e44ba4b7cfeb07824c1c06180b112de113c869496f9fd6))))) (q (q (q (ReplayFast.packedGroup 6 0x13cc1f983310c56129412986890d4a1aa401280c10452215435a898111d225e46e2888c90ab20d441d87950fae1ec442a88850cb6158423c8924910b165438c860b12e9215644288d912d223143b9c21323111aee195800d00061414037806b0e62091435f84d7087a1bb41bf84a70d7625144a3891b0d161ac441a883b0fae1ec423c84510cb61294352893f0e33180c2ca47118e221ad235ec06f0cf619bc25246bb801a0cac037806b0e62091435f86bb09fe24aa35dc00d065601bc0358731004e006421e82450dda0e4c34586b109fe20cc49491910b66248429bc603237d14d60948fe088fb34f4006443d89b61afc122432ba64e0cac0138019072601ac0a6800d0696030c058896e8697152c122432ba606000c988801900d60034282806f00460efc76a882f1e1a037c29c834b0aa61b4c35d811309ae0cac16a434b80d60534779848702da1c6420c824500d63bcc0368f33094e018435d82e112ad0cae33f86730949004e34786b2801b000c2828e8b00da01ac470801306960cac21e841908fa3d647c88eff1e7a038412c848710b2080497b8f2b247205fc0eb82dd1ee60034199854c88fb10f42828e8b00d60ef423e854f0a6e24c221ec06f00d614147458f851f0e3be429a847f0a9e24c2195c06f06563f8c1e4812d21010cae1e083bf21a5004e470800300c2004c003843d06561af41dd83c10ee62154832907d01b20804827904500760fe40b383971f59215600186bd11c2004c21e832b090e0f041dd8d8d000e14147458ec319de24e46ef812921891dce6c685051d1601b482c91031d86121c67787728d7b004c03786bd210604d482047739bbe24e235ec77300250cce06080bf0de20cca195c5051d1601bc99d933f0a0a3a2c99d80c30162113c00380c1004a0eec6c68cef0c321af4039832502aa088419585051d16121c094887b1f6608bc85146bda00e42aa21ec43d002701ac42a88e10006141474586bd00263acc23e8ec09d6701bc0358eb280271414745806f00d63d647c38eff083205b4243885900d601b479e8eff00de3e1c03092891f324cf478b893701ba4cdc009893a8d7b2384001850500de01ac7618ec51eb23e1c77f841902da121c35e86d10aa11af6745806b1a3e3484677893910b201b479e8eff00de3e1c03086db1d7a1af4478893b05060b82762cec500053b8e37685509d8b1414745806f00d63b8c77c847f1d893b8e2828e8b08fa3b162a886bd1276130448c4ddf8866030c06080bf00d60a041fb820107f2094c43d8ec50db64bbc6ef8d049d8b1af4378893b11e2462c74b92b09d871b4c2a84ec1818602c422789310c62131c99c893a9d7b1bc42a845378a6e3c52759cef91e2211fc29b893091c301ac103843d10ab3bcc7b3812b1e1910f6037843d229604b4835443d87824cc21a5c06f069610f41e083bf22a110f68a5836587924522090ce8d078a39e2006c5051d1601ac78b8f911dfe14e4243893080070d94001812111c20efc1e0800d087a081c8a8443d87760f046c68855000e0304058843d07ee1b6c3288325063e0aa221ec2072289061e0c287f2801b0d94001812111c2061c006432b82aa3eb40369059018202fc03080250442416c21e82dd20ee0c7c1954ea783420b34741d2650b05061e7fa8186801b0eec1e08d8d10aa00347414d8d850239fa006c3c10776001c060806d00c2009436d83f720fa440c6c683ef01b20964862917302ca17dc2f483fb0826088c7e6800d22293a0e1e083bb077e001c75191750b121b6a6b0c25d25092386090800300de4cfc09083c700de238485f806f025241e247bc0c1017e0caa006c037001923861b281870006048442a80070489222e107918890ab01bc42a88e1111623dc2a48207225923de037820722520f2489548e1877e0f0447085491fe24542470d153040e44c242ac06d00c2036442a83bf07760f0447088f722a645dc8c1908d040243a486b83f9007605941cb8fce91ef152486948e1a20e1524882488ba29645341e485492291215642a877380de04a43b9485580de420c84283c90a9242023b9c12d21990486001836500de01ac090877310aa3e1a3b9c34b00d61dcc7c8840d04023cac2aa806d00d63cf40bf8eff018202fc03086f10dda1ba41038f171eb2059406f82591ee60ccc16e81d71bce49dc423c86710ca1fee319921e8ee701ac1de8efd02563c523abc84725610d2e037806b1ec23d9c1de8f648243000c090932c86831d343b942d18be21b6a090c365030e000c090834100de01b4035806105a208043ab87fb1f0e3bfc79e8f171e563dfc0b28049040e3d6406e834b23660e5c0aa8ec2872f09640bf82330fea023c1cb87231bce07621a5c06d00d63cf412c806f1f0e0304030802507de17dc2f483fb1f1a088c761841306951fee168806f00d61fec42acef902563c423fdc06b07723bdc0958f0e8eaf01bc0358d1f1a260ee4687434b8eae1fd21a0c0c3017e01bc33b866d0d8e128429642d185020fdc1fc83ed06ca000c090806b04020b443fd858523660d041a58f508b0b01ac2c28d048ff70cdc13b87fb063a094a3fdc88900d6472406080250442215444588cd0ff63bac795812b1e0d1fee02087fa919b01b4035825904ae3cba445c06b239201bc03680611d7e3ac47608eaf1d0605942098ea69113) (ReplayFast.packedGroup 6 0x88c7c18f47082a09743fa822f04623d540fc8f2681af003409c80070006035c36084d70046141417086d10aa602fc1fd83ef02b635fc8ca42e1800610e40068139000e035c1b386db0a9610f424382e0887b01ac77b83b71df90b8617080030a0a1af409c8007001a0d9c21c801101ae1b6c2a5843d0046006408982d30b1a1bb437886bf0832059c25380c1016201ac203861907fe4d1c15484811efa1f147948f5702fe012432b4481876e037c79242e18272001c0068367000610e400880d70db61bc435f841902ce0b8449d443d80d640a476f42e191e22164253806102ee0b8221cc505018602fc037806b004e008c33b866d0d8e1ca47529219094a121c3e9892e86cf01ac01180190d0e044c67443338c8a18b2122c6cb0da21b542a98cef1d1d06b603580611dee3abc02180d10402081c77583971de1035e03580d71fea3b1a06bc201090e141436985530832035c10383f1035a05540b3806b00c23b342bf8ed31dba0374041843d0eed06b6060806b004a08ac0aa8ecd1da608841168ed081af06b410386d9018201ac0128f531e423ae419280d70442125a0d6c06b111205447fa8ed882a31b6419280d790f61af42c68877070a2202008c00702720034001806f00da01ac79c8f331dda3b3c79b841902da0edc79d854b1e123fd4035806d19f61cb40608061004a1b6c10082070bee17a41fd8f1d1e62088c75a804901ba2334801400780de01b4008800720aa04a484e40078022003406b8151035a152c0038244865704a483540078a9601bc29a80071fd50916003806f1ff2371c24841ad801a06b469e801100de42c20d6c0d700220034988806f0a6a001c26d86bf1fd505460a883c500223b8206bc011035a035c0c2817f018201bc01282010bee17a411190dc835b004498840d7801a1b040a8803d0022129c00180c100de00941008207048a19341f785f70be617a41fd82230b8606b42c7832b20c2429c885912702da035c12e84150fe50cae03780d904b207643a99239252a0cac82588171f550cae97b8129082a4322122c6d10a0a154c26d41ad90ce217c35a88350bd2203c6d7886282a304e4008806f129d01ce41d86b4802304e41dd9341035a0eec09c80111fbe04a47fb4011801a09142a5807500e60eec0038139000605447f583bb027204a4036909b0006121c0b6841907de43040418363040e00448524151883201b40309053207e059c0a883fb1f5208041039049072e417a0a8c06d20a63d2403086db02aa081c0a88fa920be40d403e825904a909161dd8139001a34f49a041ad877e0eec09c894c831309642c988610fe504e6195800d0006141403786c109ae04e433b866d094904e6195800d0312006401383930d82135c26d8367094e091430c81ad066604e21a5c06b02ce05b477443338dda008c00c811301860304036806b0b6618b417d8333069610e42c98f34887301ac7bb434b89fe248209cc00306ce10640c4800d0b12008c00c832b1fea044c16985050d82136c26b847b0696091437886ed040e129c30c81ad090214bc1bf80c3018201bc0358061128a246c4a386b5106a20ec41e87d70f5a1cf423c83d10272114421c816d094a145435286a90ebe18b41998d9104e5120623d852f0a0a030c06080bf00d6018401284dd114e389c1988229029e18ac6cb824b1b221454244875f090209cc7ab80d51d71186637680810106219c43288570d6a13fc41a885b101e389c6f88862835b0d9c1df832b0312008c006801902260b4c013839300061b0426d820706960b142bc841900da018430c80d702ce01cc094905720c6413412c817f24ee1d3c0d6461980060d9c006818900460064195811305a61b0426d84d708f60d2c1038619077e1064037806d2086427c7d890a902da0fcc008836321a118661df841900de01b4030807d006e033c048871f0c32410c84f90a9212e1c860b683968c3301b403081670f7a04a482b825920c506260018367001a0cac0c4861908320dfc253806b0d821c8476f896507a20fe422387ad1d5a3b2c41d80d10d6a260421e882f1d991c86195800306ce0624390848702da106403682070ec61fc41fc83f320224064818808306c600423f8c1291f391d8e390816d040e08043b180cf006e04a403680611fde0e5c7f6476382523fca390cfe507f23e6c7e881670e42081c7ec472180d63b1c067803700da3f54030839704023f4a30cc18900d61c841b3828106fe000c3b184871d8e18647f24763831201ac390800306ce1064195828106fe01b43b186191fca40440b687f11f4a0fcc8188363040e4064041801184b20364030927700e649cc42883a50022074c6b747f180d61c84140837f0c321fc47d1434d869a35423f8c0cf006e01b48088061072e3f5a3b1c06b08323b7c763896507da0fe40b68edd1d5a030c058844f00d601b47678061251219447728ed323ae49cc3b1418980060d9c20c832b00d60efc3f881890a723b2a0c4c06b12ca162c766857f1d8e05b403088550e1603840c4470b8e1610fa42ac439087b01ac0368ecf02fe15fc763816d0fe618c406180c100d6163c301862d1dc90d9e21e83668d7705fc0eb443d80de01ac398832b06fe003425380030a0a030c06080bf004600642c4824502263fd421e86bf0de21bb416984d7040e1aec6bf88a71c4e)) (q (ReplayFast.packedGroup 6 0x24c2006d00d0d61001e2c98942800701b4001800d0912001c0078011078200e41dd83bf20b241f484483f9040e3eb483280cf007e4a2484785930402413c40b872525f500fe007806d000e0034001848900220f0482c806b0e520efc84483bb20fa081c83283f91f5a033c1fb8d8f007200fc84691b30402413c18f907706ce0c0c47b403f80220f041dd907d077e42241fc810b0a0a154400bc6d302bd00460358eff02623ba2007c06b000e00340528011001e3ba41dd80f300d61ca406180b126460efc821400f800604bc001800f002207e2007c06b000e01b47768ced091200340528011002e3bf4360800f0e52081c778825902a2255c20683fd01421b6c43f803f12a609fc47983471de900fe42e80df00c218c4385834b0ead005e0358ced0e520912008c0a5000e12240068003018602fc036806b00220dfc1dd8047087a3bb4774820725123bc478180dd04b2106c00b815307e23b9c77d80f502c6002c27584dd0a523c0200bc06b00da3bb41038ef104b23ba406e81890db20184757840504aa06b4773834b268613c47804011891202940358007001a000c060806d00c2009400b8eed1dd2062477b80d11dfa0fe41f68eaf1df600fc209836300221c7c3d483d507ae13742e293431dce095412e82291ddd0346035800700da3bb4244800d0006103406f82011dd601140bf82071de2096406882171d5d03460a882331d91005e08583bf002e00e406180b100da113c318828107f204bc81c8fa7040e0804067903b206e08cc12c8e5b102d02960038489001a000c06b80a501a10a06097903e81e70a046c040a5877600e4079812f014a01b481f903907f21b0410382011f4e40ec1b3903681e70eec01c854500da0184097903f2072411c1fc820708323e9c81d807d019e096497292950402205c81b40d181ae151403580070e521224006800319da3c041a580f30c9a0bd430c80d11d5d0bd620c806b07f2054c77b83f11dce0d7477d80f509d60f5491f814081a301ac00380d7001a12242a28f01069610647748003007e03440d6c06b00da3bb403082071de209649729295102e080477540f38a8a01ac780834b1dd201b477683f707f606b206bc007001a003c2c4800701ae0034007828100d61ca477e84890d82000c1038ef100da3bb41008eeb02fe03cc36d804501c2096420680270032085c75782330726205c2bc87230e9e06aa10bc18900d601840a98ee707e603d477d8ee906c6058c3814189818201ac012808100fa3bbc7578243044103ce070840d00d601b477684a70dda151c780834b01e6163c42392fe81e701ac0368eed0186030431681891e05035e00680070006042c1df8017a626410a007c43d07760efc83d40078006049400b8497000603cc244800d00da01ac09182f50d8234f467380d70a96151478c8cf31e1e081c78486bd06ba011c785800f04b21b6c30c8447000e085a06bc003002e048c06b42658cd2198c25240178006048c2448017001a000c036806b00c204947848f1507f2081c7588f0b007e472413242f580d61caa102c7150dbd005e0018123040a003424b8489000601ac1df8eb107e601b478486c109ae11ec00b421780d601b478480610b86163c10082171e0d081600684970006081424442658ca205fc12c8817072e1c8c08c82f4840b035401f808d077e10cc036806b00c234f4360882f09ae3c2478382050a8e081c78c87211e15081608585530a2e099200bc40d01e6030c060806b00c23c4c0418363105e3c1c022817f002e4ba410291d7074a0f5c78d858f0b8a18ba10bc17f042d19461008f068c9b152c36d461980fa0204060806b004a186475b83250441186603f808300d6054c1f88f048aff4b5c3b291da8a6b01f40418fbc892f000c0928003024e01ac00181231e2d1246338867f05ed1226001810b264d120696886b488fb13840a04367846605fc12c8813102e0cdc391874f1bce47040eb82c505ba0c32199c27f067d00360018333001a042c9a94333800604bc00641518a5e0542170c3fb02bd091606180b1264507e6085815e82a314e49834139807e00460688090801b000c035806f1df2048c788400784021632001c00d002234f406180110162054422780070272000c037806d00d601840a68d071daa3d847998ef31ebe10640b6848706ba4a24328929d1e9e164c1d292e905c23aec0aa8cee82a3001c09c806f00d605447b08f5f076e3d920a8c01108f9035e037806b1e1e3c541db8f108023001c09c800d000601bc035801101ae07e4788806b1e1e01ac0a882071e15054603583331dd2121c76586c10a9610e41b38505001e1b6c100815511120542007c25900d63ba41a584190a0a018436c83fb048a0fbc8e4858f1e26003c3f24333876e01ac78a42e180fa096406992fc83f3035c003932481af00440038139001a000c037806b01ae05346838ed51ec23d7c1db835d1eca07e41998ebb02aa0b82199c72701a2010c04841f980d601bc7b08ef3090e106406180c125d20e942c7859306663daa06bc011000e04e4006800300de01ac1b380d71db63fd4037806b1ef2120475f804301a21cc40b385050912152c0fc86da8913154c3688406890301ac03787310a0a030405f815505c2154c37883311edd0b862a5871a83f30304037806b00c200942fb85e907de) (q (ReplayFast.packedGroup 6 0x29fa7a2c7f925813d0e27e8c509e8305640ad805380a6044a3b1c68f0ec53cfe05b852a9dbf3b7c62f44c98992302a79dc70f0f493ce623286809e6f17f47734f3587a60dfc1ff4f318bfa24ba797c69318253cb613f86369e53180c31b4f278bfa09fc7734f25841e1732772cee51d2e4852790c83b0f62165a78fc13d02b1088e0c582229e3b05e419f4f1b8bfa18d274ece9d0d61168e2d182c69d7713fc2808b109cb7396c75d4f198ac2182c2e64f1789fa2ffa25fc4bf098630b2052c69701493c5659284bb15e53c4e2fe832e8e231c4423c4f1185561a441714bbb9e222eea396c72d14f62aac25d8a8a8e5b3c4c39684c714d53c4e53884c115013c462638ba49e1f2be42608ae89e17140427f8bd29e0f10a42954c8b9e0e2a5c53fc4fd14fd1d8e2b085fb1c65018627e8c56808f011c3b184cb00c23132023c0471e16322a023c04718853c2e25684c1181d3c2660084ff18353c1e54b8a80991730b42558c8a9e0b15ac0d9858c9e07242428087ae9e0315842fd85cc9dff12e42668c0e9dfb1a443478ad49df71014073844e9def09fc19c422384c6088a777c68b241d3bb62fe93509dd707f42c64ee9a6361b82773ce9b25613b96301863491b7236c3b54ee18bfa172c32a86e09dbb3b7476fc50109fa315276ecca318bd3b6e0d08da98d1636a276cc27f1d7d36a66d492b09da7068450845718d4e15c43404ed18a1a14246454ecfa3321aba766c6a50d013b2e93482cc9d9303749a44ec786764c648fd4ec58c16354491991be9d872bdc27e8af88e1b1c343584ec18bf209dc3294ebf834233d25dcd187258124ee49d8bb89d77316427e8c629d73314427e8c5a9d6f114c6414eb5821a226a651c4ff0a02328a759c44710f53ac602e83929d5f182c34986de9d1f0aac8074e5b8a0213fc6534a9789fe140454b4e3b898638ea719c399096a38cc3594e3d8ef620ca719c83b0f6216526f4c1a10ab2377e9348d5e9b7f06842ac868d233536c6155869b0cc136ae2b0860b10c136a641a9209058e19748cd4da7a4ca0b323f8c55b0fe1367e98d892e9b3b1a9c1794d998a022f9a6cbc501199936460d089ff93fe463210bc2a5042d363634686b09adf06846afc2ab058d0dee1bc837a9aa3158430585ca9a7b000c45b4d0d883a1dda674c2770495339e219854c9873182c8df48299052214a484c003121127fe1558d5e883f107c22749818d3e16b24bcd2bb05920aac56449758d4a16b242fc31d10bd25be35a883524124aec16482ab1595226e44d86b292d30bfc1764965863a21924a9c8110f7e4b024a7c003122923be00188ee929b000c4874947805e00c411480c91d0d246606280c712312516136816f0661250e09e8dba927f00c40108112927713f45dd49398d061ba436d493188ca00d2497c6970dc124a6085813d02b900362b0868d001924962198552924347ac67c491da56247a467c491ba576482c9584919845200cc743485190a2213247fc4bd098230aa47bc603243d18663458619102123ce40788f1904218d2474c6930c061b7a470cc730c0631b246dc2a7059923662fe860b187123362fe860b198d23162fe860b18dd1206240833e91373e7c41a488d88ce1a02444c5090ead22166668509197107a607081e8910313fc64f487f8d0638f243dc6ed0aa521de33186da804b0094060822890cf0a7c12948658d06236a431cdbb23d64b12430c3990b2908162fe820490bf0a64129485d868e30f242dd1910a6d21662fe921e90af017420347e18fc2463242ac7b3109e1b820e5c39103961632428c8372561211e32e82c8905f000c44c4817897612f461a4813870a46723f8c68b23351f9e1c28fb88fcb1e1c95d47c59b4e37c23d7c00311fd1d8e25d84bd095230623a8c29b04a51d2695087419aaa1b8239fc60b156d1cd6301832e8e6309bc315472d897612f453d472b81b61eba392c4cb25e11c6634b92168c531a4c38c438b86be0e2a2c2cfc31f6d02a606d80a886971a3c1a54281810a0a0206ac03b2381024606a80908873037c3f3415182e20542061c07f0d8a1b1c0418dab239a36a40408d9f25be36749858db10cea19b43144027804a1b140608229004602fc90c924100d61ca471980fb00de1cc401386c701863a1c37b84130b0a01b4396825908721cd4296847b02d24a8c93d89ff06691c862f38de885a305c4168471b86424a4a38ac6e924fd1c1e2ea875084d709ac39f46bf8b6e0eba35ec65711ad00162c980048caf01fc0408dba8ca310c413780ca8c53164c2d6876e8c4f10b424a8d988c4b068411c4619906e1ac22c4cdaf034236fc40a44f3913617cc2f488a5115636bc40887bf2596227a277c5050ead13ae45184ff113d12ce6d788aa896300740188392892f18ec74b86b4891319fc179443d885609bc2eb8628800b00143834397886205cc294434b895a114c24743478c0617f461b42f58d520bca168c10709dd0a0603580e31a1909562b88034840b1a2c102424586d61d0210bc6ef0ca506b62d0842e832306443a44189820e13cc8ca415188524d2a079c3212619035e2f4857307c6176a068c3250dda0b42058c6250192189a052c6030dc221343c687cf05c619742cb4061895e12cc023c4b918c500fe028807880231a342ac92cf0d61003e007891d09622462007c4bd095a) (ReplayFast.packedGroup 6 0x132c26289f29cdb1a1c73647e98a2a050475087e8a3871b142f48864a38317f44789252a36718d494d857aa34f083c67c51a3865205f242dc57b10b61fda8cec7b1109d45e618d9178a30f0c6c0e1917887d30fa427a51838a6e4a444b5518185f2480a8bcc2f91acd12a62ad879d0f6612a42be48f3863a0a8437783548b9723cc2e5517780ba41f240ec697103945ce5ef85011779454e34b91e723f5454607092f4a29b104c1b1839c844b03d40b18140832b089411081950bb544c62b385dc9257036403b400f92124c7c285813f001e142c7d9892aa25f4a843ca912d8f420cea894c4ef1d1542de0ea85969ed341c485b8f68800f106c0bf8006a24f0ab4189511588a6122a885c13d254144263ca83109257140449551078a02242274bce970d61440e091833aa1d301b486ec67d0cde0bca86dc2ad0cc1435e79985931ec1255e15882e289533d340cc820f0495003e23d800f125612a44ab4d878142361a7f8c31b1fe143563788552839717dc0e5428182e60a023fec5e925650d9e067836689cf058c8fb4215842a139a003c5930ffa001a14fc29f0522032a869c31f06a94346026807891eb0c8447a50cf86421b6a866c5f7234537266e486b090cf14248fd4097812e219a865c0c5018e18aa864c5dd04d616b240cd11b21ca3f1c40c90faa18f021404584049e2f021c04584fa9e133c5c784488d99062232862c56b0366077c15f8196a18719f433782f0a183077c0cb4ffd8d163ff285fc31f02bd419628285508a4313d427d852102e2032a5f3d06517cd375e6eb816f02b520260af815b01fe2022768c05b0225132676884c9194d42ae232837ca09b021c8ca80bf00693ce63548f38839b0734826509b8646057c0ad810f213539b615c8e6ca153084c18a50a78c3e177211ac2130469403680684ad09822e9a852c517114d3f6e7ed8f0d26523b5274ace951a09428e1168338a143145c2a8509f845a33e284ec5f90a0a1b9284dc0870069425e2808a20a11f442494690daa0fb022c83e50878d8e421a846c20f0629421e6419086a117341474a92a293a3272c28089d0a113108c29550178292405a843c4632599098e13182690bb9421613182208123084c188404380860242840c16f232941fe0ad815f23264a8a83ec36d006941ee1508252a0f309b41145045a08a2672832cf0f098e41523c0c781058d3f0e0598fc2a0c71e5441684e906253ff634a8ffca09b0c8c8264f079e0e13ea317c2750c5d418621683ae9c1f1a5c707505f85724b327dec3e107fd3ade7de8eb718b120766af881d1c1d416e0a384f6a0af41bc9978f66a0ab2b9457484bd15e540d681a9026a0a7084c816504da34e4064826504f8d4e320c340504d821e0b5a6cccd991789412e3bf85cca0930dac80c4eff89963bfa823d12121ce08b4888504594aa084c55e488d8d522232821c5e10c3e0882820c10f0069406615d82bd0069320e15f8c82818301b40609018897727b451084bb13f9320e160803498c713142658c008993142c64144bf897e1324631503f829213ea81dc6e31aaa0c52233c6a908ce0b04340445b88b6143490250398a0a214281bc0a108053c563a0831497cf3c545814bbb97762ed45e284bb17cd2eee5dd84c1097a2eaa81ad077024a3dca819c14709f540c61888d550dc940be3c6884c8203040408186809fa71a2c7e9502d92424b12815d0e1256140a607f815aa03302fc19882eca02f11ac27b4aab95161404555485190a24d4280ac5eb0d8a471a0a1c14306a93b2e0d08eca989b313426184af1831344668884029e8b3d144255013899a29aa808c68b08e62ee2807c4c5099a27727efc4c5099a301a014c0291fbd40365d284b5176d0fbe1f786daa00711444164c4d989a12dc60550019d060b1a7ffc20f1ff53ff63498c989ff70f4c2e84ff9945a068455c4ff783be0bca7fac36b07613fce2ad85ca9fc714347f14ff1860a37627f7c11b20dd3fb613f8fe49fd713fc50a4fe989fe2a7a7f3cfab05a93f962fe8e9b23fd3f8e22d91de9fc30dfc0084fdf8036044c9304a9d89fe2a72430c5fb10c13f6651981a1157d23c63fc88f09faf13fc4e74ce78a0a339a7eac27f1dd13f4e34a8697161d34462148d109fa30c1c1a94fcfa6321b827e6c829125d3f0e05b852c9f7b115422d8c4c9f73112422180ca96232c4457c47e38d4a1a0412ac56f04a915c62b88034891b1f8c2464fb790a23bb27d9c68b1fcd01ce039857c9f6314046294fad8a161d5a2d1c2ab0b453eae0d881c100690eae1d585ac9f53182c6384fa7998614046354fa581c20c3a039c79d00e5254e4a98f4c9f2f3e5c35a457f84ae15fa7d1c4ff18f12c4627f8b109d1f1a447474f998d5e3e5e8cc92529f2b49f440f4f938bfa367a3afc2730ebe1452652cf93194938ee0868e3a9f2713fc6304f8f84fe4c6a506ca0d09fe27ca7c6c1eb05e53e2e04f815e9f1314046334f838556043416447c18dfa105c3e083d498ff016463f4f81a522494a7bdcf4d24661b9278ec27f1e393dd63d083329eb70dfc2c049f189fa14044f84f57a3f647cc6af45a38342168a42ac8551e9b156c2e648db8342236c11c4f178a023c5a7a1c5011e85018628080609e97068494c40f181e218ea7a4c27f23163cee79d83389bc747e46f182c89e8f14045434a7f8a02)))) (q (q (ReplayFast.packedGroup 6 0x15c234fcdad03921a7a9b9c6ed1c99146e28d905aa69f17a49a74ecf9d9e160a952c0330442089c13780d6a51b17bc7084e4d8d8a39328f9cd5f23e624ba30ec61f0c39460618d917900b24602931c10b1a69489e1078310a3bf0c940ac51b38d6a04dc39e883c9e773cec31b50cf8bee22fa7f1c321037649a27d1c6d10db20d427c3c17123293c3637892269c2f318c1e28f869be715b42b385c282f71b14803817a990b15648d9418784ba061a63cc1351e19310e09e84fb07a63b12588c321057a043c70b45078a0e0b1a45fc687219d22f62fd86348e734a94198469f8bea1632344c5f9226111fe01d8738823b11fc08e86890d3e16cc64f469f823a1a7c95888350f2a22f433885b3160a2e2234fc6a50d3e011a344d2b110664644286921288ff047435285b319090476344811d24c5047e172847f23f5047645e86a50d121e5445f8b1118860ac463c84ad08a647fc9268fb3243e20b4419811f023a14342ad855f0f120b8c130823fa3124a8410c823f028131e645e8c430d4a2c443ca84ff117a0ac4262924d1f66487c08c8115083a1fa49504c4f86fe0f4c6c34c438d4a22f45888c430d124dc45c5928316a9310e3528fa3098a47fc45e8c430a1a2df2621c45310661f7c34491de9623310c5b28a8d8562046c25c924c917f1e5445e86a5117e2a349b88c5f0ee62d92546cc43189e12e434491ff10661f7c7f148bf917a48246b787950d4a22fc54684ad152e22f43388b05149d22fe45f84ad117a1a94353869f09aa046c8378305065a41da582d2a1027a37cc7d948bf917a1e5435284ff18f24dc4644877316e522f635385b3163a4a3495888350d4a2c143448af908a62c449b88b2117720e0c1c489a7101e1fe445e88bf1642156c9298ac7105a067427f8213056e1ed43e08f4ca51b1a9c2d98b1d0d122be49468b2125062ba2946c5eb0d4e4a3458853718bd24a3635286711bfa37740a3928d0a554dbe0b9852aa6db0f946a450378bee40da11ac5fb0ac208d26e7c31f1b9d4d8606e93609aa7037c6a94e7d863646021afc35f1cf910ae058862d085617829b5c3df26b14da63e6843aa6cf00f41e29174a6cb16848dc503d84ae40f29b1c3bf22e94d8612d9276a6bf159c2c6535d86d606b29adc5eb04a54d662f48d94a38f059c8e3472b807a1caa7cec5a11ca53e6e01080789d5b3e6c756464b8c96113a7c8d1e304513ab67c88eac9f373e6c7ce43a3890e0e8a9abc40b06be0f5a0f4c63303d14aae2b68e729f3704a47cd51c7881e4aaa737c8271cdd45d606d8076a07b08b414344ed885213b20c3c081030d3e8611687da9f23082c7d04f7f9bf6449a2cdc59f0b35318e6318f7f077e45d2631c3b707763e4225fc4bf099a318a62dc4c50996316a24cc5f1053a4cc2249c49909261a02421c0e110853c3685a8f0d025a40f225dd1c709754d562318ddca6834d047af5321a6423a8a9a9c05725e94d461b68392930315b44c0534d81d64342797c6951e5d4d2e0918478a687007c0198392a3d346348f49188a4a302140449250a09703849034235846a084c82587669a5b34b42ef533fa15a04a4833533d824a407299dc6ef1c1949d605e80bb0116022493a4da3863a368a1d0c03300620b0a012c25104a600941d053399d9e4b0298cc32526313916203840306fe0f4c722451987ba146427a53378bee0a4414f8fb907ba100a99ac08901163422998c3210376092a7e7cfcf06754cbe28c8552a65b10ac5b8532b87a63fca994c96b0b2e06640e8820ca64b0efc6f753238b5a170a990c3bf1d214c7e06d80d91c7d4aa634892a91abd4c6e32e82c6a6330a7c1aa41318216049c09881332632012c67953198d061a1c85f931b05ba4c6298dd31b041633b298dcd071a76082410181f71c6237944018e02a6330c346bd523da47a15ea98bc1a11c594c4e1e383c91cf5391e13082591c8d4c360bf930b84b20762983c05702bd4c16206843aa60708046834db18ab236c242dc55910b5429e33386d5214d4c0636781730aa14bfe97f8e791c9e0f041058d0ea5ff0ee41e38e510416344a6e4c6911b91205e635881719854bf626092fc984f309c40b8c02a5fb131c62d43d980a20f6297ac68507b14bbe0868ab88513038414452df855a084c18b4f819f02221a967c5eb259b15b42ee4e9d8ac217ec74e52b38616368a674d1890672083c67444a984ee12a294ec4950e7513b61bc84ed1d0d4a4e1918d66911b223401a528d886210a46ca4ef980c601940348ef8a513036412b8181007608b41428341034d4a1636386da891b1a5424686e2a5074b2c2608ecea4ff17f42e6527da40e3d32803c431200d45462089150a4f71d4c94a83daa4df03fc08184f6a4d30bec6b35241888e0ffa30dc61b1b29106e64c84af18e1001620d8004819f033c03b523f88420eca0ffc1ff231148de32f848e9d2f3a5c31d500784ea18aa09ad32b026a3bc6094906e825704ac09a9006825704ac7784ea19d420502095c12b1eb148ce07d8140a42f478c1104745a3c61d1290ac3d309e9482e4cd92bb13890a2612d8288a40f0604116830ea407163c0bf81d8a3f30c942f58938a3ef1ba42aa4427809a044a146c42706e60a32898c5e72261479e032806705cd476e025820c86af17c41ab51d7821a4c5a8e4c05d039d21fe363887ea38f) (ReplayFast.packedGroup 6 0x13fc62e517da356302a806d00d17a212ac5e24faf80fa020c7d740b981720cc279cd17d0c6644aa446cf391119490636386811cdb11ac234803486f30de4736517b881a1044205917aa0f741ec9b7417b82f64a8a2e6c6b1106a203c332822d0b993a763468e9ca4371a3433251f9988229e448e8b5c84bb011440d4185830a097410c51f58bd615d410e85dca3674cf47ae519b86424a3a8b8c8cd199545be135921b05dd042623581088ca3022432851498166031c22750e1a1c21aba860ca271466460c51644afa18212bc2628b0ea1832bd425c8b0283d310440f440ed81da113a70dc2fb1c3520a64148536a15b08742ba90c0a1430f949ac4fdd8bf24d3a76bd1f506751f963f28800825b3b5c0968fdca0ff0cec96892b0a0f7188c6ca4cfd80ba33f282fc1af037a00d2821d13b222e18cc89f501d855a4a627c2c30323f93df66648eaf19993de680e90ad0246419a7a3c1991a813c7e339866b0cf219fc7c84ee58d264e121d1c41907453a6e18e92b288fb05ac23e4097863e025a730c4132689192e076864a9c2f17bc9204d9b8d8a47e21abc2a106ad033e01b80ce957717c455d461b8bca186a290c4630a41318e2f29042989b1a3c71940d381a6398260dc6cd20fd303636990a0957b1a1c82f4abb863a41ea55ad35f18992abe37892dc8a1730342858c1a848b1cec1228402954f155436883fe953b05bc73a4a9186860d2436d4a878ce2122253bca7718c60f041de83b91ef929de53b8a87078e0f0c7c24a87a2de0f247bc4a779c2e45c200ac0152291299613d86050c6d294613b8a41886618ea4ccc153080525b608d91b291574b5484048a9863e360a1e8c5f910a1069e0d38f47154d069e1e88abd0dd2069c2828a9d157622a454884cf0b72155455a843323a522a61e88abd0b7229dc1e88abd034e141454e8abb156a0e648ce85bf155d1fbe15891ec8e9b1bc418f896d1e19199674d86b08abf042c78f43d189de069a1c3c2ff1e19069e1e886e9157a1a2c3788a65153a2aec45488ab14a229dc3328aaf099a4ac47728497106a20ec419883f04ee09fc13d82830ff21c3c3c487a70c6a181c9c992e50e9a1fbc0d391cf0fe64d242af919a834f1974159919b0af60e1c0d347ef8dd22af4958883f0f4e4e4c55a8a4103c6266453b86e9157a133436986d111561fbc54380a11b354e4e3788a6502ea0cea543c6d30d9e1b2436890f90c9a43ea528ca9d15760f443748abd0de22994958883f0f4e2944319833894a31ba41978abc92d30edc9c94665953a0f443748abd0da61b4455d89690b6606fc55a86031dce09dc3324969953a0f443748abd0de2299455d899904fe3b9c30193a0924b078c4b443d1950e4e7c53293a5155e249454e8abb0aa2129c9cc8abd23fe20ec387863b04ee1eb441a87950d160c7c1ac8a7705fe204c1c28a4114a20f44158928906214e9654e8abb27322af44928551094e3b949d0c5b315694e7e54e8abb27322af44928551094e1a2c359883b0e1e4e84492855127324e7c54e8abb094e2af434586b310761c3c31d8277064a02849d1c80904a54e7e54e8abb094e2af434586b310761c3c9cf53a1a31626629ccc551099e2a449d08a9d15761a5440f919127321b829d0ca9d1576249431a93998c064e629cfd18b0bee26629cec6030d263e529cdc6031f294e662dc8ab4a6671a149994fef89723fba54eca9d1d654e5e09e90a4a72b255c3ed9188953b170455e9395150e12b4548851715394e562e08abd23fe20d43fc85bd0b6e2abc53b8ab50ab215ec1c28a86a72715642ca4e179c2e45f29c8c39300ae100a9c7d38f19c2182c671538f8bfa180c66f538da67e3d729c3d0b920e604a47b5464b884a192a9c2c5610c16165a9c1c1671f654dce29083e70196148e291905aa33b1564474919d0c5123c62fe88f125814dbe2f085db04de18b2706c6f11c193e567ca8634990b180c642535f899a12e42628bfc9bef02046fb4ecd80b60e4a2b2c5651d990e861d0837685970ab416553299b4e25aa6b3d09920a204a479941e5841a09c40f242fd85fa359a8fad1f505c54c6e3018ee6a4e3179c9af5193856220b27fdc559109621343fc87cf2651340650585c1141119060d087f924124c6c2be463f8aae195493885dc8c7b4db433d8dfc85d343848ff42d18cba3fea0a8c2970dde434a09fc5ab1a01021e16886d50d0e04fc13a817327064dcc18f815f01fe021c17481511da21012174c6850daa1a1c7dc937f080d0b4613a8173066a04fc9c2827502e64e0c9b9831f02be03fc8c9808708620b4431e936f0de2190436d86a70c7e1a041748d8385460d6231ec27502e64e0c9b9831f02be464c6c186ef0c79360e13a817327064dcc18f815f01fe4204168813f270a464c8038d8320be4e1a9c5cb6f0a022e3a9c4cc770a02333a9c3ced10ff904fe9b9813f0bf2345209fc31f0a0a1a0c09f85b90c814dce13a817306613456197894e8c8310c468a93730c5d18fe12a8d83009a18fc32080eea70b05cc13a8d2f010e4e0e9178330a0030ab48004fd18dd60c6c7e8504980de41221afc41706bd4e061918938a6ff016c49f8392845f0234117908ea6fb0ddc1d6537b8222043c12a537980b634729bbc0571a394dd62fe8f4c9263084c7804103820624c292ac5cd24aa0c422b8c2b91cda)) (q (ReplayFast.packedGroup 6 0x6ec8be86b516a620d441f82770f2a1e9c3998339041e2b448c48b3a96a71ad441f87a71a7a2b9c2d5d09b09fe308c5d485ab16a5426e6048ba51dee2772573cae509fe2b9a311c6210c46032a23fc32d156a135c89e85c3040e07d410582010b1e44848808f7321ce09640bf80d908fd253e4a78d94a10f478c113508384263d3283ec7ef2312277c1098c14a0e305e4749505f8fee1dfc7a65059851e0a6c065504f855a3d2a820cb5f20323502615d195245d2946528934696ab0684800490d907e1e9c41a879516aa30ac5d5890d15d13e5e7cb81a6a033406453d4733864a1cca485cb57186a30cc5d68aeb121629ca80cc1a113d940160b7855307f648927f3c16f02b13f869bf815e83b70a8c0ed465183324e4a001c0030ca13f3600192409cdb000c736488d800622327dcc00320bd3eae0019372953b000c54e474d80061d3209fc003027d1a7e001869e8207000c0814255800609523f1c0030fc53cf6001937a8ae3000c2b841518006054230ec0030c3939be0018e6e9e73000c8bb4f0380064cda745c003263139d6001904e9b5b000c6d641db8006076a14fc003053d148600185209c2b000c83e4e0d8006421a6d0c0032135073600181cc9a5f000c80c4d2580063ee2641c003190534560018faa957b000c73a49e3800634ba0f6c00303d9077600181dc852f000c14b49e1800646a2065c003019500d6001803492eb07f4329496da3d635ba4a7c73b0b592536219918a926f140461549158672083c13b824e922318f42288c3d0ab6464a487c46f232524368c48339041e09dc13f824f13c5242e34882ad241a1fb4386810b027a09fc8ef89e49213066442f49078a022d52481c31f0dcd23be3c1879d12d523462b690c8916f0c7c8e14899820a0562438c5f712c91a26219868890c30ed43ce91850afa083c2ab85dc8f5f0ab45dc847724191cce2fb80a104a112a638784a90c6d1a261e98da08b571a443588835107e1e543d391890672083c13b827f049e278228ac4ff16a5115e13180e505510fa69c891d4826f20847964113800639b41f48034817f000c2d5406b80063f9a013c20f0d1100662f586da800f000c08890408007001c0018027060e3c0c22b93090031009e001800706161cca011c56110c1006605f89711e19003e37885548007253c03585150006136c63c4003929e1454035802300324c9c63c810b0226129c26b802708f6000c98887af116e463427f8835107a241c3eb873d0a2e04dc007482f897225b23f5c1c904a517fe2f48e0c804f43a40134515800e000c3d782ff060a22dc44c84c50d22043490888d088af001c20cc6f1063e0d621e8c10d242101b62828ebc804f001c013806d05f22a1c55e439f823249321cec5ef267504de08c907102ce04da007c52f00d63da420c800e8257084c4a940c18bf63cb2007c4ff0a2a1fac9398d25073a115c23c4007818204ac1848687000e0c8c0078027251a136a007c0070182000c007890d02560c2448a84a705f622dc8c68833232214dc488412b801e0304001800702560c343d784db09ae13fc35489070a2e4af2095c6c10181003e001800f025501be1558697125e212c4268fcd24121e3496482e4801f000c1cf89030b6e2444037806d001e17e42fe89750ada243a1cfc00708f61ab426b400f8d5a3452003c0c1000623bc007882f040e244448682010256001c219839f12061a3c74b827f12110e7e00183d1025716e448a40078006003c0958007073e240c1e8c06f1d16401428283d0873f44a449b412b8b662432003c6ad1a2a001c2fc86ad105e000c037806d0b8625342b685ad0d4e234454688b6800f030434786b1106a1fe4103800f000601bc036806b121612e49298bb9025617fc79c835d073e001c9748f3d220a1c749b3412b8182081c358883f0f4e04ac3588835101e000c48588711772313c7f9482f801e000c2db890c8a87081c69e400f8a86003c0608003129e242c1848303040e080441788b7055638b40d089099a7a21c22a1c00f0b7e253a007c00f0a860304001868d0d6220fc3d3820702563854438412b91de01ac13f812b0665003e00780030b7a242a2a1c0031221003e841800f20b2150a3ddd0a32311150e06082fb1b1a20cc8c88003125e22da007cd8d107a1eec7f08003122220bc76d8871268e000c219844712124c5400784cb0a861414745505981823634419919105f6000c45b87af098a416408d89031d1614148fd50838af21ab42c786310b854166037806d210641629ccc32504954e163469384a7270a7469e53858bf619929afc8352412441e93191ee9ff709dc69e4ce98bea33a270ac2011a7b0c9405089818bee094a060c0c10f5e441c3d7894f000601bc0358c79098a135c8ff88350f2a13fc48390a50a2e118c09e88d11c2a4a8445b47338e664c9a060c0c10b8216fc69e806b0d2e000c488890b130224bc427870f0c6e09dc2dc8ffb12192606037806d0bf2180c2fe890d1302243a9a2c559073215ec4ae8628917f17c445f4f218ab23c82841c59321054cf69a7867b1bb90f46037806d07a225d296ec37f08f1485e2ed85e104de485a96ac26d1e3d10d62ff84350c694b460af92b38db2101a947ccbf04262e228d5c6cf0a990a2620882889f6b1b3c36b8358999f333c47f8c60994308b47da4c5d9942) (q (ReplayFast.packedGroup 6 0x23491750e987f2306c7fd50d38efa1e248e750c9865a44f2853c21323d125e651f8afb021a25e284fc2ab0d22498c9074c218d220aac93648c3a3de383c0918e9291832b6c46188c115f62ca47d9872525da308490f509b830e2e4a82acc690a023302820c0dd0ebd283605b82a893e327c4506501986fa320a02ac05500b2057a2e7c21325be4b9c2e7489b821a131444d4ffb8de2467a7f8c60b243d3f7e0e192689f630bfc14c84189f5b2db427f8b849caf07140d98034999f141490a41ed86a615440f685548fd717d43f544c7898e333a708c3231c21119e34286c50ace119a055c0ab1cad112e0b78838888b112c22280ca9e7f47940804f11a3fe20fc3d388350f2a0ba484f83389d83131425c8c469b2313f47d84aa5954a14045424cbd97c214045df4a41948232f2291c4630a4506560ca85de8a5302cc05b852899e302cc79f4cc78a5605c427d4c2da0da04a47b24c0f87fe4ddc2014b7d89fe14045be4c0188424df2143c775050d245e48b8aa297fb05cc0654be58a022a225d5ccc70a0231ba5d4ca890a022aa2574cbc30a022f92561ccf1258904260a481089483140463249178a022a0a489c88717d5241e4978ec1067123ce2238d3d206e4d1c02e93508fdb1a2c3a68419094e09dc3578fb3107614143878a4121a91c6623287e28b5729ac27f8a6e8a1706ec69e446d833247ca0f4c1991ff5047e24e81e902c6047c24e8c3508da2d7c7f88a7b15e6142c4f690411ade04f43be90a50f121fbc60c450b8d8e2d7c7f88a7b15e60ac447980d10cd2146c19a826d06ae429c0cc9299187d11b624e917c82c712740b181e9985a14046054163893a142c53d8bb516be0cb457982b1186a244c48b811f08da30943638447061a392c89d80d113da40648208cf523e61e040b1827903d1142e343811f093a0c8c2368515184912763f684bf023e16ac3f6850b093a241a284c4631609127638c850523fe20cc8c88509093a3c22284c6910a121b1c1ce8ac3258e29b41e88bfc95872a34607449d88c612746c447ed8b56047c2858d9100db129c036450b8b56047c561868b0fda3fc451b45098a1614242868c0e8b5716ac348890715d230045dd8bab0e321acc7d685050a1220d45d38ba90f2a442c4534c019e221c946004f11897e0ac48c68719243e4bb49268835083a059c3928a8d022a1e5427f87e906252ba608f85ab0dda2ba46c84dc9a41235ba6c8c8410e3130860b3841d0c2605dc27f875e920f047c5a7890d120d127626d84a3093a0ea4724490d8dda2434574c4a725a5244609e87db864a35f21e8c4c507a116ae08f8ac315a21f6c2d58a370d161fb2486cfb31083141475947ed95ca2ffc1e847dba0aa4bc457445ab86461a1c57385158d8e4a3225ec21310a911fe109937488e71bc4869411f823e31045af8af30d2e30d4605846d097a3092236c4ff1815047e23f811f08da300c5728c0914d64ac43f68da91db6246c1978757106a05ac270819f01ea18242fe8795047d11b623f811f0b56210428a82b10fb612b4345847508e611b491e855b241a1cb4536890b9c4e069a3edc68b23fe3ecc41a88330a0a1e543c492a1231204f410784f708a2464c2ac855b121636443ed8f10921718f40d34515823e11fc42082b10d16145427f8475241a29ba420c11f08fe2bc451b8ae7108211d448d484190b223dc90f85f921d116ae08f847f15d629cc48d87ed1216042c09e884088ff047c5ab8ac314921a5c1558edb241a498c4da411f88fe047c61a8c4115e62d7c6058697097b16ac3cd84bc8b57214c3708537110e17e461d90a1187d12f634b92a1231204f41078501185a429431e8c19187e114c443855b2326212a0c3c2b10d16487c8c68e93106a20cc41f871902ce1e543c487a7083a4624171833901ba061a08fc47f1222047c86484be823f2444610847f09ba1a2c25e8ae5174a0ac46e4832f25621d5c29e8167083a20d4419879523221e24950811f0b560b9225ec47f122212f484d8fdf121a4ac27efcab51c4e40447ef509b898a300a488cc2108fe426c882912915e21a2c8ff88351f661e5428292a1231204f4107891109ed44a68ff883510661e548c8912915ca4a848fd813d0a0a229c5468bfca25347fc4199191106a1e5419186870a0244a4950918923f6216409e820f0a0a229c26b806d0c7a30a2894c6c715d21bc4789883115dd441661988f710b2487c6178c310bf2428284dcc2108fe426c5788bb323fe3ecc41a8833107e14143ca87890f4e4a848c48339027a083c13b863d049e229c83e509ba3fe216490f88f7106a20cc41f85f90f2a1e243d3868b213643a48c4833912ae09fc3ed50e995de42845764c2188fe2d3c5ae84c5184112a62fe84a8a193129c75e85171569428e4258886a1372ebc8508bb09843216490f88f716b617e48508b5888ff45f423f8515094e01b425f4bff898a2b9228acae70a2a1a4435788350f2a4a846108bff09c21c62610c2b10d221abc41a87950622083c4199191065e17e427f8c230e6a221c60f92ab1841145628a8b4e8e9b497c3a68ebc80db01b43ab45ab81f61fa223fc47f0b56428c84d84a7233623d433f8673057617dc25085c324a20ea400350a38b562d4c84dd17d256220fc3d384c521352d4e0dd85428b572d4c8be86b5107e2b9c3d385aa96a7) (ReplayFast.packedGroup 6 0x3a742fd9385117a165c141806703a615fc96b81750ec220bc09d8db5007245d2011cefd0d5e20d43fc81a915a62b449658adb0b662b4456a8efd0d5e20ec3d88add004616f457041a98d5a3bf4357883509ae1fe40d48103061a16cc1738fef176e4b2c5e441a98d5a3bf4357883509ae20ec38787b10ff20d3c5d38bb717964b2c2b08bc906820b140e185bd179e22f42fd81a90b2a43941df820b1e550b7e229800d8ac200341cc859905be0d2a1a7cefd0d5e20cc3ef878910761ec408d834f1c66114c1a58fff0fde2d1a7ffcefd0d5e20d42b0839923262cea719cbbf1786008c5d2434f8b7a046c35788330fbe20d43fc834f069638cc5d792cb17d138ce1cc82e6869f2ef45df8ba50ab6182c71943419842296a142c1bb069d06a62b0907d1d3a17ec9c288bd030217340708285068206a2708c6871c2124ce49986ae96eb156c7ff460d94061dcc5ba439b8ac218341cd8594a0fb158430790b69fff1274960455d86fe15727d7c6031e593eae4198789106a1e5483e4eff936a03045ae4ec19316030453c4a0994121dcc5bd498f8e1e1ec454980c1131d3a6e419919126222ada46fca7511be304a5c8cc8d0fde2e4239bc24b04a61cdc8ed4e93a20e069a703cc950fde2e624c7c98f0046266a594cb2b164e2ca40118b0692d317ec4b488bc9aa71b1c41845ff8d8a17fa644c6eb1d352c1603f8fae86cf00dc1b345718d0e15c23f4c16b0fd12a362318faa845f09dc117496f82ce354a20dcec108351d169168744800b0984002469f8e361a7a011c699004507360e6920e9227040c2db85b3213e1ad441a880f0ff2069c48987ec92c31ad4499c835101e1fe4489c55b118f4b04300d253093b0dfc0cc855c86672ca476d89ac85cf1ab424e419b8b1e244c0cd82ab107e1e9c419878910761c3c4638933192210d48ec8f2d066618040ba81230fe60b9a489ca0311bf20cc463c2ab1c0d15763998fff1b0d0e061c0855d0af5204e4b781a68fdb2164558475197c614045e0465b8bee026c3a84103820606ec2a184b8898f1a9433e865b1a5d12e60dd88f5057612e2114c2530452094225cc7331a7a08a61478228856b4ac4254883a820716cc2db810280bf027c02f42b38d5a131a081c7e30206163c356868b0fda12e435788350f2a0ad415947fb83fa106215ac8130a021fec26b92d285671a2c25c86af106a203c4b0883f0f4e20cc8c887951026466c1598b35118e2b844d78b0d159a4c647cc88c12426067419c92ed07120e0c15b851102ce09f413c870285670acc5cf818717ed0ace357883f0f4e20cc5dc88c107120e0c15882b3056a2d2c46f86fd243e3a4c19c861127064d82460c55b177211bc33047ed82061a2c35888350f2a1ab440984ff098a466c3f68463023e4a0c59a8b05173d204e9558b008ff7287c6658b230ee62e323f6ccb716322e148538a14817302ec05c410382061f8e15c86a705f6465a32dc3a90b590426363924b08c61f8a081c58f02061ab408f87ed0d161334357883f0f4e21648f484cd10b21a2c357883f0f4e20d43eb87950ff204249b98385102613fc2bd81991226196c23c810b06460b6433f8b0516923bdc4e1410382061ab408f8eff0d161abc4198789106a203c3fc87fb16422c747f2937525963e6411689a28ff7216499d850119122a345c5410382061a94356811f0b1e13343fd87ed860a1fb23fdc47b23fe20d441f87f90f4e1fec460909b23d34dec4d6509ba59634569a889a28ff747fc41f87a710761eb441a8795021221649b984ff070a244c852923d027a0e5495083cb0ff62d22489cbd9030e2e0a084d1ff10664644345891310b2426a081c6a50d5a136c084830524be490401983a90205042619186ad09b612fc352811f140247a42318109057648541d480071f1634ba084c6c70646280434386810ade3cf416c81091a294e7e6928552a6fb113c20053778382016c16d51e999463aec4f886910d5e20d441f87f90f2a1e9c8f48edd25961dcc59e8f1d16c947a68f48b8909fa2dfa257c68b0d5a12bc357883f0f4e4ddc9bdcef715bd4dde34586ad095e1abc41a880f1fda2b0423f8adaa6e72dac0c38bc0a6a33c9c5694edf95f22b4c78e89a29d8726dc3f789ee994727c47618ca304262df2761cedf04262d8e5b184fd16c93aee75d8ec2a6772dac3f78c488ff71fec19c533784fe287291bc11b246e47b2993c5fd1e594c663458bb8a62b42fc07f922ea39740bc4434b1d963a140457d4e078f1247b2081d215060a472c70381c102054c4679881a6a6132c8c2808b00a5574aac63952e799ae3fc4669523d8a2e48f2969c3050e994b260b9897092ef10743af496192ee36bc4b052bd8292429239fc73f034d4aae4fd877316d912e625c84c518953c3e2658f0ea4db109431551df9fe22ab26e7c68d23bd17b62f686851b9d49360d0902ca483483c0e081b124192c86590850115fd48f623184a48207040c25052158cfe1282907c3231aea0b6c0888d2ea41b0c8c0038d2f05ad47ae05a80b3016e0cd40a851e58d5a16f424e51df8d1e1a4458451a9837e34f28cfcafd0a022c7a8cdccd7165628948538b949f873f0c2a9452b82e214aa5efd07117bd274e4e98beb0ee62d128c5cadb0e4a2c72884d10910952f7e5ef8187171145de34586e0a253432c19a5105827a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x20fc3d386f90d3e41c466546f993f231cc78e8c5e8d3f140499b83388973008c25c457f96d614045c54023804606ec28486910d5e20fc3d38d3d04ee0ce22aecc730a6e31b2011c1d70045142624e81d717ee1a44357883323221424081853717e114260d38c21178112762de800d03ae12742ae81030afe1424332c3230d0e183e946860d865a4a8a284c60d0d221abc41f87a7106a1e543fc860f0d221abc41a87950a023b742848b8a8c1f27e46368b6b0f7625aa306c725197d15fe2ae810303ae2fc45e085bd0d221abc41a87f917d615648bf890f1691157624e84b98d22075c357883f0f4e20d43ca9209034e0aac16384b90aba1eec7c18b6a8abb3e0c4fc44b9834e3e0c5e0449d853a142c192869103ae1abc41a92090d5a069c6af82df83320a162db849c83af216414282df03ae040c7f881871735075e14281d70b661a443578833232220d4904885909723e0c7f88c6e89731cfc49742df8d220a1435788350f2a075c00682df020612e442c89d90ee62d2a25cc1c306461a443578835101e1ab42fa92510aba12e42bf82071c520e3c0e6457f962217d419187eb26620274107869f07e613fc6bf8bdb1e022f5a2aec5f524a2070c19186f309b6157471481cd05aa0dac33992148abb0c8c1058d2126650b7e14286910972216416f44b990b22f0a257c0b122a90d062d98bbe85bf299c1e88b4a850b16f40ebc1d705be0a141a081030ab90d0634886af106a482425741d783ae1a4414286af106a20cc41f879523221e9c4e983410dda17bc2238906850b0b7c34886af106a1fe496582e683af075c14281030972157642c92e689730d3c142c1d7231a20d4904832505be12bc356830d0b6e0a12257cf830fd9127618681a885bf0b7c081849d231a20d43ca8ff113ee1dcc5b4449d85be040c0eb8ff118c90d2e2ae92c086833fc45ef42df8d2200343578835106620fc90487890f4e0b7c1a58341150647bc230d1031c1d0d0634886af10661e2441a880f0f2a48243fc847b2582494c1a0898d0ee6292a1a0cd6f06810d2e5de89cb1ade296216fc6910d5e20d490481d705bd0d060248daf0ab61a4415591ef033e3a3c8f3836101f21c14380876508c2138c2728ff30f6a4a8412f92d685bf441c54142858352066495491de83af1a4449941a9853a17c439b400d801a06a408181d715be2c2c597918f10761c3c14284b9135a3ebc2de8b34850b06a40eb800d0646040c5978dcf0d0e0a144d6879316421b1c94684af16690a160dd8d3d04ee0a7459a86030cc9075e0d481031b9e003435788332322075c16f81a903ae040c6e7800d0d5e20cc8c882851b9e1abc41987df0f12046c3f7834b093a2d6a142cc6d0b7a0a1216fcc950b7a0b7a142c53718e5075e0d481031b9e003435788330f120a1499d81d70d5a373c3578835107e1e9c1a088330fbe1e2408d834b023e12761cc8e0686831e5464a8a07191e156403987bb16f1075e35781d710690a160d48103001a0d041428c95182a323c1c28010850b06a435684d702360a121a0cdcf0d5e20cc3ef87891892301c6368399246d0b7e29b8c9a850b06ec69e820720dd075e5f88bcd17d615642299193169106a600681a703522bfc585810d0d1e484456541a9801a069c356830d0d221abc41a92091f061ab426b8fef1891045e57f810d1025008e35a883524123a4a006c023001a06a40818dcf0d5e20ec387811703ae16f416f8dcf0d5e20ec3878341050a2cc47f689aa850b158424e41d7822e12e40d441178352040c6e786af10661f7c41d87b1106a1fe400686ad09ae0a141a782e7022e4b2c5838b2708a648142828ee31639045e6e786af10661f7c41d87b1106a1fe445c88bb15ea2bec57e89a31f32156c1c08c4d0732068c0ce860f0b32075c3a986f908be045c24742859b9e0b9c594928305090b7e57689a101822bc2142cae515ea2bf43b18b0082770b9c9658978826b28e457d8edb13450036011918d106a1e5409d8285026a040c16f857f001a2164504400da31a20cc3ef878910761ec400688590fde2e6a006c4530d2200322bfd18d10761c3c7d58eff16b10b7e09a82df097312e40e1854285bf04d4081828503371ab42e141358d5a135c011819b0b660a1409d813505be15fc356830d231a3a6c8c6883b1fde263a2bfd18d106a0e6e9048f8285bf463441d870f106a482446f85611d823a3c23891ee826b1ab426b8023061a066c8c6883f0f4e06fc69e8277041204d419f419b8d5a008c142813b231a20d490486910b860b9c94182df0fda357c0cd91ee85bf0a1435689130b850a162de82850352040c09d918d10661f7c3c4883b0f6220d43ca869123ca4a0c5c882df0c190a161a781a98d5a135c18690c88277008c8c688330f1220ec387828502060e6c0d487ef02762da42b088c5189904ee602813b18110e6e2de82850736040c8c688330f1220d43ca91e51d861dcc5b38b6916c2156c24ec60b18990e6e142834f83764e4a142c6ad061a0a1442c86ad09ae3fbc62542858b7a1ab4186834f231a20cc3c48835101e1e5434882851d861dcc76d8a4a869f1ab426b8fef18890d065868b0901822692142cf990ab6127499c41a99896311c0608e9d270a27bc1078277050904ee08d918d10661e243f7883d0e7a20ec38787b10d22158483e839b0182) (ReplayFast.packedGroup 6 0x44442e4916c90631b1441848bfa71e44fa41ed1671ee60efc8b048139ca6154a3f6c1f7098d1c6e0648a0c8b3b16747b944019a5e4a9420046c9875e10bc72480c9032918ee2f28c630bb5031606280b3055111967b983bb22c1100633e82d51a5d0c6e3018cc4860b1efc32e857c85df15cc16a4221844210aa16dc1eb05dd0b561f18d488493140466441e7995e13fc63541e59e0e13da0e6d1b118ed07267f589fa809f013c03c804d05b5009618280248373092412985eb1f21009601281b9040645e20dcd25f248200840128079016a02cc151833502f900960dc8305004a07347868327065207220e6c025060a45e40e681fd0d920c6c40941cd873a00948c3802503721aa415c91810d0e34744fc802523020ae40dc83051cfa043c8bc89610bc5009618281b9063600943a684191e1a073433c923b05aa147c0f390d5133e15da0e6c025060a3c3437886871ff61c14182802508323c3413381b90393497c18d87ed019603ce28e8d2521a9009618280250cf20c6c076896105a903b626d898e804b0c140dc831b01da07940e681c90bea03cc38d89e11aea483c1b5867310ca00920f2c6ef117d073692f81cd01d9071e90781b5038e48320e6c30503720c6c92081bb11ea0a6401984650ce60792076d25f060a03b40e6831b038608f2060c6a5018103b61ce831b060a100416b8111021e03b492f81b9107a178e34385c30e324902200c6730cfe03b492f83050372490441e8a0683cb079410680250b4e170a076c1fd01d90e9e8d9906681db0a941828d75063606e492f920f14120aec842867d04ee16e414982a3135a03b44d283a706e618b429085e31e1210040468a1d00c210dc31d88210ed2328c11b89f0943b293c51a8a1c949f293c23d8ca313e23b7411b8e0126e9293e660838518c126b61828d750ce606e492f920f141219fc4d64a3588f6328c76e85fd12a528766609171171a287c0958cca935b3f44252817313592826339867f140f00941d485c2935b26b441e49f9810a022c05780bd26f9274e2d3820c935b25c47e849a78d4a09542d649a5a6ee41224cfc6c50d8e473433686770a8a12924c9c6c508e63414417924e931f12fc690459da2ce0f148ad44938b3a124a4bcc49b0a9d237e4bc88df07760f148af4979a2b23db41df915692771a5c3b047fba01e0c1e26189fc83f7135c3a641b9860a0c1c18d81fb021e04449a6804b00f202d405982a306b205f43688407080606e43fd41fb860a0c1c18d82db03f60d6402580168ff745e419a470582e64012183c93b12f20c1c26987fb060e3c3420c925f0dd645e49078d750cfe19e433e9381248648bc1fd83fd07ea16e4382855292f3135c49d496183fa20f245dc371006200cc95288ba92770c1463c4933963613fc58149139606243e2808b2491ff452401883e107e246540ad48f3a5f6076412c913291bf3dbc1db8f709137226c799485d91b221720f2c6eb0b72079245dce151a9122e63778e4c913743d41df90f8885710ac2ee488184de088241ec31b060e1bac1ac423d8be60e3c7144223847a088a076c42101d906e679c836d03720e4a417c275225107960f2835090273a541a847ed8de2360a3b0c5fd1f29005600a876122863d921b2c3651eca0ef47b0436587820d923c9c17f24f64c2a39ec73d22891d8e10989fc8ec345041db8f5e8e7f032493c44afa71e12ba39ecf670776452a39bcccb0a0231ca382ce5306f90ace47f82b318111c0671e86b08df326ec27f89b68d3f1fe440792c11e6a3fca332cb7f09fe2d9a2e6c68b0bfa1732300cd51199e3aba2aecd3d049e4d1c81b818b1e72405c4a34515855a0242285c1991b51142650e850113f112e62ad860117711276785893a88f73ae47a1888086672634280899285bf0a7447942859496140452741358a022962006c00d098a1334603800d099a04d45ff413b8c160cba09ac6910d6220cc8c8800d099a131409a85bd110e302209ac00d0207133417340c18752009626d84a080474d1c70a9036801b008c00680250d6a20cc8c880c102062cbc29b8b34822f294469e40c18046003408b81a680e70dfc0858e22804b16f4011800d004a0ccc0d3868706461e4c28a8b20804b0a7428583250046003435681a7050a1a2c0cc889b15fd00360118073020600348ff88332322216461c8b30801b01cc33280730206008c09a800d03ae1ad441d883f0e1e1e9c09d8501134e2c8c0608b1e801b008c0398323001a06ec75d80a10bee1dc432d8523004904d62de8023026a01cc08181d70d6a20d48c5880f05be14044d38b1f158e084c3058f4c85bf1c9457c4135869e01ce0118073026a11ec16f885914850b7e35a883b0e1e127468a82df264e267a24ecacd05be2c0223dca3515a604347b18ac085bf04347b1413b9dbe2c0209ac5bd004601cc35a88350ff2482409d813480e71ab41868023064a1ad441a880f00e60b7c0df85f50b661cdc13b8fe516621ccc2b0860b1e490b7e01186b5106a48244b0897880e70a742de88f30b7a0c940398b1c83af2b642808ad280e7156c35682df00e5008e28481d7093a1a44357883f0f4e20cc8c8800d004612e4081869f0aba11ec77b8537145111ee29786910d5e20cc3c49191106a1e5423d8cdd173e0ac495091fb243e0b9430a80fb09fe1fa234fc6910d5e)) (q (ReplayFast.packedGroup 6 0xb6433f867305760af469e85670d8a0e444b04197804a00ac02f85b30d16070c3588833232220d43ca81f50c86159c167805b021e0ddc0cb820f0a6e2d1c8c48adc86ef4cd41c7803486e7412c31b436f8c0614dc8e88f2c830f31bc5cd8b3117e613140c34321816a18ec0ca43078a0a17e499e42e1801a2fe457189db0ee62d3216bcf8f125d089e50f850113f507067b89075025242ea02fc02b0612017c2e141a99c9221242ed418f8bd64cc202fc02b0416017a084c32126b5017e02f81bb0a8600aa02fc05f05ae0c8c0158309004a081c10081f502120b640b1832d0646063c242867d0ce619fc19192611f1641242d690cb0352135c91e889883531284113418f864649841bd41098d0e0b3c088810f1d9a00b41b7836d21161c6445d859b09ae2ad4006832d254a17248238a3080bf00ac5a9832305ae04249308025074e003401583090d0e081c10081f505b20cb40b1867f0cf219cc843818f08660c1c02f8d2f03520b8432641a98b1e07048739121220244442d083730b923e820c7c32305b2058c196926111be168402f8d2f098e0dcc26b8aa68213043c088802b059e00941d3800d06120b5c191868703ea063c219811f065a06a49618f3d060e0ddc26b864d0d4a042424983fb244a16b4865919486ef3dcc83b81292179063e1678687065a058c96188df0b4a0ddc0c784d7075a10b42a7418f883e063a1d3c3a70056080419182d924c2017c20043a788ca00ac16782d3004a0c240b186c506460b5c343820703ea0cb41d384d70382169460043a7865a0e9c1fa81c0874f1b142b686a50d020cb4219858f0b42124c24d85510da236541d38307099a0e9a232c02b059e0b5c01283090d0e058c23284d714ee168439d935888cb0cb446f86c50ada1a94340841f892625e2183c307098631dc7a48bc487eb152c41843a7a2024484873825902fe076493d8fcb07e20fcc2ce42d78056082c16b437b86464c1c2004371825e409a16bc02b06120094103820103ea12fc26d8d210de60cb40b19223220244848738f7306ce3f2c1fd83fd0b390aa672486c904ab00cc154402b864600aa0e0c2550382119216ace15080509568ab8f6d0782456a11ec2d5006906a600680bb017a06a2113cab5107907061e383b91edd013e5cb8213144d00c620f84048057009401886870c1e013c920802b06e1013e0128227038209540188715047a11a426e835b004202c4196852f07c214641d9938d041246b402780cd227645ec89c83d50f521f2482191bc847b0094196823d02be012c1d3423d8062095438a86e9047a0094196938c84ab089c0e080b1004a003419688be838300c436281c10bd224e211ec04f269a3f0a0e0c23d044e070412a86ab0d8a1a1c413837b13f107060e08255a4d649020e0c23d1aea070416b810f005a1b140e185e2847b089c33e92752482008412a82270cfa49d49208021006208f46cd8400847b089c33e9275248208f411385c284ab06ec20041a98c5606a2113c5b9044e009419684d7156a44f2113c25505ae043c6ba81c1036216cc0188715004a080c1fa802d044d0fd619692c30bc509562648255004a0cb401680210fda4e3212ac5b30d4a00c42d084c9247a00840168715057a19e433f86a5094212942a3851f2446465491283fd07ea0952264c2bb24820dc600d8227810a3682018c0310c9506a6044832d12fa22444768dc5130900c60188371004a0cb434385c10b6e16f40b180d7001a17bc0d4837f06da0dac1b78fa7254633bc2018099007e1324295824922fe1fdc8c88e5b0a0213d42828f7c835300c42f78033035200941b880d7044e00342de85c102c616dc19686871f4e135429583851cce33bc7de8e5a8a573ea463a44d5a2ba444c1c283748993458c8b483bf1eed06a62db81bb03510df62ac859512ba15f2018c37101ae00c4012832d227e0c6e060850122e2233418d437598ea1d8c5b740c1918a2382018c5b3004a0dc406b800d065a16e40b1803109aa0dac1d48d87008e13449528fa70b92456c1c28c74806300941b880d7001a16e42d981630de60cb4343803106da0dbc9519223219a0fdc95293890182011c26885c922ce10dc66640c18b720302018c5b90ade00840168033006242ac1be8e6d099100c62dc8021006200b41f088ff0992237c0fb89a686e30094196837109aa4a8c500924106d627e41ba85ef244619241ff4375804a00341ba832d01620ea42dc852a8c972804920452b8a561322321c1c324e11356045837324810dc6012832d25460dc42f7864324450dc64d684d506e216e405843718b7e27e49bb8393006600c41b8898f0376008c3258d3c93f317a48638d8713c3490447ac57305ab4a9416a44d5804a0cb44d692a30d0e1bcc41892230162432c26a83fd135a2804920815b00620dbc8ca80c10a55135650092410ade42ac26a88f4935b26b42e0808b248200941f1800d07c2396a4d6c08b24820f8c1f080310162432c4f085b9004a0cb437989ad244527868ca83f5244926b633c92c3040635d2295c4f509f610c4295463b816a02dc31642a98ae618ea134c2690551205e61392fd102d26962fe8c76899313440238525099245aa4cfc00d271e24bc599498f8bd2352444085da92c349c42f38e15242d23d6023913c84ab0df412a85c28d871ba436145c9a2ca) (q (ReplayFast.packedGroup 6 0x1bb42f483e5088a475420180570136091c12186530c7a04fc0a5861c897f17e434f44458bee0f946a986690cce13d427d934f02e2187c30e84451bd912f615688c089774ac441a87f924a6156c41d870f101e27144c385fd1e6e49fc0cf8fa50c69129653883851501126e6a984998cd2124e3338464890b292c76d89b688cb4d3c6ee85f92071116695888350f2a0cbc8c485f9041e39ca21aca890e6a2a1220fc5f9259d10062b68e7487eb296476d89ca83df083c48e40c7898a404a053c6c50e72031c19681e30c5e029c0f78e2f02990636002818c81bf037c8e343a78da21c12089d28b02250e7e1dd8e7e86f717e41974177883a05da1bbd2650eb10d3e356872d06133b6c25d42fd863e4a1217dc45321b50b860648790857b0af40d342dba62a30aa16cc29901250af67898a8885773fa454442b998de312c1cc8c08852b1bc4942423d9cda15c211acdad1f99061632392870309070e2b6894e8363417c929406b80d62c3c34c8b3280d71a6c34e8c98800b01ac3f1800480d701ac1848323000a0ae43518f8d05f904461c990c681733494201406b800a0bec11e832300d600940028fe305f6386c7ef92690222043c0cc81b10172070c2f782351402490472d8e6d07c213ec27a9033029e422420142358bde0c8c93482b905f638440f5929683874e3c0e18ba31466336c6718ffd0979070e0e189db17de2fd45a68bf912d6084c720937483874e3c11a81c32306337c7fe885483874e3c11a81c32182460c1098cde8387271c0e1929b1e5908d65cb8cd5144e336413f823485133b343fe423d847a4a4a0e1cb9d12d62e5a0d4c3910b19063e0ef81e10441013e0278cd880d701ac7f1800480d701ac0e1829481db00ec9b1406b851216dc0c78289000a06a403586a90bde0ae401286ed088e35d4708897523e20b6a035c00503521aa414485ef0572063c35686871c360c8c0878d75140201ac07692230c9e0aea076c20301d90aee9798c0e83530a2435681a9094e4b6c02341a985121ab426b92db0352001415c818f004a386c1918d75022228040d882b91aea066434586af1066464441a880f057a290423d8e6d0c020aea15ec68b0d5e20d43fc925312d61d443928cc48577323c9638cbe847b07ac15d40b9817208f215dc2b905e90aa630e85dc847b02fc11e40b98172430c93a4289800a0ae40c78289033506a60c781a8852b001415c818f1ae90a260f18d9c838310c49b741bb88661a7a0d4c323140227820cbd2a102c646220c7c2fb0009061e2808b88822b2e342808b6c80c32d0c2808b3c80bf364462e402b80c23292002c0050b7a00ac02f8025065a00142f782951c21017e0c3802500560c2402f800d000a04546668b8f164a255466189590d2e0ac40c78a210932083c8c481ff10aa1e5c3cc879b0f2a184c308878d0f66214c3d091ed05ca1ed48fd833b0232137c820418f85621a5c3b982130f2e1e643cd81ff10aa1e343d9885304fa09e430891ed05ca1ed48fd811909be1d7a08ac005069e063c0c3802500560c2402f800d02f20cec3d0879f0f2a203c8c892c7022a2cdc59689b1161e156c10990a90ba204f427e83d324622c6a08ac17906761e7c8c892c70f461e343d087950d2e0ac48978ec72312255c433892f05ca04f42738505022a05043a18de71ac2182c44288a71939063e012802b0612017c006850116dd061e012802b0612017c0068d98821313145b2405f80be001414e81bb014204220bbc0fb0fd105d61f292e11519017e0158309097e017a0b1c20f027a18f202fc0050b6e179436282a906460094015830902c60cb4002868709b6082c677883c800b00ac184802500be070c002800d02ea338c5fd8b39174616cc9c7892f1096214c3ca87a70ee60c8c6748a3282eb009402f81c300560c2400281770a8600340c781870d2614dc414884b109e214c3ca870f0f4e0ce413d828304fe27b451889c7136227f42b08ec523264a840ba84ff086a1164005418f801a2fe457182e10bfa1a5c3a04187801a267c7c78a2c82ef16cc02f400580be070c012802b061216cc3218207065a00140c38ce113062fec59c897f17461a4c158832318ee05dc51987eb031e0fcc1078721062217e43cd8853237d05de0cb817902ea05dc0d4820f0b0a0fcc68441a985620c440ff87970f3609e43c688530fde13fc370897723f5065e19d8fcf0f4217e43ca888b2261061e012802b0612017c2d9868b0d6220fc3d388350f2a001419686430ace179c0d4820b040e0dfc3628197065e1d5c2fc841d22621c84107818707e6185c83f833902ce0374191832d24460fb4379815b0a5e04f40e083151df2238c38541978d6220cc3c4883b0f5a2ecc5f98ae1169623e447d832f056213341cf82e30b260f2c144911e800b00940158309032e017c2d986430386082c0fa820705760cb42b385e70352171469e8005138e28b44d889fd05621a4c29b8829014a0754425884d02ea074c3ca878d09fe0b9408a823e800b09fc7a4833921de3d4488f87a501b60efc38780051e590aee2b385e717ea2b8c5a68537056221343c691ed17a22f1427f8bdd0ee20f949b74197832e00ac02f85b30d16070c358883f0f4e20cc8c888350f2a081c77b8d3d0576009c19742bb8a6e27048c489aa832f00ac02f81c30c86081c34381970646) (ReplayFast.packedGroup 6 0x16164788c4f0b95026e04d80ca86cb0d9479641758bd205d2269c6930d2a311a265c7830efa0ed468c823b220a449a16dc58505b512262699200885b3ff437142bf857e132a1d5c62307550b6e37886a30d0610641a981f10412076c16d8443013e4354214842d0aee3fec24483fd21ba406417945858de210641a982931a4a1bc499781da836306840d84571863e00148f080990292057c404842704190d4e18f832906a515be2ac91d3199e172a244c6a30911153e229852b8a5645fa2a5c699259625746d545478bfa3d14370452b8a561ffa2a1c8f507d114ae3db8478848b1cec12284048a3f4a448bf42698c7609a227ec6d90bb9132e0d790ac897737749a7936d1bfa33c40b8800288b33984804864688af17a46ee83e50381113602c81ce88030f7c0ca4395889a17bc04c8d1086cb17e4430430d8d8a100211ec6c70479044610e811280331b1400c410f821e008a016c209040634f200dc01b005a04420d6c3270195052e15f8ff6803b052c192801d005e0034362829d1a7a0cb40d68cef0402392a0d6c14b003a00bc006829d1a7a06642bc9347206e0dfc1ef83e30d7e080410182e70d160d94767414b805e003400e814b256220d43fc81ad07ca1b14322934f0cf6155c33384fb19de054c6e587fc835b001400e814b088e11620a5c005035a15e4017800d072a1ab400e8005061a23d41f485b70bd21b24173832d0d161bb431885c50d5e20d40a587950c821be48708cf9227644dc0cf8843077e445c1048f5c880f0e4c7668f8a879f48243ca84c8872b00bc00680050bd215e447a83cf0726027c1ca43cf805e00348ea8458872b100c1f284588207027c42b401d803a15e4081434f800a4d1c0e4c0a1064a34d410b815a835b403c76d80c682af0874399401d82ae0074002802f0d5a0c3405083251a6a056c85a80ff084e3bc47b34157803a02841928005069e00bc00685e90d8a1ab469a815b01fe0c3476893470ffa4204725864c803b00bc3568005061a432401780050d5a00341a784fd09ae389c0e4856d003a00bc356800d069e15e417384fd09ae0cb4002868b0d6620ec38787ad1c4e0724352830d0bd210cc31a85f911a20e5499f83ce803b00bc00688f5069e1ab426b8e270bd215e40d6840709964dfc1c986d302ae00747c38552835b00bc00688f50d5a15e4173830d0bd2027c0258457072600540d684ba89fb15e42e144cb9fc2101a1f4c3e50bd20fa225dc02f065a410a0e4c1c91db60aea0e0c1c10bb50d3e002834e89370f8c01a434f805e0d3c356800d09360c3436284db1cba1bcc866434f88b20d3c25d449b864a00bc356800d099613f4379849a89971ab426544fd8d623aec9af8c8a89971a445f344bb805e091c006445993e23b6c64541c78bd2431c6c383e3038d00be002802e8227405c089444581421bc460d90ce857b02842f482bc837717f444387610376212a21ac5e901920f7c0ca85e907be10941ff43f78a461dc40ed4367a4420d4a144c3f721d1085e07f8ed0805f0cd40174109803e08a2036c5ef0dde4772017c02f00da085c2228f1302122ea210fc66d10ed085e2db86ef0bde01b4017831f0d5a0a946ec834f09b60d5439f862f042e024c1058cef1b1e347c0a1c1291ba1047604c8289217d042676d8226807713142658a80805f497c036803b0bd200bc39f8825023a19ec333866f0ada1d145b885df07ca042208ec2750e7e087c082c5e907ca4d3c0c4862326dd00be0a1802f016602641b3402f8286497c017806d007615b4084867b07ca37f4819814906ce027c05f402f820a01b418f821f07ca4d3c9b6898f000600bc0b88f40820b01b401d811d020a062410fc4bb050a116475d418987ca051c27c411d8cf615b46ee8109897610d2082c14306ce1b3c92f806d00761b1418f821f020a05647a0802f24de04044c7806d00760472082c105021211647874105827a17a435a88350f2a04141ef83ff1a92176c1bf820f0c46062476d8dbb002227020c4c011154904162f486c5019641ec1f28189020a1a0408ec4fd086a29fc08e44fd87ca12ee76d89f0886b2a5c21a421f8bd20fc46a4898f0bb6087c21286230c590d9e00b922f01fe3b443fe919482870c7c0a1403b80da00ea145c9bd0a0226da01dc31f117218c419b86ad0af20a942db834f09b63974721820103ea082c6fc8e131a3e00ec1b3825901b2352c145809f0eea36d449585e911ea1b241c9839f873e3a42036c33500d902e6050922f02e217dc92f8f0309e2093c239826d01710cd605085f7057b0c7c404885e80db01b426a831f066e0cd415e86b5106a48243ca8641099212ec4e142bd866a15e426a868b034e0af494182e689df13bc86a433589fa1ad441a86410f2a482437885e923ba147c13a83348a3f1bc42f491a1063e377426486f889fb1a2c357883b0e1e13bc27e43359e1a081c239427582e60cd413682751ce513f637885e92342477426a831f21aa2abc6ee843308860aec74b863504ee17e42398e730bb62a746ad44d59d66111c2f7925f054a085c23989e30132021a084c4cb0211132695d855f224d131e31f857c888b069c76d8508860f1bbc18e8444848f487c1838fb2848724bc18391fa8297052c27f883f0f4e20cc8c88a59120e28e20a5c83f0f4e20cc8c88a3b120e297209fd25b088e)))) (q (q (ReplayFast.packedGroup 6 0x88c11dc0050669088e35482490de20c7c5168973058a1a0466a82230f061df41da8d190c2217fc2f490bf02b247740468099027a189411d820f1fce0aa42f0932d1ce518465168cdf0a2a2e72111c68119aa088c6b78b3288371a1430842498d5e3322111c6a918e2088c3788248844731c41248223173a4aec3c287b718e20c7c8da8cb50d8e188c64c841b08a611e46e98cd5070a30ea357c50118e11aae17f89228447042c73e92ef18e105f617c91790316088c83c817c8d53001455c4681863e1a142f98295236d17fe2ff83350bfe2ae418f86f10d8a374c66a8ff902162e7416587830f3a31c461d83850b0508ee55c847304ee1bc418f815f1a6a023451686810d8a374c66a8ff904761dac15392c517391a065168cdf173a084c4a092de8c9b1a142c686cb0d01190e41881a68c47497c17f86428c1f4a7c31145f1800a069a233c42317f90eae2f8939886871a347908d8c826b04d452f40878502021a194c2c1266a0014362803d08ce183c17f9335000a1b1401e84670d52007c019803519063fda151c2ff000a1b141c3832924be00f438a864d054a0a8c0ed83ab0b860e1c362864d06860e321d5c6a90ada078c1d5450386520c9c692430980760c2462d44a987e21f4a1abc4a90a06310419785f90d5630f4898800506ad1aae2d988d88953140c620800509511a96109869d92424aea281cc09126e140c5ae43ef8d8e35fc28b8c0d07de1532348c69705c640bc8fd46898556378a281cc09000a29e408682ad05921df468c86e90d0613fc61186c7219a27ac1569127062204f410782130c7a30f2254c68b0d6220d46198a791db627ac254819924c63e7a254c6ad0e660d5e10791f88387070c25441eb8d0a07aa0e1c50306ae30442df8c171832070c39a8c128a070d5c2de8c1086af070c6098f2f16a20d5c2818689182d140e15685590a6e20a49ce884b0a7e1fe49048795105a15ec95d912701f211bc1b084e50e12140a344c901120a070c6098f2f16a20d5c33985c1183119ce83f891d1db60cbc3ab870d01ba059c12f86031a190d5e5a882ad03863cbc6098ba70ce63064358902b1db620d40cc89df0f2a1cd460b922706ad19ce5a882ad0386304c37585c1182e180c71681a10616277c6d192b710e1193e0d088ef258904de3208136838716e40e144a9800a29b20e1c1c30bf20cbc60c41c38b7230640028a6d0386277c2d98edb1821070e25485eb0b6616e460c84a905ce1a9c0f181c2895316e460c84a90c9e16cc608464f8fe23052254c5b9183230540028a6d0b6630440d089df0d164ac441a883b1772203c387837f0bee16dc60b85fd0c6a12a43448ff28c971a5c8e582e28b9f28f42808a388a5301a4041841324ed147e12c86ba83f707ec0af451b8942128c23185288a33100c1ff809f072511166d48f96852f00bc00641cb831600140e741b7888a0cd20a8c8cb160606dc59c85ef0dde468427f850116362c9428c851b088e3acc14b815123d6278c32941b7836e01ac49941b7839626c2035cb03121e0f940db8b390c362ccc2f486c51c4e1bb409f8e17161e01ac91189b106fe29145818acf08a616f459684af0ab2436c3fb44d98a3e23a21a4c65d244e18fa0dbcacf000a29141a48505036e244a1a4c349000a291415690310dca083c4258795224e04f431e81cb0fb626c20e5cb3712262c0c2fe822b09fe2c6c0028a45039606da128c1a104a112fe22386ed0bde12fc32944af834235120e5c9b10396212c56787950a2910ae18f838d8de2374a0e5c5050a2e3f4c36f41b7959e0d240db884b071a1b8459b8e271fa506de156901711961e544079127062204f410784f709f218f433486710cf619fc1e98b371fe6173c59689b103961ccc0db8234871b2b3c37086e51fa6141497543498bf217f43018b3721422cca128c005148904b610d8250824f40d40968133024e3bd216dc3b3076202dc7cd428d8d461b0a110c2dd009608241018fc72236200c87240fb8ea605a407d8ea083f740a421341df884a18b201ec2ff03da16fc0fd82ff03be07b42df833709b2011c01e804b0412080c40c403d83da077c2f985bf008e0bfc26c8f670b6615e4110820d2236162c8a2803d051a452c39e835d071a24aa110c685063e1bec1a482ec83bf07dc0ef41eb863e1bea0efc1e303c207b42df82ff066e135c55a8f6703be16f40f881eb2236439406c85f31a7a1a2c135910d08564a2490380b107a203048aa41df8b7e2ad426b81e303c2077c17f85bd095e159c2f3822105830a648d441ed85fe0b0437882db0c9a0d0c32581ec8c9b0bfc20c42db85b60bfc0be82a5124a170a325c2db09ad0b0616d82ff09b2011c18f86490b86078c325804b1b3a0b04213815e8c970bfc82b4649863e0bfc6ec42db85fe0b6c244442d8a0a10b22fac325274508a62fa92710451026e18e91a302fa4914193809a8ad717d42b581b70b19191e22884571d6d12d625a88f6851b0a3491f8ff507fd190e378841906a603ce14980f303b50b6e3a682db09ad18ae88486e08c231b142f38ffa8857159c2154205a3fe20d44078795040911a62fc85e306350f861f08468840b08142fe85050b9d183e47a80351cae0e4493845e38ace4d3a2e5c49d04fe27c22e4c38f0722320a234c4691f7a422427a45a586fe1ff22cecd9718e9) (ReplayFast.packedGroup 6 0xf7481b8d872376042204dc023044e17dc05081dd0d8e044404b809a82230be41a685f4813749742fb831f1afa026c0a3829e812f077401186c7044e02842fb831f07ca04443fe903724ba0c1c0dc842504ea0ad49b6936f012e087402e823d057909d636786aa83bb089c011831f05660a6c1f2903724ba06e421281dd0cd21b3c3338ddd206609d474541dd87ca40dc18f925d0372109418380a10ffa044436385f7056a4db49b7821d26e2025c73780250585025e2fb830707ca41ec81b80a11a7a025c91781dd02090ad633e866f0aea17547378732837302843fe811107ca1b1c2fb934f23ea177c33d867d0cce19bc10d8dfd039239bc0dc42b38046089c16081bb1cb600bc23d429b8376008c14d802f0b3a4e2c11382b50376008c01782b312250ad62ad87970f321efc3d988c68537008c11382c105362c720c3c18716cd0ace18f857325410a6e0dd8023044e0b047d380051a6a042c2e989168517178c2fc8196844f089c0028332844f008c0dd829b256220d43ca920905160c7c26441bb80460c7c34188b70dd606ec4f885090c220a2c36382270df628642ad85b90bfe17ec0028333055a1a4c85187f9105a15ec228846f0ade27cc21b89dc83d31a6c2fd855b21463b1437087610ff220b4426884f0af61f3c387896908de0e2a0ddc023116e21c4078c5b90b82322405882d88077057410789428047008c01d81bb000a1afc6cc403b856a008c0dd86c301420014078803b0ca236a41598a7e807719446d4803a81e31b0c05081e901e206646d4803b05671ad48cc844481e31b0c28081e91a7a09dc0788ae917761ad424b883508661fe49a3903706fe0f949608bc081e334f413b8501090203c454482b30d9204520f4c49d191600ac6d481e90a750ad601181bb056a2e3c6cc832505be101a15ac02303761b0c0508493093a0ad434592b1106a1fe440784b917c60f943fe861b06fe00445f042b58d86127436385f7000a297c6d481991a7a09dc57483250de60ad477390cd17c617e4333934e8927008c0dd86c30b4a124c35986dd800a0a12359c6511b51124e34086c70d8617dc19280050d661bcc15a90cd234a124c5c545a5849e06ea222c5830b4a1112127c325256220d441f87950f4e35f412783388d8706fc8b986c317120dcc0028aa2849f09dc09e908d049d1b269318f628d8706fc8b9850116ce00141b98a828a7b0014541453b81e2120629f853b090103c624b853d01e11afe1928aab05be4e2a35dd2bb0efa3464357c2ad064a1ccc10783170ae704f46be4407800a2aaa1f0ce6d207e00d20ddc023053627441f081bb20fd0f8601187570537425c4fe41bb8536001419981bb044e0f84284828b0dba14cc4f98a210b7a1ebc50c429b93e20a2c00283330376089c1f0850907ce0a6c2ff43e7855a1a4c3058561237e212c3ca882d224e114462143e18bde27c414585bd07ca286430d85ff0d2615641f085f9269e4cf42ef867b0a0a083c6fe813d20750f86349828b055a46fc4259209105a0cbc95d847113f906ee4f8828b000a0ccc15681bb0bfe0f9c28483e50ada4d649b685f9041e0cbc1f0903087cf001419981bb0bfe17f414dc29b22ee1b941f0c53314410a6e002833313e20a2c425884d0f2a203c8938cf9027a083c14d846307c20e4634a868b14150a6e1c8829a87c30a2c0028333055a11443e8855b053716cc50c41bb93e20a2c15686930a6e212c3ca912719f204f4107863d0a1215848018c42835f0f3c425402380461abc2dc85c10bfe089c002833305161a4c29b884b0f2a0f3c8938cf90db204f410785bf0c7a28640dd850882931b048954111829211ac6fe40238d5e170405085f724ba0444192868300460d3c8a49089202e042401883e11f72196a084c0a10bee06fc19286c707da13d4338867f1d56042468e4023837e497408886c70d06148c23187710d4241641278d3d23c63e440de80b5089e4d1c2588022822316fc2dc8407053602740de81af022502762f5832504a6093404e81108537497414d83e70cf60f9499e8105084a40da1f3c4f520b60f9c82c44078bd60c9405083e50ffa07042b984068d670c9457481150d66140416f8aa88d670c9416f8a888d5f27c424e868106e6188a354c55b10aa196492a468196fa2d8a311c005191518464f885ef250917fe50d850113ed0e464f8863d09f64cac284409f813e0e4420241978d2e1b844258795032d15ae4f8847b093a322c75f8eba88130f7c2048720814f1b142d985bd01624a8c33c866d05b2024c19680a71b49072681b81dd09e906fe0df8005039108a648c921883930c9405081c90ad608a205fc0bf08ad0ed619a8b9c86e734d408592bb0efa482468c87a1122a33e219ac6a904462fd4162837304ee0ed4962902d0f061df4107879d2322093c19a8a2d0db2084c13f8cdf19c218fc2de857d19a90ed61b982c504462fd41da8a2d1ff209fc66a85bd19c10ed60f4837384462fd419c8ac30f421e5467c9127027a083c0cc8733145a084c1b9433584462fd455c82df066a0ce41e787a0866b088c5fa8ab9145a09fc6708335205a3504829820f027a0dce66f863d236d0cd67fc85bd19a90b7e05082df0f4248243ca92bb1252449a16fc33904ee35f469e813d1e8d0aa62de82de8493221c427870f10aa3e041b987608447)) (q (ReplayFast.packedGroup 6 0x61a02fc023045600ac00f805f04fe07fc0848ca280bf007c1588023005606c409a402b803e00ac030802b00be00a40c385bd0b66025a015c05f0d0211ec311801f0d2e00a424e80230056083c89885f923e608b4774402b803e00a424e802303fe09fc2de802a80bf00a400f82dd004608ac2bc805f093a1a0434b82b10132462495080810422139c0028c8b0ad635bc0d0878104fa1df47ab881d23e614cc3c4841d09c201943f7875e8133007c0118797054e35bc311405f803e017c030c3e50bd2065c2fc933d0bbe141410791fb1aaa462202fc01f0046090c002884b1b920a1200fc01f0392008c04c801f00be4c2413f8ebb0052026c489800d003a0f9458e87210b6617e490d80608137026c2dc80608137007c011809b055a4c5c2df8b1c8133007c01481d680c3007c8cf405f803e16f458e801d0b82244a00fc029004608ac081800500be007c08a8ba900c22eac1f387370bd20f940a94061800a2ea4011811500c21cdc82981a10b664152030c0051752008c08a856d0b664db482a820f2499007e02f925d004608ac03088f507ca05d40f1856d0b664db44c7801f0326041404c83930ff9041685086210ada1a9c2f4860f020a05cc17b417580be01841f28023045617a40148153812e0c841f28023045623d42f485192376113c212933c82230f942f4934f08ae07049b7866909f210944cc8830812f0f942f486850ace16fc0e0936f0de613e4204815310610186011805f000a00a40888061026a025c0ba818d0b7236645dd8204831b00a465e41758052008c115805f022201840028097055a04d42fe82130d8e163c349856112623a74058817510221a0c35183030fa2443c22890868223017c084c02304fe001419c87a10f4a1e7c407870f232214dc0888109034e084c443865902a104462bf85fd1dc2221c31c86e507a61a5428285311b122dca084c3390f421e540118ac319f2068410981110b66042202fc02b00be396c01480230456172c0028c8b093a16fc23d81a115861a0202fc029004608ac2e5800519163b9c76d860300bd04d601487508207040c01180290b8216f400285b7026a06348b981871f4e245c40b8f10831b008c0c6938b066a193c555418d80463b6c0d3872d048d04d601185c502ea1a2c09a818d1db612945dc418d8046061c947891d154504d601481350e4a45ca0bad38b066a0f9c555413580463b6c39692f1012d040e2e080231cb600146458edb020504762d983b4820716f423d405f88f616cc02f4097805204d2036c69b0c063ba2014c06d0b6e077408e809724ba00140f6811d012e4974291877107ee040c367802882070bfc18f88a9035a0d42014c06d023a025c92e83f70ee2118c29181e305fe00140ee86a70052008c11586ad0d8e0c2426d857121f6032c2278221064e08347d181030319047603685b3012e01b408e90a10bf200a40178174823b00a4017811d03ba05d60ba8b1c823b00a408e86ef005e01b42d9819a83bb16cc036419ba0aa17f4088411d805200bc036809700461ab4363831f1ba6061c58e81750bf2428408887731a3220cc40b91fe80db025c3638023045649740cd86ef0bda01b42f791a103ba23d41f2811d269e40cc30e41dd812e066c377831f0bde4a1401486c7073a17b4011822b0d5a0c2426d86b51cba20d417f8795005e061c58e87730221066e0ee819b00510776014809708d20cba0e4c0050b9d06c6109815082eb025c0118187005245dc0cb884b02221e543b940298052101c0028097063e1b1c43285f3120622dc0ba80290046069c5d482130bfa06c42808a831e9a16e44078aa50d26428a0d8c21315462a044a9838514e105d636e8029812e1b1c18f80290d0a06c40ba938a8363025c36380290bda06c49c481c90b3a0a2c194806a8393008c0ddc213055a05420d8c0970d8e1a1418f81758dd61bea014c0291f4e061c15680970046061c45b811104261b1c481905502a317f418892550f361954429888682233e2465f4029863e025c363802910ca008c9c58111209e1672088c111012e008c115802911ea047404b831f0d8e21940ba81511be64d3a0bacdf326d905462fc8097063e1b1c43283e5004608ac9c582ad011209ac137870711022a340c9817520660624338817305ee065c0a841758046068430783b50c8e1a4c4a84111863e025c363802910ca008c9c586ef00da468478b904f0b3a4d3c25d861f0c8a05d2084ccc50a0231b2014c023034200a42f4938b203a1672014c8b70bde00a401181a10c8204243c1879d24a6160c08885b918d9044628083851851042696282c7022a1964851857e8053008c0d085ef0052460c39b4029804606844b587f71a3200a428a811480531b4418588a9004606844b587f9104220043c387f70efe0b1404b831f0bf624c4956863707a609dc7d180291ade026c24483270a41026e5628501158d025e0028c8b0046025c72d809b00be16cc76d847a8137001464580971cb6008c6df847b0b7a1cd40154097800a322c011822b116e16e476e8ca30b8216fc18d81b108f5008e00281bb012e396c0118227058211ec05085f7191624246d44097812e0774011822724ba026c33486cf05fe02842fb831f06a60424148829f0ee20f740e481e4821349141a8409b8046089c2fb831f250a025c377809b016e) (q (ReplayFast.packedGroup 6 0x20d441d87690e1e009e8c280271e5904e619481a6826b11fc0d3412b827a3dfa08ac6c11e9d01ce08b80731a6904264ce810d13f902de05b89b0820b0c7400c41038dd2007a07bc5fd025503b601780e98546007a072cf13034d038e01281a681bf001453d40cd8d0a159205bc251165902be223801e804717f42fb8022815317f4124409f800a290a035c06b1635026e1fd815a8133012c0fd401395123fa4005c00b0132004c2d785e281330264544400b9512002c04cc4c106ad002e35a8835101e1e5452981a700262a240df899b0426002c549809907a6174432e8501062e4e5c55440999afe007a005ca53034e004c0df899b04261ad441a880f0f2a1da42f986c70d0a2a24229850115523fec533809b07a602641bf8711243e1a3c54484530d6a20fc3d388350f2a20cc0d384dd082e171c33080f71f6641fc19c90a90c26144c06e800a8137174432e8310813306fc4cd85f31162027c202808d047206642c68f050ad20f82009ca89115a22bc558809b152612b4229868f002620d441987f9101e0aec26e80a9034e02642ad925309720e241c186611336060c529821321060adc3e085d081530aec04d8a93151212b4123409b95622f9455483571512130435a88350ff24b2c48582ba81332ee40d340978546069a04ac0ff2099023e223869e810f084c35440798a5e007a038ce27003d001e6c383e3038e0b4c0ab800680770c94050803b0e6500ce34687010b2d00860198021039d018686b8f6a809b1584305804c80bf17f434a8ee8809b084c1589254808710c43174041998e149201bc49509a100ae15590d323dd00a684c90510246402c0388f33009a01e401580991f7600dc02f90f901d243b4014804121fe45443e59295012d010604390f0806f02647dd8f33005203340678037100d00ae01590fd00be43e429c9098805743f401590f500823eec84c807d00d2017c87c840f00520334021806100be43e4207802900e23ccc07490ed04ae43ac04787cd0f9649cc94a809521ee45342439050812b033405a85d707b643646dc822b012901c60388d6680c343fc84c80690052017c87c8061015210e43e68617013502a602f90f9081e00a4066860526d2026e014927307464142030d09900fa017c87c840f00520334021c96f1a61010601590f500d243f4014805f21f203948769099008243dc041804321fe096c31980de8087038c799805f21f243f40148061008643ca030c40f0e55010e87b80832132059c07290ed01c63ccc034805f21f200a403090eb04ae02a402180de80c3015c87b80e31e66017c87c8061013609042c581ca81373ccc07690d880c3017c87c840f0052033438b871d0f861db498784410087163c318863a8083010438e876d0052017c87c840f00c101060718f3300be43e41f9809a805743f4020805f21f2103c04787cd0f9636d494a802b21da03a46b3402b80be43e47018e0504b6095c87f90eb02063eec1ed90d90316010c879805d015e00ac84c40af816e02bc1b58035075e47142d481008207038c79990ff00be43e49ae809ba6ce43ca020c0411f7602660718d66811f00a402f90f900c3033421d404180be43e487e840f0052033403e905100ca05b4971402980be43e401490fb07923ccc07490ed077a43d41e190f326ba43fc12d8411213215040718fbb00fa18cc066905100ca059438540298082017c87c80b700c24d749b285a121e612540148e4920a243f407480e321ee14d403290ed1f76426404b871f0f5225bc9ab82570b8a0bac8754061a1fe018487e905100ca05b46b3805f21f2104406680e901c643b47dd825b00fa4a0404b406180be43e42088041019a189c94e90f321ee0f140418f3301d2038c84c90ed1f76414404b825b00ca0594940404180be43e4066889b21ea03a40718069081a0edc8768fbb213243cc03e8097252a010487f825b25ca0594828404181d243b4034805f21f210340718fbb012e1c7c87887270eda1ea4066806121fa010487b83631cc20f5c26e85c5072e401c29786312379010607490ed2132038c7dd90f11c0638141b6809921d60104047406181d243b40718fbb00be43e484c80970e4e1db420680cd0a72059c21f863100c102662eb92d509da166c97c404180821d7403e805f21f202dc12b8e6b113a25bc2e2909121fa13c4743409787b6023e10190d880c3017c87c840d00d2025c87b805101c63eec03e80e921da033410190d9008208cc030871f011d01860668e031c0a1ef4878825721d6175c21e92d50b3e018204bc0e31f7603a4876805f21f2103403480cd016e0d8c10190d900820f6c119871f0fea1ea412b83d721d6171439840618b66347202fc0eb1acd00ae09c900a80533ccc87c889b078a149c87940238ab6028472284330b09007e011805f003e17040028ba8803f007c16e802900560034203402380be007c16e802900560034011809b0e6d008e04b806100be008c015801f05ba00a400687730f2e0a9c6b7809920a9026e2e0859c813317047d340978b7a017c00f82dd005200ac00685bf2711018602f802b003e0b74014800d022a4e2c03085bb030d018600f802300561a0402f81150bde0b74014800d271621fc191828505563d2c2bf405f80be1b74014802b00be007c16e800d271616fc00f82ab004600ac02f857f1e96) (ReplayFast.packedGroup 6 0x1e5405e407b817201ec32a865d0d6220d43ca85bd01020c4446b407b810602042e840358586032441a8795006a06d405e81cb000a1e5416c8795101e36bc03d85e50dde0bf4334866708ca02e20e5c835012f00143ca84eb0396195c04b41cb8f2a234c32b84ea836b06d400288350f2a195c05c86ad0b7a07720dac5bd11c5025e27f88d4806b032401a8835101e020c0408df1106a025c0a7c0050f2a01ea04bc07f03e6025a09cc8690223195c4364097812e00140884097817200bc41a87950cae04e446a88350f2a195c05c802f11ae18c42b385b3012d04e627f85e9123e1a147fd801e822302e401788a50ace18c42d9889f09fe228c04bc01f0de2044201ac0b9106a203c06481391b5e00d400f8edb000a025a01ac835019204e43ca81cb106a1fe409c8035101e36bc3ca807b036a1e5432b88d3003e1e5432b84ff11aa053c05c41b5906a1e5440781391b5e1fe401a807b0172227c27f88a3003e053e24c901481870bcc13882f080f7069c32b88dc806b030c03d807f010601f48c082f922f239f40da819912d615f43b78557006a42540a78fc481871b1406140358d4e1a1c08083790069072e2bc807f00fa0204436865710d2460417c91791cfa072c7df814f212504e6002883505d60c0409c883505d620d43ca865706522372180c0b901023a742d9876e85d71e5400282d98d7a2292168c0b9010602043e292b081930b0c41a879501910b0e95880b8857718646d740c9800a0322121c00510d1032644a8657119d02f603f8081062a238a05cc0b90ece3464064807f01020c5447540b98192090c44780b911fa01f40408dc3130616f44b386250179090e0648325017201ec041807d11d60aec3cc87b30486252405081bf12ce36bc4bd83e503723f242258b0484870b0c064c0c9003d0846086868881931a0c37480c91b36030c86641ad8dd248d2061c08300fa020436380c3014234dc1088d46819302e400282eb01922254434889325b60b4445740c985b20434064824309fe06b446a42eb899e090c16c889e848701fc0408243112a2284434889305a222bc2de88a509fe228c34a831520763c543cc85050bf21ecc99e84b285a301fc03e80811b861d9c68c831484871ba4041807d0102043427f80c911aa21b446782d10b7a238c6e187670efe090c6f888dc85b301fc040887911a6218c0d085bf123d0b4603e8081021a236c06488d68173007c37880b9004a0b4418f809905b221e4434810d019221b216cc0830102366c16c86c701861cbc37b8211928e084216cc68321990b4601282eb113e08ac378831f01320b4449c85e91ba6249c16c891e85d708ac012868305d613cc7fd831f01320b42175c22b00fa020408688db021a0324012831f01320b4421588d685a3020406192b50e5d02e6168801f05d625ec80a8669125a13fc4a480b91bb90bae00288b305d6259c6d788150f36195c47542eb837e0b4644782d112f6007c03e8081000a22cc17587670efa08dc13b841905fe23247c1892c85d70b644b385bd1306020c040877f1be10b6603e80810b110b46447801f00fa020420d8967000a0a8c45985a311910b0e27f892c8577195c05e40c99bf6195a05ec005116502760028a5880ab0c9404e8055022502ee0648400811717bc95c40898112022c05d80bd1a590ade0c58a7a806302840189346856b022c24d42b386ee35ba13ac30b04e90a7e932917e85370e4c02b898085233a9c669428b800a2a3a142c385268909d63a6801e84df0014009425d800a0772128d253034d09260028a848487159c2d8811080330c9400c4241853a12fa11ec301029908e6078896482eb05d429b42358b7e047a0f4d19309ca07a2114c5c106ad089e6d384ae8443179c20442118d8e08a2078c6c501e104b62f5812c83df495c18341e582d248ca0eec013157d075e310936a839f05fc47941c98d0a08d20e3cfb3042642a42828091027a0b4427c41ad8d061ba426783ee8317062c08f4197976a09fc4f6418b8b7e007c0c585bd037e06b42d985bd06ae065c19785f910ba07bc89841ad883616cc42e832e832f2cec4da827f263616cc5ac418b8b7a302c1ab8b5f055a1a142f981bf13da13fc61286c71ff62ed413f81b1067230fc3d0856726da1e549134187863e219208fcb57035a061c08f8bad031630d4345902b123a1c340cc820f04ee08b41d589e4823f062c08f8649030d062e2e0818786ae061c5d6802514e6071c57581c9186a2d5c156801f0316065c4f241c98d161ac441a8187175a00945398b57063e0f3a0e3c01f030e2eb418f8b57038e141416e82e7186a00945398ebd079e133c3c587ef0385071e0c38bad063e009453991fb10960f3c5ab4187803e061c5ab41ad800a29ca0cdc4cf1f09065e0128a730602300c38a81c30d2a475c6cd90a31861063617f8da28317009453982ad0316047c15181b11861062e0128a73055a06c4618830b0b720a8c38a8c2f15d6070c29b884d0f1a47b20c3c357030e279413f83391e761e8c3018837185e4ac42dc8c34830f0d5c1158187186a00141978a730c1217f4815891d04ba246a0c3cd9b186200142dc8a73185e0ab434985370ac23b1442687d107ce138c60e41838546047a0bac5590c06212c426884f0ff21f3c387917f0c520edc31a41578d36180c7ea41538d62))))) (q (q (q (ReplayFast.packedGroup 6 0x1b6400891c3034d004636c8011001616e405485f3023e470c57789e91bd230da054c0df0c62171400580a90b722172054c00b061602a40f4c5f3023d02a60548011004a07a451b8235209e26820f4c5f703d108d6368892283d302a4158855b004a0a5c11a869b0362460c851807f131606940f442978b72002a11ac2b10362279a054c0a901bd085e2e0800a838f16fc00540a9801608d400881c7066e002c2dc8aed0d2e02a20e3c3370d2602a20c1c0e1042900462fb800b004a1b2c0b1801110e600f2008c00b0b72058c79785bf023e004406f8347004a060c8c181a1034e2924851880f2105060e00585bf023e16e40128011186e2d648278a7482c7085c13a40df8452002a008c00b0db2470a005c0df001600140b1811f256220d43fc8795101e00440d3868b14d616ac80884b91316071c183401181be002c00f8163023e1a2c6d48edb256220cc00889e913ba12f418340118332047c14b92b110761c3c41a92090ff2004403983568017007c06f816305ce0a8c06f8183256220fc3d38357000a002c52b8a491dee093c4c5400b81be058c08f8183256220d476d879524120adc183800b123a0cbc264856d041e17e427e42b7823e0d5c6d48199256220d441d870f24121fe40394197809643440af418382c6047c06f801d01be058c008801e8017001408f80df10de262c4f3830713921a2c00540118022047a0b1c579031616f41ab800501be4ac441991910a6e16cc53a40df81be2d7c162816303062ed41ab837313da065c56181a1056d060e00f83510836060a1a8c02514f62d7c3788163187e0d441aa86ab13d90d5615681b106ad0d4661f802514f62d7c0b18357063e2bcc0f7c697079e428a0b1d17d01be07bc4f685bd023e06845af9053205a35040b18c3e83df07bc5af85bd000a29ec156811f187e194494c41ef83de2ed45af800506e629ea0e2c1a121c506a60e281a886833f5c154406b80d62cda05ed08f017a32847e042fb8bce3baa14dc31f115648ba145ceb10535041634c82fa80fb041464681bf00f9041608283b5256220d49048005151e01f4145829d1a7a06649628b768517325c0028a8f020a0ed46d48199256220ec387883524121fe4039807c820b311c03e8501190e13fc63e83250d8e17dc49c407d851604146468a05034201f45e58341192e09fc5618b76868317040828c8d140a0ed40028edb151d041650285bf076a0d04145407d80fa04142df8c8c820b00145478105140a01f445b8c95209e2dda082c07d0dd61a0c1a8810519290d4603e85c1192e16fc0118c8c80fb0a2c1da807d191a00bc958883500f2321c3208fb1140901f61da8005151e0d04502807900fa321a1a6c93523f60cec497841d067203740b3825b05d50d0662381c3098217cc6238685003e13fc63e86c71ff62ddc7888bca85530014154834117790aa652c82a917860ca45e292b110761c3c41a9209013a0d341bf811703324b1459e434d813a0ca45e292b1106a1e543fc858303321ccc1078b3d122236ea194c3290b722efa04ec329177e16e41a08bbd13962f1476d809c86830d04194c2a91786180c197832917890cd601d891a86530ca42df8bbc86530ca45d243338d26180c2ac879d0f6225ac28f859686530aa40ba8bc2863b0aa45e1831d0e6a2efa18ec5b9178a16cc00e8bbc8553007c15485bd063a17045e2431d800a0fd45de431b8f76357a18bc48516cd0c5667592a2861300144da8309003e0e144c384c3021a0c0c2dc87151382153c4dc4309936a0e144e384c10d6a20d437c87f92582091c4e14307936a00145af811f1db62922180c6670d0a4c8a005c00b0ce50bce00587aa85e3002c76442eb80161d7a16cc00b0e050b4e005934885a3002c38542c380164bda15dc00b0de909ce005827284ab002c972424380161ef2120c00b24ed04fe00586fc818f002c3f9408f80161dda008c0c7011e16dc151801103420aa4005886f13ce272434586731369004604785b7000a29d422380111c3a16aa047c5b7018e00149588835011e068409f82a913d104fe06381a1027609044f3408fa56220d40d38a750c1617bc04740c78af200141218a6b018e1a2c7cc81a7088e13fc537813f07ca09541f44243a56240ac41a8f9f021a2d3a118d2cd076908be7698a9a842f133c00f41cd8a8a007a0e5c1a11bbd06d63608014829f16fc65641398b722a6a08aca9f142a3b6c65641118a0e4612064c1151eb102f6847822f0462437a05cc6cf0dae0d5442240a78b42170a04bc80d05a631fa041c65f0919020612e90d5063e1bc4040810b02be0fc41fd91a109ea0732040cc7721aa0c7c5d18081257613fc59c877d19763464885815b07e213e2040c38721aa2614281407f8d2e1d2203ec31d014e0e3201dc10b007501ee29b811c806b1b641fe9225042e057a005c0b91c4a002c01a807d012e066403d800500fd01ee03d83e50f2a48243fc82c5058e0b6432e8f5b1b0d01f604b807b010601f41f280a11ae634f203fc79500fe020418a8892806b06fc005c0bd05d61da403d8035017201f404080c9003e18946e1800509d6002c22385428193090c3ca8110817b1e54002813900fa00d43b480811b861e542de80bc80f701ec05c82bb019202e203dc0b900f60326958814f106901ee05c861905a202e403d92b1106a) (ReplayFast.packedGroup 6 0x340a01cc4a7007100c6018800a807346ac00f4031807200c403186850cc61a0c03b8d1b19f6038412c80b91a1e032c67b85c302fe163c98587930ea61d6c6f38ce507d64ba49a983f31a260c0468b840d06c614a473083d7074a143c2e28d23200e342a065c077260502e603b930300c601dc68d83b71a261a1434185c30b42349c208858f007203840188cfb19ee032c169407780c601dc04bcd8b0252373203bc03900620f141df80771c12382c9a98cfd26ba34cc6ed8e1904b639da03bc3bf078a01dc1008e4f19fa394203bc039078a018c34286830b8601dc05c8deb06d63b346b681251aad01de2c78259077e0f241e2811f263e1a0c986875324724a5403b81211cfe168426b8e85092a360420882c31d0101de342868726fe0f6c03b8d63024a361203bc6870d0a4dfc9a98ead024a34aa01cc03100c6047c34286831c7e340c6ff931f00721c5c924800b078a0efc71b8e3919fa4d742e18de11c8e480a01cc11f0d0a039c6bc80cf00ee378469c80391aba38c4050809681cf047c9b38e370d0a0efc71c836b1d9a35740928d76819733b40b28cf2806306bc09980630b4e07d401840b9a64a37d2018c031001502162eb819080c702e40d1811f0d0a1b3c341800b0206170c2c780631a06347c67b80cb1a1e0ee468985a10b4e349c67d930d003e1e4c3a98ce507d6021407383f11a2e0d7c67f826d08ce1542065ccf7023e340c34286d507f2006c672801f07b6110c22487232602379c065930d04e233ea031c6850d06068c08185c30b1e002c0f480631bf20f1c6f592f500b604d2031c6850d06068c081811f0b86163c0f485a70b4202e403181c325ea4d4c02d813103ca35720e1c00b0172040c34286830346170c2c781e90b42169c03183c70cce1b540e381d507e2176c0e140638842018c08f8e431d52384c06c825b039e1e4c3a98de71a960fac07383f126a63a6473f835f082e38ac1208161157907a6005811f03d2085c11941038d0a1a0c2e1822904a608f40d1858f0206047c0fa82631b7a04a46bb426384c636cc0948d6c84c7098c20e84151c323a7c3c983f11a9d098e06c82631b6e35a40b682d284c703640b382d3025235c2114c0a70451094e11e82531baa04a46c942538d0609162a284da847b33cc11c85451a4604cc0b386850d06170c2c781a319ee047c6818cfb0f260bc4672841507e2345a11cc68309b504ce0fa8d06817304cc0d781a3023e198c33582290b4e274c17b80b884531a0c26d84d70a8a0992099c133035e163c0d1811f001607a41148d1f0467390c74883bb1cfe0fe46a58e5d0f2607d470942298346342c10bc00b023e1b5c34186d5078e0f0473c8e3907f2094c6a182330ff507a667b8def078237e2099c1a30d0a002c0998cf71bf20f1c6f5836b1d9a04d2099c1af0b4e16840998e70838f047c68183c71c6d04ce005811f0d0a071c68183c71c6e0dac76681331ab9071e0d7800b0b1e1a1436a81c7048a0ea409881e51d9a07541e38cfb0f2633920f2cd590f263ab20eace090f2634fa0e3c00b07e24d4c36a86670bb6342c0e1c683078e3a1426684c3134a31d20d7c6850d06170a0d1c201020506761dd800a814f1a1434180a68317393c1fc8d3a830f397c2438d7a82d32e8c2fe8ba0826b04c46ab411f840e0824081cd7b1a0e04a46e040df8c16037a07eccd10bfa334a06fc60319ad00c672c83bf1ca1004610d82631055002e002800b003e1ba40088683006209d426781c31ff60c7c17e8099047a1ca408d8ae680630a5c0188baf180a037c0868b591efe1a7409e820f00622d6427f8c1f06e618f44f38213186d038e15582c92412029206fc031052e29d201ec005007902963c591ec80930c0c7324031809200c40718011001600144c585c1038e0d5c08f8239026a295a024c049006200145244049838e047c10b85590d260d5c30185372306029403f884b00ce074c8c9885b08de0d8407e804905e500c600585c101be00c415580e30d26163c1ab86030a6e01fc425884d24121e54407878d1abe4aec67c91e705c60b9402280f5030207540b4801f020613740f2823f0e861584956813f06d2464a081c103243900c607189b501be085c1ab86030b1e00440818031037e047a018c325055638b442d819906fe196c0184103864a004400586830dd200640ce893881bf037c0718103136a062c4e480110016068c0c3418b826a062a0d1c6cd035d040e30186310b1e0044005868302060c9400c86db033b02c46a641038206002a09ac5590c0646fc4148f3b273a213442780dd066614fc3e7875b0c521db498240e381c6085c1ab818b0342460a071c005042e0d5c30181350d2628dc5248fd50a6e295c425880f126203a40714135826a071c08f8559000a1a4c005821706ae180c6f4889714ae29240b191bf23060ac403f81c31096068c0ce882d01fa114c22e87f905e645fa09ac00b02ae08a2071c0e3176100462fb81c7023e00440f4800514ae29244c582e706ae09fc19c87a10bd2203c09a41e9856e07a2173c6d90d961b9c00542b78bee004415b89c90bd22ec47a582ad16750ade365800b0db20adc3738356856f17dc15b800b0b72279c15b85f70db226d40d7c1af0a6d0ade09b81a104fe2b0c2fe85e916b508d6301813681533cc48178e0e802317dc054800b004a)) (q (ReplayFast.packedGroup 6 0x3152067c41b003d016634b91fb23da4a84370817705c9001e0038cbb00b216f46574059970e016400d8b87019e2c6c0038cbb063e22e465c80d3142e1dcc3cb87bf0016009455081a10fce3162069c01b0dde17bc18f86db01422aec150924704064b0a067c01b000e32ec2f780cf063e1bbc36d80d3142e028415092470319034e00d80cf000e32ec18f88b919721bbc2f786db170e084c8278aa102fa0be471040cf970e01660038cbb17ba007c3768059142e001455081a115864b1413b877d1d66022c02ed191213901665c3837301a5001e0038caf00b206fc2f98cb90bfa285c3188b8700ba16cc95b92a280bb006c2fe801f1ff62f740d886591fa9016600d86c5000e32bc0df8a170be6007c7fd8bdd04fe3cec301811c800f2e1c02c880f000e32e423f8023142d001e02c879524121fe40038a17000a19045504007800e034c0cc86ae800f252c0038aa124c60b2a003c58306fe001c69a40599042017406780231b0e045c9a38cb9086618d42fc91f51a6a016415a80ff0fb5033e00d8b871096208450b80051542068415680cf1e964b1465c87830d8a17a43ce80cb0afa18d4796865517ba1b7c2988ffb194d033e5508a17041e49345c3405d970e0dfc02e8a1716aa034a02ec0d9041e20840678b87004640dc65c85d9043a039c30183b500ba00140638aa080bb40dc1f183df1d4a0284192837f1296066402e8f390b061fdc68c80eb16360ac467c8319154204f4087815c81d7006c353830d0202041c0ae40e781b2008c65c821d1042033c81b83e301420dfc5c3863704ee34f40cc805d2002368455040d986fe03640cc8b87000a400455040d986fe2e1c42588210e66285c07b8cb90bd2032c06c892f1e5a18dc1f98b1b17ba09dc17f80bc81b3212c41080cb1a9224bc31a8f2d0ada2c6c5ee8223054623a42988ca681a7001455040cf86fe10cc1f68f1b0c6a321465c85f926b20ed2065c5f90c0608c2063d2630d7502e61c28b54815f1df48c8906523f5029e1c2800a812f2c4c2de8b18811f0374047408596fe16f45c2407798f616f4640406398f61c5464f405789fe0aa2023c00514c1010e0028a3e80831a2c197891b20561c343048045045a206a01bc0dd02ce023a00dc057001600dc020801b023e398c718825b00c639640218e51077201dc10186311bca034c0c540438036018c72c80eb023e38c40208e63001600dc34180430842393c10181f71bca00a4042923f0e760eb4023858f1caa0d6c98684170ea60fac1ea84dd023e38c401b84a70d9e37042a882f102c214b2042c11f1c62379400d803703ee129c02086850cce198c33586d70d061b5433482f5093e3ed47258173157a17741258e1f001a08b4513838513f9018e0058037077a0f0c72880431c9d00de0318037010a010408f86cf0daa01dc0e6865280ef010403b4037810a1b5401b8627253a15141ff40858d0a1a0c04285c300821b3c08f808b003d02162c7801b0406010408f820b03ee37947318d7b1cbe38c4014841d02da0bc46e040778036198c34181f70601018e00d820b1cb9010602080578416006a020c041003d010e00d868507b1010608f8e3100863964070804100361a1434185c303ee080c2c785a100523794728825902fe10340638dc102ca35ea021c01b0082047c71886850d06002c10180a70b86379472881f70b1e00a43c9930d1a76062c3ad83f106ba0ee49748e551cba104c2a281870749010622386cf0082010c72885a11025010e00d800b1cb21a1436a83b71c9e01441c9887b06da100c1408e4a8083396472e804100623942020d35d1c9e00e61e1800a80630ef4005401b8082007c00d800b00720f041e48031088e3a32020c01b001600e400f8031088e047c36786d50ca64d749894039806202bc00d800b0062047c36786d50ca6346c1de83c31a264d74687401b8036347c01c8683012e344c00580411a1e0edc1228d1a80831a1400d8d1f012e344c034811f1a0600c436786d5008202141fc805707e6194c68d839300c64c0c03b8d170816047c68180390cce1b5405c92a50bc2010c68540b9807200c4318811f0dae1b54115865b0496023c0b08002810b006c08f8d03006218c467280851a4e096c069930319ed02166728685023e340c01886310dae1b54322840306da3ac41458cf701a6096412b8cfb010a33fa020c5b70061006e342801b0082025c73f836b1d9a363c0928d64812f00e4018811f0d9e1b5424a80370a8a4d9432940418072006c00583c5008200c422380370286363a01bc683006d010601c8031023e1b3c36a86531f3a3a8a00dc00b003601041dd8d850252371a020c00b017200e434182450195006e01c868300823a44122868309b600c408f86cf0daa194c342801b0072025c74483f301de278c7344097807214bc7468031023e1b3c36a86531c720364342801b0c620f4c20591bd27221f2c1ad83eb07aa0f5c73484dd0b8a0e544f14041801600c41df8041088e025a020c00b077e08e401c80310cc619a47518423088e0fb4250804081734bfc1cf4039806202bc01c8031023e1b3c36a8653001602e49b280e726421b3c34180ce81cf02e401c86cf0d06347c067c55309a1032e73c8e7b077e343a05cc6d5023e00c42db82651c921b3c329935d07fd01de12c813319f5018e08f931f01c2) (q (ReplayFast.packedGroup 6 0x2c044d1801f08360c747d785b315f9005e0128055000e13fc9588833232220d43ca9209000a007c938892f23f617e428291310e42083c1f683f30aa6462400b810b23de292a02ac0250ace0dec9a740478b7a0092021c01b0de23fec20c831f1e1a22a417e829b06ce4b2495f80071fce154c86884a8804b0074012800b099a01dc02180250016133403b86ad23fe20fc3d3883323220154023833923f61414002801f132a09fc75981dc808f009400584cd00ee011a02ac0250016133403b8047004a002c266807723fe20fc3d388332322003419c892f23f609dc2fc850523ea015400384ff0a7901de8ff88330f1220d4904868b00ee2bec46182a8804b002c012802f099a01e400384ff15f61f84085802f15f60c7c8ff88350f2a056409e92a10cc901e601791ff106a20cc3c491910f2a137400f852f00f22bec155805916cd01e6345802f00ef47fc41a920907a23e0c5644035803600d47fd404989fe001a012c01f00360094024802f15621bc418f8f130c85012615286ef003e0dec0454007800e16fc04b8049010a006c005809700922f540038329070a01dc03c8ad70d2e10dc5e986e91682151c5ec86c5003217a44e792230172297203bc097009201dc042c08517b501de04b804917aa001c03b85b917ad01de0038097009201da04bc01f000e01e400d831f004a0264375830b08323c341b392c905360e9c0d68ffb03e215da00ac015001501e60038079063e00142dc85bf012e32a454d8b81055a034c1179299238632c2069c01b00f2001c37580ea812f006c00380790b8216fc3758005012e32b454f8b8501a603ae07890cc81a7193c50a409780f2001c0b1800b02ea001c03c85bf000a24f40f64079800e002c02480eb17ae17045ed8079178e0ca42df828517a901de03b832880f3002c0248007060617045ed871517a610dc0758bd7065201dc2df8bd480ef002c1c28c8480930014024807701a62a6203bc0050092001c09c8049000e170407f8a9e80c717f40d3404980f204540318007003e012431885bd012e31442da811c8093001c08a811f009216c40874049823e001c00f86e9022a0124090810d1f06482405787a1099e038c19c827f00ed048600385b118a1047e00f811500c6012408f8c5718a6055c57b411f822a018c024811d012e0dbc58a411d800e1ba408681151f061df490480af23221e8426780e3125e0d343018076822b01240d0808501d6045471d800a822b012462b823518a5043e0318b12820f0aac3c04049803e034c0248a0f01d628440428a1501ff05d400540eb8b72001a024c0070b7203ac00386e90336006c07580630092001c37480190b82002c65b8cb31902152c62b40498036001c37480190c6202c402480231961012600d80070c06012486640eb8036001c37483370c1a4332073c0dd05d5034e2df800680c7001c2df8063141e0c9416f8b7e80c7007c0428007029e001c2df827f010a08ac19b80630016001c374819b18f6001c18185b91952180c1cc911d23724462031c0070a5e0b1418185b90e2a018c6548269001631441cc8603021a40948a7893f076102162e08007800e4ac404288332322007c4209212810b02140df80d3010a001c07392b1106a203c3fc8005034e03fc5ba8a9881a7021400380e7256220d440787f90d16034c65b84b91959034e003808501ce4ac441d870f106a48243fc80d3195636a40cc807281a7039c00392b1010a20cc8c8883b0e1e3cdc78d8eed04ee10cc282855c80774b1495d81990075021600380e701d6041c06980851e26284a042c007010a3b6c5ea8f271955034e08780e701d6001c95888352412041c9628b831e6e001c95888352412041c96282c501d626ec13f80d2821f001c07580e7010a4ac44199191106a203c345810f0b6604544438a12822b09fc1168bd91e322f5a087c00726363cdc2d98cb0820f03ac003808501ce001452e81a71e4e264207fc251153103ae0758005153d03ae00380e7058a045465b85b3027632ca073c007000a039c07580ff0229040e20e82ea81ff00140758a9f000e4ac441a8b8501ef482415682c701df066406340eb810a001c07b80ff1db603bc4e792b1106a1e540758335168103be00380f701fe3b6c2e280ef033e040c43e89bb256220fc3d38833232220d43ca9127123a41fc9098339065e05ac12f80dd083a37da081c0f7000e03fc958883b0e1e20d490487f901d601ca07fc103000a021452e80ff000d040e042800514ba001c958883f0f4e3bdc4c840f781ce001454c808517aa17140038b7f0083010448e40ef800e039c07740eb833217a4075800701ce0014958883b107e1e9c07b81031b523bdc50741038e1e2a641b2899081ef001407380eb000e03dc07fc24f149903de00380efa05636a45bf40eb800e039c002808517aa36a452e40e7810a039c5ed8085000e16cc5eb800b0552130447b40e7800e06fc00280e7153e28540058c5709823c445c240e7800e06fc2d992b1106620fc8c887a71dee14dc50840d3810a29749628b40810b02140698b7f000a2a64003831f01b30f3c71240d3800e00bc17f925f003e1bc420c835303b6110c27740cf800a0af2042c0cf01a6001c1608579000a0c7c2de8a9f142a32dc04292b1106a1e5448d855f25bd034e00380050d163c4c0d38b8307a2) (ReplayFast.packedGroup 6 0x1bb40454025800a009402d92b1106a48240088bbd0f2a20fc3d38013106646440148316804b004402d89f500262d9c156801f004a4ac4151883518ce1e54048405b804a004c08692b1106a482400992bb0fae0b24166865d0cbe01e427f8479000e0dfc00f80110d5a26fc02d8b950dda111c43d85550a2e135a02dd2b110761c3c00885cd17260a8c8ea894d1689004e00f80050262004c07280050262004c02d81bf012a263420d809d04fe4c6c2d98248812b012400f805b000a04c400980950a0a3edc0d385671fba016c00f813120720256002801300e6069c42c80798982002a039d017251606fc2f38567083606a408981b31e0a16cc00785c9017e063c2f181890ce220e417b405b802214f400281310026016c39a8aad09fe04d4003405b800a0394009403ba4964af46d68078805f4d54003402981ba4b12008c011256220d4407855b005200bc6d481990ff20d2a008c02f1b524ac441a87f9002220ec3878795241200a401d805a802300bc28580290bee01cc04480ed005e4ac441a879524121ab419280a10076006409686f300220d3c692854903123eb2039d3930051016e0cc8d3d053a01cc5cf402f800a4ac441a87f9005e09440cc880f034e00a42ad834a80af0bbc7dc402f80521b1401786ad0022097400ec0d1003d0046014801d057e4ac441d870f106a1fe431880290d8a021405083250bee1ab404486f30022066469e811704ee18dc2fc81b901ae057c0ad805b0129004605083250bee15f42c1855706fe00449a38117080a34940de82b5028a056a017c005256220d43fc8029053234f40cc80cf04a100a601480570c9200ba02ac31f021d00a607092b1106a48243fc800500aa00a4960920b08ee27ea014c0e100ae0154356800503ba00bc17f92b1106a1e5451782a3143e27142f4802903a209ac0f18a2b068617e42ef83e51112001a014c2dd0051015607080f501d201544e140e9a56220ec3878f1b027e01560748057005e4ac441a80e101ea0bfc3ca82dd028604e402a41438d164ac441a880f1066156c2fe8fb721b63fcc28284df08a20f4c0a0c4f5000d04fe07a805701c24ac441a880f0ff20cdc4e1925326ea412c79b413983c600a6014818519f103d6076805681d3015c01782ff000a038439a899703c600a44c380f501d2069a07ac02f256220ec3878835101e0b7419b8f1b26ea060c79b40e180ae00bc9588835003e190407080f5000a0a8c03140f5a56220d4320826e81c34ac441a86410d5a097402b8005005e4ac441d870f0c6e18d407088350c82007c40787f9066e0a8c0d38251210649f202bc00500ae03d409892b11db620fc00981338f4e3bda07dc0fb1ac1015e00280f500ae001c09992b1106a203c0988013148e1cd423f8a63034e04d61bd90a082673b6c07ac0f5068203d4002898913664ac441a9209257620cc154813308ea091a07ac00502624ac441a88330f2a464407a898700260cbc909868b0e6a221c2fc8997034e42842b680071ce6138484640f58d161c3495888332322484c098801f256220d490487951066464441f87a71b5203744e2827b0506067c43581a50ff20cbc19d860702ce03d400582c907020abc16c40f5821a26da06ed07f1236247489384c924260ce406e80f508fa1b4c28287470aa21d943bc84a71cd6216481e4133936626244eb82a90d1612f2098c90d003d03fe13a800b0db21b2c92f80351e1a10641d380990262099c692409b8036109a038c4ab0015010e786817302de010c04d90d4809f079c0028ab301fe2fbc5cb8373144e001455982ad009e33640d883e719b616dc1da404f80e2324c5cb8695000a2acc02786e3026a212a027c00515660ab434a84dd12c61414289804f24121e5416482c706220c4c07a8045030204f40a084f709f21d0c228813f105a158c1f28cd8809f144c28880ff17de1a540028ab312c61e84425833b06721b8406e825b04e648ac02781331efd013e28290170a26001455982ad0d2a137409e8141044a117c34e82c91e82083c3be86d9064a198431f804e808f17bc377804681ff3e9c11d8a27063e0cdc36381390de22cb40028ab30556034c07f8cdb19b206c45cb413997de3ec45f786f1063e04e4080821f0d8a013c17f813b8cf21b148b78e2082731b2c5f7831f0272034c66d4139800a289c378831f1566043c66c81bb172d04d65cb9209257604ce0868c6a82631ba42a981b50b72394a092c325101104860d08226823b04845e785c10239048608e800b023e2f242dc817500f9047e2df811d8016001452d8bd1023a2f242de81bf179e2734154900d09fe001c59f8205048e2f3208ecbd1023e20d43ca9209000a296c76d811d1399047e0058bd1201a47fa08ec03b167d006e00d8f3e822b006c1d0401980360062087c01b1061040600d8ffa81ff006c6a940d180360342078c01b111903ae00d8a9081a7006c94640b980364de204bc01b0e89021600d90cc80f3006c706407780360402023c01b0db500ce2b092b110761c3c16e8e9d0bf622f49c2818100660384023405594521cd45174047842a0c3a00bc9ff1601003e00b8025008e007c00d800d063e17cc7fd82950cee19b433a8679000e193414484ff21aa003c951817b0c4e20bc96480c1245216b200bc055000e00940df804709fe4ac441d870f002e)))) (q (q (ReplayFast.packedGroup 6 0x34244c781c103260202055c16326dd0266069901e8103047c06640558d26013a023c2ab0d2e3b5a001c567027a058c0a38d490e42083c2fc80030c1e3c540178ffc808703940ee8029008603c413f84ff03223cea021c029010e17a40cd8101003d008e086812080271bc402a802300264354219841905fe0c7c0db80990de2009426a8081155e065c4c98dd3001a24ec05b91c0802702ac17f85050046001404c80ad0de20c7c0db805508e600940b986ff008e374c0068043002e004c3528144808700947bd86e5027e212c90480428157008c20c404381be0b2201ec0a70019008e0118207063e1bc41a980428047008c14986f101d60d1492f81db273e03cc4b8842903c602ac01e40eb840e3c3201ad147033a453a011c0eb08360a9404c812d004a050c0758023006a03fc4258eae81ff0a9413b80ad24124aec34986df109e1c3c31b8078806b141404c82a504ee00d43878637010100d642791be80470a641528099000a00a40cd80350046021a01ac005006903ae04c8299054a09dc00280ad028600342ac80eb014e039476580ce81d700348bf87f9104203ac7538f29017d03ae79481dc81330c2c002831f01321064786814d01fe03aa09dc19d065642c2069ced5033a4082041c08322a502b608590bf036e1bc40b8855301a60c7c0ac81a3027a1b1433681f307e24a8c0b792bf064e1bfc09d926d015905c6069810b063e056409e86f102e205ec0d292af1e1905ee0db925f05fe10640ed84290a3a00f433681f302f6499c09d41a582160c7c0ac92bf0347042c08081a30de200140db810901a60c7c0ac813d00aa0e340068087034204346a080628347001418580fe81a7042c18f81590de23acc152835908e6034c0b886fe833f41b409190b2833700a436280878026021a0c8c1dd0bf2004c3018143031b058c9ac400782c6001a005c3cd0015062e1e5800a83130efc00541878782002a0c2c3c5001501d603a800a83070f1c00541818986002a0bec3b9001505de1e4800a82eb12dc005416b8732002a003c4f9000d05a627d800682c70f940034147828e001a0b0c517000d047e231800681bb1b1c00340bb8bd202ea011c56705f5007601181dd003a1b1c06e402381ba008c07685eb023e17e40df800d01420f943fe903706fe10cc31a8821103e1fe43ca9191069215ea08fc11f004700940df80230019047e19280dd023e06e206ec0dd000d05761078d48810f03b4012813f03ba021c0a18f190d26203c851415b809e0032043c5b3010e0032088c1a1026e17e4966820f230a0444182876a82a71f444268886822b045421740e192da1dca06fc2ad055601ca06ec4ff01c902562db8142811701b4027c5b30285009606f8095009e001c00f808b0d8e009406e85bd01a6003419181a703424b146a0877d027a3acc8c890a50b6e10b2012c02501c209fc19c879f232214dc0a18005034e2b0c0d0814f8b66003206fc5f1004a03841b9808a809f13fc06f400d801a013a065c00d01950516006816880d700340354081801a020205bc00d016d04260068108828700341da413f801a411209cc00d1fb104d6006837482630034680412d801a4e3a08fc00d1169044e0068a9481fb00345a640f5801a2fea078c00d14d103b60068a5481d3003452240e5801a2a2a070c00d17f1037e0068c7481bb003467140d9801a2b8a06bc00d1605033e00689fc817f0034519409d801a276a04ac00d1461022e0068ba080f700344e34079801a2e8a039c00d159d018e0068b6e80b300344764049801a239a020c00d136100ee0068b38806700345054029801a2672013c00d18ed009611d801f001a0c7c00281a71462009402781a117420ab429783cf258a35043c5884b0efa132c68c827708320bfc59b805909c247ea012c00d0b7a338c18f8ba1000a069c1e7884b00f5005e0068a330bfa28c2009c06303b9004627b8006801f037c07e400d801e06fc006400f80261a2c00784ff000e1b1c00f800d01a213148ff883b0e1e20d43eb8eb503320f440868011172a3bbc32f92dd022d003e006801300220c9406c8b66801b007c0078049002e141400680250b7a01ca00bc025001a159c7ee8850801b003c0128027002e0032013c00f004a005c958883323221a2c00780250b7a13fc0038027005200cc4e28887138500ce9588833232220d4407803311ca2e7c2f985b31736180478c86710cf619fc235820f035243140e44033a56220ec3878faf04fe3cdc2d98b9880534ac441991910d162d244438b4a804f003c27f8007256220d441f87a7106646443ca92090d1600942de8013258a4aec014819908e211d42d990db001617cc2ab81a90b1a0e3c01d811f0082009c4eb803313a901065f9856117ed009e10284b517e1005e37884ff000e1b1c0f5400f804a003c154841b004a16cc01285bd002d003e01285bd001e00942d9801781820cba007c0250b7a004c00885c50d8a179c2b393350352022c8ff883b10661c3c3ef800f0016005c0cc85b324e201e42e480f1131e0f94003802700822da4301845b1e5a27ba013cc6f08b6312a00bd1ff10761c3c41a876900260ba45b68025004e26da007c02500261a2c007819913fe005c0a989a2811713340054079804a16cc958883b0e1e004c862820f123a2da44db8faf16d90096012801e80b7) (ReplayFast.packedGroup 6 0x5e0548051012200f4009800d002e023404591af018d022e00b808b0da20034048803d011a004c05a84211c923bea063c07f0a3646ec2514017812200f4009923f002e31e419e9134818b02242a840918866024400f40ad87f200f2018c0c5015a05dc0188f6e818b3dc48af818722cd02b67b9818922c102a6054801e800703140638003033a02b2063c17d03063d52062cf532246061c89240bf8112007a05bc0891ad602da05ac0172269010605a80411da102e60428a24816f41842a640b5a6fe0b3c05c4007800e0c52001c0c9000502ce00382e0815b052400140ab800e1832054c28d0005029600382688143001c062409d800e4b6204acd9b000502468fb8002811b1c54001408ba3fa000a044c6e90005021e35c800281031a8c001407f8d42000a03dc007023901e600382a880ef001c5f64073800e298a038c00714cd01b60038a6080d7001c5f44063800e2b7202ec00715b5016e360800280b3001c4ea4057800e276202ac0070e350146003832c809f17a4055404da5a2057c02884b126861b6416a4049801e029c06040439da24dfc00186b70083161c03b403da16630b4003819f2046434405a80b3066244ea01dc303000500ce7fa923f203e061481140298d261a5403e40278b7e000a012ced50312408200ec01d004a3dbc0c19160804b05f40ce8f72803b456c7b6818722ad005e89b817d2279004e2dc8002801b170400140078026007a001c01f002600f4002801d0086007401285e9004e00f4156800d0006033c27f8163010234243908033041e17e434a862a800700940068567003a00f42f480270006005c01482a909fe16cc0b1818f000e0704684894509220502014c27f1dee3cec3d080cb0f2a469a006c01d001a00a40d080cf007a009c1568025000613fc01d8143000e216c09e84771efd00ee00e80cf09fe007c012802700760e4402e4029801a009c1568025258a38b43be9209028634643d0856d005213fc0b191a71a9100a600e800305523bdc067401d804a00f42f480890d8a00140138017003a06fc156800d018e06649628e2d0efa050c68c86a70ada1f6c69a813d00ee36ec1078056804b00140138025005200740df82ad001a03bc94c4029804a0014013803d0052021c0208027209e053a020c2ad004a084c0a1812d0ac24952014c025000a009c00180cf00520ab402081430ac21a4c29b884b241220b423892ba8083000c01380cf000a00a427f82ad008200ec00f40418b6600cc00684530d2a156c0a9403b800a00a4013811f02c204240958010804f001403180fd007a000c00b80ed004e01ec01d8145008216cc09b800c8083009407e82dd028615847d78821104613fc40787cf1e32354431484591dc900ee03d80ed01fa00ec04680410286180c09b800d0ace09fc7d7882109fe1da40b1815d046d01062f480fd00f60104076403b80f603f4076803b0bd201062d98111001900ee2f481430c0604dc006856704424dbc27f8162804f03b407e8003064a06fc050800d004e050c349860303f24ca40cc8d3d04ee3ba2013c02701420492013c01700c6028419280590e66375c69e828f0e661f6c0138f1f03ae13fc0a39058804f078c3538b16800700f412e803d01ea009c03c803b004a0ab42f4800306220c4c107813d09fe058c6948006800701e41b9803b004a0ab41628797054e4b1427f813900060154006403b855a0b141b980bf20a6024410981390f3200343d98f19009d005e02d803d01be012400b80270552035c01d832500e6010413b806b041e01340f7802480d70c443cb87950f1a1e84230404d8bd60934065846c80833e4c0ff806d1b3e0094107841f028500ee03880ce802f00f4024805b01be025400b803b017e1a5c27f8003004a0134070815a80070b1402e85e902c60c84003813d0006350409c800c800f058c2f4800702d219ec0e04017807a016c06f8049012a005c02081b109fe01aa00bc0df013a1a5c27f808b04fe02940a1805d004a005c05481510c9603ec03f40a58a6e0e6c425409d81ea036404e8697036200942f484ff00ba058c0a186031bd201fc006813d0ace07040034095807a012402d80df012a03d406c869701ee212c29b88870286009427f805c812b01241b9805a80e71a5c192822b25761df48c887891a3207bc29b93948093016c01e806300f203f4039804901be13fc280807100f6022c13b827b050634f40cc82c70f023d5c40e91f324120594052810281173e4c0368d9f004a050c2fc818c80e33b6413f808b0019016e002805a80bb17a40b1856d26b217842fc820f0c55016e01e81dd01e2039407484ff003a064416b8028807b007c05b800500b6039401e80cf06e6018a01ec05b000a03942de800d007a0684800806280b7001402d84ff1d6614140b0811308a61a5403886e3109a1f1c245816b0129016e05b805d0efa48248c887a1067209dc759909d00b5017602e810d2575017605b85bd001a00f4056807b0342017416388011c6901763d385bd001a0684163865d0672160413b87f71d66017402d40b7800a03c407e82a9007a007c2de800d09fe03740688b55013900f605b803d055102de002803d00c603941b980cf0b7a00340d085ef258a40b43c1877d041e04d43ce9191098d02b606884ff01b900f62de803c8103159c3628163005e)) (q (ReplayFast.packedGroup 6 0x1d7492481d9000245b405881150b8a00c410c81df04364442008c02700da007c0448011001a01c400b801300e6321467384d88023009c03680a700f1000e010801720360094001400ba3de48243d0877d0f124644707802b23f624bc08c841d04c20ce4073833a8003003c000860b0c060034013809f166a2cac580810d014e04844d78007812a007a000c0010c1600140d386030016003400f8a8909fe001a005c001000a180c0068a93003e046c0ba80830a0a005c062400782c200ba000c6150c06185c34982ab0002156400380170042002c0198067006a383c02080370a0a1e8441684510906127c01d400b802e000416e800b1b621df401191ef00a2042c093400b80f20004155800988e211bc14f82c8800f37a4000c6030012009c00082ab0c06001c8e7800b007d001e15580110f2e1e54153878d0f42001a008c6930c2e185400080670b2200f4301802d23f600fc28282ab25421eec09e87a1105a418c2288010807f00345ca403d85560b1c083881d1eae33d43be816704fa3464330848302f20bac274845525422d9a005c78b0f1a48243ca87a30635000630180010013009c006807680030aac30186170d26002c03280010012028c8f3881d0f1a06ac3d1874f050e0ce2005c603007e00f403f82ab0c2a185c3498035239e383c2c881d30b260104282816d006e1e843d19209105a1ee41648d5f08a203e402281ab093e1d2c2538243057601d41b0800a806f0cec01b8338807f0aac30a86030c2e1a4c006803e80833b1c01b931c807f009c4af803523d900f60068027192100ee03d82ab0c0600ec19c87a124120b24006810d189500ee03d86930c2e180c30a8de90066019c01a8e0f03a61564155860b006e0cec76387a102da48243ca882d059203e40068b7b20c608fa01bc165011d00d6389878d10a61e8c371833b006e0ce2019c55905561a4c02382e30d22059c3c7878d0f621e8c2cc833900d2023a016c2ab1096213442992090f1a1e9c003c4610591000e0018006804b010400340238416001a010c087000d006e103800680330804003401780b6001a00ac1f5000d003e01d8007801a001c0138013001e07dc01f82ed012e00840038013004e07dc1048081000a0bb4049809b004e004c04580490099003e00c8015002e0dfc053800f086a00840038013012e18b40f082ec801f0dfc00f802700260234058800f1ed6061401a923f0079005e0a68015004e008c00d84ff002e180c016810d004900b600c80070102052c00980b1012e058c861898e804b00148a3937f2049005e00f8017002a004c0138019004a00a404684a700fa114c035810d08f204cc3ee4029821a3a9a012c08d0052005c00384a7021a009403e8a2308a611e492c8308804b001c0468017094e180c0128a0308a605ac23c87d90fba1ec43c388470b2900968bf87e50611006e0118019004e004c002801b132e216c4ca401b8046007c0468013005200540138005004a01f403984ff04fe017c7ea81a70bf2006a012c08d000a180c0128fd500d900968bf85590fee1fe43bd88210b2a3cb40b5807a8047007c04680130052006400a8027002e129c002802315622a4c0388ab708a605ac8bf87f70ffe20043ef87b70f4e0cec9a5848e804702340448005004602e40988a2b0ab204344e2920b020a1df2011c08d00520434148808d002e14bc253810d0046257c03b8c9108a605ac23c87d90faa1f743d687df0f4e062c0059115091e103c06d851302520b4413c833e8043005427f801b803202ec2f4801302c6013c0ca867d0085006600f8089005a05340424015803e009c009808d000a01e400a8a831512092453e8603005215640b5862906fa20143e781990ff2208c8bf8f2d06fe045c4c64015802a007c0448013012a02c40608e650109005600f8079004e004c046852f002a00644fb89f513f627bc43a855902d618a48ce880b0f9e144c28685110f4e208c8ec8a650eaa095200cc01f0026023400c80210096006c0198025015a026200dc007029a02240138013010200140298155021e006a025c01f0032008402a8007009607c4050809d05d90156003808d0102052c0138013000a11348e480330131012e00c820d04d602f200cc04b0412080c0fb80910179005600f80270026023405580190412080c16d8015057231a40e289fa802b01e400980a90246005413f905c802b042c04689f713de05ac00a4019803e004c0468017004227dc4f7801902d63d82010c01f004201e40138013011a09fc7a781fd03e201540528f23076601840d08c648043009c009808d000a0ae463489fb1ec206841d880211e4502ae03c8027025e02a463489fb0c8244b2054c079004e004c054860318ca27dc3208f74815302340148fcf00f1025e0598b708123001c0408a87012e0bb2045d069203e048c857404da0e6409409190b88087001c04080c2802b41ac85881232041001e00f8017000e02ac00a800500863f6a00ac013011a005c00a8019811248fc4094015802e004c0038027001a00542a28433011a02249a08f69009a006409d8f611de6121c03e808b014e134c9cd82b8811701ec5018c9102ae2c1a026c0b100924e1a01fc04b000a0cf49bf804c800f022c00b804b000a0cf401f80070086009c026408b80a2022c9a68f788117012c00292b303f5) (q (ReplayFast.packedGroup 4 0x5400592a71a790056000801111060026086821109fe0022005c0bf01090026071800a800702fc00180790002004400b8013001e008c03180a703020acc690808500b1000e000801300d50006013800f0022005c05f800d00460054690800300022cac580810d014e048404289ae8003000c00b8023002a348400680bf004e0044000807900ee029c159808500ad0006000806e8007005c01180151a4202fc00780110006006405380088033000403c8137010a01bc4d14003800202fc00b8027001e004400f800300f201747c187830efa1c3c8c8863519ce23a2001c0150032006c013800f0b1e000c57d8d3d02ae27d2001c0190036008c013800f0022043400e800304fe34f44d44003803e005c690901b000624fc05b401d803e02fc00b80af1f050026086852b0cbe002200ac0110302006400d800d004e003c00a8c69160215640e58d3d13f5005603c8027001e007457d802d0a6d004600980150022009c006818115062a2400ec85b00724e7200ac01103020922008c0170022003c0068013003601448908015003a265c13f8ab6803b003c011801700a23dcc69080130022008400091bf22da214c08a87a7003a0cec0128370802b003c00a801700a2440400c90e702fe006c890825900463dcc6908013001a008411580d50e96) (ReplayFast.packedGroup 2 0x140138013001200040018011001e2bf4037800d0006000457e8c65002231bc0608ed9000e27da004c00f0022000c000800b12b60024593400b80220004053801509fe03740058029135500560538011002a3a0c6af4015802206840cc800300a2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34990 : (runProg 6 (evenMask 217) (s34990,get4 s34990 0) p34990).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z313 := (m.upC 6 0 [2, 38] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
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
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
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
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3943 := (m.poolC true [44] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3951 := (m.poolC true [49] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3959 := (m.poolC true [52] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4233 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4329 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4341 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4357 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4601 := (m.poolC true [42, 50] [2] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4673 := (m.poolC true [49, 50] [2] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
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
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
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
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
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
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h12 h28 h30 h31 h46 h63 h64 h75 h78 h80 h84 h93 h100 h102 h106 h116 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u76 := (R u12 Z546 12)
  have u14 := (R u78 Z652 78)
  have u20 := (R u84 Z970 84)
  have u38 := (R u102 Z1924 102)
  have u110 := (R u46 Z2348 46)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have good : Claims4 f s34990 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3783,(R Z7079 u80 80),(R u1 Z3 1)⟩,⟨(R u116 (R u84 Z1011 84) 116),Z5278,(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨(R (R u102 Z1972 102) u110 110),(R (R Z5665 u100 100) u106 106),(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,⟨Z2829,Z6408,Z2829,Z2829⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4230,(R Z7273 u75 75),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1198,(R Z5375 u106 106),Z1198,Z1198⟩,⟨Z2198,Z5793,Z2198,Z2198⟩,⟨(R u121 Z2964 121),Z6618,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4477 u100 100),(R Z7601 u31 31),(R u65 Z421 65)⟩,⟨Z1427,(R Z5470 u106 106),Z1427,Z1427⟩,⟨(R u62 (R u46 Z2360 46) 62),Z5984,(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨Z3323,(R Z6761 u75 75),Z3323,Z3323⟩⟩,⟨⟨(R u1 Z817 1),Z4722,Z7829,(R u1 Z817 1)⟩,⟨Z1715,(R Z5561 u93 93),Z1715,Z1715⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z6202 u75 75),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3566,Z6860,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3827,(R Z7130 u28 28),(R u65 Z23 65)⟩,⟨(R Z1070 u93 93),Z5296,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u71 Z2010 71),(R Z5683 u100 100),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2863,(R Z6456 u28 28),Z2863,Z2863⟩⟩,⟨⟨(R u102 (R u78 Z293 78) 102),Z4279,(R Z7419 u80 80),(R u102 (R u78 Z293 78) 102)⟩,⟨Z1223,Z5395,Z1223,Z1223⟩,⟨(R Z2239 u75 75),Z5818,(R Z2239 u75 75),(R Z2239 u75 75)⟩,⟨(R u121 Z3047 121),Z6672,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z519,(R Z4570 u106 106),(R Z7701 u31 31),Z519⟩,⟨(R u126 Z1544 126),Z5490,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2438,Z6016,Z2438,Z2438⟩,⟨Z3373,Z6795,Z3373,Z3373⟩⟩,⟨⟨Z882,(R Z5210 u100 100),Z882,Z882⟩,⟨Z1789,(R Z5582 u93 93),Z1789,Z1789⟩,⟨(R u116 Z2645 116),Z6252,(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3615,(R Z6891 u28 28),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3866,(R (R Z7195 u75 75) u80 80),(R u1 Z41 1)⟩,⟨Z1108,Z5323,Z1108,Z1108⟩,⟨Z2055,(R Z5705 u100 100),Z2055,Z2055⟩,⟨Z2908,Z6516,Z2908,Z2908⟩⟩,⟨⟨(R u71 Z328 71),Z4345,(R Z7462 u80 80),(R u71 Z328 71)⟩,⟨(R u121 Z1277 121),(R Z5418 u93 93),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2256,Z5840,Z2256,Z2256⟩,⟨(R u116 Z3117 116),Z6725,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R Z621 u14 14),Z4631,(R Z7741 u28 28),(R Z621 u14 14)⟩,⟨Z1633,(R Z5513 u93 93),Z1633,Z1633⟩,⟨Z2472,Z6072,Z2472,Z2472⟩,⟨Z3443,Z6818,Z3443,Z3443⟩⟩,⟨⟨(R u84 Z904 84),(R Z5230 u93 93),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1827,(R Z5613 u106 106),Z1827,Z1827⟩,⟨(R u116 (R u84 Z2710 84) 116),(R (R Z6310 u28 28) u80 80),(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩,⟨Z3665,(R Z6982 u28 28),Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z88,Z3955,(R Z7241 u75 75),Z88⟩,⟨(R u7 Z1148 7),Z5346,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2105,(R Z5771 u106 106),Z2105,Z2105⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6560 u28 28),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4410 u93 93),(R Z7513 u31 31),(R u7 Z344 7)⟩,⟨Z1361,Z5440,Z1361,Z1361⟩,⟨(R u46 Z2299 46),Z5866,(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),Z6744,(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨Z705,Z4683,(R Z7778 u31 31),Z705⟩,⟨(R u1 Z1668 1),(R (R Z5542 u93 93) u106 106),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u57 Z2518 57),Z6138,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3521,(R Z6841 u28 28),Z3521,Z3521⟩⟩,⟨⟨(R u84 Z948 84),(R Z5250 u100 100),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u102 Z1902 102),Z5633,(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨Z2770,Z6358,Z2770,Z2770⟩,⟨Z3719,(R Z7046 u75 75),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3789,Z7096,(R u1 Z10 1)⟩,⟨(R u116 (R u84 Z1015 84) 116),Z5282,(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨Z1977,(R (R Z5669 u100 100) u106 106),Z1977,Z1977⟩,⟨(R u63 Z2834 63),Z6418,(R u63 Z2834 63),(R u63 Z2834 63)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4238,(R Z7283 u75 75),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1206,(R Z5379 u106 106),Z1206,Z1206⟩,⟨Z2209,Z5798,Z2209,Z2209⟩,⟨Z3018,Z6630,Z3018,Z3018⟩⟩,⟨⟨(R Z436 u75 75),(R Z4486 u100 100),(R Z7633 u28 28),(R Z436 u75 75)⟩,⟨(R u84 Z1435 84),Z5476,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u63 Z2404 63),(R Z5992 u28 28),(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3327,(R Z6780 u80 80),Z3327,Z3327⟩⟩,⟨⟨(R u1 Z827 1),Z5195,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1732,(R Z5566 u93 93),Z1732,Z1732⟩,⟨(R u116 Z2598 116),(R Z6212 u75 75),(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3572,Z6866,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3832,Z7145,(R u65 Z28 65)⟩,⟨(R Z1075 u93 93),Z5303,(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R u71 Z2018 71),(R Z5689 u100 100),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2874,Z6476,Z2874,Z2874⟩⟩,⟨⟨(R u7 Z314 7),Z4297,(R Z7439 u80 80),(R u7 Z314 7)⟩,⟨Z1232,Z5400,Z1232,Z1232⟩,⟨Z2243,Z5823,Z2243,Z2243⟩,⟨(R u121 Z3060 121),Z6698,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u12 Z551 12),(R Z4578 u106 106),Z7713,(R u12 Z551 12)⟩,⟨Z1585,Z5495,Z1585,Z1585⟩,⟨(R Z2451 u127 127),Z6028,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3382,Z6801,Z3382,Z3382⟩⟩,⟨⟨(R Z886 u20 20),Z5216,(R Z886 u20 20),(R Z886 u20 20)⟩,⟨Z1805,(R Z5590 u100 100),Z1805,Z1805⟩,⟨Z2651,Z6268,Z2651,Z2651⟩,⟨Z3620,(R Z6909 u75 75),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3881,(R Z7207 u75 75),(R u1 Z45 1)⟩,⟨Z1123,(R (R Z5328 u93 93) u100 100),Z1123,Z1123⟩,⟨(R u102 Z2071 102),(R Z5757 u106 106),(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨Z2912,Z6532,Z2912,Z2912⟩⟩,⟨⟨(R u71 Z332 71),Z4363,(R Z7468 u80 80),(R u71 Z332 71)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5425 u93 93),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u12 Z2260 12),Z5845,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R u126 Z3195 126),Z6732,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u78 Z632 78),Z4643,(R Z7749 u28 28),(R u78 Z632 78)⟩,⟨Z1641,(R Z5517 u93 93),Z1641,Z1641⟩,⟨Z2488,Z6084,Z2488,Z2488⟩,⟨Z3472,Z6824,Z3472,Z3472⟩⟩,⟨⟨Z908,(R Z5235 u100 100),Z908,Z908⟩,⟨Z1836,Z5619,Z1836,Z1836⟩,⟨Z2735,(R Z6324 u80 80),Z2735,Z2735⟩,⟨Z3689,(R Z7003 u31 31),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4191,(R (R Z7249 u28 28) u75 75),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1165 71),Z5350,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2126 121),(R Z5776 u106 106),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2952 121),(R Z6574 u31 31),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4414 u93 93),Z7561,(R u71 Z366 71)⟩,⟨Z1368,(R Z5447 u100 100),Z1368,Z1368⟩,⟨Z2308,Z5958,Z2308,Z2308⟩,⟨(R u126 Z3302 126),(R (R Z6749 u75 75) u80 80),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u7 Z716 7),Z4694,(R Z7790 u31 31),(R u7 Z716 7)⟩,⟨(R u1 Z1677 1),(R (R Z5546 u93 93) u106 106),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u121 Z2541 121),(R (R Z6174 u75 75) u80 80),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3528,(R Z6845 u28 28),Z3528,Z3528⟩⟩,⟨⟨(R u84 Z998 84),(R Z5254 u100 100),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1914,Z5638,Z1914,Z1914⟩,⟨(R u126 (R u102 Z2806 102) 126),(R Z6368 u31 31),(R u126 (R u102 Z2806 102) 126),(R u126 (R u102 Z2806 102) 126)⟩,⟨Z3752,(R Z7050 u75 75),Z3752,Z3752⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3805,Z7102,(R u1 Z15 1)⟩,⟨Z1025,Z5287,Z1025,Z1025⟩,⟨(R u7 Z1987 7),(R Z5674 u100 100),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u63 Z2839 63),Z6432,(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨(R (R Z269 u14 14) u38 38),Z4248,(R Z7322 u28 28),(R (R Z269 u14 14) u38 38)⟩,⟨Z1210,Z5386,Z1210,Z1210⟩,⟨Z2216,Z5804,Z2216,Z2216⟩,⟨(R u57 Z3022 57),Z6638,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u78 Z483 78),(R Z4502 u100 100),(R Z7656 u31 31),(R u78 Z483 78)⟩,⟨(R (R (R Z1469 u30 30) u31 31) u61 61),Z5481,(R (R (R Z1469 u30 30) u31 31) u61 61),(R (R (R Z1469 u30 30) u31 31) u61 61)⟩,⟨(R u63 Z2418 63),Z6000,(R u63 Z2418 63),(R u63 Z2418 63)⟩,⟨Z3337,(R Z6786 u80 80),Z3337,Z3337⟩⟩,⟨⟨(R u65 Z849 65),Z5200,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u102 Z1757 102),(R Z5572 u93 93),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨Z2626,(R Z6220 u75 75),Z2626,Z2626⟩,⟨Z3579,Z6874,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3854,Z7158,(R u65 Z32 65)⟩,⟨Z1082,Z5308,Z1082,Z1082⟩,⟨(R u71 Z2023 71),(R Z5694 u100 100),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2878,(R Z6494 u28 28),Z2878,Z2878⟩⟩,⟨⟨(R u71 Z319 71),Z4304,(R (R Z7446 u28 28) u80 80),(R u71 Z319 71)⟩,⟨(R u57 Z1248 57),Z5405,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2248,Z5828,Z2248,Z2248⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z6716 u80 80),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u12 Z559 12),Z4594,Z7727,(R u12 Z559 12)⟩,⟨(R (R Z1603 u93 93) u127 127),Z5500,(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R u46 Z2456 46),Z6048,(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3388,Z6807,Z3388,Z3388⟩⟩,⟨⟨(R u84 Z892 84),Z5220,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R Z1815 u100 100),(R Z5594 u100 100),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u116 Z2694 116),Z6292,(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3642,(R Z6941 u80 80),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3885,(R (R Z7217 u28 28) u75 75),(R u65 Z65 65)⟩,⟨Z1127,(R Z5336 u93 93),Z1127,Z1127⟩,⟨Z2083,(R Z5762 u106 106),Z2083,Z2083⟩,⟨(R u116 Z2923 116),(R Z6542 u28 28),(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4374 u93 93) u100 100),(R Z7474 u80 80),(R u7 Z336 7)⟩,⟨Z1326,(R Z5431 u100 100),Z1326,Z1326⟩,⟨(R (R Z2289 u100 100) u106 106),Z5853,(R (R Z2289 u100 100) u106 106),(R (R Z2289 u100 100) u106 106)⟩,⟨(R u126 Z3201 126),Z6736,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u78 Z684 78),Z4655,(R Z7759 u28 28),(R u78 Z684 78)⟩,⟨Z1654,(R (R Z5523 u93 93) u100 100),Z1654,Z1654⟩,⟨(R (R Z2503 u80 80) u110 110),Z6100,(R (R Z2503 u80 80) u110 110),(R (R Z2503 u80 80) u110 110)⟩,⟨Z3498,(R Z6830 u31 31),Z3498,Z3498⟩⟩,⟨⟨Z917,Z5240,Z917,Z917⟩,⟨(R Z1844 u52 52),Z5623,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6334 u80 80),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3697,(R (R Z7038 u75 75) u80 80),Z3697,Z3697⟩⟩⟩,⟨⟨⟨Z141,(R Z4206 u100 100),(R (R Z7254 u28 28) u75 75),Z141⟩,⟨(R u71 Z1172 71),(R Z5356 u100 100),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u46 Z2143 46),(R Z5781 u106 106),(R u46 Z2143 46),(R u46 Z2143 46)⟩,⟨(R u121 Z2956 121),(R Z6586 u31 31),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z387,Z4434,(R (R Z7588 u28 28) u31 31),Z387⟩,⟨(R Z1390 u75 75),(R Z5451 u100 100),(R Z1390 u75 75),(R Z1390 u75 75)⟩,⟨Z2336,Z5968,Z2336,Z2336⟩,⟨(R u126 Z3306 126),(R Z6753 u75 75),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u71 Z746 71),Z4703,Z7799,(R u71 Z746 71)⟩,⟨(R u65 Z1695 65),(R Z5551 u93 93),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2548 121),(R Z6182 u75 75),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3545,(R Z6851 u31 31),Z3545,Z3545⟩⟩,⟨⟨(R u116 (R u84 Z1003 84) 116),(R Z5269 u106 106),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨(R u102 Z1954 102),Z5643,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u126 Z2813 126),Z6376,(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z3760,(R Z7070 u80 80),Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3823,Z7123,(R u65 Z19 65)⟩,⟨Z1046,Z5292,Z1046,Z1046⟩,⟨(R u7 Z1995 7),(R Z5678 u100 100),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2848,Z6446,Z2848,Z2848⟩⟩,⟨⟨(R u102 (R u78 Z288 78) 102),(R Z4266 u100 100),(R (R Z7413 u28 28) u80 80),(R u102 (R u78 Z288 78) 102)⟩,⟨(R u84 Z1219 84),Z5391,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2223,Z5809,Z2223,Z2223⟩,⟨(R u57 Z3032 57),Z6658,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u12 Z499 12),(R Z4554 u106 106),(R Z7690 u28 28),(R u12 Z499 12)⟩,⟨(R (R Z1473 u31 31) u61 61),Z5485,(R (R Z1473 u31 31) u61 61),(R (R Z1473 u31 31) u61 61)⟩,⟨Z2429,Z6008,Z2429,Z2429⟩,⟨Z3352,(R Z6790 u80 80),Z3352,Z3352⟩⟩,⟨⟨Z864,Z5204,Z864,Z864⟩,⟨Z1773,(R Z5577 u93 93),Z1773,Z1773⟩,⟨(R Z2637 u52 52),(R Z6236 u80 80),(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3594,Z6880,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3861,(R (R Z7189 u75 75) u80 80),(R u1 Z37 1)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5317 u106 106),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2049,(R Z5699 u100 100),Z2049,Z2049⟩,⟨(R (R Z2902 u54 54) u64 64),Z6506,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4329 u106 106),(R (R Z7452 u28 28) u80 80),(R u71 Z324 71)⟩,⟨(R u121 Z1265 121),Z5410,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u12 Z2252 12),Z5833,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨(R u116 Z3106 116),Z6720,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R (R u12 Z570 12) u28 28),Z4610,(R (R Z7735 u28 28) u31 31),(R (R u12 Z570 12) u28 28)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),Z5506,(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64)⟩,⟨Z2463,Z6058,Z2463,Z2463⟩,⟨Z3428,Z6811,Z3428,Z3428⟩⟩,⟨⟨Z899,(R Z5226 u93 93),Z899,Z899⟩,⟨Z1820,(R Z5609 u106 106),Z1820,Z1820⟩,⟨(R u116 (R u84 Z2701 84) 116),(R Z6300 u80 80),(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩,⟨Z3654,Z6959,Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3939,(R Z7223 u75 75),(R u65 Z69 65)⟩,⟨(R u7 Z1135 7),(R Z5342 u106 106),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 Z2093 57),(R Z5766 u106 106),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z2941 57),(R Z6550 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4402 u93 93),(R Z7491 u28 28),(R u7 Z340 7)⟩,⟨Z1339,Z5436,Z1339,Z1339⟩,⟨(R (R Z2293 u76 76) u100 100),Z5858,(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,⟨(R u126 Z3208 126),Z6740,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R (R (R u78 Z701 78) u80 80) u110 110),Z4667,(R Z7771 u31 31),(R (R (R u78 Z701 78) u80 80) u110 110)⟩,⟨(R Z1658 u80 80),(R (R Z5527 u93 93) u100 100),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u57 Z2509 57),Z6118,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3505,Z6835,Z3505,Z3505⟩⟩,⟨⟨(R Z940 u20 20),Z5244,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z1895 u38 38),Z5628,(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨Z2764,(R Z6348 u80 80),Z2764,Z2764⟩,⟨Z3712,(R Z7042 u75 75),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R Z4215 u106 106),(R Z7265 u75 75),(R (R Z189 u76 76) u100 100)⟩,⟨Z1184,(R Z5360 u100 100),Z1184,Z1184⟩,⟨(R Z2160 u58 58),Z5789,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u121 Z2960 121),Z6602,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u1 Z396 1),Z4457,(R Z7592 u28 28),(R u1 Z396 1)⟩,⟨Z1421,(R Z5466 u106 106),Z1421,Z1421⟩,⟨(R Z2345 u110 110),Z5976,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3319,(R Z6757 u75 75),Z3319,Z3319⟩⟩,⟨⟨(R u12 Z777 12),Z4714,Z7814,(R u12 Z777 12)⟩,⟨(R u65 Z1703 65),(R Z5555 u93 93),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2560,(R Z6192 u75 75),Z2560,Z2560⟩,⟨Z3550,Z6856,Z3550,Z3550⟩⟩,⟨⟨(R u84 Z1007 84),(R Z5273 u106 106),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u102 Z1963 102),Z5648,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨Z2825,Z6386,Z2825,Z2825⟩,⟨Z3776,(R Z7075 u80 80),Z3776,Z3776⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3784,(R Z7081 u80 80),(R u1 Z4 1)⟩,⟨(R u116 (R u84 Z1012 84) 116),Z5279,(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨(R (R u102 Z1974 102) u110 110),(R (R Z5666 u100 100) u106 106),(R (R u102 Z1974 102) u110 110),(R (R u102 Z1974 102) u110 110)⟩,⟨(R u63 Z2830 63),(R Z6410 u28 28),(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4233,(R Z7274 u75 75),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1202,(R Z5376 u106 106),Z1202,Z1202⟩,⟨Z2202,Z5794,Z2202,Z2202⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6620,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4478 u100 100),Z7608,(R u65 Z422 65)⟩,⟨(R u84 Z1429 84),(R Z5471 u106 106),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u46 (R (R Z2370 u14 14) u38 38) 46),Z5986,(R u46 (R (R Z2370 u14 14) u38 38) 46),(R u46 (R (R Z2370 u14 14) u38 38) 46)⟩,⟨Z3324,(R Z6763 u75 75),Z3324,Z3324⟩⟩,⟨⟨(R u1 Z819 1),Z4723,Z7843,(R u1 Z819 1)⟩,⟨Z1720,(R Z5562 u93 93),Z1720,Z1720⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z6204 u75 75),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3568,Z6863,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3828,(R Z7132 u28 28),(R u65 Z25 65)⟩,⟨Z1072,Z5298,Z1072,Z1072⟩,⟨(R u71 Z2012 71),(R Z5684 u100 100),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2864,(R Z6460 u31 31),Z2864,Z2864⟩⟩,⟨⟨(R u7 Z303 7),Z4283,(R Z7430 u80 80),(R u7 Z303 7)⟩,⟨(R u84 Z1225 84),Z5397,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R Z2240 u75 75),Z5819,(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨(R u121 Z3048 121),Z6674,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u12 Z547 12),(R Z4571 u106 106),Z7705,(R u12 Z547 12)⟩,⟨(R u126 (R u78 Z1545 78) 126),Z5491,(R u126 (R u78 Z1545 78) 126),(R u126 (R u78 Z1545 78) 126)⟩,⟨Z2440,Z6018,Z2440,Z2440⟩,⟨Z3375,(R Z6796 u28 28),Z3375,Z3375⟩⟩,⟨⟨Z883,(R Z5212 u106 106),Z883,Z883⟩,⟨Z1790,(R Z5584 u93 93),Z1790,Z1790⟩,⟨(R u116 Z2646 116),(R Z6256 u28 28),(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3616,Z6893,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3868,(R (R Z7197 u75 75) u80 80),(R u1 Z42 1)⟩,⟨Z1110,Z5324,Z1110,Z1110⟩,⟨(R u102 Z2058 102),(R Z5754 u106 106),(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R u116 Z2909 116),Z6518,(R u116 Z2909 116),(R u116 Z2909 116)⟩⟩,⟨⟨(R u71 Z329 71),Z4347,(R Z7463 u80 80),(R u71 Z329 71)⟩,⟨(R Z1282 u93 93),(R (R Z5419 u93 93) u100 100),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R u12 Z2257 12),Z5841,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3120,Z6727,Z3120,Z3120⟩⟩,⟨⟨(R Z623 u14 14),Z4634,(R Z7743 u28 28),(R Z623 u14 14)⟩,⟨Z1634,(R Z5514 u93 93),Z1634,Z1634⟩,⟨(R Z2479 u64 64),Z6074,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3445,(R Z6820 u31 31),Z3445,Z3445⟩⟩,⟨⟨(R u84 Z905 84),(R Z5231 u93 93),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1829,(R Z5614 u106 106),Z1829,Z1829⟩,⟨(R u116 (R Z2713 u100 100) 116),(R (R Z6312 u28 28) u80 80),(R u116 (R Z2713 u100 100) 116),(R u116 (R Z2713 u100 100) 116)⟩,⟨Z3666,(R Z6983 u31 31),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3959,(R Z7243 u75 75),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u71 Z1158 71),Z5347,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2121 121),(R Z5772 u106 106),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2949 121),(R Z6566 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4411 u93 93),(R Z7524 u28 28),(R u71 Z361 71)⟩,⟨(R (R Z1363 u28 28) u31 31),Z5441,(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨(R u46 Z2300 46),Z5869,(R u46 Z2300 46),(R u46 Z2300 46)⟩,⟨(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),Z6745,(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z707 7),Z4685,(R Z7781 u31 31),(R u7 Z707 7)⟩,⟨(R u1 Z1672 1),(R (R Z5543 u93 93) u106 106),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2524 57),Z6142,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3522,(R Z6842 u28 28),Z3522,Z3522⟩⟩,⟨⟨(R u84 Z952 84),(R Z5251 u100 100),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u102 Z1903 102),Z5634,(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨Z2771,Z6360,Z2771,Z2771⟩,⟨Z3722,(R Z7047 u75 75),Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3792,(R Z7097 u28 28),(R u1 Z11 1)⟩,⟨(R u116 (R u84 Z1016 84) 116),Z5283,(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨(R u7 Z1981 7),(R (R Z5670 u100 100) u106 106),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u63 Z2836 63),Z6422,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4242,(R Z7284 u75 75),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1207 u20 20),(R Z5380 u106 106),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2210,Z5800,Z2210,Z2210⟩,⟨(R u63 (R u57 Z3019 57) 63),Z6632,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨Z440,(R Z4490 u100 100),Z7636,Z440⟩,⟨(R u84 Z1438 84),Z5477,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u63 Z2407 63),(R Z5994 u31 31),(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3328,(R Z6782 u80 80),Z3328,Z3328⟩⟩,⟨⟨(R u65 Z843 65),(R Z5196 u100 100),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1734 u38 38),(R Z5568 u93 93),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u116 Z2602 116),(R Z6214 u75 75),(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3574,Z6869,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3833,Z7146,(R u65 Z29 65)⟩,⟨Z1076,Z5304,Z1076,Z1076⟩,⟨(R u71 Z2019 71),(R Z5690 u100 100),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R Z2875 u127 127),Z6478,(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨(R u7 Z316 7),Z4299,(R Z7440 u80 80),(R u7 Z316 7)⟩,⟨(R u57 Z1239 57),Z5401,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2244,Z5824,Z2244,Z2244⟩,⟨(R Z3069 u127 127),Z6708,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u12 Z553 12),(R Z4582 u106 106),Z7714,(R u12 Z553 12)⟩,⟨(R Z1600 u93 93),Z5496,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R Z2452 u127 127),(R Z6034 u75 75),(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3384,Z6802,Z3384,Z3384⟩⟩,⟨⟨(R Z887 u20 20),Z5217,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1808,(R Z5591 u100 100),Z1808,Z1808⟩,⟨Z2658,Z6272,Z2658,Z2658⟩,⟨Z3632,(R Z6910 u75 75),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3882,(R Z7208 u75 75),(R u65 Z62 65)⟩,⟨Z1124,(R (R Z5330 u93 93) u106 106),Z1124,Z1124⟩,⟨(R u102 Z2072 102),(R Z5758 u106 106),(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨Z2914,(R (R Z6534 u28 28) u31 31),Z2914,Z2914⟩⟩,⟨⟨(R u71 Z333 71),Z4364,(R Z7469 u80 80),(R u71 Z333 71)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5427 u93 93),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u12 Z2261 12),Z5847,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨(R u126 Z3197 126),(R Z6733 u80 80),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z638,Z4644,(R Z7750 u28 28),Z638⟩,⟨Z1643,(R Z5518 u93 93),Z1643,Z1643⟩,⟨Z2497,Z6086,Z2497,Z2497⟩,⟨Z3488,Z6826,Z3488,Z3488⟩⟩,⟨⟨Z909,(R Z5237 u106 106),Z909,Z909⟩,⟨(R Z1839 u52 52),Z5620,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6328 u80 80),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3690,(R Z7005 u31 31),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4197 u93 93),(R (R Z7250 u28 28) u75 75),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u71 Z1167 71),(R (R Z5353 u100 100) u106 106),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2128 121),(R Z5777 u106 106),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2953 121),(R Z6576 u31 31),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4415 u93 93),(R Z7568 u28 28),(R u71 Z367 71)⟩,⟨Z1372,(R Z5448 u100 100),Z1372,Z1372⟩,⟨Z2310,Z5960,Z2310,Z2310⟩,⟨(R u126 Z3303 126),(R Z6750 u75 75),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u7 Z720 7),Z4695,(R Z7791 u31 31),(R u7 Z720 7)⟩,⟨(R u65 Z1689 65),(R (R Z5547 u93 93) u106 106),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2542 121),(R (R Z6176 u75 75) u80 80),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3530,(R Z6847 u28 28),Z3530,Z3530⟩⟩,⟨⟨(R u116 (R u84 Z1000 84) 116),(R Z5255 u100 100),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z1923,Z5639,Z1923,Z1923⟩,⟨(R u126 Z2807 126),Z6370,(R u126 Z2807 126),(R u126 Z2807 126)⟩,⟨Z3753,(R Z7052 u75 75),Z3753,Z3753⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3806,Z7106,(R u1 Z16 1)⟩,⟨Z1032,Z5288,Z1032,Z1032⟩,⟨(R u7 Z1990 7),(R Z5675 u100 100),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u63 Z2840 63),Z6434,(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨(R Z270 u38 38),(R Z4259 u93 93),(R Z7333 u28 28),(R Z270 u38 38)⟩,⟨(R u84 Z1213 84),Z5387,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2217,Z5805,Z2217,Z2217⟩,⟨(R u63 (R u57 Z3029 57) 63),Z6644,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R (R Z490 u76 76) u106 106),(R Z4505 u100 100),(R Z7659 u31 31),(R (R Z490 u76 76) u106 106)⟩,⟨(R (R (R Z1470 u30 30) u31 31) u61 61),Z5482,(R (R (R Z1470 u30 30) u31 31) u61 61),(R (R (R Z1470 u30 30) u31 31) u61 61)⟩,⟨(R u63 Z2420 63),Z6002,(R u63 Z2420 63),(R u63 Z2420 63)⟩,⟨Z3339,(R Z6787 u80 80),Z3339,Z3339⟩⟩,⟨⟨(R u65 Z854 65),Z5201,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1762 u100 100) u106 106),(R Z5573 u93 93),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨Z2632,(R Z6222 u75 75),Z2632,Z2632⟩,⟨Z3589,Z6875,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3858,Z7163,(R u65 Z33 65)⟩,⟨Z1088,Z5310,Z1088,Z1088⟩,⟨Z2030,(R Z5695 u100 100),Z2030,Z2030⟩,⟨Z2888,(R Z6496 u28 28),Z2888,Z2888⟩⟩,⟨⟨(R u71 Z320 71),Z4307,(R (R Z7448 u28 28) u80 80),(R u71 Z320 71)⟩,⟨(R u57 Z1250 57),Z5406,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u12 Z2249 12),Z5829,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6717,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u12 Z561 12),Z4599,Z7729,(R u12 Z561 12)⟩,⟨(R Z1604 u127 127),Z5501,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u46 Z2458 46),Z6050,(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3390,(R Z6808 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R u84 Z894 84),(R Z5222 u93 93),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R Z1816 u100 100),(R Z5595 u100 100),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R u116 (R u84 Z2696 84) 116),(R Z6294 u80 80),(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩,⟨Z3645,(R Z6942 u80 80),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3886,(R Z7219 u75 75),(R u65 Z66 65)⟩,⟨Z1128,(R Z5337 u93 93),Z1128,Z1128⟩,⟨(R u57 Z2086 57),(R Z5763 u106 106),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2928,(R Z6544 u28 28),Z2928,Z2928⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4383 u93 93) u106 106),(R Z7479 u80 80),(R u7 Z337 7)⟩,⟨Z1328,(R Z5433 u106 106),Z1328,Z1328⟩,⟨(R (R (R Z2290 u76 76) u100 100) u106 106),Z5854,(R (R (R Z2290 u76 76) u100 100) u106 106),(R (R (R Z2290 u76 76) u100 100) u106 106)⟩,⟨(R u126 Z3203 126),Z6737,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u78 Z686 78),Z4662,(R Z7763 u28 28),(R u78 Z686 78)⟩,⟨(R Z1655 u80 80),(R (R Z5524 u93 93) u100 100),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R (R Z2504 u80 80) u110 110),(R Z6104 u75 75),(R (R Z2504 u80 80) u110 110),(R (R Z2504 u80 80) u110 110)⟩,⟨Z3500,Z6831,Z3500,Z3500⟩⟩,⟨⟨Z932,Z5241,Z932,Z932⟩,⟨Z1871,Z5625,Z1871,Z1871⟩,⟨Z2755,(R Z6336 u80 80),Z2755,Z2755⟩,⟨Z3703,(R Z7039 u75 75),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u12 Z156 12),(R Z4208 u100 100),(R (R Z7256 u28 28) u75 75),(R u12 Z156 12)⟩,⟨(R u71 Z1174 71),(R Z5357 u100 100),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u46 Z2147 46),(R Z5783 u106 106),(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨(R u121 Z2957 121),(R Z6588 u31 31),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4442,(R Z7589 u28 28),(R u1 Z389 1)⟩,⟨(R Z1391 u75 75),(R Z5452 u100 100),(R Z1391 u75 75),(R Z1391 u75 75)⟩,⟨Z2339,(R Z5970 u80 80),Z2339,Z2339⟩,⟨(R Z3315 u127 127),(R (R Z6754 u28 28) u75 75),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨(R u71 Z751 71),Z4704,Z7804,(R u71 Z751 71)⟩,⟨(R u65 Z1698 65),(R Z5552 u93 93),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2550 121),(R Z6184 u75 75),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3546,(R Z6852 u31 31),Z3546,Z3546⟩⟩,⟨⟨(R u84 Z1004 84),(R Z5270 u106 106),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u102 Z1957 102),Z5644,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u126 (R u102 Z2815 102) 126),Z6380,(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩,⟨Z3762,(R Z7071 u80 80),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3824,Z7124,(R u65 Z20 65)⟩,⟨Z1053,Z5293,Z1053,Z1053⟩,⟨(R u7 Z1996 7),(R Z5680 u100 100),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2852,Z6448,Z2852,Z2852⟩⟩,⟨⟨(R u102 Z289 102),(R Z4267 u100 100),(R Z7415 u80 80),(R u102 Z289 102)⟩,⟨(R u84 Z1220 84),Z5392,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2226,Z5811,Z2226,Z2226⟩,⟨(R u57 Z3033 57),Z6660,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u12 Z503 12),(R Z4558 u106 106),(R Z7693 u28 28),(R u12 Z503 12)⟩,⟨(R u126 Z1539 126),Z5486,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2431,Z6010,Z2431,Z2431⟩,⟨Z3353,(R Z6792 u80 80),Z3353,Z3353⟩⟩,⟨⟨Z869,Z5205,Z869,Z869⟩,⟨Z1782,(R Z5578 u93 93),Z1782,Z1782⟩,⟨(R u116 Z2640 116),Z6240,(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3596,(R Z6884 u75 75),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3862,(R (R Z7191 u75 75) u80 80),(R u1 Z38 1)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5319,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R Z2052 u38 38),(R Z5700 u100 100),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z6508,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4331 u106 106),(R (R Z7456 u31 31) u80 80),(R u71 Z325 71)⟩,⟨(R u121 Z1270 121),Z5412,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2253,Z5835,Z2253,Z2253⟩,⟨(R u116 Z3114 116),(R Z6721 u28 28),(R u116 Z3114 116),(R u116 Z3114 116)⟩⟩,⟨⟨(R (R u12 Z571 12) u28 28),Z4614,(R (R Z7736 u28 28) u31 31),(R (R u12 Z571 12) u28 28)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),(R (R Z5509 u93 93) u100 100),(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64)⟩,⟨(R u46 Z2465 46),(R Z6062 u28 28),(R u46 Z2465 46),(R u46 Z2465 46)⟩,⟨Z3430,Z6813,Z3430,Z3430⟩⟩,⟨⟨(R u84 Z901 84),(R Z5227 u93 93),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1822,(R Z5610 u106 106),Z1822,Z1822⟩,⟨(R u116 Z2703 116),(R Z6304 u80 80),(R u116 Z2703 116),(R u116 Z2703 116)⟩,⟨Z3656,(R Z6961 u28 28),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3943,(R Z7234 u75 75),(R u65 Z70 65)⟩,⟨(R u7 Z1139 7),Z5343,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u57 Z2095 57),(R Z5768 u106 106),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2945 57),(R Z6552 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4403 u93 93),(R Z7502 u28 28),(R u7 Z341 7)⟩,⟨Z1340,Z5437,Z1340,Z1340⟩,⟨(R (R (R Z2294 u76 76) u100 100) u106 106),Z5860,(R (R (R Z2294 u76 76) u100 100) u106 106),(R (R (R Z2294 u76 76) u100 100) u106 106)⟩,⟨(R u126 (R Z3210 u110 110) 126),Z6741,(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩⟩,⟨⟨(R (R (R u78 Z702 78) u80 80) u110 110),Z4673,(R Z7772 u31 31),(R (R (R u78 Z702 78) u80 80) u110 110)⟩,⟨Z1659,(R (R Z5528 u93 93) u100 100),Z1659,Z1659⟩,⟨(R u57 Z2512 57),Z6120,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3506,Z6836,Z3506,Z3506⟩⟩,⟨⟨(R Z942 u20 20),Z5245,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1897,Z5629,Z1897,Z1897⟩,⟨Z2766,Z6350,Z2766,Z2766⟩,⟨Z3713,(R (R Z7043 u28 28) u75 75),Z3713,Z3713⟩⟩⟩,⟨⟨⟨Z194,Z4218,(R Z7267 u75 75),Z194⟩,⟨Z1191,(R Z5361 u100 100),Z1191,Z1191⟩,⟨Z2189,Z5790,Z2189,Z2189⟩,⟨(R u121 Z2961 121),Z6610,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4459,(R Z7593 u28 28),(R u1 Z398 1)⟩,⟨(R u84 Z1422 84),(R Z5467 u106 106),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R Z2346 u110 110),Z5978,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3320,(R Z6758 u75 75),Z3320,Z3320⟩⟩,⟨⟨(R Z782 u14 14),Z4715,Z7822,(R Z782 u14 14)⟩,⟨(R u65 Z1704 65),(R Z5556 u93 93),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R Z6194 u28 28) u75 75),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3551,Z6857,Z3551,Z3551⟩⟩,⟨⟨(R u84 Z1008 84),(R Z5274 u106 106),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u102 Z1966 102),Z5650,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨Z2826,Z6400,Z2826,Z2826⟩,⟨Z3778,(R Z7076 u80 80),Z3778,Z3778⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3786,Z7090,(R u1 Z6 1)⟩,⟨(R u84 Z1013 84),Z5280,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R (R u102 Z1975 102) u110 110),(R (R Z5667 u100 100) u106 106),(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨Z2832,(R Z6412 u28 28),Z2832,Z2832⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4234,(R Z7275 u75 75),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1203 u20 20),(R Z5377 u106 106),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2204,Z5796,Z2204,Z2204⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6626,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4479 u100 100),Z7623,(R u65 Z430 65)⟩,⟨(R u84 Z1431 84),Z5474,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2401,Z5988,Z2401,Z2401⟩,⟨Z3325,Z6773,Z3325,Z3325⟩⟩,⟨⟨(R u1 Z823 1),Z4724,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1726,(R Z5563 u93 93),Z1726,Z1726⟩,⟨(R u116 Z2587 116),(R Z6206 u75 75),(R u116 Z2587 116),(R u116 Z2587 116)⟩,⟨Z3569,Z6864,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3829,(R Z7136 u28 28),(R u65 Z26 65)⟩,⟨(R Z1073 u93 93),Z5300,(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨(R u71 Z2013 71),(R Z5685 u100 100),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R Z2872 u127 127),Z6468,(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨(R u7 Z304 7),Z4291,(R Z7436 u80 80),(R u7 Z304 7)⟩,⟨(R u84 Z1226 84),Z5398,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R Z2241 u75 75),Z5820,(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨(R u121 Z3058 121),Z6680,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u12 Z548 12),(R Z4574 u106 106),Z7708,(R u12 Z548 12)⟩,⟨(R u126 (R u78 Z1546 78) 126),Z5492,(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨(R Z2448 u127 127),Z6020,(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3378,Z6798,Z3378,Z3378⟩⟩,⟨⟨Z884,Z5213,Z884,Z884⟩,⟨Z1791,(R (R Z5588 u100 100) u106 106),Z1791,Z1791⟩,⟨(R u116 Z2647 116),(R Z6260 u31 31),(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3617,Z6896,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3875,(R (R Z7198 u75 75) u80 80),(R u1 Z43 1)⟩,⟨Z1112,Z5325,Z1112,Z1112⟩,⟨(R u102 Z2059 102),(R Z5755 u106 106),(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R u116 Z2910 116),Z6524,(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨(R u71 Z330 71),Z4350,(R Z7464 u80 80),(R u71 Z330 71)⟩,⟨Z1288,(R (R Z5421 u93 93) u106 106),Z1288,Z1288⟩,⟨(R u12 Z2258 12),Z5843,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6728,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u78 Z626 78),Z4638,(R Z7744 u28 28),(R u78 Z626 78)⟩,⟨Z1637,(R Z5515 u93 93),Z1637,Z1637⟩,⟨Z2485,Z6076,Z2485,Z2485⟩,⟨Z3446,Z6821,Z3446,Z3446⟩⟩,⟨⟨(R u84 Z906 84),(R Z5232 u93 93),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1831,(R Z5615 u106 106),Z1831,Z1831⟩,⟨Z2719,(R (R Z6316 u31 31) u80 80),Z2719,Z2719⟩,⟨Z3668,(R Z6995 u28 28),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3963,(R Z7244 u75 75),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z1161 71),Z5348,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2123 121),(R Z5774 u106 106),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2950 121),(R Z6568 u28 28),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4412 u93 93),(R Z7527 u28 28),(R u71 Z363 71)⟩,⟨(R (R Z1364 u28 28) u31 31),(R (R Z5444 u100 100) u106 106),(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨(R u46 Z2302 46),Z5954,(R u46 Z2302 46),(R u46 Z2302 46)⟩,⟨(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),Z6747,(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z710 7),Z4686,(R Z7783 u31 31),(R u7 Z710 7)⟩,⟨(R u1 Z1674 1),(R (R Z5544 u93 93) u106 106),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u121 Z2535 121),Z6154,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3524,(R Z6843 u28 28),Z3524,Z3524⟩⟩,⟨⟨Z969,(R Z5252 u100 100),Z969,Z969⟩,⟨(R u102 Z1905 102),Z5635,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u126 Z2800 126),(R Z6362 u28 28),(R u126 Z2800 126),(R u126 Z2800 126)⟩,⟨Z3742,(R Z7048 u75 75),Z3742,Z3742⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3801,Z7099,(R u1 Z12 1)⟩,⟨(R u84 Z1017 84),Z5285,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u7 Z1984 7),(R Z5672 u100 100),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2837,Z6424,Z2837,Z2837⟩⟩,⟨⟨Z247,Z4246,(R Z7287 u75 75),Z247⟩,⟨(R Z1208 u20 20),Z5383,(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨Z2212,Z5802,Z2212,Z2212⟩,⟨(R u57 Z3020 57),Z6634,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u12 Z456 12),(R Z4494 u100 100),(R Z7648 u28 28),(R u12 Z456 12)⟩,⟨(R Z1443 u76 76),Z5478,(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨(R u63 Z2413 63),(R Z5996 u31 31),(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3333,(R (R Z6783 u28 28) u80 80),Z3333,Z3333⟩⟩,⟨⟨(R u65 Z845 65),(R Z5198 u106 106),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1735 u38 38),(R Z5569 u93 93),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2611,(R Z6216 u75 75),Z2611,Z2611⟩,⟨Z3575,Z6870,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3835,Z7151,(R u65 Z30 65)⟩,⟨Z1077,Z5305,Z1077,Z1077⟩,⟨(R u71 Z2021 71),(R Z5691 u100 100),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R Z2876 u127 127),Z6484,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u7 Z317 7),Z4301,(R (R (R Z7444 u28 28) u31 31) u80 80),(R u7 Z317 7)⟩,⟨(R u57 Z1242 57),Z5403,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2245,Z5825,Z2245,Z2245⟩,⟨Z3071,Z6713,Z3071,Z3071⟩⟩,⟨⟨(R u12 Z555 12),(R Z4583 u106 106),Z7715,(R u12 Z555 12)⟩,⟨(R (R Z1601 u93 93) u127 127),Z5497,(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R Z2453 u127 127),(R Z6036 u75 75),(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3385,Z6803,Z3385,Z3385⟩⟩,⟨⟨(R Z888 u20 20),Z5218,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R Z1813 u100 100),(R Z5592 u100 100),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2665,Z6276,Z2665,Z2665⟩,⟨Z3633,(R Z6913 u75 75),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3883,(R Z7210 u75 75),(R u65 Z63 65)⟩,⟨Z1125,(R Z5332 u93 93),Z1125,Z1125⟩,⟨Z2076,(R Z5759 u106 106),Z2076,Z2076⟩,⟨(R u116 Z2916 116),(R (R Z6536 u28 28) u31 31),(R u116 Z2916 116),(R u116 Z2916 116)⟩⟩,⟨⟨Z334,(R Z4370 u93 93),(R Z7470 u80 80),Z334⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5428 u93 93),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u12 Z2262 12),Z5848,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨(R u126 Z3199 126),Z6734,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R Z651 u93 93),Z4650,(R Z7751 u28 28),(R Z651 u93 93)⟩,⟨Z1650,(R Z5519 u93 93),Z1650,Z1650⟩,⟨(R Z2501 u110 110),Z6092,(R Z2501 u110 110),(R Z2501 u110 110)⟩,⟨Z3489,Z6828,Z3489,Z3489⟩⟩,⟨⟨Z910,Z5238,Z910,Z910⟩,⟨(R Z1842 u52 52),Z5621,(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6330 u80 80),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3691,Z7012,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4199 u93 93),(R (R Z7252 u28 28) u75 75),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1169 71),(R Z5354 u100 100),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u46 Z2137 46),(R Z5779 u106 106),(R u46 Z2137 46),(R u46 Z2137 46)⟩,⟨(R u121 Z2954 121),(R Z6580 u31 31),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4416 u93 93),(R Z7578 u28 28),(R u71 Z370 71)⟩,⟨(R Z1388 u75 75),(R Z5449 u100 100),(R Z1388 u75 75),(R Z1388 u75 75)⟩,⟨Z2332,(R Z5962 u75 75),Z2332,Z2332⟩,⟨(R u126 Z3304 126),(R Z6751 u75 75),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R u7 Z723 7),Z4699,(R Z7793 u31 31),(R u7 Z723 7)⟩,⟨(R u65 Z1692 65),(R (R Z5548 u93 93) u106 106),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2544 121),(R Z6178 u75 75),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3531,(R Z6848 u31 31),Z3531,Z3531⟩⟩,⟨⟨(R u84 Z1001 84),(R Z5256 u100 100),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u102 Z1951 102),Z5640,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u126 Z2809 126),Z6372,(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z3754,(R Z7068 u80 80),Z3754,Z3754⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3809,Z7110,(R u1 Z17 1)⟩,⟨Z1038,Z5289,Z1038,Z1038⟩,⟨(R u7 Z1992 7),(R Z5676 u100 100),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u63 Z2842 63),Z6436,(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨(R (R Z271 u14 14) u38 38),Z4263,(R Z7356 u28 28),(R (R Z271 u14 14) u38 38)⟩,⟨(R u84 Z1215 84),Z5388,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2220,Z5807,Z2220,Z2220⟩,⟨(R u63 (R u57 Z3030 57) 63),Z6652,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u12 Z496 12),(R Z4506 u100 100),Z7663,(R u12 Z496 12)⟩,⟨(R (R (R Z1471 u30 30) u31 31) u61 61),Z5483,(R (R (R Z1471 u30 30) u31 31) u61 61),(R (R (R Z1471 u30 30) u31 31) u61 61)⟩,⟨Z2423,Z6004,Z2423,Z2423⟩,⟨Z3341,(R Z6788 u80 80),Z3341,Z3341⟩⟩,⟨⟨(R u65 Z856 65),Z5202,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1765,(R Z5574 u93 93),Z1765,Z1765⟩,⟨(R Z2634 u52 52),(R Z6224 u75 75),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3591,Z6877,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3859,(R Z7180 u75 75),(R u65 Z34 65)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5314,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2036,(R Z5696 u100 100),Z2036,Z2036⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z6500 u31 31),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z321 71),Z4308,(R (R Z7449 u28 28) u80 80),(R u71 Z321 71)⟩,⟨(R u57 Z1251 57),Z5408,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2250,Z5830,Z2250,Z2250⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z6718,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u12 Z564 12),Z4601,(R (R Z7733 u28 28) u31 31),(R u12 Z564 12)⟩,⟨(R (R Z1605 u93 93) u127 127),Z5503,(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨Z2459,Z6052,Z2459,Z2459⟩,⟨Z3425,(R Z6809 u31 31),Z3425,Z3425⟩⟩,⟨⟨Z895,(R (R Z5223 u93 93) u100 100),Z895,Z895⟩,⟨Z1817,(R Z5596 u100 100),Z1817,Z1817⟩,⟨(R u116 Z2697 116),(R Z6296 u80 80),(R u116 Z2697 116),(R u116 Z2697 116)⟩,⟨Z3649,(R Z6949 u28 28),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3907,(R Z7220 u75 75),(R u65 Z67 65)⟩,⟨Z1129,(R Z5338 u93 93),Z1129,Z1129⟩,⟨(R u57 Z2089 57),(R Z5764 u106 106),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2939 57),(R Z6546 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4391 u93 93),(R Z7480 u80 80),(R u7 Z338 7)⟩,⟨Z1336,Z5434,Z1336,Z1336⟩,⟨(R (R Z2291 u76 76) u106 106),Z5855,(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,⟨(R u126 Z3204 126),(R Z6738 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u78 Z695 78),Z4665,(R Z7765 u28 28),(R u78 Z695 78)⟩,⟨(R Z1656 u80 80),(R (R Z5525 u93 93) u100 100),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R (R Z2506 u80 80) u110 110),(R Z6112 u80 80),(R (R Z2506 u80 80) u110 110),(R (R Z2506 u80 80) u110 110)⟩,⟨Z3501,Z6832,Z3501,Z3501⟩⟩,⟨⟨Z935,Z5242,Z935,Z935⟩,⟨(R Z1893 u38 38),Z5626,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2758,(R Z6338 u80 80),Z2758,Z2758⟩,⟨Z3707,(R Z7040 u75 75),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),(R Z4213 u106 106),(R (R Z7260 u31 31) u75 75),(R u12 Z159 12)⟩,⟨(R u71 Z1175 71),(R Z5358 u100 100),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u46 Z2149 46),(R Z5784 u106 106),(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨(R u121 Z2958 121),(R Z6592 u31 31),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4451,(R Z7590 u28 28),(R u1 Z392 1)⟩,⟨(R Z1392 u75 75),(R Z5464 u106 106),(R Z1392 u75 75),(R Z1392 u75 75)⟩,⟨(R Z2342 u110 110),(R Z5972 u80 80),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3317,(R (R Z6755 u31 31) u75 75),Z3317,Z3317⟩⟩,⟨⟨(R u12 Z764 12),Z4710,Z7808,(R u12 Z764 12)⟩,⟨(R u65 Z1700 65),(R Z5553 u93 93),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2551 121),(R Z6188 u75 75),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3547,(R Z6853 u31 31),Z3547,Z3547⟩⟩,⟨⟨(R u116 (R u84 Z1005 84) 116),(R Z5271 u106 106),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨(R u102 Z1960 102),Z5645,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u126 Z2816 126),Z6382,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3763,(R (R Z7072 u28 28) u80 80),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3825,(R (R Z7128 u28 28) u31 31),(R u65 Z21 65)⟩,⟨Z1056,Z5294,Z1056,Z1056⟩,⟨(R u7 Z1997 7),(R Z5681 u100 100),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2854,Z6452,Z2854,Z2854⟩⟩,⟨⟨(R u78 Z290 78),(R Z4274 u106 106),(R Z7416 u80 80),(R u78 Z290 78)⟩,⟨(R u84 Z1221 84),Z5393,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R Z2237 u75 75),Z5812,(R Z2237 u75 75),(R Z2237 u75 75)⟩,⟨(R u57 Z3034 57),Z6664,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z509,(R Z4562 u106 106),(R Z7696 u28 28),Z509⟩,⟨(R u126 Z1541 126),Z5488,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2432,Z6012,Z2432,Z2432⟩,⟨Z3359,Z6793,Z3359,Z3359⟩⟩,⟨⟨Z871,Z5206,Z871,Z871⟩,⟨Z1787,(R Z5579 u93 93),Z1787,Z1787⟩,⟨(R u116 Z2642 116),Z6244,(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3613,(R Z6886 u80 80),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3863,(R (R (R Z7192 u28 28) u75 75) u80 80),(R u1 Z39 1)⟩,⟨Z1103,Z5320,Z1103,Z1103⟩,⟨(R Z2053 u38 38),(R Z5702 u100 100),(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R u116 Z2905 116),Z6512,(R u116 Z2905 116),(R u116 Z2905 116)⟩⟩,⟨⟨(R u71 Z326 71),Z4341,(R (R Z7457 u31 31) u80 80),(R u71 Z326 71)⟩,⟨(R u121 Z1271 121),Z5413,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2254,Z5838,Z2254,Z2254⟩,⟨(R u116 Z3115 116),Z6723,(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨Z599,Z4628,(R (R Z7737 u28 28) u31 31),Z599⟩,⟨(R (R (R Z1630 u30 30) u31 31) u64 64),(R (R Z5511 u93 93) u106 106),(R (R (R Z1630 u30 30) u31 31) u64 64),(R (R (R Z1630 u30 30) u31 31) u64 64)⟩,⟨(R u46 Z2467 46),(R Z6068 u31 31),(R u46 Z2467 46),(R u46 Z2467 46)⟩,⟨Z3437,Z6814,Z3437,Z3437⟩⟩,⟨⟨(R u84 Z902 84),(R Z5228 u93 93),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1823,(R Z5611 u106 106),Z1823,Z1823⟩,⟨(R u116 (R u84 Z2705 84) 116),(R Z6306 u80 80),(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩,⟨Z3661,Z6965,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3947,(R (R Z7238 u28 28) u75 75),(R u65 Z71 65)⟩,⟨(R u7 Z1141 7),Z5344,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2097 57),(R Z5769 u106 106),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u57 Z2946 57),(R Z6554 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4407 u93 93),Z7505,(R u7 Z342 7)⟩,⟨Z1341,Z5438,Z1341,Z1341⟩,⟨Z2295,Z5863,Z2295,Z2295⟩,⟨(R u63 Z3228 63),Z6742,(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨(R (R u78 Z703 78) u110 110),Z4675,(R Z7775 u31 31),(R (R u78 Z703 78) u110 110)⟩,⟨(R u1 Z1663 1),(R (R Z5529 u93 93) u100 100),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2515 57),Z6126,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3517,(R (R Z6839 u28 28) u31 31),Z3517,Z3517⟩⟩,⟨⟨Z943,(R (R Z5248 u100 100) u106 106),Z943,Z943⟩,⟨(R u102 Z1899 102),Z5630,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2767,Z6352,Z2767,Z2767⟩,⟨Z3715,(R (R Z7044 u31 31) u75 75),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4221,(R Z7268 u75 75),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1196,(R Z5373 u106 106),Z1196,Z1196⟩,⟨Z2194,Z5791,Z2194,Z2194⟩,⟨(R u121 Z2962 121),Z6612,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u1 Z405 1),Z4463,(R Z7594 u28 28),(R u1 Z405 1)⟩,⟨Z1424,(R Z5468 u106 106),Z1424,Z1424⟩,⟨(R u62 (R u46 Z2351 46) 62),Z5980,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3321,(R Z6759 u75 75),Z3321,Z3321⟩⟩,⟨⟨Z811,Z4716,Z7823,Z811⟩,⟨Z1706,(R Z5559 u93 93),Z1706,Z1706⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R Z6196 u28 28) u75 75),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3563,Z6858,Z3563,Z3563⟩⟩,⟨⟨(R u116 (R u84 Z1009 84) 116),(R Z5275 u106 106),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨(R u102 Z1969 102),(R (R Z5663 u100 100) u106 106),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u63 Z2827 63),Z6404,(R u63 Z2827 63),(R u63 Z2827 63)⟩,⟨Z3780,(R Z7077 u80 80),Z3780,Z3780⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3787,Z7095,(R u1 Z7 1)⟩,⟨(R u116 (R u84 Z1014 84) 116),Z5281,(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨(R (R u102 Z1976 102) u110 110),(R (R Z5668 u100 100) u106 106),(R (R u102 Z1976 102) u110 110),(R (R u102 Z1976 102) u110 110)⟩,⟨(R u63 Z2833 63),(R Z6416 u31 31),(R u63 Z2833 63),(R u63 Z2833 63)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4235,(R Z7279 u75 75),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1205 u20 20),(R Z5378 u106 106),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2207,Z5797,Z2207,Z2207⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6628,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4482 u100 100),Z7627,(R u65 Z431 65)⟩,⟨Z1433,Z5475,Z1433,Z1433⟩,⟨Z2402,(R Z5990 u28 28),Z2402,Z2402⟩,⟨Z3326,(R Z6779 u80 80),Z3326,Z3326⟩⟩,⟨⟨(R u1 Z825 1),(R Z5194 u93 93),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1728,(R Z5564 u93 93),Z1728,Z1728⟩,⟨(R u116 Z2589 116),(R Z6208 u75 75),(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3570,Z6865,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3830,(R Z7141 u31 31),(R u65 Z27 65)⟩,⟨(R Z1074 u93 93),Z5301,(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨(R u71 Z2016 71),(R Z5687 u100 100),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R Z2873 u127 127),Z6472,(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨(R u7 Z313 7),Z4295,(R Z7437 u80 80),(R u7 Z313 7)⟩,⟨Z1228,Z5399,Z1228,Z1228⟩,⟨Z2242,Z5821,Z2242,Z2242⟩,⟨(R u121 Z3059 121),Z6688,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u12 Z550 12),(R Z4575 u106 106),Z7712,(R u12 Z550 12)⟩,⟨Z1584,Z5494,Z1584,Z1584⟩,⟨(R Z2450 u127 127),Z6026,(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨Z3380,Z6799,Z3380,Z3380⟩⟩,⟨⟨(R Z885 u20 20),Z5215,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1802,(R Z5589 u100 100),Z1802,Z1802⟩,⟨(R u116 Z2649 116),Z6264,(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3619,(R (R Z6902 u75 75) u80 80),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3880,(R (R Z7199 u75 75) u80 80),(R u1 Z44 1)⟩,⟨Z1116,(R Z5327 u93 93),Z1116,Z1116⟩,⟨(R u102 Z2070 102),(R Z5756 u106 106),(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R u116 Z2911 116),Z6530,(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨(R u71 Z331 71),Z4357,(R Z7465 u80 80),(R u71 Z331 71)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5424 u93 93),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2259,Z5844,Z2259,Z2259⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6731 u75 75),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u78 Z629 78),Z4642,(R Z7747 u28 28),(R u78 Z629 78)⟩,⟨Z1639,(R Z5516 u93 93),Z1639,Z1639⟩,⟨Z2486,Z6080,Z2486,Z2486⟩,⟨Z3447,Z6822,Z3447,Z3447⟩⟩,⟨⟨Z907,(R Z5233 u93 93),Z907,Z907⟩,⟨Z1833,Z5617,Z1833,Z1833⟩,⟨Z2731,(R Z6322 u80 80),Z2731,Z2731⟩,⟨Z3670,(R Z6997 u28 28),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3967,(R (R (R Z7248 u28 28) u31 31) u75 75),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1163 71),Z5349,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2125 121),(R Z5775 u106 106),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2951 121),(R Z6572 u31 31),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4413 u93 93),(R Z7535 u31 31),(R u71 Z364 71)⟩,⟨(R Z1365 u28 28),(R Z5446 u100 100),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u46 Z2304 46),Z5956,(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨(R u126 Z3301 126),(R Z6748 u75 75),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R u7 Z714 7),Z4687,(R Z7787 u31 31),(R u7 Z714 7)⟩,⟨(R u1 Z1675 1),(R (R Z5545 u93 93) u106 106),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u121 Z2538 121),(R Z6172 u75 75),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3527,(R Z6844 u28 28),Z3527,Z3527⟩⟩,⟨⟨(R u84 Z997 84),(R Z5253 u100 100),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1911,Z5636,Z1911,Z1911⟩,⟨(R u126 Z2803 126),(R Z6364 u28 28),(R u126 Z2803 126),(R u126 Z2803 126)⟩,⟨Z3743,(R Z7049 u75 75),Z3743,Z3743⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3803,Z7101,(R u1 Z13 1)⟩,⟨Z1023,Z5286,Z1023,Z1023⟩,⟨(R u7 Z1986 7),(R Z5673 u100 100),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2838,Z6428,Z2838,Z2838⟩⟩,⟨⟨(R Z268 u14 14),Z4247,(R Z7289 u75 75),(R Z268 u14 14)⟩,⟨(R u84 Z1209 84),Z5385,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2213,Z5803,Z2213,Z2213⟩,⟨(R u57 Z3021 57),Z6636,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u78 Z472 78),(R Z4498 u100 100),(R Z7651 u28 28),(R u78 Z472 78)⟩,⟨Z1464,Z5479,Z1464,Z1464⟩,⟨Z2414,Z5998,Z2414,Z2414⟩,⟨Z3335,(R Z6785 u80 80),Z3335,Z3335⟩⟩,⟨⟨(R u65 Z847 65),Z5199,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u102 Z1744 102),(R Z5570 u93 93),(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2613,(R Z6218 u75 75),Z2613,Z2613⟩,⟨Z3577,Z6871,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3837,Z7153,(R u65 Z31 65)⟩,⟨Z1079,Z5307,Z1079,Z1079⟩,⟨(R u71 Z2022 71),(R Z5693 u100 100),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R Z2877 u127 127),Z6492,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u71 Z318 71),Z4303,(R (R Z7445 u28 28) u80 80),(R u71 Z318 71)⟩,⟨(R u57 Z1245 57),Z5404,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u12 Z2246 12),Z5826,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z6714 u75 75),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u12 Z557 12),Z4590,Z7723,(R u12 Z557 12)⟩,⟨(R (R Z1602 u93 93) u127 127),Z5499,(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨Z2454,(R Z6044 u80 80),Z2454,Z2454⟩,⟨Z3386,Z6806,Z3386,Z3386⟩⟩,⟨⟨(R u84 Z891 84),Z5219,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R Z1814 u100 100),(R Z5593 u100 100),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u116 Z2693 116),Z6284,(R u116 Z2693 116),(R u116 Z2693 116)⟩,⟨Z3635,Z6926,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3884,(R Z7211 u75 75),(R u65 Z64 65)⟩,⟨Z1126,(R Z5333 u93 93),Z1126,Z1126⟩,⟨(R Z2081 u100 100),(R Z5761 u106 106),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u116 Z2921 116),(R Z6538 u28 28),(R u116 Z2921 116),(R u116 Z2921 116)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4371 u93 93),(R Z7471 u80 80),(R u7 Z335 7)⟩,⟨Z1317,(R Z5429 u93 93),Z1317,Z1317⟩,⟨Z2274,Z5850,Z2274,Z2274⟩,⟨(R u126 Z3200 126),Z6735,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u78 Z683 78),Z4654,(R Z7753 u28 28),(R u78 Z683 78)⟩,⟨(R Z1653 u80 80),(R (R (R Z5522 u93 93) u100 100) u106 106),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R (R Z2502 u80 80) u110 110),Z6098,(R (R Z2502 u80 80) u110 110),(R (R Z2502 u80 80) u110 110)⟩,⟨Z3491,(R Z6829 u28 28),Z3491,Z3491⟩⟩,⟨⟨Z915,Z5239,Z915,Z915⟩,⟨(R Z1843 u52 52),Z5622,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z6332 u80 80),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3696,Z7031,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4205 u100 100),(R (R Z7253 u28 28) u75 75),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1171 71),(R Z5355 u100 100),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u46 Z2141 46),(R Z5780 u106 106),(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨(R u121 Z2955 121),(R Z6584 u31 31),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z386 u80 80),(R Z4422 u100 100),(R Z7579 u31 31),(R Z386 u80 80)⟩,⟨Z1389,(R Z5450 u100 100),Z1389,Z1389⟩,⟨Z2334,(R Z5964 u75 75),Z2334,Z2334⟩,⟨(R u126 Z3305 126),(R Z6752 u75 75),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R u71 Z745 71),Z4702,Z7798,(R u71 Z745 71)⟩,⟨(R u65 Z1694 65),(R (R Z5549 u93 93) u106 106),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2547 121),(R Z6180 u75 75),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3534,(R Z6849 u31 31),Z3534,Z3534⟩⟩,⟨⟨(R u84 Z1002 84),(R Z5268 u106 106),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u102 Z1953 102),Z5641,(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨(R u126 (R u102 Z2812 102) 126),Z6374,(R u126 (R u102 Z2812 102) 126),(R u126 (R u102 Z2812 102) 126)⟩,⟨Z3756,(R Z7069 u80 80),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3821,Z7120,(R u1 Z18 1)⟩,⟨Z1044,Z5290,Z1044,Z1044⟩,⟨(R u7 Z1993 7),(R Z5677 u100 100),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u63 Z2843 63),Z6440,(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨(R u78 Z287 78),(R Z4265 u100 100),(R Z7406 u80 80),(R u78 Z287 78)⟩,⟨Z1217,Z5390,Z1217,Z1217⟩,⟨Z2221,Z5808,Z2221,Z2221⟩,⟨(R u63 (R u57 Z3031 57) 63),Z6656,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u12 Z497 12),(R Z4507 u100 100),(R (R Z7688 u28 28) u31 31),(R u12 Z497 12)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5484,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2428,Z6006,Z2428,Z2428⟩,⟨Z3351,(R Z6789 u80 80),Z3351,Z3351⟩⟩,⟨⟨Z859,Z5203,Z859,Z859⟩,⟨Z1771,(R Z5575 u93 93),Z1771,Z1771⟩,⟨(R Z2635 u52 52),(R Z6232 u75 75),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3593,Z6878,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3860,(R (R Z7188 u75 75) u80 80),(R u1 Z36 1)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5315 u100 100),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z2047,(R Z5698 u100 100),Z2047,Z2047⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z6502,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4322 u100 100),(R (R Z7450 u28 28) u80 80),(R u71 Z322 71)⟩,⟨(R u57 Z1254 57),Z5409,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u12 Z2251 12),Z5832,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R u116 Z3105 116),Z6719,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R (R u12 Z569 12) u28 28),Z4602,(R (R Z7734 u28 28) u31 31),(R (R u12 Z569 12) u28 28)⟩,⟨Z1606,Z5504,Z1606,Z1606⟩,⟨Z2461,Z6056,Z2461,Z2461⟩,⟨Z3427,Z6810,Z3427,Z3427⟩⟩,⟨⟨Z897,(R (R Z5225 u93 93) u106 106),Z897,Z897⟩,⟨Z1819,(R Z5608 u106 106),Z1819,Z1819⟩,⟨(R u116 (R u84 Z2699 84) 116),(R Z6298 u80 80),(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩,⟨Z3651,(R Z6950 u31 31),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3935 u106 106),(R Z7222 u75 75),(R u65 Z68 65)⟩,⟨(R u7 Z1132 7),(R Z5340 u100 100),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 Z2091 57),(R Z5765 u106 106),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 Z2940 57),(R Z6548 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4399 u93 93),(R Z7483 u80 80),(R u7 Z339 7)⟩,⟨Z1337,Z5435,Z1337,Z1337⟩,⟨(R (R (R Z2292 u76 76) u100 100) u106 106),Z5857,(R (R (R Z2292 u76 76) u100 100) u106 106),(R (R (R Z2292 u76 76) u100 100) u106 106)⟩,⟨(R u126 Z3206 126),(R Z6739 u31 31),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R (R (R u78 Z700 78) u80 80) u110 110),Z4666,(R Z7769 u31 31),(R (R (R u78 Z700 78) u80 80) u110 110)⟩,⟨(R Z1657 u80 80),(R (R Z5526 u93 93) u100 100),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨Z2507,Z6114,Z2507,Z2507⟩,⟨Z3503,Z6834,Z3503,Z3503⟩⟩,⟨⟨(R Z938 u20 20),Z5243,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z1894 u38 38),Z5627,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2761,(R Z6340 u80 80),Z2761,Z2761⟩,⟨Z3708,(R Z7041 u75 75),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4214 u106 106),(R (R Z7261 u31 31) u75 75),(R Z164 u20 20)⟩,⟨Z1182,(R Z5359 u100 100),Z1182,Z1182⟩,⟨(R u46 Z2154 46),(R Z5786 u106 106),(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R u121 Z2959 121),(R Z6600 u31 31),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u1 Z395 1),Z4454,(R Z7591 u28 28),(R u1 Z395 1)⟩,⟨(R Z1393 u75 75),(R Z5465 u106 106),(R Z1393 u75 75),(R Z1393 u75 75)⟩,⟨(R Z2344 u110 110),Z5974,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3318,(R Z6756 u75 75),Z3318,Z3318⟩⟩,⟨⟨(R u12 Z775 12),Z4711,Z7812,(R u12 Z775 12)⟩,⟨(R u65 Z1701 65),(R Z5554 u93 93),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2556,(R Z6190 u75 75),Z2556,Z2556⟩,⟨Z3548,(R Z6855 u31 31),Z3548,Z3548⟩⟩,⟨⟨(R u116 (R u84 Z1006 84) 116),(R Z5272 u106 106),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R u102 Z1962 102),Z5647,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R u126 (R u102 Z2818 102) 126),Z6384,(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩,⟨Z3775,(R Z7074 u80 80),Z3775,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3826,(R Z7129 u28 28),(R u65 Z22 65)⟩,⟨Z1062,Z5295,Z1062,Z1062⟩,⟨(R u71 Z2007 71),(R Z5682 u100 100),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2855,(R Z6454 u28 28),Z2855,Z2855⟩⟩,⟨⟨(R u102 (R u78 Z291 78) 102),(R Z4275 u106 106),(R Z7418 u80 80),(R u102 (R u78 Z291 78) 102)⟩,⟨Z1222,Z5394,Z1222,Z1222⟩,⟨(R Z2238 u75 75),Z5817,(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨(R u121 Z3046 121),Z6670,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z512,(R Z4567 u106 106),(R Z7698 u31 31),Z512⟩,⟨(R u126 (R u78 Z1542 78) 126),Z5489,(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨Z2434,Z6014,Z2434,Z2434⟩,⟨Z3372,Z6794,Z3372,Z3372⟩⟩,⟨⟨Z873,(R Z5208 u93 93),Z873,Z873⟩,⟨Z1788,(R Z5581 u93 93),Z1788,Z1788⟩,⟨(R u116 Z2644 116),Z6248,(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3614,Z6888,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3864,(R (R Z7194 u75 75) u80 80),(R u1 Z40 1)⟩,⟨Z1105,Z5321,Z1105,Z1105⟩,⟨(R Z2054 u38 38),(R Z5703 u100 100),(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨Z2907,Z6514,Z2907,Z2907⟩⟩,⟨⟨(R u71 Z327 71),Z4343,(R Z7461 u80 80),(R u71 Z327 71)⟩,⟨(R u121 Z1276 121),Z5415,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u12 Z2255 12),Z5839,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3116,Z6724,Z3116,Z3116⟩⟩,⟨⟨Z615,Z4630,(R (R Z7740 u28 28) u31 31),Z615⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5512 u93 93),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u46 Z2469 46),Z6070,(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3441,Z6815,Z3441,Z3441⟩⟩,⟨⟨(R u84 Z903 84),(R Z5229 u93 93),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1825,(R Z5612 u106 106),Z1825,Z1825⟩,⟨(R u116 (R u84 Z2707 84) 116),(R Z6308 u80 80),(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩,⟨Z3663,(R Z6972 u28 28),Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z87,Z3951,(R Z7240 u75 75),Z87⟩,⟨(R u7 Z1145 7),Z5345,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u57 Z2099 57),(R Z5770 u106 106),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u57 Z2947 57),(R Z6558 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4409 u93 93),(R Z7512 u28 28),(R u7 Z343 7)⟩,⟨Z1355,Z5439,Z1355,Z1355⟩,⟨(R u46 Z2297 46),Z5864,(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z6743,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R (R u78 Z704 78) u80 80) u110 110),Z4681,(R Z7777 u31 31),(R (R (R u78 Z704 78) u80 80) u110 110)⟩,⟨(R u1 Z1666 1),(R (R Z5530 u93 93) u100 100),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2516 57),(R Z6136 u31 31),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3519,(R Z6840 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R u84 Z945 84),(R Z5249 u100 100),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u102 Z1900 102),Z5632,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2769,Z6356,Z2769,Z2769⟩,⟨Z3716,(R Z7045 u75 75),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4226,(R Z7269 u75 75),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1197,(R Z5374 u106 106),Z1197,Z1197⟩,⟨Z2196,Z5792,Z2196,Z2196⟩,⟨(R u121 Z2963 121),Z6614,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4474 u100 100) u106 106),(R Z7596 u28 28),(R u65 Z418 65)⟩,⟨(R u84 Z1425 84),(R Z5469 u106 106),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u62 (R u46 Z2354 46) 62),Z5982,(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,⟨Z3322,(R Z6760 u75 75),Z3322,Z3322⟩⟩,⟨⟨(R u1 Z814 1),Z4721,Z7827,(R u1 Z814 1)⟩,⟨Z1712,(R Z5560 u93 93),Z1712,Z1712⟩,⟨(R (R Z2584 u52 52) u58 58),(R (R Z6200 u31 31) u75 75),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3564,Z6859,Z3564,Z3564⟩⟩,⟨⟨(R u84 Z1010 84),Z5277,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R (R u102 Z1971 102) u110 110),(R (R Z5664 u100 100) u106 106),(R (R u102 Z1971 102) u110 110),(R (R u102 Z1971 102) u110 110)⟩,⟨Z2828,Z6406,Z2828,Z2828⟩,⟨Z3782,(R Z7078 u80 80),Z3782,Z3782⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34990 ok34990)
