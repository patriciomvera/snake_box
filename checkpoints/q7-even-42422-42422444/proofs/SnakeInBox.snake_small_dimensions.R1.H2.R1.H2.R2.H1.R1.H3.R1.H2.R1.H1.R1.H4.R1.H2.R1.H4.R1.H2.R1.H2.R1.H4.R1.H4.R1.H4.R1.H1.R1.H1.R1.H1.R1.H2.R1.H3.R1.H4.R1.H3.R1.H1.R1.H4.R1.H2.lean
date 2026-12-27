import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H4_R1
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
private def s11616 : Store4 := (node (node (node (node (node (lf 1204359) (lf 15101206733) (lf 900825487650652224) (lf 828759099465662500)) (node (lf 48929945346057) (lf 135805189808295) (lf 94565113888808) (lf 48929945346057)) (node (lf 26941055082509) (lf 206716307161176) (lf 1144014369366425654) (lf 26941055082509)) (node (lf 106115691372703) (lf 3547567) (lf 9150485886046581620800) (lf 106115691372703))) (node (node (lf 1630343) (lf 14899822746) (lf 1144037459983581280) (lf 1630343)) (node (lf 1826975) (lf 7315742797) (lf 1144024264971190312) (lf 1826975)) (node (lf 12819226791) (lf 14093884496544902398014) (lf 918834386655871030) (lf 12819226791)) (node (lf 9445602264933595545776) (lf 3482023) (lf 918844282260521032) (lf 9445602264933595545776))) (node (node (lf 94567664820362) (lf 1585320401457348696) (lf 7527091320773662916632) (lf 94567664820362)) (node (lf 123158188507280) (lf 17114718383) (lf 918828887084318764) (lf 123158188507280)) (node (lf 12282388643) (lf 3514795) (lf 900825483422728250) (lf 12282388643)) (node (lf 48933703852103) (lf 3539325) (lf 1026932872340865100) (lf 48933703852103))) (node (node (lf 5436219409) (lf 195720318328930) (lf 8412616101106624823320) (lf 5436219409)) (node (lf 11544076450) (lf 8523817079) (lf 1008900881645305900) (lf 11544076450)) (node (lf 136352328261814) (lf 3178801) (lf 1144026463994478650) (lf 136352328261814)) (node (lf 6376005711) (lf 918834388602028086) (lf 9372063007504822370404) (lf 6376005711)))) (node (node (node (lf 1335435) (lf 14966907031) (lf 918844284206678088) (lf 101166210547750)) (node (lf 12416393367) (lf 1892553) (lf 918834384642424872) (lf 12416393367)) (node (lf 8707709976289488486564) (lf 140754200477880) (lf 8412580088802280210486) (lf 8707709976289488486564)) (node (lf 140200551833775) (lf 3408225) (lf 918839884214009920) (lf 140200551833775))) (node (node (lf 106507) (lf 794717) (lf 1117019159478976519) (lf 106507)) (node (lf 14966579351) (lf 7315497005) (lf 1026943867054456872) (lf 14966579351)) (node (lf 11215841098488869093392) (lf 1153061708849987774) (lf 1008906379203444790) (lf 11215841098488869093392)) (node (lf 1859779) (lf 3424633) (lf 9371954905720602493000) (lf 1859779))) (node (node (lf 1187975) (lf 15101321425) (lf 819738702179123224) (lf 1187975)) (node (lf 12013838499) (lf 1958097) (lf 7527172396562072010796) (lf 12013838499)) (node (lf 2523172) (lf 3195149) (lf 1116998268757737530) (lf 2523172)) (node (lf 14027399367) (lf 3539327) (lf 1144026463994724428) (lf 14027399367))) (node (node (lf 1712273) (lf 195720318328868) (lf 8412724187497681911832) (lf 1712273)) (node (lf 56628540153895) (lf 8523800631) (lf 9150611975841031946284) (lf 56628540153895)) (node (lf 11585104749883086422042) (lf 3473717) (lf 1117015860944044090) (lf 11585104749883086422042)) (node (lf 14966989007) (lf 1026920779927552054) (lf 738667312957390860) (lf 14966989007)))) (node (node (node (lf 1597603) (lf 16510402710) (lf 1144024265575612488) (lf 936853188446388286)) (node (lf 86871821664394) (lf 136354878750920) (lf 100062672109608) (lf 86871821664394)) (node (lf 8707709976289488437388) (lf 1007725) (lf 8265042165009354391606) (lf 8707709976289488437388)) (node (lf 1144019871287656606) (lf 3391845) (lf 9371954901322555981888) (lf 1144019871287656606))) (node (node (lf 1155211) (lf 17114603743) (lf 819738698689347608) (lf 1155211)) (node (lf 15101075615) (lf 15906676941) (lf 1117019159478976552) (lf 15101075615)) (node (lf 12953460909) (lf 17249067233) (lf 9150611981338590085174) (lf 12953460909)) (node (lf 1876163) (lf 3187075) (lf 9150620998433449492552) (lf 1876163))) (node (node (lf 1302663) (lf 7181492323) (lf 1008889885857628184) (lf 1302663)) (node (lf 15235080355) (lf 974947) (lf 9150485875051465343020) (lf 15235080355)) (node (lf 7010591510958326464662) (lf 3408153) (lf 1035937872303685690) (lf 7010591510958326464662)) (node (lf 13893214411) (lf 1035911486239457304) (lf 9150621011627589025888) (lf 13893214411))) (node (node (lf 10403111059) (lf 1892455) (lf 9371972893730832941080) (lf 10403111059)) (node (lf 26940786663433) (lf 16712130743) (lf 1116987273641803820) (lf 26940786663433)) (node (lf 35738356244535) (lf 3359035) (lf 1144039658134208570) (lf 35738356244535)) (node (lf 14966972615) (lf 100062672109579) (lf 828759097586614280) (lf 14966972615)))) (node (node (node (lf 73735) (lf 66526963769369) (lf 112159515033676) (lf 999907981276201030)) (node (lf 6375858207) (lf 109412288176133265261412394) (lf 918844280247222312) (lf 6375858207)) (node (lf 12819243183) (lf 1941693) (lf 9150485880549023481910) (lf 12819243183)) (node (lf 21475369022) (lf 3391851) (lf 9150620994035402981440) (lf 21475369022))) (node (node (lf 1155085) (lf 1826975) (lf 83569997578264) (lf 1155085)) (node (lf 15101075601) (lf 69826438324327) (lf 8412535047308448284716) (lf 15101075601)) (node (lf 1466419) (lf 2105569) (lf 9371981917422762115126) (lf 1466419)) (node (lf 125358017413314) (lf 3416479) (lf 9372062992111659581512) (lf 125358017413314))) (node (node (lf 1695903) (lf 15504007363) (lf 8265006119719660945432) (lf 1695903)) (node (lf 3020234789) (lf 811059) (lf 8486421102795223040044) (lf 3020234789)) (node (lf 9076653868811560468630) (lf 3440925) (lf 1008918473160097850) (lf 9076653868811560468630)) (node (lf 12249124504285802504204) (lf 125353654517800) (lf 9150621013826612281444) (lf 12249124504285802504204))) (node (node (lf 12282175639) (lf 16040911047) (lf 918828887084204072) (lf 12282175639)) (node (lf 95669055742090) (lf 2023655) (lf 1008906378532044854) (lf 95669055742090)) (node (lf 69823350956087) (lf 3375425) (lf 8265042170506912530496) (lf 69823350956087)) (node (lf 53331750395977) (lf 123154631229498) (lf 101164197281800) (lf 53331750395977))))) (node (node (node (node (lf 1335431) (lf 14027432081) (lf 1026926277217255488) (lf 7674737337554715590692)) (node (lf 153937533673494) (lf 1892581) (lf 1144008871808172072) (lf 153937533673494)) (node (lf 11068532859376786292772) (lf 25233924214) (lf 7379562420672666271798) (lf 11068532859376786292772)) (node (lf 140200686117047) (lf 3293515) (lf 9371846814931498893376) (lf 140200686117047))) (node (node (lf 40134926082057) (lf 1654938) (lf 1035953267681312868) (lf 40134926082057)) (node (lf 10671579287) (lf 7315742765) (lf 1008918473160097832) (lf 10671579287)) (node (lf 16040583343) (lf 14093884496544365527102) (lf 9371864823832450269238) (lf 16040583343)) (node (lf 5033746499) (lf 3252619) (lf 9150503904843137646664) (lf 5033746499))) (node (node (lf 112159850864778) (lf 1585320401457348688) (lf 8264961083723387158552) (lf 112159850864778)) (node (lf 123158188458128) (lf 140203773452495) (lf 1008900880973905964) (lf 123158188458128)) (node (lf 12282388627) (lf 3383707) (lf 918839882200645690) (lf 12282388627)) (node (lf 44535120453641) (lf 3359103) (lf 9371972922318135263308) (lf 44535120453641))) (node (node (lf 9731940489) (lf 1603340847750594596) (lf 900803495471939608) (lf 9731940489)) (node (lf 15302172834) (lf 8121147495) (lf 9371954890327439704108) (lf 15302172834)) (node (lf 136352328261784) (lf 3375413) (lf 1026943867054456890) (lf 136352328261784)) (node (lf 7449747535) (lf 918834384642424843) (lf 1117019159479009382) (lf 7449747535)))) (node (node (node (lf 1597579) (lf 16510599366) (lf 1026930675263766600) (lf 7674737338654227218470)) (node (lf 1253513) (lf 2040037) (lf 1008906378532012072) (lf 1253513)) (node (lf 8707655931444491223180) (lf 1040507) (lf 864791191127326774) (lf 8707655931444491223180)) (node (lf 140200551833759) (lf 3440993) (lf 9150503900445091135552) (lf 140200551833759))) (node (node (lf 221195) (lf 761933) (lf 1117019160754192486) (lf 221195)) (node (lf 14966841503) (lf 1941733) (lf 123152416636968) (lf 14966841503)) (node (lf 11879702701) (lf 1148553160883421374) (lf 9150593966940080570422) (lf 11879702701)) (node (lf 13624729795) (lf 3449251) (lf 8486529204579442917448) (lf 13624729795))) (node (node (lf 1302673) (lf 140752589668560) (lf 9371765728147973521432) (lf 1302673)) (node (lf 15235063971) (lf 2105521) (lf 8265042159511796252716) (lf 15235063971)) (node (lf 11437512784544503578662) (lf 3244301) (lf 1144019866924613690) (lf 11437512784544503578662)) (node (lf 1646791) (lf 83571943735320) (lf 9372062994310682837068) (lf 1646791))) (node (node (lf 1237139) (lf 1876195) (lf 1008889886529028120) (lf 1237139)) (node (lf 1035923583015338118) (lf 7986798647) (lf 9371972904725949218860) (lf 1035923583015338118)) (node (lf 12953559213) (lf 3506485) (lf 1144037459110920250) (lf 12953559213)) (node (lf 13893198023) (lf 1035927978913873974) (lf 828752500516749320) (lf 13893198023)))) (node (node (node (lf 873787397950750854) (lf 135254830006422) (lf 1144024265844047944) (lf 104465953390654)) (node (lf 6241345549) (lf 61030076604459) (lf 123151745237032) (lf 6241345549)) (node (lf 4228259887) (lf 893021) (lf 8412616117599299239990) (lf 4228259887)) (node (lf 1144019871287591070) (lf 3424613) (lf 1026926275271098432) (lf 1144019871287591070))) (node (node (lf 1269899) (lf 17114603743) (lf 918817891967893528) (lf 1269899)) (node (lf 12953264273) (lf 15906676909) (lf 7379517379178834346028) (lf 12953264273)) (node (lf 11879686289) (lf 17249067201) (lf 9371972910223507357750) (lf 11879686289)) (node (lf 1679561) (lf 3219847) (lf 9371981927318366765128) (lf 1679561))) (node (node (lf 1433735) (lf 15504023779) (lf 1116976278525132824) (lf 1433735)) (node (lf 12013887651) (lf 974899) (lf 9371846803936382615596) (lf 12013887651)) (node (lf 9076653869361651925142) (lf 3424537) (lf 109958276907066) (lf 9076653869361651925142)) (node (lf 13758980291) (lf 1116976279532273688) (lf 1117015860944126048) (lf 13758980291))) (node (node (lf 1253523) (lf 61029808136231) (lf 9150620972045170425880) (lf 1253523)) (node (lf 26940786647049) (lf 17114783975) (lf 864791188308705334) (lf 26940786647049)) (node (lf 35738356244527) (lf 3391803) (lf 1117019159478976570) (lf 35738356244527)) (node (lf 16040714439) (lf 100064887128118) (lf 855785093397463048) (lf 16040714439)))) (node (node (node (lf 1122439) (lf 66526426767385) (lf 1117004866834595916) (lf 111063023157322)) (node (lf 1302683) (lf 109412288167125515646877738) (lf 1026930672914726952) (lf 1302683)) (node (lf 11745452199) (lf 17181802684) (lf 9371846809433940754486) (lf 11745452199)) (node (lf 21475369008) (lf 3441003) (lf 1116998268758081600) (lf 21475369008))) (node (node (lf 5167751181) (lf 17114587343) (lf 1116976278524985368) (lf 5167751181)) (node (lf 105563720712336) (lf 13503516619794991923246) (lf 819749697295401004) (lf 105563720712336)) (node (lf 450611) (lf 2105537) (lf 1116992771199942710) (lf 450611)) (node (lf 15503794375) (lf 3441021) (lf 8412724216084984234060) (lf 15503794375))) (node (node (lf 7600842271574581133446) (lf 15504007331) (lf 9371810764144247308312) (lf 7600842271574581133446)) (node (lf 6778331173) (lf 2023603) (lf 918828889097732140) (lf 6778331173)) (node (lf 106115288719513) (lf 3490077) (lf 1026932871938015290) (lf 106115288719513)) (node (lf 14027432139) (lf 900814492534374444) (lf 9371981942711529554020) (lf 14027432139))) (node (node (lf 12282159251) (lf 16577781959) (lf 1008900880973791272) (lf 12282159251)) (node (lf 94569476931722) (lf 16577781943) (lf 1026920777309962294) (lf 94569476931722)) (node (lf 69823350956063) (lf 3408193) (lf 8412616123096857378880) (lf 69823350956063)) (node (lf 53331750395921) (lf 126450682773515) (lf 855785093665898508) (lf 53331750395921))))) (node (node (node (node (lf 1597575) (lf 15101206729) (lf 1035933476472012864) (lf 828759099599880230)) (node (lf 153937533673480) (lf 16711999717) (lf 864791188308672552) (lf 153937533673480)) (node (lf 11068532857727317475340) (lf 206716307161176) (lf 7527136373262611120182) (lf 11068532857727317475340)) (node (lf 140200686117039) (lf 3457357) (lf 8265060184905422045248) (lf 140200686117039))) (node (node (lf 79791760533807327459983364) (lf 14899822746) (lf 125353654567012) (lf 79791760533807327459983364)) (node (lf 12819095707) (lf 7315693645) (lf 1026932871938015272) (lf 12819095707)) (node (lf 35737416605737) (lf 1153061708850118878) (lf 8412724203990356328502) (lf 35737416605737)) (node (lf 1630403) (lf 3375481) (lf 8412724213885960978504) (lf 1630403))) (node (node (lf 112161729912970) (lf 1585320401457315920) (lf 8412535036313332006936) (lf 112161729912970)) (node (lf 11208532131) (lf 140203773452463) (lf 1026915279751823404) (lf 11208532131)) (node (lf 20669939748) (lf 3227913) (lf 1008911876090232890) (lf 20669939748)) (node (lf 48933166964745) (lf 3383707) (lf 9150621000632472748108) (lf 48933166964745))) (node (node (lf 1187981) (lf 195719848542244) (lf 9150485864056349065240) (lf 1187981)) (node (lf 125355869642914) (lf 8121147447) (lf 8486529189186280128556) (lf 125355869642914)) (node (lf 11585104751532957909034) (lf 3391797) (lf 1035951066443415610) (lf 11585104751532957909034)) (node (lf 7449731143) (lf 1008906381149601846) (lf 9372063008604333998182) (lf 7449731143)))) (node (node (node (lf 1335443) (lf 14899789974) (lf 1035937874518523976) (lf 891803991590617126)) (node (lf 1515673) (lf 1876169) (lf 1026920777309929512) (lf 1515673)) (node (lf 8707709976289488486540) (lf 1007723) (lf 9150449851752004452406) (lf 8707709976289488486540)) (node (lf 864796144030826654) (lf 3490145) (lf 9371864829330008408128) (lf 864796144030826654))) (node (node (lf 352267) (lf 1826911) (lf 1144040758250029158) (lf 352267)) (node (lf 12953313433) (lf 1941709) (lf 1117015860944044072) (lf 12953313433)) (node (lf 12953460911) (lf 17249067257) (lf 9371954895824997842998) (lf 12953460911)) (node (lf 15235375299) (lf 3506553) (lf 9150611991234194735176) (lf 15235375299))) (node (node (lf 1433745) (lf 6913040483) (lf 864774695634288664) (lf 1433745)) (node (lf 11476983971) (lf 1153052362329948336) (lf 8412616112101741101100) (lf 11476983971)) (node (lf 101717107957911) (lf 3162383) (lf 1008916274136809530) (lf 101717107957911)) (node (lf 1663051) (lf 918817895927611416) (lf 9150612004428334268512) (lf 1663051))) (node (node (lf 1269907) (lf 15369789605) (lf 9150593950447406153752) (lf 1269907)) (node (lf 26940786663461) (lf 17114800375) (lf 9150620983040286703660) (lf 26940786663461)) (node (lf 12886450348) (lf 3522869) (lf 125351439925306) (lf 12886450348)) (node (lf 14966972619) (lf 100062672109575) (lf 828753600028393480) (lf 14966972619)))) (node (node (node (lf 872488965) (lf 66526963769417) (lf 1026932874555457612) (lf 936857586492899398)) (node (lf 19059671066) (lf 109412288176133265261609034) (lf 125351036928040) (lf 19059671066)) (node (lf 7449485359) (lf 208915397443676) (lf 8486403093894271664182) (lf 7449485359)) (node (lf 9371810785588483047582) (lf 3457381) (lf 9150611986836148224064) (lf 9371810785588483047582))) (node (node (lf 1400971) (lf 1827023) (lf 1008889885857480728) (lf 1400971)) (node (lf 15100747921) (lf 15906480301) (lf 7527091331768779194412) (lf 15100747921)) (node (lf 12953460881) (lf 2105593) (lf 1035927976967716918) (lf 12953460881)) (node (lf 1876169) (lf 3375485) (lf 1117002666804592712) (lf 1876169))) (node (node (lf 1695879) (lf 15369789635) (lf 1143997876692008984) (lf 1695879)) (node (lf 15235113123) (lf 1007715) (lf 8265060173910305767468) (lf 15235113123)) (node (lf 9076626847213796245654) (lf 3490073) (lf 1117002666804314170) (lf 9076626847213796245654)) (node (lf 927853687049044106) (lf 105562176487464) (lf 1144037459111002208) (lf 927853687049044106))) (node (node (lf 1245330) (lf 15504007367) (lf 819749693805658152) (lf 1245330)) (node (lf 1400875) (lf 2089207) (lf 900819985864540214) (lf 1400875)) (node (lf 35738356244511) (lf 3440955) (lf 136347495776314) (lf 35738356244511)) (node (lf 16040845519) (lf 1116992772206690358) (lf 891813890416492552) (lf 16040845519)))) (node (node (node (lf 1237127) (lf 1818826) (lf 1117015861950873696) (lf 114361558040656)) (node (lf 1302679) (lf 1941613) (lf 109958276907048) (lf 1302679)) (node (lf 12819226795) (lf 14093884496544902529118) (lf 8265060179407863906358) (lf 12819226795)) (node (lf 106115691421873) (lf 3457387) (lf 9372062987713613070400) (lf 106115691421873))) (node (node (lf 81000834017446539126980612) (lf 17114587295) (lf 7379472332187444281368) (lf 81000834017446539126980612)) (node (lf 123155906756752) (lf 17114718439) (lf 9371765739143089799212) (lf 123155906756752)) (node (lf 483379) (lf 17248821441) (lf 1144014369366818870) (lf 483379)) (node (lf 8486430125394151096454) (lf 3473789) (lf 1008918473831350348) (lf 8486430125394151096454))) (node (node (lf 1140957193) (lf 1035953273856082082) (lf 7527172385566955733016) (lf 1140957193)) (node (lf 6778363941) (lf 16510632114) (lf 9371864818334892130348) (lf 6778363941)) (node (lf 136902151184567) (lf 3522845) (lf 112157300195386) (lf 136902151184567)) (node (lf 13758980237) (lf 900819990092513334) (lf 1117018059967381604) (lf 13758980237))) (node (node (lf 6715326495144419672198) (lf 131407143526599) (lf 1026915279751708712) (lf 6715326495144419672198)) (node (lf 95668988559498) (lf 2023607) (lf 100062672142390) (lf 95668988559498)) (node (lf 69823216705591) (lf 3440961) (lf 8486403099391829803072) (lf 69823216705591)) (node (lf 14027448525) (lf 136347495383047) (lf 7674737329858134196246) (lf 14027448525))))) (node (node (node (node (lf 1204363) (lf 8265082710607389065360) (lf 1116998269764829248) (lf 855785095410728998)) (node (lf 1253527) (lf 2040039) (lf 900819985864507432) (lf 1253527)) (node (lf 6936768500368374268044) (lf 25233924184) (lf 8265006136212335362102) (lf 6936768500368374268044)) (node (lf 140200686117023) (lf 3318163) (lf 8412634137495366893632) (lf 140200686117023))) (node (node (lf 109960827576454) (lf 6510321741) (lf 1117018060974129252) (lf 109960827576454)) (node (lf 14966579355) (lf 7315693613) (lf 112157300195368) (lf 14966579355)) (node (lf 35737416572945) (lf 1153061708850118846) (lf 8486511180285328752694) (lf 35737416572945)) (node (lf 1663171) (lf 3408249) (lf 9150593976835685220424) (lf 1663171))) (node (node (lf 81605370723245044590002182) (lf 1585320401323098192) (lf 8486322012608304431128) (lf 81605370723245044590002182)) (node (lf 11476967587) (lf 1144045712428351662) (lf 94565114003500) (lf 11476967587)) (node (lf 2523186) (lf 3178765) (lf 1026926274868150330) (lf 2523186)) (node (lf 48933703852041) (lf 3408255) (lf 1117004865827848268) (lf 48933703852041))) (node (node (lf 14026940557) (lf 1603340847750594596) (lf 9371846792941266337816) (lf 14026940557)) (node (lf 15302230181) (lf 8523800679) (lf 1026915280154820652) (lf 15302230181)) (node (lf 11585104751532957909018) (lf 3424565) (lf 123152416636986) (lf 11585104751532957909018)) (node (lf 14027448519) (lf 1026920779659116598) (lf 1144050653250650218) (lf 14027448519)))) (node (node (node (lf 1597587) (lf 16510599318) (lf 1117002667811340360) (lf 101166478983210)) (node (lf 1269787) (lf 2040009) (lf 1035927976698888232) (lf 1269787)) (node (lf 8707709974640019669132) (lf 1007675) (lf 7527172402059630149686) (lf 8707709974640019669132)) (node (lf 1144019871287656622) (lf 3514795) (lf 9150593972437638709312) (lf 1144019871287656622))) (node (node (lf 614411) (lf 1843423) (lf 1144050653854679160) (lf 614411)) (node (lf 15100797081) (lf 1941677) (lf 1144039658134208552) (lf 15100797081)) (node (lf 106114751766673) (lf 2105599) (lf 1026920777712959542) (lf 106114751766673)) (node (lf 1679555) (lf 3539321) (lf 9371972920119112007752) (lf 1679555))) (node (node (lf 1695889) (lf 7181475939) (lf 900803493190123544) (lf 1695889)) (node (lf 12013854883) (lf 1007735) (lf 900814490588217388) (lf 12013854883)) (node (lf 105015642841239) (lf 3211535) (lf 1026930672914726970) (lf 105015642841239)) (node (lf 99740291179273090748661770) (lf 1026904286984699928) (lf 9371972933313251541088) (lf 99740291179273090748661770))) (node (node (lf 1466515) (lf 1876133) (lf 9371954879332323426328) (lf 1466515)) (node (lf 22542605918217) (lf 2040055) (lf 9371981911925203976236) (lf 22542605918217)) (node (lf 1564735) (lf 3359031) (lf 1117018059967332410) (lf 1564735)) (node (lf 16040714443) (lf 100064618692662) (lf 7305658325498614562824) (lf 16040714443)))) (node (node (node (lf 2483134469) (lf 53332287234073) (lf 1035940073541779532) (lf 108863999901766)) (node (lf 19059671052) (lf 109412288176133265261609002) (lf 7114014760) (lf 19059671052)) (node (lf 7449468967) (lf 2105533) (lf 900819988146356278) (lf 7449468967)) (node (lf 1581121) (lf 3539301) (lf 9371972915721065496640) (lf 1581121))) (node (node (lf 1663115) (lf 2089183) (lf 1026904284635398168) (lf 1663115)) (node (lf 15101075609) (lf 1957999) (lf 8264961094718503436332) (lf 15101075609)) (node (lf 864788446912544912) (lf 17249018049) (lf 9150620988537844842550) (lf 864788446912544912)) (node (lf 1876173) (lf 3391869) (lf 1144024264971468872) (lf 1876173))) (node (node (lf 1433759) (lf 15369789603) (lf 7379562404179991855128) (lf 1433759)) (node (lf 1351717) (lf 1007667) (lf 8412634126500250615852) (lf 1351717)) (node (lf 9076653869361651826838) (lf 3391773) (lf 1144024264971190330) (lf 9076653869361651826838)) (node (lf 1679437) (lf 109960223064104) (lf 9372063005305799114848) (lf 1679437))) (node (node (lf 1237015) (lf 15504007335) (lf 94561892663336) (lf 1237015)) (node (lf 58827831877675) (lf 17114783927) (lf 918834384642457654) (lf 58827831877675)) (node (lf 69823350956091) (lf 3522875) (lf 1144050653250650170) (lf 69823350956091)) (node (lf 53331750412365) (lf 105562176487482) (lf 936849886690279432) (lf 53331750412365)))) (node (node (node (lf 1368199) (lf 1818778) (lf 1144037459715145824) (lf 130854232637528)) (node (lf 1564831) (lf 7315742821) (lf 1117002666804314152) (lf 1564831)) (node (lf 16040452267) (lf 14093884496544902529086) (lf 8412634131997808754742) (lf 16040452267)) (node (lf 141300197744817) (lf 3309935) (lf 8265060189303468556360) (lf 141300197744817))) (node (node (lf 112711552868493) (lf 1843297) (lf 7379517368183718068248) (lf 112711552868493)) (node (lf 123158188507288) (lf 17114718415) (lf 900814488306401324) (lf 123158188507288)) (node (lf 3959873587) (lf 3449251) (lf 9372062982216054931510) (lf 3959873587)) (node (lf 1646665) (lf 3506557) (lf 9371954907919625748556) (lf 1646665))) (node (node (lf 3288473613) (lf 1876069) (lf 8265042148516679974936) (lf 3288473613)) (node (lf 125905692565667) (lf 2023543) (lf 8412724198492798189612) (lf 125905692565667)) (node (lf 136902151184537) (lf 3457325) (lf 1117004865827602490) (lf 136902151184537)) (node (lf 1062963875027697804) (lf 918834384642424839) (lf 1144039658134257764) (lf 1062963875027697804))) (node (node (lf 1253401) (lf 127008828350631) (lf 1035922479140667432) (lf 1253401)) (node (lf 1417261) (lf 2039929) (lf 1116992771199549494) (lf 1417261)) (node (lf 106115691372719) (lf 3522881) (lf 900825485704495168) (lf 106115691372719)) (node (lf 14027432137) (lf 136347495383051) (lf 828753601907441700) (lf 14027432137))))))
set_option maxRecDepth 524288 in
private def p11616 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x522017c6a5037e015402980490042007c00186ab0c12185c30e82070592075c30f81db03ca045c139861b034600bc14980fd0c1d1aae01086a5037e015402481c50c2a081c0ed86a78136088a352c02100361a9c35285f5038e185a352c6a500fe02f21e5c2e1063903be07783ca8d4b1a940e383b1011a0f4c354c307075a0e3432846a587621a9410a8217011a0f4a323c1770c8d000600080748d4f070c0e086a58036030c2fc46a385ea0ee2061c00101850d861b083a68d2b036c32d436586ca0c1a201c0db080517be010801f003607040e385ee8c031a2c0a243b98042007410843b1804200741778210817b014402480bc870f0dfc1e443838c760e2a078c0f101de18020f9c1f301390aee19783b884fb0bdc193402f805e0aec1c38382814706b416e406383a2028a013c063004d07263398306829f08cc1c783b106621a541258087029e082c0e4827d05b91a861d3839104c11a7e17e82dc84f70cf413d469d849e0982342c2fd041d0e1617b81830d090766154803b077a0e140ec469b85fa082a34cc17903311a5e1dd86438c7605121dfc2f30c8509061df82408d2b08cc17a820e8d270e041d383068d0f0ab4343469185ca198a347c1470d1b0db41d783008d170e541b4468382d600c401a81310d051a26318865a86130c241d34687806e00c410081de8d0b0ccc1944683855e04321a2c3bd072a0982112c25305b9002600480e2806700dc019823704490cde18783808613192c32d4029827a190200cc0370066088a00ac01500320d14014411b85de0cdc18440cd82360334075468181a6035416e43b7834a0eda1d2c3c3074919fe3148302831b00740c64267849e099a0c6c0210419046608c818c877f0e341df467d84de038a097c25905f60b7201fc12f02d60ad401f810c87f707ac1fd437d8c760df2303c0e90c0d19ee126826287f706ac04e402b80560dd433083fa8cf304ec1b68144842701e417e821280db01b4048467786ea198631d865c84af0bf403c820e84ab0cec18d402d84ae0954009402b805600b4330466d825619b233ac2c100b519ce33481988ccf0c5416783008cc30fec329c13d02d118be3308300852f093c14b432b85ea0caa0cfc0310ccd028e11a821c80e3028c0388090826f046409b819f0c790f16044807c878308bc10e409b80da026c04843b9857e0c921dbc1cb01390ec617a833104660ca2060c0a900f902ae05581230181059609e816481cb03941d5c01103710e861d0818c8747032c07243a182460c9218cc2f50649042e035807c820f042c18c8106873f0c541bf8198865b06a416e42ed865a0bb21c7c33105ea08cc192415780d6022403a415182a20b6c0ab434d8c5e083a1a1c30b068500a6014834c86430c3c1d1429b861e0f12012c30b0641006600c802485330c3414c4297861a0a6a14ac30d052d073e1868294807b00a401e402f805e073a18ec30b06390596187816482d30c3c0b44167861e059a18fc30b063d0c8e185832286a70eac1a9438187720eda1abc3b906ad011e1d8804686ff0e041bf437787020dda1b6c38106d90d761c0835c871b0e3c1c6435b871e0d6a1cec3a107390e161d08384872b0e841ca4387870e0e7a18ac3c106290efe1df8314876f0edc18a43bd877a0c521ddc3bb062907561778308808b00c402241bd806e0752075c01f01d503f601a80fc81f700d407d409d804206f203ec01d00f9010e0188042812300cc0484087813a00740438652820b04141afc36907420d7a338c16b021119be14781608c5b00d431640278036009a0f4c1e9059919b6099805a8ccf019402d434d802a00f2023c34d008d195601a8654869f0d3c023434b806a199a1a2c34506950d861dc83608cd704940cd437387720dca1b2c3a707720d9432e466987520df2333c0cd023603f2332c3a7031d198e1818661862a0e9c1dc83b68c9304f432481468cbf0ecc0a3464986da0e041d7818e86e319241b843a987560ea232ec13d028d196e09e8144878b04fc0be816687870f141e18646874704f432d434587460d1232dc14501a2059a32cc3c506e1195e0a283b38c9a0c0a1b0c36502890d261d9834882530d8409443438686191a020c0310081195606380fc8ca701ac03e40f9806a03e21ccc3c707720e6207cc11d01f10d86023836107620d321dac01101c10d0e1e1834303230ed418a418f85c20c0a02bc19100ae063a321c32f057a0c9a068c64306e1033e06780d105b9194611482408c9f01e40aa464785c2191a326c3a70c970ee41b24389862a090c1c483b685e30bc419b815d06110c16170830486430ba4190464986860de40cc436f878a0dba1c4c3b90711191e185832086cf0b94181433f86ce066419f837c8c8b0f0c321c3c506c519060a38631862a18c41b3463f8276051a31ec2ad06350d5610182cc86830d041aa463b87560d9a31cc135025a016a260c16b098118de043863580d601d2319c33304f705ac18d427584ea09ec16e4393862a0e4c318c3ab0775032e06480cb05b918be17c820d004207ac0de40c3811a01d2060c1f500b502fe02480510181012e061804b017d0bb6176830883cf083c10682f90393079c01081c9034a06f2316c11f01f118ae18182630c530e9c1c8c3b90721189e1e283c28c4b0854183462385ca0c12310c2d30289) (ReplayFast.packedGroup 6 0xe5c16983c48123003c1118091043911b6189827c863308dc18c446b84520e02234c2a504b10ece17283b30c3510b6351862b09bd0b6616c8144882f0a9c20b4393853e0e4a213c2e50ce5108e11d82ba883703dc0b4419381b6064a20bc0dd04b108f61418469086a0a1c236823d04fb036c12c423d850611a414f846a82970bd411e832881d303a40a540b385c20a9c35540ad815a060c13e80b3057d104617e80790421102e26280db08ed1026170866487e7047c07e4387870e1a620b3c0db01b212e2005c00b0371029e09f81668123029c04843ef855e19c212cc3ef05a209621f7c64506050906114824087b708ac1a943cf8cee059a002c005017d0b1613c83870bd508fe0b8823e852b182c1e7423f827a059a0a5c13f02950126047829a800b001417782fd07ea04ec11f82f5085e0c2c2fa81b30836089c0da8427054a1902002c2f505f20bf411f8003000a10b41f5840d061606cc20b8227036a108c1528600800b000c17a829508220c2c17e83dd047e0b1420482270c02102400281b900920a7415483db02d6010c13786c8858b000c0db840b011a0a9c14e80bd07b50a5617e81b3036a183c1f0860b07cd070e14f829480bf0a7c34e401780be005a091c2f3058a0c9a04fc23305ea0cc41f983ef064a01a60e182bb0246027c02d8069049519ce3398302857f0afc33a46d3830e061402d437d86fa17aa368c07b04221b3e0f8820e8c0b04f40bb833e825715f415c857e81c3043c088812b01f9031607080c50c090c7e0bb831f0cb5040e07b81028d9708bc10f4037806e1b2a366c3230d3d1b2e0d380128d9304c408845ff8552128a19fc33f02890b1e09182c683e307c404e45eb82ee066217dc2fb06460b72286c6c90a1903c60bb84f481db03b42f580f10bfd17c606c865a829b0534108432382820c8a0a8c01f00a60542027c04d009e0b1a076c0ed0be10c8e0a18012863b0c7419182e70ae605dc2cc45ed844e17b2286c54902fa14322f6c1f9048d03b607980ed0bd9193e17e814305b9181617e864e8be3181407885f08d9305e40bb84fe861304f409d84f883270c240c74151803a01440c9815081830844060820a8d57037435546c781ba13b2300c13b0c81096630082628203096408045c1854e17021d2c2e10749170606e85c08d8b18ec0a44267853e099a361c2a7053e13c2360c32f06511afe19783268c530cbc13e411580c204540944267860218a4133465381ba194a14ac24f05290e4e18683928d7b06641bec37d028d0d4632583508d2f037434b44db81b2126a128c25109b5199e185830d0bcd16f60f681bc89c3199c1b6814505ae0b4c31741e783ce0a8415184d483cf16f415484e0810f021c0f3453985c20b9417185388ccf0ebc33346bb834e06f235cc0d902891ade06580e08d6b036c24046b381b2186a358c38106f6066a357c2e105ca14f2356c693059e0b5c34746ab8c8a063a300c2d30c011a961f2830686bb18fc25d435986b20d7431d831505ae051a04ac2290129139e15384e68d47037406d847a89cf0374273425b85f6096c16e402380460212350c1a703711a36292867f85ca0952315c0d909510d8631582d306c116ee114822b0b7519ee114822b0b7d0e0e15783828cf30b8c3314665853e19fc34e466185420d4a1ccc1cf073219821c9c3930d3918861b686208cc30ae4173831c8ca7036c2414645874e192c0a282d90c55089617e82248c3f0804125461d8c3a0da40a2461d849e0e54131461b827605122e0c01b0629094614f861a839f094415c81ce89cf19e418a44db89ce0a9c15284da89cf139c15485c08c370a8c15084d68c33000c1ee461785a60c0a12ec179083906b60d6825c8c2b0b8c181460f85c60952306c0db0cf5182e152808c835706ac0f581bc8c13036c186824f053e0e4c131460384a60be416e45fd8cba051c09d84fa8b4b04ec27e446188c2169410d846888c3085410c84608bf30bd416e45f7800610422fac003081d10060018400852f0a7c14b45ef861e00a220fc66107350c7e322831e86c30d84183441d867e18fa1a9c30b06a5090e1c083bb074e18ec121830287cb01541d340d18ca6034432d43a5874a0c021e2c36d028d081e1038622870704c4077435387021992164c2e10c550a4e18581d985c218ba017c22b03b1005e00b802e829f0bd40a7427982f20092139c333030609f20f9c00d01c5079617a82370415071611b821e83870cc4194418d814e01b2080c25b002503be19d82cc818709e40f940bb80d605341e2408d85c609343508302810301fc0288049017500f60bb81c0805f040401e401b86da0522001c003045a0632001c01b000607140e1827301861872001c01b00420074001802f03ca0a4c0e386150bfa19f40408603011a03ba149c0210186185a017c02f049200840618618803709cc061801a83830e940c7401b8042006c2fa85f9038217da139c02f0492063212ac3b30c7d0916346865c84870b4c0a3402f805e08fe1d8841d0d460ee420f82fd031e0f94103c3a70c9618fa0f2c021003e18342f7860a805f08fc01741a3849e0a7c131402f805e1a941d881a3042a0ee417e822907ea090c1c1863e8347006c122838b07520d4c04281a3011a17e20d1c62507a502f60b58254805f00bc04680bc822f0be41dc40558c96)) (q (ReplayFast.packedGroup 6 0x5dc01e406387160ea4312404986da0ebc1b3403d833219a40c74039853e15fa01bc2ff02c100a617e80210421005618b80150d9601c411783c1041e092c10682f9040a0fea00ac16b00c6005401b82fd005200e401e822906a500f601c816b002a018c01b82fd00520be401e85450a0e17bc024822b00ee030c2c2403d86160df42b284f90c0208ac2ac81b7011a158a01cc16b002a018c01b82fd0052055401c856b0b2214b40b88426807300dc17e816b02aa005403182df005208a42f782550a0100a60aa80290bae16742bb853f04520242014c50d005215a42c7852b06120b14116821f011e0f3a014c50d061600e4014854880730c2c3384037807a063410f806302d60054045803702aa0a0403a806b00de084401c80830ad60c3c32e813d0c9619041bd867b033206cc0b7817103e2076c296408384521ab410c85ef08a900e62c8845b04520864356403782d600540c68223043e00f411c823502aa00640398005006e022434080cb00721644041854a81230c3c0b8839e807300e42b580bb0a5900e61148359012e00e4083408b82aa175c2bb8083845217ba01ec18d043e08b4111806302d6005407f803d01060244002808b01460224052837d09fd028e03a806b04220c2c114837d07fa0ffc229821707020eec1c48555073e0dec1e3863b036a06ec0bd819b059a05242b780db0229022e1be85688113158410481a700320c8c3668073011604040d980a30111024600a8063043e08b4185837d0481020e2c78549061600a61148028807b020c01e830b031a087c116822302d6005400c809107ee08a41a1860102de13cc0f182190ac211340d38209064615c406781588123020c09e8229061600543204083807a0b840b58545048a05ac01e818d00ef151410f822d0446069c03b8561039615e4045821b08b101de09e8507028e05f41e18362807b09dc114818d043e08b401e818d043e08b403b8425038101de0c6821f045a018c0b580150446073413b822b0ab2159c1cc85650366153404882e10116096c228821b06021a3c1d6813906820894041816300ee06b213bc01506a506360c683b4848309042b4421d845215620f5c2290ad1078e114829280c7018c18b82ef03aa0a140d086a700fa07ac0dd83b680c70a1c031414d827a036c0f14063862e0a3c0318091013a0682051c2fd0b7a06ac0a680a283bb0bfc14841db84fe0562024c2e902fa0e94180822d074e087c1b98048838f08bc10540c380e2023c048817d05360ddc1e48025045a087419680c282ab08dc1e581c4817704ec0b886bc814b08b413c4015862e02ec0d9801503421a9c14383fa802b071c05280bb0366024400a808b05fa076c03a806b00de09fc0aa41db8ac200520e3c0bb03660d3414840a5817606cc0488015011605ac0b1408b8ae2015e20886a704b60fea00ac16b02c205ac00a807f04ed005605d816b06560d3418b80a50d4e015c0d980ff05ba026c0ed81dd002a108c14f808b038e0ca435782150d1e09142d243298a1a179a0e3c5d5095618ac2e9408b8afe03c42db40158c2618442fd808b0be6071c00a42dd82d609de04d804a814b08dc0e282f5065202941d041ad85ba055413b81ac81770d34195816b062e02ea083c66d020d02ee05d86a70d42072c2b081a10abe148c2a141a185de06840ea456185fa104431a82108a87163432485428a47148c2b0825d09ed148e09e86490cbe0b94291455f8abe162c1be85ca869b06d40d881b7069a1a9a2b8c0190a8f026c00281d286571a9c19581d7036a06c41a6c5bd0187030c10f4285836a0bbc0ea81b10d4e055c142834d03e20842211c5470ae10fbe10f821d00e206ac10643cb85ea0ed6038820e8657075c35386a1076a08d419543b5843e01c4196c1cb0419026e04d86ca8657075c35d86a6863b0b6c19641d380e6004a048c1d30121040e151810286330cec31742eb82620fba132c2af04c90b6617a8422859b0f2c18e40e1855e03820f1c29f0c3904560f1811484cb05ac364425b8282096a105c3390c3d079610c86a8837308dc0f281ab043903a617580e882330af413940b5811e088a057c201055a0ce405780b5057e0c9419582cd05ee04620d4c6690bd506860ab821082a705ac19d81a082430aa423540eb845e1b2c1e081a7018701c41a64087810e092a060c21100d6030205dc1e501860c62044c15302aa0484075407d8372003c0d481a504160844054808900fa02ec34f424d849a0992062c3b506460312131c2a701ba0e4432582d904c51a2e1bf85ea8ceb1b4c02e82be85870b0c192465785c6195a1d0c3a106510b560b8817d0b0509861dd82d504c119ce15282a10bbd18be0b582af0635019603280428c470bd435f426581b609940a44597861e18ba1dcc3390635099634582648503003c03a41a182620682002c0050771011e0f08099008d03ae06780ea81870694061427f84fe0a0416e432d8d0203f215dc32d0025030e0e580c283d30cbc02d82bf03d20aea26ec2a7054a13722b8c5330b2e05c42b845478c4614240be85468c4705e40bb84fa8297188c299405d865e052a00ac05d002910960bb817909f103c60bc80f0870f0a94150842484f30e1c13c467184520e7a1bec13d06f91916114830f0d6118ae06d83e5031d137e18682a104560e021e2c05f0cca) (ReplayFast.packedGroup 6 0xf609780cf0159005e17b86c0800319fc000850b002e027c29e818f075e0dfc2f584fc802f00f40eb867f000214a42858017042a06cc28b401784520fb41f8830703920eb41d7838d06fe091c328819b03c2018404c8113069e0d2400b403d800219fc2948521007a011c1468516808f085403185ec807b000433f85210a5214bc152822906a606e429e4001800203ac0234001807a011c33f83c507d20004299818f074e0e440ed403d8cfe011c0f6830d04860a7c025867f07d214240468533084600f2023c097036e011a04bc0970cfe0f140f14097808e06dc023867f012e049c1c98524824f08540d1829f0366144a04bc30d060e0e9c3258693053e17f2023c67f03a619fc0fe8047061a090c150851d042a0a3428740478cfe0c34349830705420eb41d785050a3a0f8c1ef838d06fe19440cc819b048e12240898127008e0d1c00bc307074e0d5c3528017012d07f633f81d30cfe07b60f681a382aa068a0f6c29f0542147a0ddc303074e0ea41c88260821f0c3c3484035806a00c408740af845e0fba048c2db07e60244193408d846202ba037c30d03f9012e025806f0cfe112410d8517036606ec29081b50a6a182c297406f8cfe01bc186804b011a06dc22082a10456198c1a982e30896111c0a781ed036a10fa046c67f00de111433282e10896053c2218229072501be0258219043619fc04681b7040a053c0da851b00de19842874205836a1442046c04b0432086c33f808d029e081428984090a3508160a781b3037614e41818665074e137c28f41a386a60e4c299408d8a4a144414f81bb011a149a025c04b040e1124248820b0a1504ce06d861a8097081c0258307074e137c2208133036e1112099c2050861012e1048207009604cc0d1820b860e0ebc1bf83ad06820e9c325819b010b02140a441a3861a11d415180eb041504ce0998307074e0ebc1c8837f041a059c0d1866b09710836246841708e904ce24282050a11012e02580f3855e04ca042c0f30109082e101848a8413081c1b284f2840b093c14f80db06c104ce00a83b882130a8423c404d855e0134099831d0211014e0298108840708a434941db80be071c0ed40eb836a03aa0fec2a308d50476156811c80030bd400041bd82aa16ba0b1c30f0d1101b635381bd00b201b40b141f5845212da0f6c215043608f20f4c22b0b85078e114852483bf08ac25241db8456147a0cfc33d033d0756187830d092d06ee17c81bb0181074e114822b0a39070e1158229094507060e084b9053e12ea0e0c2a3054e14ba0d6c2a30bbd06ae15184a6834308ac2c3419f845e021a0cac19509920a84267419585460aa42d04193856a0c6a0c8c06702190636187830d098d06260c482c10c51062e0d8818a82a30f040d581508317094c056417b80ea05de17e86d080b7016c34f4171840607f401040f1861e03c20b1c21f03da1a9a01dc4eb0076170a0b0c1af0a8d055e1c281f504e50006119800082a308bc34d40018662000207ec30b061a177a078c30d0ad9029e0dd841080df08ac287403982aa000c01c85b90b5a14642aa806f0136169c1148319004a1344153819080df00e42aa8155014e16e201cc03901e201bc04d80fd004a0d8c31f40fd8006153c07e84e7063212fa037c0f105ca055400185af013616a411481610cc500e60aa806f02a2055c04d803d0af615e4114803906a5055e0aa815682c30a7c2db4157883a160a0a8c15500de000c28d851309ea140c0a885110ce20a7c28b41518bd60dec1bc86270c8e08b4105850f054a08ac19b4139854a0f6a078c1550a36144c07884f4814f14640a88580804b05f43138659004a08b409c80a682a309e4041822d0273023c10f40f18326121a037c06f0a0601bc16a854080df01bc0b880f10a3504d614085bc81f71a0407d411d826a0d5205ac1cd016902ae19780aa822f08a43314115855e0cbc00a831a820f03dc0e1400180020c92080c2290a2103f6114854c817308ac114859e81170bd411d82c2810302e4040406985b2022a000c00100d101c60008070818b000406240af800202ba067c0010201022e000808a8187000415d40bf800207a2056c00105f500b6000802c8157000405640a580021b4a040c001057d016e000832280a7000433640518002067a01bc001015500a600086388043000402d40138002004a00fc2370709007607e83f3023a0c9a002c2a7053e133a001c30f061a154a000c005000202dc0148003003a007c1d8840e803b19bc00e401f806e0076028801f010200741e981b3022e06d41e6829507a10076010841100a60144010801d036a06cc108811705be197c09d83e707c2182c1f54053817e007c052814f018610bc12e83f480a30144014c01d0051014600183dd003e19fc2fa401f803e0bb40a8401f814a014c028828f05da06540678287003e05e42fb401f8006007c206860707ad033e147861881870084109823302a102962008289080a0294203828d07aa100c32b813d07ed0296147840081470b8c172848e8123047418e405d83160172045c6750da6188a03ec335050e01f2034c33100d1010602081de81131b0c27482a30bb901f6147828b05de06840ea815700fa06bc367408382e20dc411f40238cba0d4410b802280ef104412b81a503e101c620881a503a501be078855680d7))) (q (q (ReplayFast.packedGroup 6 0x1564152849301b609a400dc01b072d008e06d8492803b04c4157816b0306055c1c282f70312028400e80668043005408840178ae600842cc8017017614da00bc049002e08a401b40178bc6013c2e282a1009203fc01185e5004216641878429005603cc2e886710c8a0c540b7817302ea0db400b822d071207e40fb81fb0b6204a414686950bb1013e02480230bca0cbc031404989da00842cc84b1014e178a01bc0f30ba1008e010837d0b31008618c80370b8a00840db85d8804315cc01085370046178a01bc037061e15ca01bc4ed055201242e882290c6213b401080370a6d012627685e30ae603dc010853702761b2c0478169008303b41ba403f85520eea01bc6b30961008e27680f702761b1c32183750736020408540218ae600842e2831909da0aa404c830f0c620c642768573027a0352010c4b10ae6178c01b84ed01ee0a8c010802301b217c40688369011e0e7414c81cd044500de15a80bc8047178c15b803709da054c1c1820103fe174401185b0806f15cc15180f7006e0364258403782c6034432d8093020900860bf81810306012421582ad02e2008401b804501de067409b4037809e0b1c0f7804080430604215817f02e205bc2b9803f05d60e0c01080d7006e07bc190808f044101262b980f5009205bc33b816480930bf41568049025a047c077820103fe17442d8802302a603ea011c57302b612c4011847280930d2c18e863702b1007619d834b031201240ab8385003a02340ac80a9018e014413240d58d7212c2069c1ad09d502d618a86210cc502c60be80e8814f049406c810306be17c2048c0df002501ae0db807680d308a4256406780a20432008c01101c500ee073803a80bb01740004063802a064a02ec06300ba01ac14f8067014e0ad4319809105ca14b41148068814f019c035829f082e024417281f500d10246332806a810302d414b406780ba019c15a827a80cf053c033406b80c6017403582b50c6614f4357825480d7105c25d86b50765019e03180670ca60eca033c4170979018e18c818f074e192c023841706b900a610080b10d0e0ab402280ef00820744014405d80ba014c06b8259053e0ecc290405d80a6035c234405380ba01dc04880630b86020405385bb082a019c17b829d04a200540294063807601dc048805d0b0e01dc0c781a90ab50176048807700ba029c2dd806680bb034c01d800105fa024403b829d05420e1c128801501aa01ac031805385b20cbc02e805280d701ac2b640d5829e177c324856c81a700ec03b80910342164c055c2a100cd0246053809104fa070c03440918122020403b829d053e02ac12884190b920cbc17b801500ba0b6402940ab853e024401d818f075e0dfc07c40a780960202048c22b054a01a2040c03b000101a60dd82d1059e0d12033c243059e0482024c0d30121011619d811c807700ec02282eb00920b041f9831d01aa17e2024c2650d060e0c0338068808b00ec03b80a70092020408c8251008a070c0ea84170cf211fa024c081014e01dc0248127038602aa024c04904f902ae20b8477021e11d2024c13300920542053c03b00ee02040538385045a046407883d90156044a078c5bb04a203c4331831505a60b8c1b686b909c9029e03b80810b76029c0938495021e1232053c0770b76029c172851f0972059c27d82a902c5029e03b82510b76198c08480a68103020401d40a7861e1312031c67b0b8603f42e7867304061a443318215043214cc17181bd08e2029c2ed403b863201dc01d812f00c6105c13e8482825f00ec03b80b3027211e4022c25104f900ee03b812f03d200ec27584af01b2018c02285e9048504be03b813f031e0e9c32582e1061604bc33181df01b20522097c1270be204ba09fc4d704a20f6a099c13302a1049e09f8126826b00640c540f98b1217ac2ae40bf85960c6a029c0f900a501de1468076810f085404340b9836205dc02d4087843611ba02dc1b100b501b635381a700d901de1418087014601dc04340a3850205ea040c38f00320202043c28d010e00040328264810f021c0518283026a02fc05c8109059e0b8c17281d30309042618183a70c961acc35c81d305ae198a05fc00105560cec09a8109060e0e9c05f818d04520cdc260831a831b04d408480bf044e04d4084818d0d2502fe141808709aa066411580be821304d405180870211066617182e50a4d0426183864d021104d609a8195010e08540f3413581460c1c1d3864b026a0a0c0cc84d90c1e12d20ccc2a10cfe12ea09ac2a90d6617c427b40b9826a085400180b90d2212ca09ac67f096d042606c86b303a61382051c0870506028c0e181090cc6048616b865e82130a0c0518303074e021c09a812102121202090c311024206aa09ac5ff08f5021e00080b700020cf409a8249010d04d6000833d049604d4353408181620202088c2b3022106163488527042a1452076c63b0c7d033606680ec82a30a9415384b4827f0a941538478825f156c15484c4824f11f415484a4824708ac10e4113886e0794254410b827e106a07cc6810039033e1998185024502fe2cb84c2815b08a42e9409f8452173204cc22b0b89025e187830d0ae9023631680f9064d018e26e85c3055213aa02cc20f00b2042a030c185017d017e158831a80b700b402d404b838e0542023c39100bd) (ReplayFast.packedGroup 6 0x14ea008c0010bad003e0008574801700042f340098632000e00084f10aea000c006808901ba026c00080ad02c5000e00080eb051a174c00181b7000213c400286670b8e07e40174005869a00042ba813d012e003408a84f1029e02b400240018012007c0004009801e000600a80110016006400a80090366004c000400b802a00641a9801b0c92002a00cc009003608a4115801d003202bc2dd4019831e0e9c3258015038e006200ec5c3038e173a009c0130752006c07e80d3077500560038014801715b415184c48013045400e82f700121adc005401f8056004a007c28d001d006e02e8007082e097c02e8013074e192c00d865d0815006e02e83e5002500560288000801b00342b7809f002a17ba006c00d0ade19741b18025009614c200ac13d028e0dac1ad85cd012a023c0e285e101120df418c8594801f0d34000c00100ba003c004819f08c200541d3864b0cba081c27d4015860a052a007c0b7001201740078319040e14cc0e081e301fa0762007c05d001e000c10a81c70d19003e18c803a800b0a9c34b4003801e000c002801b002a0bc42be401b8036000c00a85508037000c002828b02aa009c02486950c960dec2f582870b65003e002828700061454007857d003e009c0aa85b3009204ec0bc80db067d000e007800305ce006c010800500920a2c01380db0c1215fc18f85528043001414580270092000c13882b90256154c06d86048007001402381550b6e006c001829f077a0e543068048803f0a2c002401b8626001414580270092183406d801a802b0a1c002400f80ae001600f8005002a0104001805d02aa004c1d383af07020a7c00785b7004602dc2bf868b0aa5005600f803301d6001600f80150cfe00140038100800b005400f800500260e9c325802d00420522002c0050051005600f8015000a009c001802900260e9c1c081b7032900a600f8001032e19fc0144005803e000c02e8013075200c41dd8007000900c6018801e8067009c018c46d006d00b611484ca805300b400485028043036401b401f803e03ac2d38229002a134402480d90aaa058c15185b4803f00542688003004e007c2e082290456169c2d1833902da18f200fc01509a2009c06e80030b821b14114822b073615542d385a300520adc08385b4802b00540038038803b0004004c34d00a2002200cc42d003900260ee801f077e006415e80cf05e6014c01d865502d60abc09883830322002200fc1dd00320af4179833301160ccc19380450149005613781b700ca0acc00a80bf0041004e00981c7003e004c075800701ca014a00fc289003e004c075830305c6063c2ed830305c6063c20b800709dd007e0a780138062007c0188307031e00d4003803d0066004c0438023043216a201ec03506060b8c0c781bf051200f2018c30706060b3c0c78031000e00d40db806b01ae010c10a84e30b7e19ec02a803e808700c401a830305c6063c01e8031026a00d201ec28d0b6500d6003830706060b8c0c78035042a00f414484ef082e176a01ec027082e134a01ac5cf082e138a019c421042a104a018c00700660c0c16f83a300170cbc0b6800a8027056c062806a801f01fc007401181ce014a006c1550bc1002e31e80528013061c09882af00c1001e0038011001a0bf4065800903e6030a003c00f0822072c003800f00220eac0058070800f003c03c81b3056a005401a800d05fa084434281a503e2001c01e40118566003400a869f0c0609b401a804e801f001c03a400d8282050c00680310026016c00881af002a0134021400d802a050433e80e0800f0164003807b05fa050c10882750145001e0078007001a151a02cc07b05fa072c1084033806609ac327805a80af0a1c08d815f05e20bbc14780c1050202740f88058803b196c00e4055875218ec30b814480a306cc036402388c6113c0118027029a0142011c28b08ca0144011815508cd008e0c782e1074e015422b833b0046117c0758027053e093c06d82c88047137c22e8003022e01bc14f843d0046009a02ac18f0352113a028c07d00a210dc21d83c508710146075828b086a06dc2198227087602ac21c404f836a02e2024c07d006d011e1458026806f000c24f80370932127415080530456035c05a404181d6009a01bc03702aa128201bc037036e009a01bc49f031e0e9c023849c805b146c013828b0a32063c015c3a70c9601ac06b8148804f153c0de802706fa15ea013c02d004e196c1b1836f05e200b40de8513093602c414385aa804f00ac0de80270a2605f406b82eb01ea01040b2402781ae057424d828701b21334098826505d6009c066402d837a19242d6402b89b61332011c16b00bd007600e828f0ad200ac2b18023003a1854144856480570a3400ec01d005a15a401580d700d500ae0168569005600dc2b282e307ca0c0201bc283003900ae0158569005b0a2c00e402b803a15341fc821b08a206dc2ac8077024601cc01681b10122151c26180c9055217e41a9856a803b0fe42b1802b006e15a402e801d08a2015c0b04023874e008c02a401d8a9a00dc2b4821b003a151418383a7075e0dfc1d683410c96066c0428492803b00dc2b4854d0436158c02e849301b60124261801d0ad60b841338566809302cc131856b074e046418082e30ac900de1438563092609342b2402b8ac6)) (q (ReplayFast.packedGroup 2 0xd3400280008007000c05781c700070024001800706260a0c00c86a7002e073420f81ce8013000400c801b029a000a003c15504520042002c3930007000c002800700250016002800b0012005413c822d043e003c04780828003000400640178002005a00dc00100d1006600081ea802b00042cd40138002) (ReplayFast.packedGroup 0 0x3e800300fa))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok11616 : (runProg 5 (evenMask 217) (s11616,get4 s11616 0) p11616).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  intro h14 h26 h28 h30 h64 h78 h80 h84 h90 h93 h106 h107 h108 h109 h116 h117 h120
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u105 := (R u121 (R u107 (R u106 Z2112 106) 107) 121)
  have u110 := (R u126 (R u109 (R u106 Z2380 106) 109) 126)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have u98 := (R (R (R (R u106 (R Z2183 u105 105) 106) u108 108) u110 110) u122 122)
  have u74 := (R (R (R (R u106 (R Z2185 u105 105) 106) u108 108) u110 110) u122 122)
  have u66 := (R u98 (R u74 (R u65 Z70 65) 74) 98)
  have u10 := (R u74 Z440 74)
  have u34 := (R u98 Z1712 98)
  have good : Claims4 f s11616 := ⟨⟨⟨⟨⟨(R u65 Z25 65),(R u120 Z2070 120),Z4422,(R Z7512 u28 28)⟩,⟨Z555,Z2659,(R (R Z5069 u84 84) u117 117),Z555⟩,⟨Z1088,(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z5430 u93 93),Z1088⟩,⟨Z1585,Z3620,Z5596,Z1585⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R u109 Z2345 109) u110 110) u125 125),Z4672,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u80 (R u71 Z740 71) 80),(R u62 Z2780 62),(R Z5137 u84 84),(R u80 (R u71 Z740 71) 80)⟩,⟨(R u71 Z1172 71),(R Z3234 u64 64),(R Z5460 u117 117),(R u71 Z1172 71)⟩,⟨Z1654,Z3830,(R Z5659 u117 117),Z1654⟩⟩,⟨⟨(R (R Z294 u66 66) u78 78),(R (R Z2477 u16 16) u64 64),Z4802,(R (R Z294 u66 66) u78 78)⟩,⟨(R u80 (R Z808 u78 78) 80),(R u120 Z2860 120),(R Z5224 u93 93),(R u80 (R Z808 u78 78) 80)⟩,⟨(R u121 Z1276 121),Z3337,(R Z5509 u93 93),(R u121 Z1276 121)⟩,⟨Z1823,Z3879,(R Z5739 u117 117),Z1823⟩⟩,⟨⟨(R u7 Z344 7),(R (R (R Z2581 u34 34) u52 52) u58 58),Z4843,(R u7 Z344 7)⟩,⟨(R (R (R Z911 u66 66) u84 84) u90 90),(R u57 Z3019 57),(R Z5294 u117 117),(R (R (R Z911 u66 66) u84 84) u90 90)⟩,⟨(R (R Z1442 u84 84) u90 90),Z3545,(R Z5541 u93 93),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u7 Z1986 7),Z4326,Z5862,(R u7 Z1986 7)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u107 Z2233 107),Z4470,(R (R Z7593 u28 28) u108 108)⟩,⟨(R u74 Z575 74),(R u120 (R u116 Z2698 116) 120),(R Z5091 u84 84),(R u74 Z575 74)⟩,⟨Z1124,(R (R Z3120 u108 108) u122 122),Z5437,Z1124⟩,⟨Z1597,Z3759,(R Z5604 u117 117),Z1597⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R u62 (R u14 Z2364 14) 62),Z4701,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z749 71),(R u62 Z2792 62),(R Z5172 u84 84),(R u71 Z749 71)⟩,⟨(R Z1205 u56 56),(R Z3260 u125 125),(R Z5490 u117 117),(R Z1205 u56 56)⟩,⟨(R u98 (R u65 Z1695 65) 98),Z3860,Z5692,(R u98 (R u65 Z1695 65) 98)⟩⟩,⟨⟨(R u71 Z319 71),(R u80 Z2489 80),(R Z4809 u117 117),(R u71 Z319 71)⟩,⟨(R u65 Z845 65),(R u120 (R u116 Z2910 116) 120),Z5247,(R u65 Z845 65)⟩,⟨(R (R (R (R u26 (R Z1314 u10 10) 26) u28 28) u30 30) u58 58),Z3373,(R Z5519 u93 93),(R (R (R (R u26 (R Z1314 u10 10) 26) u28 28) u30 30) u58 58)⟩,⟨(R u98 Z1845 98),Z3886,(R Z5749 u117 117),(R u98 Z1845 98)⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R (R (R Z2586 u34 34) u52 52) u58 58),Z4883,(R u80 (R u71 Z369 71) 80)⟩,⟨Z926,(R u57 Z3031 57),Z5301,Z926⟩,⟨(R Z1472 u30 30),Z3568,(R Z5570 u93 93),(R Z1472 u30 30)⟩,⟨(R u71 Z2012 71),Z4348,Z6047,(R u71 Z2012 71)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R u107 (R Z2239 u105 105) 107) u108 108),Z4510,(R Z7736 u28 28)⟩,⟨(R (R Z646 u78 78) u93 93),(R u116 (R Z2716 u84 84) 116),(R (R Z5098 u84 84) u117 117),(R (R Z646 u78 78) u93 93)⟩,⟨Z1128,(R u62 Z3181 62),Z5447,Z1128⟩,⟨(R Z1602 u93 93),Z3776,Z5637,(R Z1602 u93 93)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R u109 Z2430 109),(R Z4753 u84 84),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u80 Z794 80),(R u126 Z2815 126),(R Z5185 u84 84),(R u80 Z794 80)⟩,⟨(R u120 Z1223 120),(R u126 Z3293 126),Z5497,(R u120 Z1223 120)⟩,⟨(R u106 (R u98 Z1746 98) 106),Z3866,Z5700,(R u106 (R u98 Z1746 98) 106)⟩⟩,⟨⟨(R u71 Z327 71),(R u57 Z2518 57),(R Z4819 u93 93),(R u71 Z327 71)⟩,⟨(R u65 Z853 65),(R u57 Z2939 57),Z5256,(R u65 Z853 65)⟩,⟨Z1388,Z3433,(R Z5527 u93 93),Z1388⟩,⟨(R u109 Z1899 109),Z4030,Z5845,(R u109 Z1899 109)⟩⟩,⟨⟨(R u65 Z424 65),Z2613,Z4893,(R u65 Z424 65)⟩,⟨Z976,(R u121 Z3048 121),(R Z5308 u117 117),Z976⟩,⟨Z1554,Z3589,(R Z5576 u93 93),Z1554⟩,⟨(R u71 Z2021 71),(R Z4355 u117 117),(R Z6829 u28 28),(R u71 Z2021 71)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2261,(R Z4540 u117 117),(R Z7751 u28 28)⟩,⟨(R u7 Z725 7),Z2743,(R Z5127 u84 84),(R u7 Z725 7)⟩,⟨(R u71 Z1163 71),(R u126 Z3208 126),Z5452,(R u71 Z1163 71)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),Z3803,Z5645,(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩⟩,⟨⟨Z247,(R u109 (R u107 Z2440 107) 109),(R (R Z4764 u84 84) u117 117),Z247⟩,⟨(R u80 Z804 80),Z2836,Z5216,(R u80 Z804 80)⟩,⟨Z1235,(R u126 (R u120 Z3304 120) 126),Z5502,Z1235⟩,⟨(R u98 (R Z1761 u66 66) 98),Z3875,Z5707,(R u98 (R Z1761 u66 66) 98)⟩⟩,⟨⟨(R u71 Z331 71),(R u121 Z2547 121),Z4831,(R u71 Z331 71)⟩,⟨(R u26 Z875 26),(R u57 Z2946 57),Z5263,(R u26 Z875 26)⟩,⟨Z1393,Z3454,(R Z5535 u93 93),Z1393⟩,⟨(R Z1950 u34 34),(R Z4168 u84 84),Z5855,(R Z1950 u34 34)⟩⟩,⟨⟨(R u107 Z529 107),(R u116 Z2645 116),(R Z5062 u84 84),(R u107 Z529 107)⟩,⟨(R (R Z1073 u93 93) u117 117),(R u121 (R u107 Z3058 107) 121),(R Z5424 u93 93),(R (R Z1073 u93 93) u117 117)⟩,⟨Z1560,Z3614,Z5591,Z1560⟩,⟨Z2041,(R Z4396 u93 93),(R (R Z6844 u28 28) u108 108),Z2041⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u120 Z2072 120),Z4446,Z7547⟩,⟨(R (R (R Z569 u10 10) u16 16) u28 28),(R u120 (R u116 Z2693 116) 120),(R Z5072 u84 84),(R (R (R Z569 u10 10) u16 16) u28 28)⟩,⟨(R Z1098 u30 30),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z5431,(R Z1098 u30 30)⟩,⟨Z1586,Z3668,Z5597,Z1586⟩⟩,⟨⟨Z161,(R (R (R u109 (R Z2346 u105 105) 109) u110 110) u125 125),Z4674,Z161⟩,⟨(R u71 Z742 71),(R u62 Z2781 62),(R Z5141 u84 84),(R u71 Z742 71)⟩,⟨(R u71 Z1175 71),(R Z3235 u64 64),Z5463,(R u71 Z1175 71)⟩,⟨(R u1 Z1672 1),Z3854,Z5661,(R u1 Z1672 1)⟩⟩,⟨⟨(R (R Z295 u66 66) u78 78),(R (R Z2478 u16 16) u64 64),Z4806,(R (R Z295 u66 66) u78 78)⟩,⟨(R u80 (R Z810 u78 78) 80),Z2868,(R Z5228 u93 93),(R u80 (R Z810 u78 78) 80)⟩,⟨(R u121 Z1277 121),Z3341,(R Z5510 u93 93),(R u121 Z1277 121)⟩,⟨Z1825,Z3880,Z5742,Z1825⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z2582 u52 52) u58 58),(R Z4845 u117 117),(R u71 Z361 71)⟩,⟨(R (R (R Z914 u66 66) u84 84) u90 90),(R u57 Z3020 57),Z5297,(R (R (R Z914 u66 66) u84 84) u90 90)⟩,⟨(R (R Z1446 u84 84) u90 90),Z3563,(R Z5566 u93 93),(R (R Z1446 u84 84) u90 90)⟩,⟨(R u7 Z1987 7),Z4327,(R Z5864 u117 117),(R u7 Z1987 7)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R u107 (R Z2236 u105 105) 107) u108 108),Z4490,Z7613⟩,⟨(R u80 (R u74 Z583 74) 80),(R u120 (R u116 Z2703 116) 120),(R Z5095 u84 84),(R u80 (R u74 Z583 74) 80)⟩,⟨Z1125,(R u62 (R u57 Z3125 57) 62),(R Z5439 u117 117),Z1125⟩,⟨Z1598,Z3760,Z5606,Z1598⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R u62 (R u14 Z2368 14) 62),Z4704,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z751 71),(R u126 (R u120 Z2809 120) 126),(R (R Z5174 u84 84) u117 117),(R u71 Z751 71)⟩,⟨(R u120 Z1212 120),(R Z3263 u125 125),Z5492,(R u120 Z1212 120)⟩,⟨(R u65 Z1698 65),Z3861,Z5693,(R u65 Z1698 65)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z2501 u108 108) u110 110),Z4812,(R u71 Z320 71)⟩,⟨(R u65 Z847 65),(R u120 (R u116 Z2922 116) 120),Z5251,(R u65 Z847 65)⟩,⟨(R Z1363 u28 28),Z3375,(R Z5520 u93 93),(R Z1363 u28 28)⟩,⟨(R u116 (R u98 Z1847 98) 116),(R Z3978 u84 84),Z5752,(R u116 (R u98 Z1847 98) 116)⟩⟩,⟨⟨(R u74 (R u65 Z415 65) 74),(R u116 (R u98 Z2589 98) 116),(R Z4885 u117 117),(R u74 (R u65 Z415 65) 74)⟩,⟨(R Z966 u84 84),(R u57 Z3033 57),Z5302,(R Z966 u84 84)⟩,⟨(R u126 Z1541 126),Z3569,(R Z5571 u93 93),(R u126 Z1541 126)⟩,⟨(R u71 Z2016 71),Z4350,(R Z6796 u28 28),(R u71 Z2016 71)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R u107 (R Z2241 u105 105) 107),Z4512,(R (R Z7737 u28 28) u108 108)⟩,⟨(R u14 Z661 14),Z2735,(R (R Z5108 u84 84) u93 93),(R u14 Z661 14)⟩,⟨(R u7 Z1137 7),(R u62 Z3191 62),Z5448,(R u7 Z1137 7)⟩,⟨(R Z1603 u93 93),Z3778,(R Z5639 u117 117),(R Z1603 u93 93)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R u107 Z2433 107),(R Z4757 u84 84),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u80 Z801 80),(R u126 Z2816 126),Z5210,(R u80 Z801 80)⟩,⟨(R u120 Z1224 120),(R u126 Z3294 126),Z5498,(R u120 Z1224 120)⟩,⟨(R u106 (R u98 Z1749 98) 106),Z3868,Z5701,(R u106 (R u98 Z1749 98) 106)⟩⟩,⟨⟨(R u71 Z328 71),(R u121 Z2535 121),(R Z4824 u93 93),(R u71 Z328 71)⟩,⟨(R u65 Z854 65),(R u57 Z2941 57),Z5257,(R u65 Z854 65)⟩,⟨Z1390,Z3434,(R (R Z5528 u93 93) u117 117),Z1390⟩,⟨(R u109 Z1902 109),Z4042,(R Z5848 u117 117),(R u109 Z1902 109)⟩⟩,⟨⟨(R u106 (R u74 Z470 74) 106),Z2632,Z4896,(R u106 (R u74 Z470 74) 106)⟩,⟨Z982,(R u121 Z3055 121),(R Z5418 u93 93),Z982⟩,⟨Z1555,Z3591,(R Z5579 u93 93),Z1555⟩,⟨(R u71 Z2022 71),(R Z4356 u117 117),(R Z6839 u28 28),(R u71 Z2022 71)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2262,Z4546,(R (R Z7755 u28 28) u108 108)⟩,⟨(R u80 (R u71 Z733 71) 80),Z2744,(R Z5132 u84 84),(R u80 (R u71 Z733 71) 80)⟩,⟨(R u71 Z1167 71),(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),Z5453,(R u71 Z1167 71)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),Z3805,(R Z5648 u117 117),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩⟩,⟨⟨(R u14 Z267 14),(R u107 Z2444 107),(R Z4766 u84 84),(R u14 Z267 14)⟩,⟨(R u80 (R Z805 u78 78) 80),(R Z2848 u56 56),(R Z5218 u117 117),(R u80 (R Z805 u78 78) 80)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R u126 (R u120 Z3305 120) 126),(R Z5504 u117 117),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R u107 Z1799 107),Z3876,Z5732,(R u107 Z1799 107)⟩⟩,⟨⟨(R u71 Z333 71),(R u121 Z2548 121),Z4837,(R u71 Z333 71)⟩,⟨(R u26 Z879 26),(R u121 Z2957 121),(R Z5264 u117 117),(R u26 Z879 26)⟩,⟨Z1426,Z3456,(R Z5536 u93 93),Z1426⟩,⟨(R u98 Z1951 98),Z4206,Z5856,(R u98 Z1951 98)⟩⟩,⟨⟨(R u107 Z535 107),(R u116 Z2647 116),(R Z5066 u84 84),(R u107 Z535 107)⟩,⟨(R (R Z1074 u93 93) u117 117),(R u121 Z3059 121),(R Z5425 u93 93),(R (R Z1074 u93 93) u117 117)⟩,⟨Z1563,Z3615,Z5592,Z1563⟩,⟨Z2045,(R Z4403 u93 93),(R Z6992 u28 28),Z2045⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u120 Z2073 120),Z4450,(R Z7578 u28 28)⟩,⟨(R (R (R Z572 u10 10) u16 16) u28 28),(R u116 Z2694 116),(R Z5089 u84 84),(R (R (R Z572 u10 10) u16 16) u28 28)⟩,⟨(R Z1101 u30 30),(R (R (R Z3094 u28 28) u58 58) u64 64),Z5432,(R Z1101 u30 30)⟩,⟨Z1588,Z3675,Z5601,Z1588⟩⟩,⟨⟨Z163,(R (R u109 (R Z2347 u105 105) 109) u125 125),(R Z4680 u117 117),Z163⟩,⟨(R u71 Z745 71),(R u62 Z2789 62),(R Z5142 u84 84),(R u71 Z745 71)⟩,⟨Z1193,(R Z3258 u125 125),Z5488,Z1193⟩,⟨(R u98 (R u65 Z1689 65) 98),Z3858,Z5687,(R u98 (R u65 Z1689 65) 98)⟩⟩,⟨⟨(R (R Z298 u66 66) u78 78),(R (R Z2479 u16 16) u64 64),Z4807,(R (R Z298 u66 66) u78 78)⟩,⟨(R u65 Z840 65),Z2869,(R Z5229 u93 93),(R u65 Z840 65)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),Z3353,(R Z5514 u93 93),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨Z1827,Z3881,Z5745,Z1827⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R (R (R Z2584 u34 34) u52 52) u58 58),Z4847,(R u80 (R u71 Z362 71) 80)⟩,⟨(R (R Z915 u66 66) u90 90),(R u57 Z3022 57),Z5298,(R (R Z915 u66 66) u90 90)⟩,⟨(R Z1469 u30 30),Z3564,(R Z5567 u93 93),(R Z1469 u30 30)⟩,⟨(R u7 Z1996 7),Z4342,Z5868,(R u7 Z1996 7)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R u107 (R Z2237 u105 105) 107) u108 108),Z4494,(R Z7614 u108 108)⟩,⟨(R u80 (R u74 Z584 74) 80),(R u120 (R u116 Z2704 116) 120),(R Z5096 u84 84),(R u80 (R u74 Z584 74) 80)⟩,⟨Z1126,(R u62 (R u57 Z3129 57) 62),Z5441,Z1126⟩,⟨(R Z1600 u93 93),Z3762,Z5607,(R Z1600 u93 93)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z2401,Z4706,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u80 Z790 80),(R u126 (R u120 Z2812 120) 126),(R Z5176 u84 84),(R u80 Z790 80)⟩,⟨(R u120 Z1217 120),(R u126 Z3291 126),Z5493,(R u120 Z1217 120)⟩,⟨(R u65 Z1704 65),Z3863,Z5696,(R u65 Z1704 65)⟩⟩,⟨⟨(R u71 Z321 71),(R u57 Z2509 57),(R Z4813 u93 93),(R u71 Z321 71)⟩,⟨(R u65 Z849 65),(R u120 Z2928 120),Z5252,(R u65 Z849 65)⟩,⟨Z1370,Z3382,(R Z5525 u93 93),Z1370⟩,⟨Z1871,Z4006,Z5841,Z1871⟩⟩,⟨⟨(R u74 (R u65 Z418 65) 74),(R u98 Z2596 98),Z4887,(R u74 (R u65 Z418 65) 74)⟩,⟨Z971,(R u121 Z3045 121),Z5305,Z971⟩,⟨(R (R (R Z1547 u78 78) u90 90) u93 93),Z3570,(R (R Z5573 u93 93) u117 117),(R (R (R Z1547 u78 78) u90 90) u93 93)⟩,⟨(R u71 Z2018 71),(R Z4353 u117 117),(R Z6808 u28 28),(R u71 Z2018 71)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z2259,Z4532,(R Z7749 u28 28)⟩,⟨(R (R (R u14 (R Z675 u10 10) 14) u16 16) u30 30),Z2740,(R (R Z5109 u84 84) u93 93),(R (R (R u14 (R Z675 u10 10) 14) u16 16) u30 30)⟩,⟨(R u7 Z1139 7),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),Z5449,(R u7 Z1139 7)⟩,⟨Z1604,Z3780,Z5641,Z1604⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R u109 (R u107 Z2438 107) 109),(R Z4761 u84 84),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u80 Z802 80),(R u126 Z2818 126),Z5211,(R u80 Z802 80)⟩,⟨(R u120 Z1228 120),(R u126 (R u120 Z3301 120) 126),(R Z5499 u117 117),(R u120 Z1228 120)⟩,⟨(R u106 (R u98 Z1752 98) 106),Z3873,(R Z5703 u117 117),(R u106 (R u98 Z1752 98) 106)⟩⟩,⟨⟨(R u71 Z329 71),(R u121 Z2541 121),(R Z4825 u93 93),(R u71 Z329 71)⟩,⟨(R u65 Z856 65),(R u57 Z2942 57),Z5261,(R u65 Z856 65)⟩,⟨Z1391,Z3437,(R Z5530 u93 93),Z1391⟩,⟨(R Z1920 u117 117),(R Z4138 u84 84),(R Z5849 u117 117),(R Z1920 u117 117)⟩⟩,⟨⟨(R (R (R u74 (R Z487 u66 66) 74) u78 78) u90 90),(R u116 Z2642 116),(R Z5058 u84 84),(R (R (R u74 (R Z487 u66 66) 74) u78 78) u90 90)⟩,⟨Z1023,(R u121 (R u107 Z3056 107) 121),(R Z5419 u93 93),Z1023⟩,⟨Z1556,Z3593,(R (R Z5582 u93 93) u117 117),Z1556⟩,⟨(R u71 Z2023 71),Z4362,(R Z6841 u28 28),(R u71 Z2023 71)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R u109 (R Z2342 u105 105) 109) u110 110) u125 125),Z4666,(R (R Z7759 u28 28) u108 108)⟩,⟨(R u80 (R u71 Z736 71) 80),Z2772,(R (R Z5134 u84 84) u117 117),(R u80 (R u71 Z736 71) 80)⟩,⟨(R u71 Z1169 71),(R Z3232 u64 64),Z5457,(R u71 Z1169 71)⟩,⟨Z1634,Z3806,Z5652,Z1634⟩⟩,⟨⟨Z270,(R u107 Z2446 107),Z4772,Z270⟩,⟨(R u80 (R Z806 u78 78) 80),(R u120 Z2856 120),Z5221,(R u80 (R Z806 u78 78) 80)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R u126 Z3306 126),(R Z5505 u117 117),(R u57 (R u26 Z1242 26) 57)⟩,⟨Z1814,Z3877,(R Z5734 u117 117),Z1814⟩⟩,⟨⟨(R u7 Z335 7),(R Z2556 u117 117),Z4838,(R u7 Z335 7)⟩,⟨(R u26 Z882 26),(R (R (R u121 (R Z2964 u105 105) 121) u122 122) u125 125),Z5267,(R u26 Z882 26)⟩,⟨Z1427,Z3458,(R (R Z5538 u93 93) u117 117),Z1427⟩,⟨(R u98 Z1957 98),Z4322,(R Z5858 u117 117),(R u98 Z1957 98)⟩⟩,⟨⟨Z540,Z2651,(R Z5067 u84 84),Z540⟩,⟨(R (R Z1075 u93 93) u117 117),(R u121 (R u107 Z3060 107) 121),(R (R Z5427 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z1566,Z3616,Z5593,Z1566⟩,⟨(R u120 Z2059 120),(R Z4413 u93 93),Z7273,(R u120 Z2059 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z2078,Z4462,(R Z7588 u28 28)⟩,⟨(R u80 (R u74 Z573 74) 80),(R u120 (R u116 Z2697 116) 120),(R Z5090 u84 84),(R u80 (R u74 Z573 74) 80)⟩,⟨Z1123,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z5436,Z1123⟩,⟨Z1589,Z3756,Z5602,Z1589⟩⟩,⟨⟨(R (R Z190 u66 66) u84 84),(R u62 Z2362 62),Z4686,(R (R Z190 u66 66) u84 84)⟩,⟨(R u71 Z746 71),(R u62 Z2790 62),(R (R Z5144 u84 84) u117 117),(R u71 Z746 71)⟩,⟨Z1199,(R Z3259 u125 125),Z5489,Z1199⟩,⟨(R u98 (R u65 Z1692 65) 98),Z3859,Z5691,(R u98 (R u65 Z1692 65) 98)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z2480 u16 16) u64 64),Z4808,(R u7 Z317 7)⟩,⟨(R u65 Z843 65),(R Z2877 u117 117),(R (R Z5231 u93 93) u117 117),(R u65 Z843 65)⟩,⟨(R (R (R (R u26 (R Z1311 u10 10) 26) u28 28) u30 30) u58 58),Z3372,(R Z5515 u93 93),(R (R (R (R u26 (R Z1311 u10 10) 26) u28 28) u30 30) u58 58)⟩,⟨Z1836,Z3882,(R Z5748 u117 117),Z1836⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z2585 u34 34) u58 58),Z4848,(R u71 Z364 71)⟩,⟨(R (R (R Z916 u66 66) u84 84) u90 90),(R u57 Z3029 57),(R Z5299 u117 117),(R (R (R Z916 u66 66) u84 84) u90 90)⟩,⟨(R Z1470 u30 30),Z3566,(R (R Z5568 u93 93) u117 117),(R Z1470 u30 30)⟩,⟨(R u71 Z2010 71),Z4346,(R Z5871 u117 117),(R u71 Z2010 71)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R u107 (R Z2238 u105 105) 107) u108 108),Z4506,(R (R Z7648 u28 28) u108 108)⟩,⟨Z599,(R u120 (R u116 Z2709 116) 120),(R Z5097 u84 84),Z599⟩,⟨Z1127,(R u62 (R u57 Z3131 57) 62),Z5443,Z1127⟩,⟨(R Z1601 u93 93),Z3763,Z5636,(R Z1601 u93 93)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R u109 (R u107 Z2428 107) 109),Z4730,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u80 Z791 80),(R u126 (R u120 Z2813 120) 126),(R Z5182 u84 84),(R u80 Z791 80)⟩,⟨Z1222,(R u126 (R u120 Z3292 120) 126),(R Z5495 u117 117),Z1222⟩,⟨(R u106 (R u98 Z1743 98) 106),Z3864,Z5697,(R u106 (R u98 Z1743 98) 106)⟩⟩,⟨⟨(R u71 Z322 71),(R u57 Z2512 57),(R Z4814 u93 93),(R u71 Z322 71)⟩,⟨(R u65 Z851 65),(R u57 Z2938 57),(R Z5254 u117 117),(R u65 Z851 65)⟩,⟨Z1379,Z3384,(R Z5526 u93 93),Z1379⟩,⟨Z1894,Z4026,Z5842,Z1894⟩⟩,⟨⟨(R u74 (R u65 Z421 65) 74),(R u116 (R u98 Z2602 98) 116),Z4888,(R u74 (R u65 Z421 65) 74)⟩,⟨Z973,(R u121 (R u107 Z3047 107) 121),Z5306,Z973⟩,⟨Z1553,Z3572,(R Z5575 u93 93),Z1553⟩,⟨(R u71 Z2019 71),(R Z4354 u117 117),Z6811,(R u71 Z2019 71)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z2260,Z4534,(R (R Z7750 u28 28) u108 108)⟩,⟨(R (R (R u14 (R Z678 u10 10) 14) u16 16) u30 30),Z2741,(R (R (R Z5111 u84 84) u93 93) u117 117),(R (R (R u14 (R Z678 u10 10) 14) u16 16) u30 30)⟩,⟨(R u7 Z1148 7),(R u126 Z3203 126),(R Z5450 u117 117),(R u7 Z1148 7)⟩,⟨Z1606,Z3783,Z5642,Z1606⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R u109 (R u107 Z2439 107) 109),(R Z4762 u84 84),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u80 Z803 80),Z2825,Z5215,(R u80 Z803 80)⟩,⟨(R Z1229 u84 84),(R u126 Z3303 126),Z5501,(R Z1229 u84 84)⟩,⟨(R u106 (R u98 Z1755 98) 106),Z3874,(R Z5704 u117 117),(R u106 (R u98 Z1755 98) 106)⟩⟩,⟨⟨(R u71 Z330 71),(R u121 Z2542 121),Z4826,(R u71 Z330 71)⟩,⟨Z864,(R u57 Z2944 57),Z5262,Z864⟩,⟨Z1392,Z3452,(R Z5531 u93 93),Z1392⟩,⟨Z1924,(R Z4142 u84 84),Z5852,Z1924⟩⟩,⟨⟨Z493,(R u116 Z2643 116),(R (R Z5059 u84 84) u93 93),Z493⟩,⟨Z1032,(R u121 Z3057 121),(R Z5420 u93 93),Z1032⟩,⟨Z1557,Z3596,(R Z5586 u93 93),Z1557⟩,⟨Z2032,(R Z4370 u93 93),(R Z6843 u28 28),Z2032⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R u109 (R Z2344 u105 105) 109) u110 110) u125 125),Z4670,(R (R Z7765 u28 28) u108 108)⟩,⟨(R u80 (R u71 Z739 71) 80),(R u62 Z2777 62),(R Z5136 u84 84),(R u80 (R u71 Z739 71) 80)⟩,⟨(R u71 Z1171 71),(R Z3233 u64 64),Z5458,(R u71 Z1171 71)⟩,⟨Z1641,Z3824,Z5656,Z1641⟩⟩,⟨⟨Z289,Z2454,Z4801,Z289⟩,⟨(R u80 (R Z807 u78 78) 80),(R u120 Z2859 120),(R Z5223 u93 93),(R u80 (R Z807 u78 78) 80)⟩,⟨(R u57 Z1248 57),Z3333,Z5508,(R u57 Z1248 57)⟩,⟨Z1818,Z3878,Z5737,Z1818⟩⟩,⟨⟨(R u7 Z337 7),Z2560,Z4842,(R u7 Z337 7)⟩,⟨Z897,Z3018,Z5292,Z897⟩,⟨Z1439,Z3531,(R Z5540 u93 93),Z1439⟩,⟨(R Z1974 u110 110),Z4325,(R Z5859 u117 117),(R Z1974 u110 110)⟩⟩,⟨⟨Z546,Z2655,(R Z5068 u84 84),Z546⟩,⟨Z1076,Z3071,(R Z5429 u93 93),Z1076⟩,⟨Z1584,Z3619,(R Z5594 u117 117),Z1584⟩,⟨(R u120 Z2068 120),(R Z4415 u93 93),(R Z7491 u28 28),(R u120 Z2068 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p11616 ok11616)
