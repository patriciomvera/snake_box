import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1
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
private def s37512 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3383707) (lf 936859785918758974) (lf 90117)) (node (lf 10805772432) (lf 7822194192156302082076) (lf 10805772432) (lf 10805772432)) (node (lf 5033730115) (lf 8634103163766457532500) (lf 5033730115) (lf 5033730115)) (node (lf 61029942616135) (lf 7453205263087864905748) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 112711552966797) (lf 837764098019508268) (lf 112711552966797) (lf 112711552966797)) (node (lf 3288670245) (lf 8633895973994342301736) (lf 3288670245) (lf 3288670245)) (node (lf 113813212455107) (lf 5460866824533992112136) (lf 113813212455107) (lf 113813212455107)) (node (lf 679987) (lf 6051252716781923729434) (lf 679987) (lf 679987))) (node (node (lf 83417800140907063963435012) (lf 116557293076564) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 792728653582860428) (lf 954857685848326188) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14698602707) (lf 8781442887394336833544) (lf 14698602707) (lf 14698602707)) (node (lf 3326231) (lf 8781505950983259668512) (lf 3326231) (lf 3326231))) (node (node (lf 972861642219094152) (lf 7822194189957278826520) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 135802505322647) (lf 837769593094619190) (lf 135802505322647) (lf 135802505322647)) (node (lf 14564368537) (lf 6051252709085342334988) (lf 14564368537) (lf 14564368537)) (node (lf 3375445) (lf 8781559997477323096102) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1335435) (lf 954846693215076376) (lf 7969885260326791331908) (lf 1335435)) (node (lf 1351717) (lf 8043600157037493141532) (lf 1351717) (lf 1351717)) (node (lf 5704818755) (lf 8634103167064992415834) (lf 5704818755) (lf 5704818755)) (node (lf 7047258153) (lf 936859783100186644) (lf 7047258153) (lf 7047258153))) (node (node (lf 81605370723245044590002182) (lf 918833289358835764) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 128104447385737) (lf 954855486825070632) (lf 128104447385737) (lf 128104447385737)) (node (lf 182524098199620) (lf 8559955857719852957704) (lf 182524098199620) (lf 182524098199620)) (node (lf 2023639) (lf 7010555466210603302938) (lf 2023639) (lf 2023639))) (node (node (lf 954862087519248530) (lf 1026940571136852058) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 11879702699) (lf 1053936877919060012) (lf 11879702699) (lf 11879702699)) (node (lf 117112149942421) (lf 8191246156226359771144) (lf 117112149942421) (lf 117112149942421)) (node (lf 3227941) (lf 8191327234213792120864) (lf 3227941) (lf 3227941))) (node (node (lf 837755303000948874) (lf 6863008534118911098904) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 1531963) (lf 8412697182392592056374) (lf 1531963) (lf 1531963)) (node (lf 999919527894007962) (lf 8191102043237306908684) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3342687) (lf 7453367404769078444074) (lf 3342687) (lf 3342687)))) (node (node (node (lf 188423) (lf 918820090991050763) (lf 8191327255104513048646) (lf 188423)) (node (lf 125906229502117) (lf 1026906483659112476) (lf 125906229502117) (lf 125906229502117)) (node (lf 125358554316997) (lf 114359545012250) (lf 125358554316997) (lf 125358554316997)) (node (lf 130857656139946) (lf 7453223278585886048278) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 3288473609) (lf 954863185621057590) (lf 3288473609) (lf 3288473609)) (node (lf 102816082665643) (lf 6862999537914772619308) (lf 102816082665643) (lf 102816082665643)) (node (lf 6375989323) (lf 7010483398720960593928) (lf 6375989323) (lf 6375989323)) (node (lf 3162371) (lf 7969903251635556663322) (lf 3162371) (lf 3162371))) (node (node (lf 963870386017198214) (lf 125353386098788) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 97318524526761) (lf 7822338320538517733428) (lf 97318524526761) (lf 97318524526761)) (node (lf 103367511432038939215052822) (lf 5903624713299868942348) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3457325) (lf 8191147092427720228900) (lf 3457325) (lf 3457325))) (node (node (lf 88521223397517) (lf 8043735262827291246616) (lf 88521223397517) (lf 88521223397517)) (node (lf 4094124077) (lf 102261427273786) (lf 4094124077) (lf 4094124077)) (node (lf 193520556818520) (lf 8781505939988143390732) (lf 193520556818520) (lf 193520556818520)) (node (lf 3457383) (lf 8191210149419573297200) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1138699) (lf 819747500218302504) (lf 8560289168072744091736) (lf 1138699)) (node (lf 100617059360931) (lf 7527082322370501181480) (lf 100617059360931) (lf 100617059360931)) (node (lf 7047012421) (lf 999895882152001584) (lf 7047012421) (lf 7047012421)) (node (lf 16040706222) (lf 8781505945485701529622) (lf 16040706222) (lf 16040706222))) (node (node (lf 1812127763) (lf 1026922976333217803) (lf 1812127763) (lf 1812127763)) (node (lf 26941055131661) (lf 8633895976193365557292) (lf 26941055131661) (lf 26941055131661)) (node (lf 14027440332) (lf 7010510420318724866056) (lf 14027440332) (lf 14027440332)) (node (lf 3162383) (lf 8560036935707285307424) (lf 3162383) (lf 3162383))) (node (node (lf 2214797321) (lf 8633778871607937433624) (lf 2214797321) (lf 2214797321)) (node (lf 93091568025196665124454420) (lf 8634040095779488186420) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 9076798002144061472918) (lf 7453160222693544607756) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3547567) (lf 8781442903887011250214) (lf 3547567) (lf 3547567))) (node (node (lf 6375596055) (lf 1053925882802733080) (lf 6375596055) (lf 6375596055)) (node (lf 105015844192430) (lf 1026932872072429644) (lf 105015844192430) (lf 105015844192430)) (node (lf 1876069) (lf 5903633724897170210836) (lf 1876069) (lf 1876069)) (node (lf 3391859) (lf 8191327243009885143088) (lf 3391859) (lf 3391859))))) (node (node (node (node (lf 155659) (lf 3506559) (lf 8781560010671462629438) (lf 155659)) (node (lf 2886000675) (lf 6715425576528734748700) (lf 2886000675) (lf 2886000675)) (node (lf 97322144410151951708749891) (lf 981902373356781654) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 61029808365607) (lf 8560027921910960783380) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 7527046286980976582794) (lf 981879282806915083) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 3288670217) (lf 8412553059507934543912) (lf 3288670217) (lf 3288670217)) (node (lf 129206375243971) (lf 6493884492663606050824) (lf 129206375243971) (lf 129206375243971)) (node (lf 1859795) (lf 7305631313796454940698) (lf 1859795) (lf 1859795))) (node (node (lf 99516071190675) (lf 981902372551442443) (lf 99516071190675) (lf 99516071190675)) (node (lf 96768634421388) (lf 8412679162496524402732) (lf 96768634421388) (lf 96768634421388)) (node (lf 14698569875) (lf 936853185225015304) (lf 14698569875) (lf 14698569875)) (node (lf 3277083) (lf 8560172043696106668064) (lf 3277083) (lf 3277083))) (node (node (lf 32437673631771) (lf 8412490000317058220056) (lf 32437673631771) (lf 32437673631771)) (node (lf 135252212498582) (lf 7896161326730020814902) (lf 135252212498582) (lf 135252212498582)) (node (lf 52232909840411) (lf 7231844329804901122060) (lf 52232909840411) (lf 52232909840411)) (node (lf 3490133) (lf 8560289140584953397286) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1597603) (lf 83572212629528) (lf 8781560013969997512772) (lf 1597603)) (node (lf 55528894341157) (lf 837755299443458076) (lf 55528894341157) (lf 55528894341157)) (node (lf 6778626117) (lf 128649974825056) (lf 6778626117) (lf 6778626117)) (node (lf 1925227) (lf 5903651740395191353366) (lf 1925227) (lf 1925227))) (node (node (lf 1695889) (lf 963869285632622644) (lf 1695889) (lf 1695889)) (node (lf 1044928033423917192) (lf 963862686079828008) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 182524098150412) (lf 7231799291609604079624) (lf 182524098150412) (lf 182524098150412)) (node (lf 2023641) (lf 7453340374375221149722) (lf 2023641) (lf 2023641))) (node (node (lf 47830836387863) (lf 1053962168901124186) (lf 47830836387863) (lf 47830836387863)) (node (lf 11745452199) (lf 7896026217641687826484) (lf 11745452199) (lf 11745452199)) (node (lf 117112082825364) (lf 7969903241739952013320) (lf 117112082825364) (lf 117112082825364)) (node (lf 3227943) (lf 8781695102167609573408) (lf 3227943) (lf 3227943))) (node (node (lf 981886983751221386) (lf 8043600154838469885976) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 32439015923739) (lf 100062404018230) (lf 32439015923739) (lf 32439015923739)) (node (lf 6510338139) (lf 7453250294686092181516) (lf 6510338139) (lf 6510338139)) (node (lf 3473761) (lf 936859784576581674) (lf 3473761) (lf 3473761)))) (node (node (node (lf 1237127) (lf 981870490002604060) (lf 8781650087062056714310) (lf 1237127)) (node (lf 1026919682631049378) (lf 8634103132980131954716) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 6912925767) (lf 114359947665440) (lf 6912925767) (lf 6912925767)) (node (lf 1957999) (lf 7453232285785140805654) (lf 1957999) (lf 1957999))) (node (node (lf 11879456909) (lf 963870385144250422) (lf 11879456909) (lf 11879456909)) (node (lf 129205167038635) (lf 8043591158634331406380) (lf 129205167038635) (lf 129205167038635)) (node (lf 7449862223) (lf 936836692550352904) (lf 7449862223) (lf 7449862223)) (node (lf 3318163) (lf 972891879056801818) (lf 3318163) (lf 3318163))) (node (node (lf 13745439023113) (lf 1053967666459263076) (lf 13745439023113) (lf 13745439023113)) (node (lf 797232803100295312) (lf 8412634130898297126964) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 122610110881943) (lf 6493920523659648335884) (lf 122610110881943) (lf 122610110881943)) (node (lf 3522869) (lf 7453367401470543560740) (lf 3522869) (lf 3522869))) (node (node (lf 87971467575444) (lf 8634031073187070640152) (lf 87971467575444) (lf 87971467575444)) (node (lf 499741) (lf 954875277631717452) (lf 499741) (lf 499741)) (node (lf 193520556769312) (lf 8191246158425383026700) (lf 193520556769312) (lf 193520556769312)) (node (lf 3457387) (lf 936856486444302384) (lf 3457387) (lf 3457387)))) (node (node (node (lf 614411) (lf 837761898996252712) (lf 614411) (lf 614411)) (node (lf 819750800968704134) (lf 810740298346299432) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 7047012361) (lf 114361960931390) (lf 7047012361) (lf 7047012361)) (node (lf 202317522337840) (lf 936857584211116054) (lf 202317522337840) (lf 202317522337840))) (node (node (lf 14161191059) (lf 981896874993221643) (lf 14161191059) (lf 14161191059)) (node (lf 33538393350181) (lf 837764095536480300) (lf 33538393350181) (lf 33538393350181)) (node (lf 14027440272) (lf 7969741112153366380552) (lf 14027440272) (lf 14027440272)) (node (lf 3293455) (lf 7305703374689027883040) (lf 3293455) (lf 3293455))) (node (node (lf 88520954929301) (lf 6862945483724127797272) (lf 88520954929301) (lf 88520954929301)) (node (lf 12148048020) (lf 8634058110177997701172) (lf 12148048020) (lf 12148048020)) (node (lf 5973401685) (lf 6051225687487578062860) (lf 5973401685) (lf 5973401685)) (node (lf 3260743) (lf 7969849215037097885734) (lf 3260743) (lf 3260743))) (node (node (lf 2214830105) (lf 6346436651858344083484) (lf 2214830105) (lf 2214830105)) (node (lf 105015844192430) (lf 963886874932985940) (lf 105015844192430) (lf 105015844192430)) (node (lf 13134604253569890156580) (lf 6051225691885624573972) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3252619) (lf 7453367415764194721854) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 548883) (lf 756688302966505483) (lf 1071971073275052094) (lf 548883)) (node (lf 6644129827) (lf 7896017197248293535772) (lf 6644129827) (lf 6644129827)) (node (lf 15235326147) (lf 1053959967663194198) (lf 15235326147) (lf 15235326147)) (node (lf 108203214782563847118569510) (lf 7453250299084138692628) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 385041) (lf 94567060521004) (lf 385041) (lf 385041)) (node (lf 97318121824421) (lf 8043699242826365239336) (lf 97318121824421) (lf 97318121824421)) (node (lf 129207314768067) (lf 5534689829625983565832) (lf 129207314768067) (lf 129207314768067)) (node (lf 958517) (lf 7453223280784909303834) (lf 958517) (lf 958517))) (node (node (lf 117110136283283) (lf 1026938369496236043) (lf 117110136283283) (lf 117110136283283)) (node (lf 4228259887) (lf 8412697176895033917484) (lf 4228259887) (lf 4228259887)) (node (lf 46734814781461) (lf 7305793433487435923464) (lf 46734814781461) (lf 46734814781461)) (node (lf 3473693) (lf 936859783905493024) (lf 3473693) (lf 3473693))) (node (node (lf 85231410240267290920763402) (lf 7527082313574408159256) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 450601) (lf 954863183406465078) (lf 450601) (lf 450601)) (node (lf 1558295504352788506) (lf 8191075021639542636556) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3359067) (lf 8560081977201117233194) (lf 3359067) (lf 3359067)))) (node (node (node (lf 2483101701) (lf 1053925885017407512) (lf 8191327254005001420868) (lf 2483101701)) (node (lf 99517145063587) (lf 8634031075386093895708) (lf 99517145063587) (lf 99517145063587)) (node (lf 117111747289283) (lf 114358337052680) (lf 117111747289283) (lf 117111747289283)) (node (lf 1630363545429098538) (lf 7010483406417541988374) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 1695879) (lf 98965375418420) (lf 1695879) (lf 1695879)) (node (lf 32438747504683) (lf 8634058103580927934504) (lf 32438747504683) (lf 32438747504683)) (node (lf 114912724033677) (lf 7969669054559328321544) (lf 114912724033677) (lf 114912724033677)) (node (lf 25502318652) (lf 8560145018799807512602) (lf 25502318652) (lf 25502318652))) (node (node (lf 84023517546408279848181766) (lf 125353654517856) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 16040452263) (lf 819754095073476660) (lf 16040452263) (lf 16040452263)) (node (lf 48934106587159) (lf 999913475613114376) (lf 48934106587159) (lf 48934106587159)) (node (lf 3162411) (lf 7453250307880231714852) (lf 3162411) (lf 3162411))) (node (node (lf 15944730714125) (lf 8633895965198249279512) (lf 15944730714125) (lf 15944730714125)) (node (lf 11584825526706189451290) (lf 1053942375477198902) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 105784551419033653416149022) (lf 8781415867995595816972) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3375461) (lf 8781559999676346351658) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1677860873) (lf 85768752300043) (lf 1044949476316086346) (lf 1677860873)) (node (lf 88858040197222780681601030) (lf 7822194198753371848744) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 98531217821735768159698950) (lf 1071944680097038368) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7449927759) (lf 7010555464011580047382) (lf 7449927759) (lf 7449927759))) (node (node (lf 14026940553) (lf 1026920779659116598) (lf 14026940553) (lf 14026940553)) (node (lf 6862972516324592599178) (lf 8633886968994110799916) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 16040730831) (lf 6125057697579801018376) (lf 16040730831) (lf 16040730831)) (node (lf 3227913) (lf 7453223284083444187168) (lf 3227913) (lf 3227913))) (node (node (lf 48930482233367) (lf 6346382606463792283672) (lf 48930482233367) (lf 48930482233367)) (node (lf 3691421747) (lf 954862083492184116) (lf 3691421747) (lf 3691421747)) (node (lf 122609976631447) (lf 7453151215494289850380) (lf 122609976631447) (lf 122609976631447)) (node (lf 3391803) (lf 8781623046772594769956) (lf 3391803) (lf 3391803))) (node (node (lf 2214846491) (lf 963853889986805784) (lf 2214846491) (lf 2214846491)) (node (lf 1564735) (lf 963882476886474828) (lf 1564735) (lf 1564735)) (node (lf 7181492323) (lf 8191264172823892541452) (lf 7181492323) (lf 7181492323)) (node (lf 3375473) (lf 936859784979234864) (lf 3375473) (lf 3375473)))) (node (node (node (lf 1663115) (lf 92368037265448) (lf 1663115) (lf 1663115)) (node (lf 2751782949) (lf 6863008542915004121128) (lf 2751782949) (lf 2751782949)) (node (lf 7047159817) (lf 118761215402072) (lf 7047159817) (lf 7047159817)) (node (lf 974965) (lf 7969903249436533407766) (lf 974965) (lf 974965))) (node (node (lf 945840594210685075) (lf 112157031759883) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 11068262641749675245580) (lf 8043699245025388494892) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 6107603027) (lf 7453250292487068925960) (lf 6107603027) (lf 6107603027)) (node (lf 3227925) (lf 8560081971703559094304) (lf 3227925) (lf 3227925))) (node (node (lf 119307817394327) (lf 8043537104443686584344) (lf 119307817394327) (lf 119307817394327)) (node (lf 4228309031) (lf 1026919677932896308) (lf 4228309031) (lf 4228309031)) (node (lf 5973401625) (lf 7231817308207136849932) (lf 5973401625) (lf 5973401625)) (node (lf 3195211) (lf 7453367402570055188518) (lf 3195211) (lf 3195211))) (node (node (lf 53328528744465) (lf 7527028272577902870556) (lf 53328528744465) (lf 53328528744465)) (node (lf 516129) (lf 981901273442500692) (lf 516129) (lf 516129)) (node (lf 125909316706469) (lf 7453178241490100633620) (lf 125909316706469) (lf 125909316706469)) (node (lf 3375485) (lf 8560172060188781084734) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 1204359) (lf 819738698689216523) (lf 8560289153779092930622) (lf 1204359)) (node (lf 11476983971) (lf 810733701679185948) (lf 11476983971) (lf 11476983971)) (node (lf 14161633475) (lf 1026940568519573594) (lf 14161633475) (lf 14161633475)) (node (lf 860263) (lf 7453340371076686266388) (lf 860263) (lf 860263))) (node (node (lf 385035) (lf 819754097556504628) (lf 385035) (lf 385035)) (node (lf 128104984289447) (lf 7896161319033439420456) (lf 128104984289447) (lf 128104984289447)) (node (lf 8634058123378647646346) (lf 6493920521460625080328) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 974903) (lf 8191102050933888303130) (lf 974903) (lf 974903))) (node (node (lf 117110136348821) (lf 119855827910746) (lf 117110136348821) (lf 117110136348821)) (node (lf 7449468971) (lf 94564845879340) (lf 7449468971) (lf 7449468971)) (node (lf 102762974708232082422267924) (lf 8560172030501967134728) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 3211553) (lf 972891879459455008) (lf 3211553) (lf 3211553))) (node (node (lf 102814874558611) (lf 810731502253277208) (lf 102814874558611) (lf 102814874558611)) (node (lf 434201) (lf 8412679167994082541622) (lf 434201) (lf 434201)) (node (lf 122060489244874) (lf 8560027917512914272268) (lf 122060489244874) (lf 122060489244874)) (node (lf 3490139) (lf 936853187506716714) (lf 3490139) (lf 3490139)))) (node (node (node (lf 4630618117) (lf 810733704162213916) (lf 972891882009591878) (lf 4630618117)) (node (lf 125906229436579) (lf 8634040082585348653084) (lf 125906229436579) (lf 125906229436579)) (node (lf 116561924366530) (lf 909808496441638932) (lf 116561924366530) (lf 116561924366530)) (node (lf 131407411962027) (lf 936836693489877014) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1140957193) (lf 1053941278180196404) (lf 1140957193) (lf 1140957193)) (node (lf 90068884532267570048622602) (lf 1026913080863129640) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 112713499443340) (lf 7453178234893030866952) (lf 112713499443340) (lf 112713499443340)) (node (lf 210014640652382) (lf 7969876230037792391194) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 118209782145171) (lf 9328967776) (lf 118209782145171) (lf 118209782145171)) (node (lf 3288703017) (lf 8043618184630142189620) (lf 3288703017) (lf 3288703017)) (node (lf 47834326425623) (lf 8560262102494514708488) (lf 47834326425623) (lf 47834326425623)) (node (lf 3309867) (lf 7231916400593078714404) (lf 3309867) (lf 3309867))) (node (node (lf 10478020867438799962124) (lf 918817893310365720) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 104466155389082) (lf 954865382429720634) (lf 104466155389082) (lf 104466155389082)) (node (lf 14967062734) (lf 7305766414088694906892) (lf 14967062734) (lf 14967062734)) (node (lf 3506533) (lf 7231979457584931782704) (lf 3506533) (lf 3506533)))) (node (node (node (lf 756688309946753158) (lf 774711497837576203) (lf 1071975472529522776) (lf 756688309946753158)) (node (lf 88859811120685952352403462) (lf 774711501729923112) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 117661100425350) (lf 909820591069544490) (lf 117661100425350) (lf 117661100425350)) (node (lf 16040935630) (lf 7453340372176197894166) (lf 16040935630) (lf 16040935630))) (node (node (lf 7674638256168252833928) (lf 963872580610506763) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 8633913991695749628042) (lf 7896026213243641315372) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 14966972615) (lf 7969732104954111623176) (lf 14966972615) (lf 14966972615)) (node (lf 3195149) (lf 7010510433512864399392) (lf 3195149) (lf 3195149))) (node (node (lf 2214797333) (lf 7895909108658213191704) (lf 2214797333) (lf 2214797333)) (node (lf 3557187621) (lf 8043744285419708792884) (lf 3557187621) (lf 3557187621)) (node (lf 9076798002144061571270) (lf 8559955859918876213260) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3522875) (lf 7010555472807673069606) (lf 3522875) (lf 3522875))) (node (node (lf 2080595991) (lf 981868288496320536) (lf 2080595991) (lf 2080595991)) (node (lf 516151) (lf 8634058123372137234508) (lf 516151) (lf 516151)) (node (lf 15369789603) (lf 999913475881549836) (lf 15369789603) (lf 15369789603)) (node (lf 3482023) (lf 8781560002974881234992) (lf 3482023) (lf 3482023)))) (node (node (node (lf 81000833945388945089052676) (lf 810742494416699403) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 57727649128487) (lf 8043600163634562908200) (lf 57727649128487) (lf 57727649128487)) (node (lf 99739700883462732043010058) (lf 999917872384557144) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 974931) (lf 8191327228716233981974) (lf 974931) (lf 974931))) (node (node (lf 29139004497941) (lf 963886877818667092) (lf 29139004497941) (lf 29139004497941)) (node (lf 97318390292645) (lf 7896161321232462676012) (lf 97318390292645) (lf 97318390292645)) (node (lf 14430150867) (lf 936845488643506184) (lf 14430150867) (lf 14430150867)) (node (lf 3211543) (lf 936853186835628064) (lf 3211543) (lf 3211543))) (node (node (lf 119307280490633) (lf 8633832914803465977880) (lf 119307280490633) (lf 119307280490633)) (node (lf 7986405399) (lf 7896044233139708969014) (lf 7986405399) (lf 7986405399)) (node (lf 6510288921) (lf 7969687071156861091852) (lf 6510288921) (lf 6510288921)) (node (lf 3440973) (lf 936859784308146214) (lf 3440973) (lf 3440973))) (node (node (lf 88521156264080) (lf 756690505747988508) (lf 88521156264080) (lf 88521156264080)) (node (lf 401441) (lf 1026937269984690260) (lf 401441) (lf 401441)) (node (lf 1044961022799544484) (lf 6493974571253223391252) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3473789) (lf 7969885257028256448574) (lf 3473789) (lf 3473789)))))) (node (node (node (node (node (lf 155653) (lf 3408255) (lf 7969903271426765963326) (lf 155653)) (node (lf 1335331) (lf 8412490002516081475612) (lf 1335331) (lf 1335331)) (node (lf 5033746499) (lf 1053958868151615572) (lf 5033746499) (lf 5033746499)) (node (lf 61029942616103) (lf 7969714097152671875092) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 774704907479523466) (lf 918828887084204043) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 26940786647049) (lf 7822257249148155150376) (lf 26940786647049) (lf 26940786647049)) (node (lf 120410416455883) (lf 5682227753418909384712) (lf 120410416455883) (lf 120410416455883)) (node (lf 13651122103079349665842) (lf 6493974574551758274586) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 83418980732527781374738436) (lf 116555078336523) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 96768634470564) (lf 8634031084182186917932) (lf 96768634470564) (lf 96768634470564)) (node (lf 14430134467) (lf 7231979435594699227144) (lf 14430134467) (lf 14430134467)) (node (lf 3162395) (lf 7305793446681575456800) (lf 3162395) (lf 3162395))) (node (node (lf 972865490711134344) (lf 7895981166252251250712) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 104465886920854) (lf 7822338321638029361206) (lf 104465886920854) (lf 104465886920854)) (node (lf 119311374647448) (lf 6272613637970259607564) (lf 119311374647448) (lf 119311374647448)) (node (lf 3391829) (lf 972891879862108198) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1597579) (lf 981868290979348504) (lf 8560181070686570725444) (lf 1597579)) (node (lf 29140078370853) (lf 819740900531290140) (lf 29140078370853) (lf 29140078370853)) (node (lf 6778560579) (lf 1053962166686498906) (lf 6778560579) (lf 6778560579)) (node (lf 860201) (lf 7969903248337021779988) (lf 860201) (lf 860201))) (node (node (lf 1187979) (lf 954862086109429812) (lf 1187979) (lf 1187979)) (node (lf 128104984289417) (lf 8634031081983163662376) (lf 128104984289417) (lf 128104984289417)) (node (lf 1495237412451287052) (lf 5903633718300100444168) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 2023607) (lf 7453277323980437848090) (lf 2023607) (lf 2023607))) (node (node (lf 954862087519273109) (lf 119853613269003) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 11879702695) (lf 6863008549512073887796) (lf 11879702695) (lf 11879702695)) (node (lf 119311307415701) (lf 8560181037701221892104) (lf 119311307415701) (lf 119311307415701)) (node (lf 3309861) (lf 8560262115688654241824) (lf 3309861) (lf 3309861))) (node (node (lf 981870491076804746) (lf 7527091320773662916632) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 34638710399003) (lf 981884781170737206) (lf 34638710399003) (lf 34638710399003)) (node (lf 1826911) (lf 8560036924712169029644) (lf 1826911) (lf 1826911)) (node (lf 3375457) (lf 7969876238833885413418) (lf 3375457) (lf 3375457)))) (node (node (node (lf 319495) (lf 954848892238331932) (lf 8560262136579375169606) (lf 319495)) (node (lf 810742502202319010) (lf 85768752857116) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 1630279) (lf 1071941381562155034) (lf 1630279) (lf 1630279)) (node (lf 130857655943338) (lf 8560027923010472411158) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 3288604689) (lf 954863185889493046) (lf 3288604689) (lf 3288604689)) (node (lf 129204361732267) (lf 7527082324569524437036) (lf 129204361732267) (lf 129204361732267)) (node (lf 7449731147) (lf 7231844327605877866504) (lf 7449731147) (lf 7449731147)) (node (lf 3195139) (lf 8191264180520473935898) (lf 3195139) (lf 3195139))) (node (node (lf 963870385950048390) (lf 125351171489803) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 97318390276241) (lf 7896125296833490157620) (lf 97318390276241) (lf 97318390276241)) (node (lf 119311441748167) (lf 6051198665889813790732) (lf 119311441748167) (lf 119311441748167)) (node (lf 3506477) (lf 8560081973902582349860) (lf 3506477) (lf 3506477))) (node (node (lf 86322065875085) (lf 954846690329395224) (lf 86322065875085) (lf 86322065875085)) (node (lf 4094124061) (lf 1026922976467779642) (lf 4094124061) (lf 4094124061)) (node (lf 1585320401457315872) (lf 7453367388276404027404) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3359083) (lf 8560145030894435418160) (lf 3359083) (lf 3359083)))) (node (node (node (lf 106507) (lf 819747494782369803) (lf 8781650096957661364312) (lf 106507)) (node (lf 6715398561535624495238) (lf 7822230227550390878248) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 4765294601) (lf 1044931878425788464) (lf 4765294601) (lf 4765294601)) (node (lf 131407344681134) (lf 7453367393773962166294) (lf 131407344681134) (lf 131407344681134))) (node (node (lf 5570256915) (lf 102261426962443) (lf 5570256915) (lf 5570256915)) (node (lf 33538124898341) (lf 7527109346167288709164) (lf 33538124898341) (lf 33538124898341)) (node (lf 114912791199888) (lf 7305658325498614562824) (lf 114912791199888) (lf 114912791199888)) (node (lf 3211535) (lf 7453250305681208459296) (lf 3211535) (lf 3211535))) (node (node (lf 48930482233353) (lf 6346436649659320827928) (lf 48930482233353) (lf 48930482233353)) (node (lf 1482916) (lf 981883681256456244) (lf 1482916) (lf 1482916)) (node (lf 9076798001593970114710) (lf 936831195260567564) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3457347) (lf 7231979452087373643814) (lf 3457347) (lf 3457347))) (node (node (lf 6375858207) (lf 1026904284770107416) (lf 6375858207) (lf 6375858207)) (node (lf 12819316918) (lf 8634103159368411021388) (lf 12819316918) (lf 12819316918)) (node (lf 57731139018789) (lf 7010438369321756573716) (lf 57731139018789) (lf 57731139018789)) (node (lf 3424627) (lf 8781623053369664536624) (lf 3424627) (lf 3424627))))) (node (node (node (node (lf 286731) (lf 3539327) (lf 972891881472720958) (lf 286731)) (node (lf 3422871587) (lf 6862999529118679597084) (lf 3422871587) (lf 3422871587)) (node (lf 13356277955) (lf 8634058128869695373398) (lf 13356277955) (lf 13356277955)) (node (lf 61029808136231) (lf 6494001592850987663380) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 918828892453707914) (lf 94567060471852) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 7046832169) (lf 837761896513224744) (lf 7046832169) (lf 7046832169)) (node (lf 129207314784459) (lf 7453115184498247565320) (lf 129207314784459) (lf 129207314784459)) (node (lf 16510632146) (lf 7453205266386399789082) (lf 16510632146) (lf 16510632146))) (node (node (lf 117108257235091) (lf 117656804655190) (lf 117108257235091) (lf 117108257235091)) (node (lf 1433647) (lf 963864885103083564) (lf 1433647) (lf 1433647)) (node (lf 8043744303020015894674) (lf 7969849198544423469064) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3293467) (lf 7453376406470775062560) (lf 3293467) (lf 3293467))) (node (node (lf 50031738724379) (lf 8633850929201975492632) (lf 50031738724379) (lf 50031738724379)) (node (lf 1107989974220062870) (lf 8043735279319965663286) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1558297154224275530) (lf 7305631306099873546252) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3359063) (lf 8781650069469870669862) (lf 3359063) (lf 3359063)))) (node (node (node (lf 873787397950750854) (lf 1026904287253135384) (lf 972891881875374148) (lf 873787397950750854)) (node (lf 88253503491431971867082756) (lf 8043735265026314502172) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 6778691653) (lf 1053967664244637796) (lf 6778691653) (lf 6778691653)) (node (lf 61030076801067) (lf 7010456384819777716246) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 1433739) (lf 981883680853491723) (lf 1433739) (lf 1433739)) (node (lf 1044931881915957384) (lf 981877084186689576) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 114912724082885) (lf 7305586267904576503816) (lf 114912724082885) (lf 114912724082885)) (node (lf 16577798361) (lf 936853186432974874) (lf 16577798361) (lf 16577798361))) (node (node (lf 84022336846697872777953286) (lf 125351037239303) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12819226795) (lf 8043600170231632674868) (lf 12819226795) (lf 12819226795)) (node (lf 118761551593620) (lf 8191264170624869285896) (lf 118761551593620) (lf 118761551593620)) (node (lf 3260711) (lf 6494001601647080685604) (lf 3260711) (lf 3260711))) (node (node (lf 1286173) (lf 819738701508034584) (lf 1286173) (lf 1286173)) (node (lf 11584834534455804051498) (lf 1053942375477149750) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 6510338135) (lf 7969759128750899150860) (lf 6510338135) (lf 6510338135)) (node (lf 3490145) (lf 7969903260431649685546) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1368199) (lf 85768349646859) (lf 8781695123058330501190) (lf 1368199)) (node (lf 1026919682631073957) (lf 1053928081826037788) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 47834057990211) (lf 972865488294707232) (lf 47834057990211) (lf 47834057990211)) (node (lf 7449960551) (lf 7969741119849947774998) (lf 7449960551) (lf 7449960551))) (node (node (lf 14026940557) (lf 981884780365135883) (lf 14026940557) (lf 14026940557)) (node (lf 102816082649251) (lf 810742497369554988) (lf 102816082649251) (lf 102816082649251)) (node (lf 14027448523) (lf 7969714090555602108424) (lf 14027448523) (lf 14027448523)) (node (lf 3482023) (lf 1044949473094860826) (lf 3482023) (lf 3482023))) (node (node (lf 1677910037) (lf 128649974824971) (lf 1677910037) (lf 1677910037)) (node (lf 97318457409680) (lf 918833286875807796) (lf 97318457409680) (lf 97318457409680)) (node (lf 119311441649815) (lf 7010429357724455305228) (lf 119311441649815) (lf 119311441649815)) (node (lf 3178809) (lf 7969876235535350530084) (lf 3178809) (lf 3178809))) (node (node (lf 87971467575436) (lf 8043744270026546003992) (lf 87971467575436) (lf 87971467575436)) (node (lf 4094074925) (lf 954875278034370636) (lf 4094074925) (lf 4094074925)) (node (lf 1859683) (lf 8781541968785162420236) (lf 1859683) (lf 1859683)) (node (lf 3506539) (lf 7969876242132420296752) (lf 3506539) (lf 3506539)))) (node (node (node (lf 1155211) (lf 92368037216296) (lf 1155211) (lf 1155211)) (node (lf 819750800901554310) (lf 8412526037910170271784) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 7047159877) (lf 999903578733396030) (lf 7047159877) (lf 7047159877)) (node (lf 24696963120) (lf 8560181045397803286550) (lf 24696963120) (lf 24696963120))) (node (node (lf 10403111059) (lf 112156629106699) (lf 10403111059) (lf 10403111059)) (node (lf 26941055082509) (lf 8633913990591875072044) (lf 26941055082509) (lf 26941055082509)) (node (lf 14027423888) (lf 8191102041038283653128) (lf 14027423888) (lf 14027423888)) (node (lf 3326223) (lf 7453277327278972731424) (lf 3326223) (lf 3326223))) (node (node (lf 84122774184073) (lf 7527028270378879615000) (lf 84122774184073) (lf 84122774184073)) (node (lf 1499191) (lf 1026919677798645812) (lf 1499191) (lf 1499191)) (node (lf 48934106603545) (lf 6272586616372495335436) (lf 48934106603545) (lf 48934106603545)) (node (lf 3293511) (lf 8191210143922015158310) (lf 3293511) (lf 3293511))) (node (node (lf 53328528777241) (lf 6641584557038233780252) (lf 53328528777241) (lf 53328528777241)) (node (lf 516157) (lf 8412679184486756958292) (lf 516157) (lf 516157)) (node (lf 13134604255219358924836) (lf 7010456383720266088468) (lf 13134604255219358924836) (lf 13134604255219358924836)) (node (lf 3449251) (lf 936856487383826494) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 548899) (lf 756688309610414104) (lf 8191327250706466537534) (lf 548899)) (node (lf 11208532131) (lf 8043591149838238384156) (lf 11208532131) (lf 11208532131)) (node (lf 13624729795) (lf 1026938369630568534) (lf 13624729795) (lf 13624729795)) (node (lf 1908841) (lf 8560054943508725055508) (lf 1908841) (lf 1908841))) (node (node (lf 647185) (lf 94564845453323) (lf 647185) (lf 647185)) (node (lf 92919941079177) (lf 918826689403387944) (lf 92919941079177) (lf 92919941079177)) (node (lf 8043708269824413548682) (lf 5682263782215928414216) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2023543) (lf 7010510430214329516058) (lf 2023543) (lf 2023543))) (node (node (lf 99516339658901) (lf 1026938372113596502) (lf 99516339658901) (lf 99516339658901)) (node (lf 7449485359) (lf 981879283612598316) (lf 7449485359) (lf 7449485359)) (node (lf 48933972254741) (lf 7453367386077380771848) (lf 48933972254741) (lf 48933972254741)) (node (lf 3490077) (lf 7969903254934091546656) (lf 3490077) (lf 3490077))) (node (node (lf 85232590831888008332066826) (lf 7822230218754297856024) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 450585) (lf 8634031089679745056822) (lf 450585) (lf 450585)) (node (lf 12765570287405265141786) (lf 8781370831999322030092) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3391835) (lf 7231979454286396899370) (lf 3391835) (lf 3391835)))) (node (node (node (lf 4630585349) (lf 756690501989793803) (lf 8560262135479863541828) (lf 4630585349)) (node (lf 125905424130211) (lf 963856088607408156) (lf 125905424130211) (lf 125905424130211)) (node (lf 125907840311491) (lf 693631316280950796) (lf 125907840311491) (lf 125907840311491)) (node (lf 1630363545428901930) (lf 7231844335302459260950) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 1695919) (lf 1026919680415924276) (lf 1695919) (lf 1695919)) (node (lf 58827831877675) (lf 1026913080728879144) (lf 58827831877675) (lf 58827831877675)) (node (lf 114362968260804) (lf 8191029983444245594120) (lf 114362968260804) (lf 114362968260804)) (node (lf 7986864223) (lf 8781505947684724785178) (lf 7986864223) (lf 7986864223))) (node (node (lf 84023517546408279781031942) (lf 6845890567) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 16040583343) (lf 8633895980591412068404) (lf 16040583343) (lf 16040583343)) (node (lf 52232775721031) (lf 1044949471886901256) (lf 52232775721031) (lf 52232775721031)) (node (lf 3195179) (lf 936842191987621924) (lf 3195179) (lf 3195179))) (node (node (lf 18143888187405) (lf 837753100420202520) (lf 18143888187405) (lf 18143888187405)) (node (lf 105015911211163) (lf 7822338323837052616762) (lf 105015911211163) (lf 105015911211163)) (node (lf 122610245099727) (lf 7453277316283856453644) (lf 122610245099727) (lf 122610245099727)) (node (lf 3391845) (lf 972891880130543658) (lf 3391845) (lf 3391845)))) (node (node (node (lf 2751668233) (lf 1053928083772227612) (lf 1071971074080358474) (lf 2751668233)) (node (lf 88859811084653856798556166) (lf 7895981175048344272936) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 118211393151171) (lf 855775196517744678) (lf 118211393151171) (lf 118211393151171)) (node (lf 7449960551) (lf 7453277321781414592534) (lf 7449960551) (lf 7449960551))) (node (node (lf 11879587985) (lf 100064618659894) (lf 11879587985) (lf 11879587985)) (node (lf 8633859947400709554314) (lf 6863008545114027376684) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 13893198023) (lf 6493992579054663139336) (lf 13893198023) (lf 13893198023)) (node (lf 3260681) (lf 7969732118148251156512) (lf 3260681) (lf 3260681))) (node (node (lf 1677910025) (lf 6641530511643681980440) (lf 1677910025) (lf 1677910025)) (node (lf 3959857203) (lf 8412670159695316156468) (lf 3959857203) (lf 3959857203)) (node (lf 135804653068487) (lf 936830095748923404) (lf 135804653068487) (lf 135804653068487)) (node (lf 3440955) (lf 8781695104366632828964) (lf 3440955) (lf 3440955))) (node (node (lf 2214846487) (lf 8634040080386325397528) (lf 2214846487) (lf 2214846487)) (node (lf 4228341815) (lf 8412679180088710447180) (lf 4228341815) (lf 4228341815)) (node (lf 6913024067) (lf 8560199054298754662412) (lf 6913024067) (lf 6913024067)) (node (lf 3408241) (lf 7969903263730184568880) (lf 3408241) (lf 3408241)))) (node (node (node (lf 1155085) (lf 92365822165003) (lf 1155085) (lf 1155085)) (node (lf 22542605918217) (lf 7527091329569755938856) (lf 22542605918217) (lf 22542605918217)) (node (lf 1477237858288304136) (lf 122059750285406) (lf 1477237858288304136) (lf 1477237858288304136)) (node (lf 958563) (lf 8560199059796312801302) (lf 958563) (lf 958563))) (node (node (lf 1220629) (lf 112159515000908) (lf 1220629) (lf 1220629)) (node (lf 11068316686594672508940) (lf 918828888426643500) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 5704933443) (lf 7969759126551875895304) (lf 5704933443) (lf 5704933443)) (node (lf 3277077) (lf 7231979448788838760480) (lf 3277077) (lf 3277077))) (node (node (lf 119307280507017) (lf 756688306724732952) (lf 119307280507017) (lf 119307280507017)) (node (lf 4228309015) (lf 8634103146174271488052) (lf 4228309015) (lf 4228309015)) (node (lf 6510288981) (lf 7305604284502109274124) (lf 6510288981) (lf 6510288981)) (node (lf 3244363) (lf 936857585284857894) (lf 3244363) (lf 3244363))) (node (node (lf 6509830169) (lf 7822176177757792567324) (lf 6509830169) (lf 6509830169)) (node (lf 4228259873) (lf 8412697198885266473044) (lf 4228259873) (lf 4228259873)) (node (lf 128108474179749) (lf 7969687075554907602964) (lf 128108474179749) (lf 128108474179749)) (node (lf 3391869) (lf 8781532989073698357310) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 1335431) (lf 819738704393715736) (lf 8781650082664010203198) (lf 1335431)) (node (lf 15235080355) (lf 8633886960198017777692) (lf 15235080355) (lf 15235080355)) (node (lf 15235375299) (lf 119853613318234) (lf 15235375299) (lf 15235375299)) (node (lf 7047274537) (lf 7453367392674450538516) (lf 7047274537) (lf 7047274537))) (node (node (lf 385055) (lf 837768490630152203) (lf 385055) (lf 385055)) (node (lf 128104447402121) (lf 8043735271623384268840) (lf 128104447402121) (lf 128104447402121)) (node (lf 8634058124478159274122) (lf 7010429355525432049672) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7986798679) (lf 7010528444612839030810) (lf 7986798679) (lf 7986798679))) (node (node (lf 810733705035423890) (lf 119853210615819) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 4228243495) (lf 1053936877919010860) (lf 4228243495) (lf 4228243495)) (node (lf 12544308434414017740820) (lf 7453376393276635529224) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3244321) (lf 999913477223727136) (lf 3244321) (lf 3244321))) (node (node (lf 120407060603027) (lf 8412526029114077249560) (lf 120407060603027) (lf 120407060603027)) (node (lf 3557105689) (lf 963870382661222454) (lf 3557105689) (lf 3557105689)) (node (lf 122060489244826) (lf 6494001588452941152268) (lf 122060489244826) (lf 122060489244826)) (node (lf 3539291) (lf 7969849217236121141290) (lf 3539291) (lf 3539291)))) (node (node (node (lf 2483200005) (lf 819740897712504843) (lf 999913479773864006) (lf 2483200005)) (node (lf 99517413531813) (lf 981870487116922908) (lf 99517413531813) (lf 99517413531813)) (node (lf 125358017388738) (lf 855766400424722454) (lf 125358017388738) (lf 125358017388738)) (node (lf 131407411765419) (lf 7969714098252183502870) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 2214731789) (lf 837769590141796363) (lf 2214731789) (lf 2214731789)) (node (lf 90068884532266470469812234) (lf 8634103139577201721384) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 114362968211596) (lf 936833394015420424) (lf 114362968211596) (lf 114362968211596)) (node (lf 210014640652350) (lf 7453376403172240179226) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 819738705199775878) (lf 128651921014880) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 3288702993) (lf 837768493180338228) (lf 3288702993) (lf 3288702993)) (node (lf 52232641372183) (lf 8781695088973470040072) (lf 52232641372183) (lf 52232641372183)) (node (lf 3375405) (lf 7453277329477995986980) (lf 3375405) (lf 3375405))) (node (node (lf 10478020865789331144716) (lf 8412634115505134338072) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 12550750362) (lf 8634031091878768312378) (lf 12550750362) (lf 12550750362)) (node (lf 14967029966) (lf 7453340366678639755276) (lf 14967029966) (lf 14967029966)) (node (lf 3539301) (lf 7305766433879904206896) (lf 3539301) (lf 3539301)))) (node (node (node (lf 83572548509830) (lf 774711504212951080) (lf 1044957173300133982) (lf 83572548509830)) (node (lf 96218610196643) (lf 8633850937998068514856) (lf 96218610196643) (lf 96218610196643)) (node (lf 117661570228358) (lf 909823889604427824) (lf 117661570228358) (lf 117661570228358)) (node (lf 16040935598) (lf 7969849206241004863510) (lf 16040935598) (lf 16040935598))) (node (node (lf 1204243) (lf 981886979388424203) (lf 1204243) (lf 1204243)) (node (lf 1417261) (lf 8043600165833586163756) (lf 1417261) (lf 1417261)) (node (lf 16040714439) (lf 8191093033839028895752) (lf 16040714439) (lf 16040714439)) (node (lf 3244301) (lf 7453232291282698944544) (lf 3244301) (lf 3244301))) (node (node (lf 1677893641) (lf 8043483061248158040088) (lf 1677893641) (lf 1677893641)) (node (lf 3557187605) (lf 963869282746941492) (lf 3557187605) (lf 3557187605)) (node (lf 8191327264458147414166) (lf 8781316788803793485836) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3350935) (lf 7453277330577507614758) (lf 3350935) (lf 3350935))) (node (node (lf 4228112411) (lf 8634058094784834912280) (lf 4228112411) (lf 4228112411)) (node (lf 516127) (lf 1026932871938179148) (lf 516127) (lf 516127)) (node (lf 15772442819) (lf 1044949472155336716) (lf 15772442819) (lf 15772442819)) (node (lf 3506545) (lf 972891880533196848) (lf 3506545) (lf 3506545)))) (node (node (node (lf 95118293082253) (lf 810742500255236140) (lf 95118293082253) (lf 95118293082253)) (node (lf 2751782921) (lf 819747497601056808) (lf 2751782921) (lf 2751782921)) (node (lf 99740291179273090748661770) (lf 1044957167193227358) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 974899) (lf 8560262110191096102934) (lf 974899) (lf 974899))) (node (node (lf 46731190542357) (lf 981901273039798283) (lf 46731190542357) (lf 46731190542357)) (node (lf 97318390292621) (lf 8043735273822407524396) (lf 97318390292621) (lf 97318390292621)) (node (lf 14698586323) (lf 7969786148149640167432) (lf 14698586323) (lf 14698586323)) (node (lf 3227927) (lf 7969849211738563002400) (lf 3227927) (lf 3227927))) (node (node (lf 119307817394313) (lf 6641602569237720039448) (lf 119307817394313) (lf 119307817394313)) (node (lf 34638307581975) (lf 8043618185729653817398) (lf 34638307581975) (lf 34638307581975)) (node (lf 14564384981) (lf 8191048000041778364428) (lf 14564384981) (lf 14564384981)) (node (lf 3457357) (lf 7969903258232626429990) (lf 3457357) (lf 3457357))) (node (node (lf 88521156264080) (lf 8633832917002489233436) (lf 88521156264080) (lf 88521156264080)) (node (lf 1441185969645944864) (lf 116555078434900) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 125909249589412) (lf 7010483405318030360596) (lf 125909249589412) (lf 125909249589412)) (node (lf 3506557) (lf 8191246185913173721150) (lf 3506557) (lf 3506557)))))) (node (node (node (node (node (lf 286725) (lf 3441023) (lf 8191264200311683235902) (lf 286725)) (node (lf 2617548835) (lf 774704904660156444) (lf 2617548835) (lf 2617548835)) (node (lf 5570617411) (lf 981902372954128470) (lf 5570617411) (lf 5570617411)) (node (lf 65427989127207) (lf 8560009907512451268628) (lf 65427989127207) (lf 65427989127207))) (node (node (lf 918820095555379338) (lf 963864884028997643) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 2751766537) (lf 8043618178033072422952) (lf 2751766537) (lf 2751766537)) (node (lf 129206509478091) (lf 5903588682303826657288) (lf 129206509478091) (lf 129206509478091)) (node (lf 2023651) (lf 7010483408616565243930) (lf 2023651) (lf 2023651))) (node (node (lf 83418980840616371656237074) (lf 116557561512020) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 96768634470540) (lf 8043744281021662281772) (lf 96768634470540) (lf 96768634470540)) (node (lf 14430134419) (lf 7305766411889671651336) (lf 14430134419) (lf 14430134419)) (node (lf 3195163) (lf 7453367399271520305184) (lf 3195163) (lf 3195163))) (node (node (lf 972865490711117960) (lf 8043555118842196099096) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 135252682399910) (lf 8043699250522946633782) (lf 135252682399910) (lf 135252682399910)) (node (lf 1794139) (lf 6493974566855176880140) (lf 1794139) (lf 1794139)) (node (lf 3424597) (lf 1044949473900167206) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1335443) (lf 83571944194072) (lf 936859786321412164) (lf 1335443)) (node (lf 55528357437477) (lf 8412535038512355262492) (lf 55528357437477) (lf 55528357437477)) (node (lf 46734412128323) (lf 125351171489888) (lf 46734412128323) (lf 46734412128323)) (node (lf 15638241449) (lf 972891878654148628) (lf 15638241449) (lf 15638241449))) (node (node (lf 1187975) (lf 954862086377865268) (lf 1187975) (lf 1187975)) (node (lf 792726454291169416) (lf 963862685677174824) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 182524098199564) (lf 6124994647185017716744) (lf 182524098199564) (lf 182524098199564)) (node (lf 16577650871) (lf 936845489851465754) (lf 16577650871) (lf 16577650871))) (node (node (lf 1237015) (lf 119856096395354) (lf 1237015) (lf 1237015)) (node (lf 12819243183) (lf 7527091336166825705524) (lf 12819243183) (lf 12819243183)) (node (lf 118761551708356) (lf 8781541966586139164680) (lf 118761551708356) (lf 118761551708356)) (node (lf 3162407) (lf 8781623044573571514400) (lf 3162407) (lf 3162407))) (node (node (lf 981886983818403978) (lf 7822239225953552613400) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 33539064422427) (lf 8634058111277509328950) (lf 33539064422427) (lf 33539064422427)) (node (lf 53332690034775) (lf 7010528436916257636364) (lf 53332690034775) (lf 53332690034775)) (node (lf 3408225) (lf 7453376411968333201450) (lf 3408225) (lf 3408225)))) (node (node (node (lf 581639) (lf 963856087935844363) (lf 8781623065464292442182) (lf 581639)) (node (lf 1026915284316102818) (lf 1053928081825988636) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 6912794691) (lf 891800695001890848) (lf 6912794691) (lf 6912794691)) (node (lf 129207784521898) (lf 7010510428015306260502) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 9731940489) (lf 963870384875814966) (lf 9731940489) (lf 9731940489)) (node (lf 102815948431523) (lf 7822230229749414133804) (lf 102815948431523) (lf 102815948431523)) (node (lf 6375989319) (lf 7305631303900850290696) (lf 6375989319) (lf 6375989319)) (node (lf 3227907) (lf 8560199061995336056858) (lf 3227907) (lf 3227907))) (node (node (lf 1253401) (lf 125353654534244) (lf 1253401) (lf 1253401)) (node (lf 797232803100295312) (lf 8043699249423435006004) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 119311441748119) (lf 6124985642184786214924) (lf 119311441748119) (lf 119311441748119)) (node (lf 3522861) (lf 7453340379872779288612) (lf 3522861) (lf 3522861))) (node (node (lf 88521223348365) (lf 8412670144302153367576) (lf 88521223348365) (lf 88521223348365)) (node (lf 499765) (lf 7896161338824648720460) (lf 499765) (lf 499765)) (node (lf 193520556818464) (lf 7969876222341210996748) (lf 193520556818464) (lf 193520556818464)) (node (lf 3391851) (lf 8781505959779352690736) (lf 3391851) (lf 3391851)))) (node (node (node (lf 221195) (lf 819747500486737960) (lf 8781695136252470034526) (lf 221195)) (node (lf 783718705347707014) (lf 7896017203845363302440) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 7047159879) (lf 1071953476190060592) (lf 7047159879) (lf 7047159879)) (node (lf 7449944113) (lf 936856484699471894) (lf 7449944113) (lf 7449944113))) (node (node (lf 10134659219) (lf 1053944574500093963) (lf 10134659219) (lf 10134659219)) (node (lf 24741897609229) (lf 7822257251347178405932) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912791199888) (lf 7453232278088559411208) (lf 114912791199888) (lf 114912791199888)) (node (lf 3244303) (lf 7010555469509138186272) (lf 3244303) (lf 3244303))) (node (node (lf 5972959257) (lf 6641584554839210524696) (lf 5972959257) (lf 5972959257)) (node (lf 1482900) (lf 8412697181293080428596) (lf 1482900) (lf 1482900)) (node (lf 1777753) (lf 8781325796003048243212) (lf 1777753) (lf 1777753)) (node (lf 3211591) (lf 7305766428382346068006) (lf 3211591) (lf 3211591))) (node (node (lf 1318945) (lf 8634103130781108699160) (lf 1318945) (lf 1318945)) (node (lf 12819316910) (lf 1053954470105104460) (lf 12819316910) (lf 12819316910)) (node (lf 13134604255219359170628) (lf 7453160227091591118868) (lf 13134604255219359170628) (lf 13134604255219359170628)) (node (lf 3473779) (lf 8560289146082511536176) (lf 3473779) (lf 3473779))))) (node (node (node (node (lf 548875) (lf 9060532235) (lf 999913479236993086) (lf 548875)) (node (lf 6644097059) (lf 7527082315773431414812) (lf 6644097059) (lf 6644097059)) (node (lf 13624713411) (lf 1026938369496318038) (lf 13624713411) (lf 13624713411)) (node (lf 108203214782563847118798918) (lf 7453232284685629177876) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 139275) (lf 94564442800139) (lf 139275) (lf 139275)) (node (lf 57727649128457) (lf 8633913988392851816488) (lf 57727649128457) (lf 57727649128457)) (node (lf 120410416439491) (lf 936825697433911304) (lf 120410416439491) (lf 120410416439491)) (node (lf 958565) (lf 936836693758312474) (lf 958565) (lf 958565))) (node (node (lf 99516339626131) (lf 117654187327499) (lf 99516339626131) (lf 99516339626131)) (node (lf 3288719403) (lf 8634040091381441675308) (lf 3288719403) (lf 3288719403)) (node (lf 1744981) (lf 8191210127429340741640) (lf 1744981) (lf 1744981)) (node (lf 3375389) (lf 936857584882204704) (lf 3375389) (lf 3375389))) (node (node (lf 32437673615379) (lf 6715425574329711493144) (lf 32437673615379) (lf 32437673615379)) (node (lf 450613) (lf 954863183003811894) (lf 450613) (lf 450613)) (node (lf 1558297154224275482) (lf 7453205258689818394636) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3424599) (lf 7453277332776530870314) (lf 3424599) (lf 3424599)))) (node (node (node (lf 872488965) (lf 83571944243224) (lf 999913479639646276) (lf 872488965)) (node (lf 88255274414891845003001860) (lf 8412670146501176623132) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 5704818693) (lf 792708309060026376) (lf 5704818693) (lf 5704818693)) (node (lf 61030076604459) (lf 7453178242589612261398) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1695883) (lf 981883684142137396) (lf 1695883) (lf 1695883)) (node (lf 1044931881915941000) (lf 8412697174696010661928) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 114912724082829) (lf 7453160220494521352200) (lf 114912724082829) (lf 114912724082829)) (node (lf 1908953) (lf 7969849208440028119066) (lf 1908953) (lf 1908953))) (node (node (lf 84023517438318590189256710) (lf 125353386082400) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 16040452267) (lf 819754094670823476) (lf 16040452267) (lf 16040452267)) (node (lf 1761367) (lf 8781559980984648679432) (lf 1761367) (lf 1761367)) (node (lf 3309863) (lf 7453232293481722200100) (lf 3309863) (lf 3309863))) (node (node (lf 18143888236565) (lf 8412535036313332006936) (lf 18143888236565) (lf 18143888236565)) (node (lf 11584834534455804051482) (lf 1026920777444524086) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 6376087639) (lf 8191120057635816423436) (lf 6376087639) (lf 6376087639)) (node (lf 3514795) (lf 8191264189316566958122) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1630343) (lf 85771235885084) (lf 972891882278027338) (lf 1630343)) (node (lf 1368103) (lf 6641602578033813061672) (lf 1368103) (lf 1368103)) (node (lf 56630151012419) (lf 999887086058979360) (lf 56630151012419) (lf 56630151012419)) (node (lf 909419) (lf 8560036930209727168534) (lf 909419) (lf 909419))) (node (node (lf 10805715081) (lf 100064618610742) (lf 10805715081) (lf 10805715081)) (node (lf 129205167055019) (lf 8412526040109193527340) (lf 129205167055019) (lf 129205167055019)) (node (lf 14027448519) (lf 8191075019440519381000) (lf 14027448519) (lf 14027448519)) (node (lf 3178761) (lf 1071971070859132954) (lf 3178761) (lf 3178761))) (node (node (lf 18143619768329) (lf 128652189450342) (lf 18143619768329) (lf 18143619768329)) (node (lf 97318457376912) (lf 7896161325630509187124) (lf 97318457376912) (lf 97318457376912)) (node (lf 135804250415255) (lf 7231790286609372577804) (lf 135804250415255) (lf 135804250415255)) (node (lf 3277113) (lf 7453376408669798318116) (lf 3277113) (lf 3277113))) (node (node (lf 86321998758028) (lf 963853889584152600) (lf 86321998758028) (lf 86321998758028)) (node (lf 4094074909) (lf 8634031101774372962380) (lf 4094074909) (lf 4094074909)) (node (lf 6913040483) (lf 936859782563315724) (lf 6913040483) (lf 6913040483)) (node (lf 3539307) (lf 7453376415266868084784) (lf 3539307) (lf 3539307)))) (node (node (node (lf 1269899) (lf 92365419511819) (lf 1269899) (lf 1269899)) (node (lf 1384489) (lf 810740298748952616) (lf 1384489) (lf 1384489)) (node (lf 5973254153) (lf 114362497802310) (lf 5973254153) (lf 5973254153)) (node (lf 202317522337840) (lf 8781541974282720559126) (lf 202317522337840) (lf 202317522337840))) (node (node (lf 14161207443) (lf 1026932871938015243) (lf 14161207443) (lf 14161207443)) (node (lf 33538393350157) (lf 7822338316140471222316) (lf 33538393350157) (lf 33538393350157)) (node (lf 1728595) (lf 8560036922513145774088) (lf 1728595) (lf 1728595)) (node (lf 3178773) (lf 7969786161343779700768) (lf 3178773) (lf 3178773))) (node (node (lf 119307280507029) (lf 7822176175558769311768) (lf 119307280507029) (lf 119307280507029)) (node (lf 3691405351) (lf 98962892390452) (lf 3691405351) (lf 3691405351)) (node (lf 6510288983) (lf 6493947545257412608012) (lf 6510288983) (lf 6510288983)) (node (lf 3342663) (lf 8560145025396877279270) (lf 3342663) (lf 3342663))) (node (node (lf 2214830097) (lf 6715371533333206204444) (lf 2214830097) (lf 2214830097)) (node (lf 4228358177) (lf 963886875335639124) (lf 4228358177) (lf 4228358177)) (node (lf 128108474425541) (lf 7231817312605183361044) (lf 128108474425541) (lf 128108474425541)) (node (lf 3187075) (lf 7969876249829001691198) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 77978150488493595035746308) (lf 810731505138958360) (lf 8560262132181328658494) (lf 77978150488493595035746308)) (node (lf 11476967587) (lf 810733701276532764) (lf 11476967587) (lf 11476967587)) (node (lf 14161600707) (lf 8634103164865969160278) (lf 14161600707) (lf 14161600707)) (node (lf 7047274597) (lf 7453277320681902964756) (lf 7047274597) (lf 7047274597))) (node (node (lf 90119) (lf 819754097288069172) (lf 90119) (lf 90119)) (node (lf 128104447402149) (lf 8412634124301227360296) (lf 128104447402149) (lf 128104447402149)) (node (lf 8634004080183119200394) (lf 5903624711100845686792) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 974951) (lf 7453232287984164061210) (lf 974951) (lf 974951))) (node (node (lf 117108525703317) (lf 117654589980683) (lf 117108525703317) (lf 117108525703317)) (node (lf 3154468903) (lf 8634058105779951190060) (lf 3154468903) (lf 3154468903)) (node (lf 12544308436063486623812) (lf 936856483759947784) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 3522845) (lf 8191264183819008819232) (lf 3522845) (lf 3522845))) (node (node (lf 85232590957989897477251082) (lf 7896017195049270280216) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 3691323417) (lf 8043744286519220420662) (lf 3691323417) (lf 3691323417)) (node (lf 122610245001371) (lf 7453223273088327909388) (lf 122610245001371) (lf 122610245001371)) (node (lf 3440987) (lf 7305766430581369323562) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1409392645) (lf 756690508633669660) (lf 8560289157077627813956) (lf 1409392645)) (node (lf 99517413499043) (lf 8412679153700431380508) (lf 99517413499043) (lf 99517413499043)) (node (lf 125908377182403) (lf 720652914045222924) (lf 125908377182403) (lf 125908377182403)) (node (lf 1630361895557480490) (lf 7305631311597431685142) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 927837190414745734) (lf 98965107032116) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 90067113590792198824411146) (lf 92365822623784) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 936861435992506508) (lf 8559964864919107715080) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 7986864191) (lf 7453367395972985421850) (lf 7986864191) (lf 7986864191))) (node (node (lf 100615582834835) (lf 9060532320) (lf 100615582834835) (lf 100615582834835)) (node (lf 1450033) (lf 7822257255745224917044) (lf 1450033) (lf 1450033)) (node (lf 52232775720983) (lf 1071971069651173384) (lf 52232775720983) (lf 52232775720983)) (node (lf 3244331) (lf 7969759141945038684196) (lf 3244331) (lf 3244331))) (node (node (lf 85835946946058649289785356) (lf 7822338305145354944536) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 12752216234) (lf 8412634134196832010298) (lf 12752216234) (lf 12752216234)) (node (lf 122610177982670) (lf 7969786150348663422988) (lf 122610177982670) (lf 122610177982670)) (node (lf 3424613) (lf 999913477894815786) (lf 3424613) (lf 3424613)))) (node (node (node (lf 79790579942186610048679940) (lf 1053928081825431563) (lf 999917878491463768) (lf 79790579942186610048679940)) (node (lf 88859811120682653817520134) (lf 8043555127638289121320) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 963883583311200390) (lf 909818392046288934) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 61030076833839) (lf 7969786155846221561878) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 14027071633) (lf 1053942375476805643) (lf 14027071633) (lf 14027071633)) (node (lf 8633913991695816810634) (lf 7527091331768779194412) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 14966972619) (lf 7231862342004387381256) (lf 14966972619) (lf 14966972619)) (node (lf 3293449) (lf 8560027928508030550048) (lf 3293449) (lf 3293449))) (node (node (lf 48929945346057) (lf 6715317487938654404632) (lf 48929945346057) (lf 48929945346057)) (node (lf 3959873587) (lf 954862083894837300) (lf 3959873587) (lf 3959873587)) (node (lf 122609976533143) (lf 7969660049559096819724) (lf 122609976533143) (lf 122609976533143)) (node (lf 3473723) (lf 7453250308979743342630) (lf 3473723) (lf 3473723))) (node (node (lf 4228128799) (lf 981868288093667352) (lf 4228128799) (lf 4228128799)) (node (lf 516155) (lf 8634040108973627719756) (lf 516155) (lf 516155)) (node (lf 15772459235) (lf 8781559983183671934988) (lf 15772459235) (lf 15772459235)) (node (lf 3441009) (lf 8191264192615101841456) (lf 3441009) (lf 3441009)))) (node (node (node (lf 42334217805837) (lf 92368305700904) (lf 42334217805837) (lf 42334217805837)) (node (lf 3288670247) (lf 7822239234749645635624) (lf 3288670247) (lf 3288670247)) (node (lf 1663051) (lf 127557308424296) (lf 1663051) (lf 1663051)) (node (lf 958547) (lf 972891878788366358) (lf 958547) (lf 958547))) (node (node (lf 15944596496403) (lf 1053954470104891403) (lf 15944596496403) (lf 15944596496403)) (node (lf 11068316684945203691532) (lf 8412634126500250615852) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 6107619411) (lf 7010555456314998652936) (lf 6107619411) (lf 6107619411)) (node (lf 3293461) (lf 7305766425083811184672) (lf 3293461) (lf 3293461))) (node (node (lf 88520954912905) (lf 8412471985918548705304) (lf 88520954912905) (lf 88520954912905)) (node (lf 3691307031) (lf 1053941275965571124) (lf 3691307031) (lf 3691307031)) (node (lf 53332287332377) (lf 7453178237092054122508) (lf 53332287332377) (lf 53332287332377)) (node (lf 3342667) (lf 7969885243834116915238) (lf 3342667) (lf 3342667))) (node (node (lf 87046200935750735069642768) (lf 7895963154052764991516) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 499761) (lf 981901273845153876) (lf 499761) (lf 499761)) (node (lf 127558718603460) (lf 8559982885914686996500) (lf 127558718603460) (lf 127558718603460)) (node (lf 3416479) (lf 7453376422963449479230) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1597575) (lf 837753102903230488) (lf 8781695118660283990078) (lf 1597575)) (node (lf 15235113123) (lf 6863008536317934354460) (lf 15235113123) (lf 15235113123)) (node (lf 8338874188302428700867) (lf 1053962166686449754) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 860261) (lf 936856484565254164) (lf 860261) (lf 860261))) (node (node (lf 647199) (lf 837768496066019380) (lf 647199) (lf 647199)) (node (lf 97318121808009) (lf 954855486422417448) (lf 97318121808009) (lf 97318121808009)) (node (lf 1679437) (lf 7453151213295266594824) (lf 1679437) (lf 1679437)) (node (lf 7986798647) (lf 7453250302382673575962) (lf 7986798647) (lf 7986798647))) (node (node (lf 954848893111279762) (lf 119856096346202) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 7449468967) (lf 1026915279886385196) (lf 7449468967) (lf 7449468967)) (node (lf 12544308436063486509076) (lf 936857583271591944) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 3277089) (lf 1044949473497514016) (lf 3277089) (lf 3277089))) (node (node (lf 120409073885339) (lf 810731502655930392) (lf 120409073885339) (lf 120409073885339)) (node (lf 335897) (lf 8634040096878999814198) (lf 335897) (lf 335897)) (node (lf 122060489179290) (lf 7010510422517748121612) (lf 122060489179290) (lf 122060489179290)) (node (lf 3277151) (lf 8560145027595900534826) (lf 3277151) (lf 3277151)))) (node (node (node (lf 4630683653) (lf 837755296490422283) (lf 1044949476047650886) (lf 4630683653)) (node (lf 125905692598437) (lf 981870487519576092) (lf 125905692598437) (lf 125905692598437)) (node (lf 125358554259650) (lf 909809595953266710) (lf 125358554259650) (lf 125358554259650)) (node (lf 129207851638955) (lf 8191075027137100775446) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 3288473613) (lf 837769595577647158) (lf 3288473613) (lf 3288473613)) (node (lf 90068884532267569981440010) (lf 1053934678895804456) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1695823) (lf 6125039683181291503624) (lf 1695823) (lf 1695823)) (node (lf 210014640521278) (lf 8191246166121964421146) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 963853893275631750) (lf 128649974775819) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 401453) (lf 8412553066105004310580) (lf 401453) (lf 401453)) (node (lf 103367511432038939215151174) (lf 5534689831825006821388) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3391789) (lf 936845490522554404) (lf 3391789) (lf 3391789))) (node (node (lf 10478020867438799912972) (lf 918817893713018904) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 499771) (lf 963872581684478010) (lf 499771) (lf 499771)) (node (lf 122610177982670) (lf 7969849200743446724620) (lf 122610177982670) (lf 122610177982670)) (node (lf 3359079) (lf 7453340386469849055280) (lf 3359079) (lf 3359079)))) (node (node (node (lf 92368641532038) (lf 810740295393411083) (lf 1071978771064406110) (lf 92368641532038)) (node (lf 100616656707747) (lf 6715425583125804515368) (lf 100616656707747) (lf 100616656707747)) (node (lf 963883583311200390) (lf 114361021407280) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 131407344681134) (lf 8191210135125922136086) (lf 131407344681134) (lf 131407344681134))) (node (node (lf 1543675923) (lf 981886982677020730) (lf 1543675923) (lf 1543675923)) (node (lf 26941055131685) (lf 819749696624312364) (lf 26941055131685) (lf 26941055131685)) (node (lf 16040845519) (lf 8560027915313891016712) (lf 16040845519) (lf 16040845519)) (node (lf 3260685) (lf 936839992695898144) (lf 3260685) (lf 3260685))) (node (node (lf 48929945329673) (lf 8412417942723020161048) (lf 48929945329673) (lf 48929945329673)) (node (lf 4094074917) (lf 8412679166894570913844) (lf 4094074917) (lf 4094074917)) (node (lf 9076798002144061571222) (lf 6272568601973985820684) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3408193) (lf 7969786164642314584102) (lf 3408193) (lf 3408193))) (node (node (lf 6375596059) (lf 1026904284635856920) (lf 6375596059) (lf 6375596059)) (node (lf 4228341815) (lf 112157031923788) (lf 4228341815) (lf 4228341815)) (node (lf 15772442787) (lf 1071971069919608844) (lf 15772442787) (lf 15772442787)) (node (lf 3539313) (lf 999913478297468976) (lf 3539313) (lf 3539313)))) (node (node (node (lf 112710479126669) (lf 819749693805658123) (lf 112710479126669) (lf 112710479126669)) (node (lf 7046766631) (lf 8412535045109425029160) (lf 7046766631) (lf 7046766631)) (node (lf 99740291233317385855918090) (lf 1071978764957499486) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 811091) (lf 8781623039076013375510) (lf 811091) (lf 811091))) (node (node (lf 46732801155093) (lf 116557561462868) (lf 46732801155093) (lf 46732801155093)) (node (lf 95119232770189) (lf 954857685445673004) (lf 95119232770189) (lf 95119232770189)) (node (lf 14295916739) (lf 8191147077034557440008) (lf 14295916739) (lf 14295916739)) (node (lf 3277079) (lf 8191210140623480274976) (lf 3277079) (lf 3277079))) (node (node (lf 720660063086346376) (lf 6715389545532692463640) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 105015642742935) (lf 837769592691966006) (lf 105015642742935) (lf 105015642742935)) (node (lf 119311441764505) (lf 8559982881516640485388) (lf 119311441764505) (lf 119311441764505)) (node (lf 3490125) (lf 8191264187117543702566) (lf 3490125) (lf 3490125))) (node (node (lf 10805805208) (lf 6641602571436743295004) (lf 10805805208) (lf 10805805208)) (node (lf 1597507) (lf 1053958868151566420) (lf 1597507) (lf 1597507)) (node (lf 127558718357668) (lf 7231844334202947633172) (lf 127558718357668) (lf 127558718357668)) (node (lf 3539325) (lf 8560181067388035842110) (lf 3539325) (lf 3539325)))))) (node (node (node (node (node (lf 548869) (lf 3473791) (lf 8560199081786545356862) (lf 548869)) (node (lf 2885984291) (lf 8633850931400998748188) (lf 2885984291) (lf 2885984291)) (node (lf 6644359235) (lf 8412697199984778100822) (lf 6644359235) (lf 6644359235)) (node (lf 57731273252903) (lf 7453223277486374420500) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 918828891648401546) (lf 963864887586111532) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 7046766629) (lf 837761896110571560) (lf 7046766629) (lf 7046766629)) (node (lf 120410282221763) (lf 6124949611188743929864) (lf 120410282221763) (lf 120410282221763)) (node (lf 2023635) (lf 7231844337501482516506) (lf 2023635) (lf 2023635))) (node (node (lf 86321931657363) (lf 981902375571374166) (lf 86321931657363) (lf 86321931657363)) (node (lf 95119165653132) (lf 963864884700430380) (lf 95119165653132) (lf 95119165653132)) (node (lf 14698569923) (lf 7453340364479616499720) (lf 14698569923) (lf 14698569923)) (node (lf 3244315) (lf 936856485370560544) (lf 3244315) (lf 3244315))) (node (node (lf 1269787) (lf 774702705234247704) (lf 1269787) (lf 1269787)) (node (lf 135252682399894) (lf 8412634131997808754742) (lf 135252682399894) (lf 135252682399894)) (node (lf 52232909905947) (lf 7010483400919983849484) (lf 52232909905947) (lf 52232909905947)) (node (lf 3473749) (lf 8781623047872106397734) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1597587) (lf 83569326358539) (lf 7969903274725300846660) (lf 1597587)) (node (lf 55528894308389) (lf 8633895967397272535068) (lf 55528894308389) (lf 55528894308389)) (node (lf 5704884293) (lf 1053967664244621408) (lf 5704884293) (lf 5704884293)) (node (lf 15638233256) (lf 8781695095570539806740) (lf 15638233256) (lf 15638233256))) (node (node (lf 1433745) (lf 963869285364187188) (lf 1433745) (lf 1433745)) (node (lf 1044931881915957412) (lf 8412679160297501147176) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 1495237412451287052) (lf 7010438362724686807048) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 2023657) (lf 7305766421785276301338) (lf 2023657) (lf 2023657))) (node (node (lf 30238650343447) (lf 1053962166686400523) (lf 30238650343447) (lf 30238650343447)) (node (lf 16040468655) (lf 7822239241346715402292) (lf 16040468655) (lf 16040468655)) (node (lf 118761551708308) (lf 936859782294880264) (lf 118761551708308) (lf 118761551708308)) (node (lf 3211559) (lf 8560289137286418513952) (lf 3211559) (lf 3211559))) (node (node (lf 8043618171440365453450) (lf 7896026202248525037592) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 34638576050203) (lf 1026920777310273590) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332690034767) (lf 7305676342096147333132) (lf 53332690034767) (lf 53332690034767)) (node (lf 3440993) (lf 7969885246033140170794) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1122439) (lf 981870486713761803) (lf 8560289158177139441734) (lf 1122439)) (node (lf 1026919682362613922) (lf 1026906483793362972) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 6912860231) (lf 909815093511405600) (lf 6912860231) (lf 6912860231)) (node (lf 1071985919098699946) (lf 7305658333195195957270) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 10805715085) (lf 963870381587218443) (lf 10805715085) (lf 10805715085)) (node (lf 129204227498147) (lf 7896017206044386557996) (lf 129204227498147) (lf 129204227498147)) (node (lf 7449731143) (lf 7453205256490795139080) (lf 7449731143) (lf 7449731143)) (node (lf 3293443) (lf 8781559990880253329434) (lf 3293443) (lf 3293443))) (node (node (lf 18143619768341) (lf 1053967664244621323) (lf 18143619768341) (lf 18143619768341)) (node (lf 97318457409704) (lf 918833286473154612) (lf 97318457409704) (lf 97318457409704)) (node (lf 122610110881991) (lf 6272559594774731063308) (lf 122610110881991) (lf 122610110881991)) (node (lf 3424565) (lf 7969849213937586257956) (lf 3424565) (lf 3424565))) (node (node (lf 720662262378037388) (lf 954846690732048408) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 499757) (lf 8043735291414593568844) (lf 499757) (lf 499757)) (node (lf 1585320401457315872) (lf 7453376395475658784780) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3441003) (lf 7453367408067613327408) (lf 3441003) (lf 3441003)))) (node (node (node (lf 352267) (lf 837761893560287243) (lf 352267) (lf 352267)) (node (lf 819747502366670982) (lf 8043591156435308150824) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 5973270537) (lf 909831586185822270) (lf 5973270537) (lf 5973270537)) (node (lf 24696963176) (lf 7453376400973216923670) (lf 24696963176) (lf 24696963176))) (node (node (lf 10403094675) (lf 963882476215304203) (lf 10403094675) (lf 10403094675)) (node (lf 33538124898317) (lf 8412553061706957799468) (lf 33538124898317) (lf 33538124898317)) (node (lf 114912791199888) (lf 936839991085285384) (lf 114912791199888) (lf 114912791199888)) (node (lf 3260687) (lf 7231916398394055458848) (lf 3260687) (lf 3260687))) (node (node (lf 5972893705) (lf 6715371531134182948888) (lf 5972893705) (lf 5972893705)) (node (lf 12148048020) (lf 981883681659109428) (lf 12148048020) (lf 12148048020)) (node (lf 53332287348821) (lf 5903651734897633214476) (lf 53332287348821) (lf 53332287348821)) (node (lf 3227975) (lf 7453340380972290916390) (lf 3227975) (lf 3227975))) (node (node (lf 18143888220177) (lf 1053925882802782232) (lf 18143888220177) (lf 18143888220177)) (node (lf 12819284142) (lf 8043744303011894837332) (lf 12819284142) (lf 12819284142)) (node (lf 13134604255219359170596) (lf 7969669061156398088212) (lf 13134604255219359170596) (lf 13134604255219359170596)) (node (lf 3539315) (lf 7305793463174249873470) (lf 3539315) (lf 3539315))))) (node (node (node (node (lf 286739) (lf 702645114081869848) (lf 1044949475510779966) (lf 286739)) (node (lf 3422904355) (lf 7822230220953321111580) (lf 3422904355) (lf 3422904355)) (node (lf 14161584323) (lf 117654590062678) (lf 14161584323) (lf 14161584323)) (node (lf 108203214782563847118798886) (lf 8560036929110215540756) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 253969) (lf 1026915279751708683) (lf 253969) (lf 253969)) (node (lf 7046766601) (lf 7822338313941447966760) (lf 7046766601) (lf 7046766601)) (node (lf 129207314800843) (lf 8559919828922833928200) (lf 129207314800843) (lf 129207314800843)) (node (lf 958549) (lf 7969714100451206758426) (lf 958549) (lf 958549))) (node (node (lf 117108525670547) (lf 117657073090646) (lf 117108525670547) (lf 117108525670547)) (node (lf 3288719399) (lf 981879283209945132) (lf 3288719399) (lf 3288719399)) (node (lf 48933972369429) (lf 8560145008904202862600) (lf 48933972369429) (lf 48933972369429)) (node (lf 3391773) (lf 8560181050895361425440) (lf 3391773) (lf 3391773))) (node (node (lf 50031738740763) (lf 6862999526919656341528) (lf 50031738740763) (lf 50031738740763)) (node (lf 3691421737) (lf 8412670160794827784246) (lf 3691421737) (lf 3691421737)) (node (lf 1558297154224209946) (lf 7969714092754625363980) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3490135) (lf 7969786166841337839658) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1409359877) (lf 83569729011723) (lf 1044949475913433156) (lf 1409359877)) (node (lf 95119098552483) (lf 954848889755303964) (lf 95119098552483) (lf 95119098552483)) (node (lf 55531042086981) (lf 909801899371872264) (lf 55531042086981) (lf 55531042086981)) (node (lf 1630363545429098570) (lf 6125039690877872898070) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 1433735) (lf 98965106982964) (lf 1433735) (lf 1433735)) (node (lf 1400875) (lf 981877084589342760) (lf 1400875) (lf 1400875)) (node (lf 112713566560397) (lf 936831194992132104) (lf 112713566560397) (lf 112713566560397)) (node (lf 16510681304) (lf 8191210137324945391642) (lf 16510681304) (lf 16510681304))) (node (node (lf 84023517546404981246148614) (lf 125351037239307) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12819226791) (lf 8412535051706494795828) (lf 12819226791) (lf 12819226791)) (node (lf 52232775721043) (lf 972891877848842248) (lf 52232775721043) (lf 52232775721043)) (node (lf 3326247) (lf 8560036937906308562980) (lf 3326247) (lf 3326247))) (node (node (lf 18143888236557) (lf 819738701910687768) (lf 18143888236557) (lf 18143888236557)) (node (lf 11584834534455803985946) (lf 8634103147273783115830) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 6376087631) (lf 8560054939110678544396) (lf 6376087631) (lf 6376087631)) (node (lf 3539297) (lf 8560199070791429079082) (lf 3539297) (lf 3539297)))) (node (node (node (lf 1122313) (lf 85770967498780) (lf 999913480042299466) (lf 1122313)) (node (lf 56628540153895) (lf 6715389554328785485864) (lf 56628540153895) (lf 56628540153895)) (node (lf 56630687948871) (lf 1044923082332766240) (lf 56630687948871) (lf 56630687948871)) (node (lf 909415) (lf 7453250300183650320406) (lf 909415) (lf 909415))) (node (node (lf 11879456905) (lf 100062001020939) (lf 11879456905) (lf 11879456905)) (node (lf 129205167022243) (lf 810742497772208172) (lf 129205167022243) (lf 129205167022243)) (node (lf 14966989007) (lf 8560009900915381501960) (lf 14966989007) (lf 14966989007)) (node (lf 3211529) (lf 8781650062872800903194) (lf 3211529) (lf 3211529))) (node (node (lf 2214797335) (lf 6198808653873847435288) (lf 2214797335) (lf 2214797335)) (node (lf 97318323159184) (lf 8043735278220454035508) (lf 97318323159184) (lf 97318323159184)) (node (lf 122609976631495) (lf 7305577262904345001996) (lf 122609976631495) (lf 122609976631495)) (node (lf 3359035) (lf 972891879727890468) (lf 3359035) (lf 3359035))) (node (node (lf 87971467526284) (lf 8412679151501408124952) (lf 87971467526284) (lf 87971467526284)) (node (lf 4094009373) (lf 8043744298613848326220) (lf 4094009373) (lf 4094009373)) (node (lf 7181475939) (lf 7969903243938975268876) (lf 7181475939) (lf 7181475939)) (node (lf 3285391) (lf 936857585955946544) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1400971) (lf 1026913083346157608) (lf 1400971) (lf 1400971)) (node (lf 26940786663461) (lf 8633886966795087544360) (lf 26940786663461) (lf 26940786663461)) (node (lf 7046995977) (lf 999907976779907142) (lf 7046995977) (lf 7046995977)) (node (lf 24696913968) (lf 936859783234404374) (lf 24696913968) (lf 24696913968))) (node (node (lf 14161240211) (lf 1026932874555457612) (lf 14161240211) (lf 14161240211)) (node (lf 11068316686594672508964) (lf 7896125292435443646508) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 5839167571) (lf 8781397851398063046664) (lf 5839167571) (lf 5839167571)) (node (lf 3195157) (lf 8191147090228696973344) (lf 3195157) (lf 3195157))) (node (node (lf 88520954929289) (lf 7895963151853741735960) (lf 88520954929289) (lf 88520954929289)) (node (lf 3691405335) (lf 1053941275965521972) (lf 3691405335) (lf 3691405335)) (node (lf 53332287348761) (lf 7010456379322219577356) (lf 53332287348761) (lf 53332287348761)) (node (lf 3408201) (lf 8781505954281794551846) (lf 3408201) (lf 3408201))) (node (node (lf 6509830173) (lf 6862945485923151052828) (lf 6509830173) (lf 6509830173)) (node (lf 516145) (lf 8634040113371674230868) (lf 516145) (lf 516145)) (node (lf 128108474425509) (lf 7305604288900155785236) (lf 128108474425509) (lf 128108474425509)) (node (lf 3219847) (lf 8191237178713918963774) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1138823) (lf 819738704125280280) (lf 8781623061066245931070) (lf 1138823)) (node (lf 15235063971) (lf 8412526031313100505116) (lf 15235063971) (lf 15235063971)) (node (lf 15235342531) (lf 1053959967663243350) (lf 15235342531) (lf 15235342531)) (node (lf 7047274597) (lf 8560081965106489327636) (lf 7047274597) (lf 7047274597))) (node (node (lf 253963) (lf 819754091852234763) (lf 253963) (lf 253963)) (node (lf 97318121824393) (lf 8633995053186144632872) (lf 97318121824393) (lf 97318121824393)) (node (lf 8634058124478226456714) (lf 6124985639985762959368) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 974935) (lf 936839992293244954) (lf 974935) (lf 974935))) (node (node (lf 117110136316053) (lf 1053959967663112203) (lf 117110136316053) (lf 117110136316053)) (node (lf 4228243499) (lf 1026915279752134700) (lf 4228243499) (lf 4228243499)) (node (lf 12544308436063486623764) (lf 7969876220142187741192) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 3178785) (lf 8781559994178788212768) (lf 3178785) (lf 3178785))) (node (node (lf 85232590957989897410068490) (lf 8043591147639215128600) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 434217) (lf 963870382258569270) (lf 434217) (lf 434217)) (node (lf 120410684874907) (lf 7969732107153134878732) (lf 120410684874907) (lf 120410684874907)) (node (lf 3473755) (lf 7453340383171314171946) (lf 3473755) (lf 3473755)))) (node (node (node (lf 2483134469) (lf 810733698323546123) (lf 8781695121958818873412) (lf 2483134469)) (node (lf 125905692565667) (lf 963856089010061340) (lf 125905692565667) (lf 125905692565667)) (node (lf 125908377247941) (lf 909804098395127820) (lf 125908377247941) (lf 125908377247941)) (node (lf 131407411962059) (lf 7453205264187376533526) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1187857) (lf 98962892029963) (lf 1187857) (lf 1187857)) (node (lf 90068884478223274941366282) (lf 1053934678895755304) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 114362968260748) (lf 5903651732698609958920) (lf 114362968260748) (lf 114362968260748)) (node (lf 7449862207) (lf 936856484967907354) (lf 7449862207) (lf 7449862207))) (node (node (lf 118209782161559) (lf 6845890571) (lf 118209782161559) (lf 118209782161559)) (node (lf 3288703017) (lf 7896044232040197341236) (lf 3288703017) (lf 3288703017)) (node (lf 48934106488855) (lf 8191327221019652587528) (lf 48934106488855) (lf 48934106488855)) (node (lf 3260715) (lf 8560054952304818077732) (lf 3260715) (lf 3260715))) (node (node (lf 10478020867438799962132) (lf 7896125281440327368728) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 12752216218) (lf 8412670162993851039802) (lf 12752216218) (lf 12752216218)) (node (lf 14967062742) (lf 8560081960708442816524) (lf 14967062742) (lf 14967062742)) (node (lf 3457381) (lf 1071971071932874794) (lf 3457381) (lf 3457381)))) (node (node (node (lf 92919001391241) (lf 1053928084040663068) (lf 1044953874765250648) (lf 92919001391241)) (node (lf 88859811120685952419553286) (lf 774711501327269928) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 113263053914246) (lf 855777395541000234) (lf 113263053914246) (lf 113263053914246)) (node (lf 7449927759) (lf 7305766419586253045782) (lf 7449927759) (lf 7449927759))) (node (node (lf 14027202705) (lf 918836583665713163) (lf 14027202705) (lf 14027202705)) (node (lf 8633913990596238000266) (lf 7822239236948668891180) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 16040714443) (lf 7453223270889304653832) (lf 16040714443) (lf 16040714443)) (node (lf 3178765) (lf 6494001599448057430048) (lf 3178765) (lf 3178765))) (node (node (lf 5972893719) (lf 7822122132363240767512) (lf 5972893719) (lf 5972893719)) (node (lf 1482805) (lf 8634031088580233429044) (lf 1482805) (lf 1482805)) (node (lf 135804653068439) (lf 8191020978444014092300) (lf 135804653068439) (lf 135804653068439)) (node (lf 3506491) (lf 8560054953404329705510) (lf 3506491) (lf 3506491))) (node (node (lf 6375612447) (lf 8412697165899917639704) (lf 6375612447) (lf 6375612447)) (node (lf 4228309023) (lf 981896875395989580) (lf 4228309023) (lf 4228309023)) (node (lf 15369789635) (lf 972891878117277708) (lf 15369789635) (lf 15369789635)) (node (lf 3457393) (lf 8560199074089963962416) (lf 3457393) (lf 3457393)))) (node (node (node (lf 80999653353768227677749252) (lf 1053934681110429736) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 26940786663433) (lf 7896026211044618059816) (lf 26940786663433) (lf 26940786663433)) (node (lf 58829979623499) (lf 130855843307630) (lf 58829979623499) (lf 58829979623499)) (node (lf 974947) (lf 1044949472826425366) (lf 974947) (lf 974947))) (node (node (lf 46732801122323) (lf 963886874261880843) (lf 46732801122323) (lf 46732801122323)) (node (lf 11068316686594672459788) (lf 8633995055385167888428) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 6107586627) (lf 7453277314084833198088) (lf 6107586627) (lf 6107586627)) (node (lf 3162391) (lf 7453340377673756033056) (lf 3162391) (lf 3162391))) (node (node (lf 119307817394325) (lf 756688307127386136) (lf 119307817394325) (lf 119307817394325)) (node (lf 7986405415) (lf 7822257256844736544822) (lf 7986405415) (lf 7986405415)) (node (lf 5973385241) (lf 936833394283855884) (lf 5973385241) (lf 5973385241)) (node (lf 3375437) (lf 8191246172719034187814) (lf 3375437) (lf 3375437))) (node (node (lf 88521223381137) (lf 8043537106642709839900) (lf 88521223381137) (lf 88521223381137)) (node (lf 499745) (lf 8634058127770183745620) (lf 499745) (lf 499745)) (node (lf 127558718603428) (lf 6051252713483388846100) (lf 127558718603428) (lf 127558718603428)) (node (lf 3441021) (lf 936857586895470654) (lf 3441021) (lf 3441021))))) (node (node (node (node (lf 1204363) (lf 918817896196046872) (lf 936857587298123844) (lf 1204363)) (node (lf 1017906985415508131) (lf 7822239228152575868956) (lf 1017906985415508131) (lf 1017906985415508131)) (node (lf 1613893) (lf 1026940568653824090) (lf 1613893) (lf 1613893)) (node (lf 7047258153) (lf 7453376399873705295892) (lf 7047258153) (lf 7047258153))) (node (node (lf 647215) (lf 918833285130780683) (lf 647215) (lf 647215)) (node (lf 128104984289445) (lf 8412670153098246389800) (lf 128104984289445) (lf 128104984289445)) (node (lf 42336231399437) (lf 7969660047360073564168) (lf 42336231399437) (lf 42336231399437)) (node (lf 7986667575) (lf 936842191316533274) (lf 7986667575) (lf 7986667575))) (node (node (lf 954862087250813074) (lf 1026940568519524363) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 7449600047) (lf 8634103141776224976940) (lf 7449600047) (lf 7449600047)) (node (lf 119311307530437) (lf 7969885227341442498568) (lf 119311307530437) (lf 119311307530437)) (node (lf 3195173) (lf 1071971071261786144) (lf 3195173) (lf 3195173))) (node (node (lf 120409073868947) (lf 8633886957998994522136) (lf 120409073868947) (lf 120409073868947)) (node (lf 1405152774043533336) (lf 981884780768084022) (lf 1405152774043533336) (lf 1405152774043533336)) (node (lf 120410617757850) (lf 7453232280287582666764) (lf 120410617757850) (lf 120410617757850)) (node (lf 3318163) (lf 8781505956480817807402) (lf 3318163) (lf 3318163)))) (node (node (node (lf 73735) (lf 837755301926486044) (lf 1071971073811923014) (lf 73735)) (node (lf 125906229469349) (lf 8634058096983858167836) (lf 125906229469349) (lf 125906229469349)) (node (lf 1026937276964839618) (lf 909811794976522266) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 130857656139978) (lf 8560009908611962896406) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 2214731785) (lf 918834384642424843) (lf 2214731785) (lf 2214731785)) (node (lf 96218878664867) (lf 6715425585324827770924) (lf 96218878664867) (lf 96218878664867)) (node (lf 5302214727) (lf 6493974564656153624584) (lf 5302214727) (lf 5302214727)) (node (lf 210014103650366) (lf 936859783502839834) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 7896026202252887867526) (lf 128652189450336) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 401449) (lf 837768493582991412) (lf 401449) (lf 401449)) (node (lf 103367511405016791359471638) (lf 5682263784414951669772) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3440941) (lf 7969786163542802956324) (lf 3440941) (lf 3440941))) (node (node (lf 88521223397525) (lf 7896161310237346398232) (lf 88521223397525) (lf 88521223397525)) (node (lf 4094124085) (lf 1026922976333529146) (lf 4094124085) (lf 4094124085)) (node (lf 53332690018337) (lf 8191210129628363997196) (lf 53332690018337) (lf 53332690018337)) (node (lf 3424615) (lf 7969849220534656024624) (lf 3424615) (lf 3424615)))) (node (node (node (lf 92369178402950) (lf 810740301231980584) (lf 1071984268622545000) (lf 92369178402950)) (node (lf 100617059377319) (lf 6862999535715749363752) (lf 100617059377319) (lf 100617059377319)) (node (lf 5973270597) (lf 972874284387729456) (lf 5973270597) (lf 5973270597)) (node (lf 131407344681134) (lf 8560145016600784257046) (lf 131407344681134) (lf 131407344681134))) (node (node (lf 1812111379) (lf 102263910301754) (lf 1812111379) (lf 1812111379)) (node (lf 33538393350187) (lf 819749697026965548) (lf 33538393350187) (lf 33538393350187)) (node (lf 8781650092566125297862) (lf 6494001586253917896712) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 3293453) (lf 7969741125347505913888) (lf 3293453) (lf 3293453))) (node (node (lf 5972893717) (lf 702645111598841880) (lf 5972893717) (lf 5972893717)) (node (lf 3557072917) (lf 963869283149594676) (lf 3557072917) (lf 3557072917)) (node (lf 9076770979996205891734) (lf 7010438364923710062604) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3522881) (lf 8560081975002093977638) (lf 3522881) (lf 3522881))) (node (node (lf 4228112407) (lf 83569729601560) (lf 4228112407) (lf 4228112407)) (node (lf 105015911309487) (lf 1053954470105055308) (lf 105015911309487) (lf 105015911309487)) (node (lf 1053967672365564066) (lf 8781650055176219508748) (lf 1053967672365564066) (lf 1053967672365564066)) (node (lf 3359091) (lf 1071971072335527984) (lf 3359091) (lf 3359091)))) (node (node (node (lf 112711552868493) (lf 837764092583575563) (lf 112711552868493) (lf 112711552868493)) (node (lf 57727112241161) (lf 819747498003709992) (lf 57727112241161) (lf 57727112241161)) (node (lf 99740291233317385788735498) (lf 1071984262515638376) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 811059) (lf 8781695096670051434518) (lf 811059) (lf 811059))) (node (node (lf 46732801187861) (lf 1026937272601968724) (lf 46732801187861) (lf 46732801187861)) (node (lf 97318390243469) (lf 8412670155297269645356) (lf 97318390243469) (lf 97318390243469)) (node (lf 14295916691) (lf 8560081958509419560968) (lf 14295916691) (lf 14295916691)) (node (lf 3293463) (lf 8560145022098342395936) (lf 3293463) (lf 3293463))) (node (node (lf 972865490711134356) (lf 6862963498122637312024) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 135802505322663) (lf 8412553067204515938358) (lf 135802505322663) (lf 135802505322663)) (node (lf 14564384921) (lf 8781343810401557757964) (lf 14564384921) (lf 14564384921)) (node (lf 3539277) (lf 8560199068592405823526) (lf 3539277) (lf 3539277))) (node (node (lf 10805805200) (lf 6862963500321660567580) (lf 10805805200) (lf 10805805200)) (node (lf 4765294659) (lf 1026937270118940756) (lf 4765294659) (lf 4765294659)) (node (lf 57731273482279) (lf 7305631310497920057364) (lf 57731273482279) (lf 57731273482279)) (node (lf 3359103) (lf 8781541996272953114686) (lf 3359103) (lf 3359103)))))))
set_option maxRecDepth 524288 in
private def p37512 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x486c1f78cf71ca636cc0a980b92285476e06091daa43709d490d52259ece3ef46838e59061e030413b815324470764910c3752285487e1f78f8ca43b0fbc90dc27b19ed48661f783f11dd5485e1b883731c91485674a8ea919723a8c716831b04ee0dec060815303be450a909c5ab16091dd63ad8774a4231fb4381520f81ba051c095520d80da4802905c02708790176023805ca413084c1225149a2920af2842c06f210947b602191eca40f03348a852058c3243aa373c6e70141474e02191d2a407035c26680b4a403035c8ffc4cf016947f61ec8a1ca3f7012489c46f382d60162372c7cf0de51b8601f80a1007e1b8437287ed0fd21b3437d8055025609b41b58262a3f3019c8c451f7835607e28f0c40323c147d60028054a2bb457405051f3862a44ba8f8c0d723dd1d963b287718fde1dc28f7c06f064202d224bc071092d47b61b88258a2bf02848af812c893701c424d51eb80960c8c05a51e986e244ba8f3c37b2311479615e800f032118263049086a3c7462c39a46eb8dd602828f0c62d08fd477e37080a0a3bb44cc12951db82a6450a3f0c7f50fc21a0a8ecc3d514e1475e01f8273006201528eac14d017e09dc1879143807e459c3cf872d04a2003c0029142a2cf00fc36a86ff22cd45768ae8256a3a703840ec8067074e0dec0c891c522c21c1a8e8c79f0e71473e05984e8a39b01242a4813ca3970854182476d8eb61db28e4c6e30141471e8c586daa38b038409542b5874e0ad28e1c4f50b4a16328e0c32507c946fe60f847717c146f603382b4a377200c3a8c7f50ea11c6e8b0871aa3731f3c39b51b7808e033c02e51b5856e46ce03b91b18e721e7c36f51af819246b617f8344a35701ac06482ff010546a68d480f901fa28c28d4c9c901fe25828d3c8030f271fd43c951a5a2c21cd28d1c6e901411e0e3fa8782a3431a5c2d586bca33f03148b5c04722d546760639158a33705bc02f519989a202d28cbc4dd0b7146560629178a3270adc8a4c0a122921cca8c8c7ed0e61463e104860b04b146363f48728a3171fa43685185808609dc8c25189808202848af81328e9f20043a7518781aa08028c2c02f00a91b663f786d8a10f1a0c35890870fbd063e37087310142063c15e51838d7a1ffe35890870ffd460683b87b0a2ff019c021820922de0adc393917d8fde1cca8aed15d0e5145ee021916ea2f301ac0415177940a28641148a46a2eb1b9405047678fd21d9a8b9c5b90ab145c6396879f0ed545be1048252a2db07140fc516b828a016a8b4c4030a7611428b3c055000604aa8b2c07122c7132c05a515ba2b602828b0c7e90df5457e37d915d8fd21b928adc6e7219604aa8acc06b038a020a8abc7ed0ded44b602a80a1225a1b328aac7cf0e1144fe89f8724a2a707640955151808e016a8a7c7ed0e4945360238058a2971fbc38251498fde1b8a0d2c06d0349451e072813aa28b1bf43e7872aa28704ac02a91418dee44fe3f686cca27b1c6489dc7ef0ddd44c60379130a27305bc02d46c98d921cb289bc32f071144d640187c58fea1f12899c72d01421b24374513186560b520d4c06d035144be1048250835303ac0d4512d8fda1b82895c0a707d144a6025832f0426098a02fc04700bd449e025832f04260992892c8070faf19a4365c6cb0fad448e0148242a24301b40d4511f89b216f288ec21b0d15446e09b8388a23301f425d511783ee073a29ec69b089214f288ac3e5222702cc2dd51058d62171488287f2a22342fc015510b89f215ec885510f8d321af2886c11306c9442e08c8526a2131704883c783220b1fd43d2510383ee04540e4510189f215f4860c1150a4d1d1e35890c10e8d43fe08b8364a1fb193c224903e8fc71f8c34147858fd61e1287dc7990f5a1d5a87cc7810f2320043c850f78a7a1e043c5c8010f1543d63f58746a1e7009401385dea1e30ca416950ef886e12ca876c48b096543ae35c84eb8cce1ffc40087d089c3138405484eaa1d31a3c2b484ef0a29439e0138438a1cb37141758fcaa1c708541dd50e1876e0eec037821506560b4a86fc5550a9e03c286ec047019e0a7402c50db808e0a8402f45618826158286cc07109a6104c24d50d781ca046a86acd2f1a66119468e50d3815216e2868c4d90aaa16d2867c04d08ad433602380cd02ea016a3b4c76921971f3c37e50c9809a134c22b50c7815a02c401550c58d1a17ac861c6b10f6a43063f587f6a17f085c3454455809a134c22a50bd8d4216da857c04701aa42ba85dc4dd016942e634286890ab942de26785b4a16b16a42e250b3819a05bc0fd50b1819a011c857c17b00b542b6072811ca157133c27450a9808e033c14e805ca14f011c150805ca14b034c1a550a3864e19822b0c07109a6124a2adc5610d0e156a849c071081a424a850c4cd213f01342058456a13b1334274509b808e034402e5099899e16e284bc047099a115a84ac04701a2016a849c4ab0996124a848c4cd08a9423e281850506c6423611c802aa11711dc2c590898d621e44843c8010fe1421619682d4a1070864168508188ee18ca3d9c7f50f6541fe177907d8d621d043ec87f8a0f711dc2c8507981d203bc0e4507790021ffa83ac0ef034541ce27e84ff005541c619e866ea0df0d541e9906d877a0eaa835c219065209aa834c5a509ea162a833c33d05dd) (ReplayFast.packedGroup 6 0x1b1636280148d871b0c00a46c18d820052394c04323e51c96070804122a51c760e892388e3301bc8784703809a4242377c0d52155124e0388492811701ac045408780d6021a131c04b04c512560388494893301c424c426b809609aa133c04b04cd0996025826484d3012c13442d980de0b62168c06f05a10b4e03782d285ab01bc16a46e980de420a16bc06f05ad04ee024813a828301240a041438092050a042c06b010902260358088827f012409f413d809204f2371c06d20e9068e03681a2834301b40d041a780da069a22cc04d08b1116e026845a88ab104c22a46d181a2429a22bc04b20d5063e0e2817523d105261d083e281eb03148a840a186664662041c14901ea3d9c7de86fd1f2e082475480651f7a0c3c8a38e19010636ec05e82e1006a06c48da40839d52451c70c80df1f2e08240328fbd061e010c633806b018e0f5c68380c104ee00bc0508145230a1b3436787ed0fde1b0439287310dde00548b7912f056e174c34e836d05b60b7c04181ab02bb040c27990868143451c70c8ea907ae341c0178fbd0182037c7cb820900ca0c3c02180490276050401280ed23d206ac2cf80a1013a077480285490aae400c345815d230a1b3436787ed0fde1cc40c786ef056e276c08082db05ba17541ab82491e89028601782770182037c1048065061e010c22b815d2006152c2a48ff50142401222bc02f04ee030406f820900ca0c3c0218c67230a1b343f686c10e061c9400a8191032645bc89785d309ee0ea41d2869d210d0f5e06391fa81eb052438e8719247603d491283d722b2019418883a704120af422b827723c9115e1888cc72462322a1ebc06506223d546728edb1b3e0e9c06081af005a0b8437440f581ea487a050c4c50142477437187ef0d86111400a40f5a28e0c440248067247a37c474a8cb91aea00bc0218209018209dc17082b70e6a1ce43f4879f0da21ca436f91f7225e01dc0a280f507ae04ec0138456a47b019c8a3831103b60e9c91f8209057a1cd43f4923ca48332740d88c8aa47f019c6cf8e0d05c2037c0d882b9237206428a3c04902d2451a38cc71d0e3248ee7518f5b246f3e3403283a70636082491b523980ca037c0d681908e331c6490f47418bb600aa399c7d90e811c6638e87330e324894104806706220e9c91bc2bd0e6a1fa491d473380ce0c4438e8149246e0824399814502d248f43f48735057a0e9c65c8df123ee44fc91c523d862248ee394923980860dc490d912ea3ef03048c247338412019c188804902760504012802701b603948fb8cb91be2030413b802f0e66115c15b836505b60b741b8815b1d2226c41248ec18baa1912399c1e31d8615542a48ebb08ce3b0222bc2090086019c39a87330fd21fbc36287290dc600548b780a1088a12f422b8ebaa3ef031c8fb872ca46f031c03383110e3a05246728e95007e03040ed83a7246a05140b48e0d051200bc06f80550d9a1fb43818731032206ac37b5235818e08028f4c0c703f11c760a4871d1d4647a47ad5233809205bc09d51e99f1a0c6c1049219009205bc859813b0356036c396471d82921c748f4805b22b147a602d91e8a46302f417081af23e948be06d80e50e5a48b691681af035a3542916cd8d036238028fac067074e0af439c879f0dbe1cb40018076a3d34894104806700860c441d382bd0e6a1fa4394837123e9479639a87e90e52010c18891e8a3670adc39c879f0dbe47dc03b472d80ce076c1d3922d03211c7602d871987e63b6a382c0670e3a1c643e787ef0e6e1c148f246e9a3660ae202dc04902de033402d414982921ba47b38fbd1d523e5c72c86fb0dfb0fe477b46fb841203840ec8065061e010c37d8dbb05c20adc39a87e90e520dd48fa46fb84120c3c021837504ea44bc39587cf0e521bf43f4812b0e6a052c15b8e1905b64672374c3ef1d463d6c7c68e5300ca076c1d380e10636082415e87350e721fa43cf86fb0e1647140c8814503d206ac77580cd03f1112e05e8043008e0814137803704a21cb43cf86e90d8e1bfc050801502660ff4225852d1f4a42447d45215a19a38328acc3f31dc5016618892151c5a0dec917820900ce010c0628047028a0164136912f0e521fa439a82b705b6053c0a591591d1548be1bd81df06224874912c3f31d15487610480670086031413a912f0e5a1ca43cf87e90dfe1cd409582b701ba0b6c8acd1591be14856104806706220e9c15e87350fd21ca40218311242e47d613a912ea38b076c021837b238905260a492251d511c2600c802708ad052690a921d1eb63d546728e951c92485c0a446f780ce01ac15c82db0105052607081db074e019c1888149032206ac37b814d1db6031c38446f783b6030401f83a700ce0c448e286f70dfa1fb43e786cd23ea1cdc19b82b8a3eb00fc03391670f3e1ce48fa82bc8e1305140fc4149807e019c38387090fd21f3c37d8737238a0ae40a6814905b63b6c8ce8e0ca43b485490b831b0086487465c8ea31d3a38b4060827700ce08240ef91d5225e450c745872902921fa46f88735233a0b6c15b521d8636010c032922f074e082415e87350fd21ca490e912ea45f48bc7c6445d809a1172917c31b03b6393c67891db84ee476a916d1b9057948ae2dc85bb244f14042cf51b9a3721c2290ad215244a485c913922987de3d6a913c1db0636)) (q (ReplayFast.packedGroup 6 0x327406f8e73195a0cf46178209061a1f3c15b873507ea1bc48c6923504a205c41b5837706da0e3469483ed0356041428791590c1234b201ec0c705720f5c16d9195010e06ac8fa80df230a05bc0bd8e731ce239bc104804300ce12c4731803d0a26040c37686c107fa0ffc84b8e66a4330774907c4c52345480e0128365049147d68c2816f1bca39ce1ba86fb8e52451439245ff86660f821ebc0c70572082418687cf056e1cd4378918d04a21a748fa837507ea0db41c6920301be1bec08283d722a205bc8538e4087af480c06383d723f639ca1ebc5ff241e0f5c8588e70a41f1a3c2879086a407031c8fd8de4a3eb06ac1f651f3818a01728f2c36b23c70e841f051e18f22169c2c551df881610ea8eec2070062315615b91e300a90ae615c8c54a3ab00dc10391b180ee46c415b4c5587f23b6a3fcc2db071f07248ca433b85b606ac8ca42b98676367c17080bd05721fe413680cd22a638340d880df006a01dc36d86f122c2466c8a68e49028a1c941c781008573367c05e82e1057238340d8803500ee1b6c8c58c5519ca056c02a4c559b3e383401a80bd036201dc36d91610de2037c903814502de0404298ce49071a1c9215ccd9f017a0b8462a830d219a339401691d5028a05a40bb80551c923dec36681d901c245fc8ab919106de0de409682b9056e14c41d28211210d475610080d51ef1459e1b583e6a283450402a433b86760a047968289051633947bf86d11ef11fe61448ce486771fe41b580c700b20c348b38e0d01be1bec7969235028a47540608f7919ca42bc0b78f7b1c921c9437c913b22fa0cec15b800507da06ac081850d0a263dc484d84b1088208f404351d5828a037c1b580c700d60c34033918f19ca00bc02a86cd0d9e455c89d87251c9201241c08137026a05c47bd814500d60fb40d58103077614342898f71236a00ac85f850b222a16728dac411081e1a2a8c7c14506d6011c0b78e490082076439290cb0dce12f405a83331f0213249158f7ca30b031c8a85167861a46740c7880105b633940a28169018239240ec91670e4a474486582b70da6001402a517f80aa450439247f98ff201628b4d1691ee145be043916989623de28acc33307cd1fe61dd83e28df70c3416e803b01050fb606381fe8107081c1af82b704561c8439a405981060dac3fc804300b21bec7de8ea31f1a316c6d98317074e076c0328209057a1cd439b917d231a455412c869522b23bac0d780bb07da06548e485af0cae45763ff86b8a2b33ef4104912f1c2a0c5c1d3836b057a1cd48c6825104da486c8a9c0cd02ea4532897c1b10ff543c63f390d58f56170237dc6fb243e3e5a864c0d509c542460d88e1102d203943fe5083894241d63be87e6a0d706ac85946fb8ff20c3c02c808306d6082437d8d7505c241ac15b46fb84120c3c37d906b8e6a463413a8250a0cf463439446fb857a0adc1d382e11b7501663fc80590df63ef491b8ea28dfb053439246fb8dfa1bea801d1f71c2220060e291e88dfb1fe4187805901060dac10486fd1002341c13b87290e4e45f419e82b69003200413b83f3198d2006104830f06d61ca4393917d057a0e9c91247fd827a1a941c246fd84120c3c1b587fd1a0e09dc39487270d9245f436a82b705b6467437e8e188ffb0dac90d8209061e1ca439386c922fa1b5415e82b7074e0b6c65c919d1be21bf60ad91f680b3016437e92191f791bf602c87f901060dac37e8ee307e63e5a37ec6fd244a3aa237ec2750df91fee06f872c8dfb082418787290e4e45f415e83a70df901663fc808306d601647de8ea31f1a0c5c1d38209057a1cd48c6825104da466c1c1405980b21bee1f78f9680b303148fd87f900b2396437d8ea88ff348a47b346e180961b823fbc31723e91fd602191dc8fe7010c8ae47f188264322396c3170e590ad603382b48fdf01a48f047ed808a463a260c4c122d11fae30990d48fd3034c0ff47e583a6483a3f1c04d24051f660e991d48f9f0c548bf4055807e01522f4c68d0bd10646032819084a3010c12842bb80ce0aea15bc067056d064e0328192832f01940cb407780c601da23dc06908f511460228450832b01940ca42558086095212cc04304b1094e021825284af010c12b4133808204ca096c041025904be020812e82630104098412b808204aa23cc06908f111f6034847c80f3018c03c43618d220d8228cc68f0a311476347851c8a371a3c28d45178d1e145a15ec067057911fe034847e8a2b1a3c28a42b980ce0ae23e4c3c720cd17ae34685ea8bcb1a342f245e78d1a179a379c0490de51f0e3f587e28f7f1fac3df478d8fd61e323dac7eb0f691eb63fa87e48e7b1fd439e470f8fea1c3a362c7e90d891c863f487208de31fa437847618fda477a360c7ed0d811d7e3b0875e8eb31d843ac47498ec21d223a2c7610e891c563b087148f571eb43d547998f5a1e623c7c7ad0f1d1e263d687888efb1eb43be47138f5a1c4a204c7d908111f063ec87c88f7b1f643e0477b8fb21dea3dbc7d90f6d1b1e40086c68f4320043e1479f90021ef23adc75b0f411c8e3cf87228f3b1f3c3ce474d8f9e1d32361c7ef0d851c7e3f7871e8d631ff435847e78ff61ac23f2c7f30d611f7e3f886b08ec71fe435847398fee1ac2341c7e70d051cc63f286828d8f1f7c34144098ec6102200ac6c70029) (q (ReplayFast.packedGroup 6 0x16415c801504ea3a74187815d031e3b0e0ec8148831f063c70880df00d603340328c5900860f44761825104ae0014106820b040a3cc483591c922ea44ec8a591610256393c0b7919b23d20a840d58faf0326064408081030c0a0efc1d584f1236541ae02384bd016a3ea419986d11f62180c7d74ec3819a1cac865812b029105760668375029347ec727401585720c3c104801505c20adc39a918d029209d41c9872882930ae4104830f002a0b8415b8735231a462c05e8073029209d439483f906d60dd47458e2d228e37c40ae8035197241ac8d84015857205246ba82751d860514926801502c203d465c524d828a031c4008df102b648768a88cb89d870fe4761506782d64542761c2b9029209d46ba8209061e3a2c761919d10020b6c0b482b71c5a1cd41ba90669d8705246ba8e8b057209d402c8ec31972082418783d11be247dc366914f23221ca415b82bd06da0b7c1d68759187e1ac2761d21d018e063c6f8924d04ea082418780dd06ea07843948ec30e4e1cac8be90cb057a04bc1d0852d2229494626785baa43b09d4187921d031e200465c816901824884716521da4a2030490e8cb8a4a337c4063827500d6019c1878043243a32e48fb86cd229e1d8439484bd06ea38b402480b506663b1c26484c71d863aec927c55508b54876063921d249b47ec716521d861e0dd490e524b86ea1c928eac2e523a949262f7868aa48f0d4c1d551b185c246c215cce9505723d52922c029048d490e06583150412010c0198fc70962021c16d82b70f9e45f48e490a1088e3f3291fc0c708de11a47e38fcd096248f626684e2a477031c27452398f32162a782cf0503fd48de3a787dea46300a421d4015802a3a2a914d0bf04891c6e2df853503ea1c6c09652258a7604ca90cc0b506663f628fac6030c0e3f643288fcca3671d64341512b8666198278ac231005505261fc81489c3f0b6c8fa4e1ba1c6090a689c36b07c1315632285d50bba09220a4c2b904ea005201ec40b08b9005615c8209061a00540608149007a3634170802d056e1cd48c58f1300a900f60a480150572016401e80a701aa344c0608209061a315470d86cd229e464412882b706d60b848a38e669c3701540168dcc98ab0c340ae86cd0a1f0824287415d818247dc02a802d1aa100f60a4801501820ae4104830d00b2057401e814502d2399c170802d18a900f6060820900860c340338f15007a059c0a98dcf1ac2451c072836b027a4734394854b1ba21b2490c8dc6807b082478a80c1007a3654733914701ca0e041b5813d0e521b2436a80550066370c8da8e1b1b9e1514291868b0be210f270dc4671b9a371c61bc4cd219d05760a4801501820ae41048043061a019c70d81451ce6387c16f82e1186e354406f802f23ee1b34367918b229e4644360913b04a245ec15e85d306ee0db40ae83fd097a11348678dc682bb45d40c4815c9c3f0514104830d056e1cd48c58e1e9c37052470d4f1581820c3403382e1005a46ca70dc1cd03f1052600a80c105720c3470d8f1302913c162c28f049e27019c0ad8e01028a010c0b381531e2638dc072813b027a47341b5854b1e2a1ca478581dd0d92483a782c1ab0325052670d801505720164895814901963c42287d14f232209448f282bc829339cc71b80e500d60304186922902da3c4c28782db010e05241b587290d921b5402a8033244905260358e731c6e143c16d8087018208241868f1109623c14019814900a9143e02480c10412010c18680670f9e0adc39a91d10a1e46348d1825103ba119c1b58f151e1615540a15229841204ec1b587290e4e1b248be86d5056e015416d8033010e489678884b11e0946e60c891b9057944ae70d80150572082418680591c0247dc366914f2322094415b82bd06d60b6c1d0912b23eb07248bc4e1b802a0ae402c91f51c35487e85f8248a3eb051491a518589b6427a70dc0c71c36388e0e281fe9c37031c104830d1c461c9c364917d0daa0adc8fb8e1b05b6021c2588e209c4748d4104830d04a20dac7398e1f02931b348c881490579387e8fb8e1f02e2379270fd1f71c36388c2338e212142387a70dc0c123ee01540198e1a8c130e34080403d81820c3416e91dc802b0ae4104830d002a18248c2803d1b194616104830d1cc600f46454e63828a481a689c209061a373401ec2e10079182600a81450c1203d466346dfa0ce1cd2304c0c7002a113e0a28200807b0adc39a918d0726094200ac2b9002a02dc05e803d1b1a322c8fd8e66807302dc8a8401585720824186803d002a363466382e1056e1cd48e8918d0dbe09441b580390c1239cc71b838f81ca04ea01ccd8d245a0e3c70040158412010c18680671cc6322c17087cf056e1cd48e89161231a1b7c128836b230a451c65681d901c204b48d1852d089e12f468d845d07fa102c00a80391a2546166459241071e3272738c75f0d61398e86680cd22a205bc73382e11cc5399e7398d609cc7082418682b723a21b7c7398de51ac200d40d880768ca30ccc26d80b4871f00d403b403d857200f41c78cc7018a4544304c16b02090e3e06381c503f205d40b48e73195900f615c8059007a331c1c78209061a0b6c3e782b70e6a4634128836b22b2193c78b450f897a194405a83331e2d04167398e36807b0ae402c803d02090f5e19983e4820b) (ReplayFast.packedGroup 6 0x42547bc415d864a033c74a805902de05d47248e0d03b203840ae8091080a3cb4328c29d235d101619282070076020c16d9195035646e419dc3a107c90576023806b016a057418c8f8109a23de20aece9502de392407081d90082011c03580b5097a0194373918f234645541f091d10742057437b4059819e454201ccf551d2a00547b383a70072367c02c8f2d053a466c1c19217077229c202cc207225e485201cce951ece076c7aa83a7002a01640b781751c92485c70680e1025600e437c8f2d229646ac0aec1ab032101667aa8e951ece0e9c00a90dd1e5a00e470681c521660ee41c19217134100e6103831701be00ec396833b0105005600a8f5b1d463e34021831500ca01640a2803919ee486c0b0816702a6056c7758fd31ca63854400914701ca36cc1b591cd027a02e43948fd50a961b240ee920f1f9900e60a28f5b007209f41388fd721b63cea01cc145007205147ad8f8d0412019418a919f1b66398c77581d102b205940a781af1c2a3f4c72991d501ca473479d813d1faa436c2a58fd71f9a181c26287f480b3005475180651f1a3d6c18a804300b2057467b921b1ce6394c2028eeb03a202fc3288db3005a06bc02a86cd0d9e1d8436c850f097a01e4053849d09c63f42328c65101963f42328c06b017e07440248065062a010c3288fcd23621d84366805524863f42328c06b017e0744032831500863f4492180a100aa3f6436691e90ec1101e0728142880b3e347398e530412019418a804318b6194405b80b91fa236cc03580a11fb21c5c7e6860b0f9e45ec16d8727233a45f470a82bd01be00bc1d486c30dde101c202923f1faa19bc35986cb0e611c5e266923a8ca3082403280430ca236cc01680550d9a1b3c8a786d922761ca41b591471c2a037c0d886c1020601e41fe850d093a109421c8fc68ca301241048315008601ac06386510e2e3f548018f051fb2182c7e64717818e01ac03281dd0e2e12f426492188e2f47243b0917d0d9a0adc02a82db005e467470a4651862a1f3c8bd82db0d92467436a8e15005e01522ffd14f22f5028602480a082bb00547ad815d04fa09c47eb8f3b0da23f420aec01502ba3bac7ad8f8d04123a8c0328315008601647398e530bfe02dc05d8db31fa245440b581731c2a3f4c06f81ad0ca23f3438b8f3b0da211947eb47178076020c05e82db0dda021c36084b107fe3f1a328cea31dd638540d680df00d63e340238065099a194479d86d11fae47d470f87ce8ca30824021803b017a1bb436083fd219d17fe7ad8ea31ce6394c77581d10412019418a8ec302d605cc70a8fd301be06b48dc83a10bfe36cc8ea8f3b0ca205ac70a81731fa617fc6d98035008e0c5402e82a11fae1c5c8fb84651f991c5e02191c90ec244ec38b81030ae607d28fbc4bd23ee493601190ce8bff011c18a804300d603142ff8fcd23ee1d8438b81f51e0a16fc7ea51f7897a02d41998fd923d313247828fd48bff082418a80432362468c3fa86c90c161ca47ec836b0bfd46c625e84c724313b0e8a8865181a23f420aec0cd02ba1826136805c85730b94041415d802a3e347ad8ea31ce6016c72940bd80760d7c080401580b20ae4021830f002a3a740328275017a05140ae8cf1018205840b3815302b63b8c7d58e4f1c22451c072836b070204f48e685450a963eb43458fa503ba131423491a31f5e1b24128820508c63cc47d085ef0a46063e8da843c82bb051413a8e9d00ca0c3c0218e631dc6030c0e8815902ca053c7088fab1c9e039409e813b239a152c1b58fad1f4a13148d187f30d92181c1288faf040a436c79840bd802a02f41fc8ee2817b0ae400a82751d3a0c3c02c818f016e02f40608fa91b5233c4035815d0292144e023872523621bfc3648251040a3cc43688faf0c06181c7d886511f49063e02c82b9002a3a740c78ec31b52144c0ee86091f5942ee26e912a8c131bbc7d4451384ea33c401680550d9e44ec36c86cd24220c3c9118e4f07a218240b881691f56384406f81b1032204040818079077e0d6c28983ab0eaa1dec250460980860c3c032827519e200b402a86cd0ec212f48a792112446393c3048251001e42ec09e802701ca11747088fa5036213140c98fa91f5a161485b50bb99e242ec7d684c51f523e94850854b1f4211b47d550bb897a15547d284c722563ec2304ccf1005a0154367913b06d604ec8a380db1c2206c43044ec3802a0ae474e818f19e2016476181dd1f5a3ea4267922aa0d710243985003866642ea782c4d9249d3b0e063806b061e09d49118e4f009201940218ec302d2384406f91f70d9a48443b084bd016a0ccc7d884c9098e3eb47d285551e0a16d2761c0c700d60c3c13a92231c9e0124032804307a2400c40091e90d9a1b3c70881ab24221d8489d80df005e064c0c884bd0202040c27883bf016a0d6c19983ab1f621d5c2649238831f005474e80cd1d86063a225c35f00ee040437886da831f00540c78da9057209d474e8065061e01641e8920702de05d47278e1101c20dd439281b1006a41ac22586f90dfe3cc436c913b0d9201dc080825105b60d5c1018242a3630dd4392914504ad41ae01a81b101be09d40328c59061e0dd4392844b0df21bfc79886d92276452c36482a100ee040408181930322094412b8faf05da0d6c27883ab041a18148d9418f819a)))) (q (q (ReplayFast.packedGroup 6 0x4754104912f23a61c0470a816b21ba0fc4768472180e60c5410481ab035e48b46638ef7074e0af439a91610e42471471b922f02d61bcc86e811b04da3b441ab803705ca08aa32bc3150412019c02186f70ff2341c1d381db225e1fdc8e982bd193a0b6c656873522fa451c8c691c906d60964394865704da379469647f9862a47543fc8f45053a466c67b4de5864e0d223fcc31504120e9c396912f23a60af406d8735231a19440b7923321ba0dac703872904da454a37bc073062a08240d581b10de2341c92083a7057a1cd48b091c5195a05a40fc46f18de238648a9826d1ce642cc72c46f1862a08241d382bd0e6a45848c691c5216619466f2915304da169e90b87288073001418a820900ce010c00a80390dee138c3288d071916331c1d391d300d61c1415e8cad03ea1cdc8be804922aa47240ca84bd0b0a169c69590d1016a346c19384c71a5919463288dbb07e23632328c005002a394c8338e0d062a082470c80df1cc6402419386510ff20ada328c7350de202f43288f449cc7383470c80df00ba17fe18a826d053a17fa729ce0d19ef33dc72c4e49864e46ba706c31504120e9c39691d3057a037c39a918d0e02383470ac3f11c011c061f88e368def00e400282090dee341c645872d23a6037c6568c9d02d245b237bc039000a0c5410487011b760e9c39691d3057a036c06f8d610e6a48cc6a886f3231a0dac37b4701808e00e400283150412019c021801500d6385438081c5100238645468735056e0b6c7248e5902de02d486e84bd06d23d148ba835f03ba267c80284dd0c8539267398e1f84da0d1270ac0150072001418a832703fe071440090091c32037c67b8e5902de466c86e826d0bff0a8c7a29007017a180c2ff86ec99ef18247394a8d81be1bc48b080bd0dfa3d1441ac29d2335200618a8209074e1cb48e982bd01be1cd46f2918d151a466a37bc26d0e5100e600283150412019c0218039106a138c37b8d0719160e9c40046f7862a082467b86f69c1b2a343794cf783560c54104919505b60adc39a916119ee3bdc0d68e191a27419c37e4cf78356465416d805d18b7082418a82b70e6a4634546c26d14e30dc43944835807206ac00283150412019c02187011a0e322c1d381db100301ac15e873522fa45848e491c5097a32b402480b48e03001418a820900ce010c00a80470e0236ec1d381db057a1cd48be91612392471425e8d6102de02d41dc881c8e030c5410491ab232a0b6c15b873522c2463485986fd238a485c72082710e511bf69258e58807306ac0028015064e07fc01c8d0719160e9c8d582bb19ae0d041dc864304e22a3201cc315041200e437bcdbb245a0e9c15e873522c247148338d60807306ac01c44e383b6074477b42bb835645e201cd19506820172002c0151d2a00e467280051b3e0aec19286f709c6035c7bc44e3817200b427186cf0db21c5c03b42b1a4220ac237bc325017200b40d581af03623b6c70680d303f205a472484e30d9a455c8b3872489c70154136834c857700e467280051b3e02e40168f551d2a00547b382bb0e02000c36b826d00ee01e416d849d1ef2035c1a280b309c50aee74a80051b3e00540d581af0fd23b6a002c03919ca0054002826d05760c9414291af1e590aee37b8edb07e23d9a002c015019201ac01c8ce51d2a3d5437b8edb017e0aec0018f67064a001401880331e5a3dc417f916e800b02fc0e8803f00ca0154366918b22ae48440028e4901c21bf48f28190800b012405a84bd22ea0c647c080a11ef1000e38086cd00aa000c002872c8e030e9c18b921123221d6c00782bc857702fc06481ab23563cb4103803122f2015416d86cd23ba464418b831905763d9c7c083a107ad1bde00a80391eaa3a5438086f71ece0cee192833a8def032467286f7038a383406f802f0e5a1d6c10182070e0e3cb437882ff0202021c1ab8f79048612c414f8f7108de3dfa3adc3a703b60642380c01503561bde06481fe86770eec1f242b18676064201cc03904da46dc00a409f8c8a085c2ea8365048d00e674a8f5500723b6c04f8d9f002a016415886f68a63008441a887702263b0412342b1817606bc103803705ca475403b82b10db638348b0872102d614c4115409f802a3a547aa80391db60fc47b3832503a2033c023806b00b2112c7968207013e02447bc815d1efa1c040b581791c923dec0708535025a1be48be82b70e2f0b6c1a5470188963cb4706803b0ff2020a0aec3252401027e2258f2d00d607440678047013e057418c8f81056238340b581791c923dec070871b0eb50ac610380df00760d7c05e86ed0dea4844391871d056208aa225c3250ca1057604f806b064a033c02382070e0238340b58e4908960572380c207019e037c01d835f017a020c37a82db0e46021c116834505463dfc2f19168813f01ac19281d1019e011c03281ab035a46548d58e0d05b63cb40b58179040e39247bd8717013e0c647c087010eb7400c7be470181c2074429a85bf025a1be4380917d0eb60aec0c585b08e2f010415b917d2392112e25e80b4880b0d8c091415d83a2019402080e10dce46e486583a11a261c9201cc0151eaa3a5401c815d1b3e10140b781751c92383422580910dee0ae601a82b8889706c40708325019e112c796829d0699112e01a82e508951bde8548f2c880b) (q (ReplayFast.packedGroup 6 0x1092298c2090419113610488011c32037c5468735056e0b6c2988e731cb2466c2ff844c8a6309f41389007214e3d12212cd070ff6327204fc1ab013e109491691ab0a6206b43fb453184e2381a212c09f04da06ac37b81010746466c64543a384da46ac8cd827119ad04061048149020208248d5919505b60adc39a91610dfa47143a641019b7604046b041498412341c6568101874e47148d282bc813f06ac12a81010dee027c14e91ab2336399a080c209041a052204fc25503561bdc04f90b3020109561048d07041b0e9c1b886df057904063fc81011cce00ec8ca820b85b6020a0a4ce19035a3bda080cd07195a0dec37d409f8de23272001c0150676000a01bc3250695000e01b80031d3a31640028015066a3e5c18d81db04f60dc4911809f1c9e3cc40a48faf053e082c18d827b06e2027c79881db18b20cd406f802f00aa1b343679211229e1b641288203020236a40d88254820309ec01780550d9e44ec06f82ff2356090c0d58357020105267cb831b04f60dc404f92231c9e076c62c83350292082e708820b1b5200b402a86cd0d9e48448a786d904a2003c106825580ee06441d1907e841b06bc7719091228d082e18d827b06e2027c79882ff233a1cc20a4c31b04f60dc404f92231c9e076c0328c5900860cd406f802f00aa1b343679211229e1d8436c913b04a2095c25e820d0416180c3028fb1064e05246d481b10322064c03b8103074613c417787450d050526024806b019202d204fc20523ae44fc12840378006001400a8cf118ce374c1928cf1019e011c74e81491b5200dc1a28255060e437404f91530de605e42988ee30e6e393c7d580e10e363eb40ae8fa8813f437474e8da904aa0b6c708809f006a27ec03b81c70db605bc8b0924b1c9d09560d881af1c22454c7714037819e0a741518f311f5e09547278425006e0814032804301be0d7c0d884470dda1bd437286c10e461b741fe822d00f217842f1849d08763e8212ac29d1e6200dc10282a31f5e019402180e106ea492c37c86ff0d861b241fe825104aa0c743038fb11f4a0ac626d90ce829305248db8cf0829333c40678e9d056207440ec81491dc50ac6678844b1e62033c6f28e0d084a0c9406f80bd05621bb2706c1ab21663b8c0d68e1102d603941b1811a9bcb33c41518faf08963cc41028e4f06ea492c37f86c904a2095418e86071f623e9426d912a98cf00540018cf1000a319c6e9c27109c5319e0018f97002a33c474e800506e2319c798873119ef437414e816f02ea0e0c04f8a8098cf0dc418d80cf008e0814128872b2196471472783f122723b8a398c3f11dc513ce14e919b0706190c54044e3a1523cc2223c0df017910968338e108007005419d80028813035c1a6418d89b211720c4c1891ba60a7c1a4418988d211c46e38dcf1b9a102c2a5870280730bfc1a540038072000c00281891d5209ec6ba802d00aa1b348a78a7083133aa41738ea9062a082413d83710e521c9c364917d0daa0adc02a82db005e46746f840038072001400a80030192034c06b900109c60c5410483a7057a09ec22340038072001413d8039000a0c541048067008600546f2800303b6138c6338cf71b7600b402a86cd0d9e453c8c886d922761ca48bd82bd056e0dac34e83a903120634172914700f21b047a28e19093a0ff42e981030a1a13cc21287311fd2102421f86070be6401a67bc1db18ce138c0ee83150412019c0218cf7233a386406f802f00aa1b34367914f23221b0489d872922f60af42e9869d0752062408184f30fc2200c887444d9c6e4022001c015000a00e46f283150412019c0218003088e0af41d383a918ce36ec01680550d9a1b3c8a787610db244ec394917b097a0dac34e844d1c32451c77b81af00f212742739000889b48442264447862a019c021873522fa462c8c691c900aa45ec25e8033005a111c6e1909f1b8d000e00a80050072379418a80670086000c67b80871c1a1b343b08e372012132426390051e0a3fd271bc3270695383602a80331fd212c48004003862a08240338043074e000c15e81ab0e6a45f48d5918b231a47248eb805522f612f401984471e92427c7a6444d81be06c4360819300f2040c2e9844d09ee10948354de5862a08247068e59074e000c15e81ab0e6a462c8eb80551c8200b46f24e0d862a488a6f2d1ab1ac133de16d82ff23ba3d1201cc015067600e241ac5d50be91fe67398e408fef09c4768474d84e2390239bc1d103b238da071c3bb07c100e600a8039019e035c6934039800a005401c8ea91972038c173c3f11d15038e18a80e30356195c6ba82e723aa38b441a8e908caf07146f883710cae38b40b7919b21ba09b4748872906be1c16395874d073d195e1b881c51be206ac0ef80dd02561be437f913b0d9202f43948e9104fa429c76240e3862a08240ca8d7505ce38b40b790dd1d220b9407142e7862a08241bd81df05ce37c48a9826d053a1ca4748872705ca45f415b42e7862a08240338043006a037409586f90dfe432c36186c90dce0ff412c84bd089a433c75d4195862a08248d591951d220b6c071c271056e0dc436f4039800a0c5410480670086005401c865709c61c843fc8c2f1a0e331c1d3872d0fee1c1415e80e305ce07d439b917d22aa47243ef91e103291fe618a91d50ff242a47a247f9862a) (ReplayFast.packedGroup 6 0x402028c68b217e00ac2eb8248805f17cc21d401581ce06fc0d0400583420694077859880070054001802f000a33c408281611dc500be001802f00a200bc05b8003028a487404f802f0126023c05b80df062a08240018145002a06440c48195185e331c07180bb03e20c940b2814f191605246948cad00d6012407280a102ba04ec09e8d2d1a560dac1c0852d0a8a1ca434587270e56172c8be879d057a16c41d483a50b0e1acc8434195805e02dc8b580028323000c0a2801500b2349a0c4c0b7028a45440c4409f805e02dc2278002805f000c017809f032205847454191813e00bc06f81910005064e2ee874083230c5413d81611e2500be06f83150412010c0338003028a005404f802f1972331c0e881891a4e035c0718165029e0c946948cad01ca473409d813d1a560dac2a58d1b098a47248d1917d0d920adc39482db1c3d0626663815919390416069844e81c70c541ce825481bf000c0178ce5013e058476d40bd882e1054345409f8006051400a804f81a6080201dc067062e0e9c8a4402f802a000c002c14500b1000e00a8005000602dc048808f005e00ec67880bf01723b8c7d48da91c463a740278f3123560bfc043844d09620a7c7d0846f1f5d013e7088273009e0c9407181ab03fd013e13982051c223e5c1af83710e0a094201dc02f1d3a000c046808f012202dc0028015009e3b8c05d8da91f5200ec05e809f1e620a7486e91ab05fe112c379811318aa3e5c1c192171501027e7d480bb1b5202dc05e806b0122027c7cb915102d6393c1ba8512813f081405e837104a21cac865924b20ce393a01dcee31d3a31640218e112152037c0d68f31040a00ec223835f0dda1bd4908914f0d821c8c38e819309ee09c4102825104a6174c115835507820dc41bb91b30755013e8668005000600bc0278da91f5202f474e808f0122005470881b1013e0c9427180e381be081422386ed2422453c0c891e504a102f6138827d1e621b447d7409f805e3a7402780030122001400a809f03da393a04fcf9706f6471437f86c904a2081467b8f30809f433400a8005000602dc01780bd1d3a0244708809f064a112c798820500760d7c02781ab088e1bb48a7825106d6038a027c2052166465472782db009e492a05ec27104fa3cc48538fae813f3e5c1b88e11013e06ac05e8f31040a111c128914f0dd902f614e8e4909e5027e85991ab232a393c79882db238a081401d835f009f08ac39186fe805f000c04880b7000a005404f80bf017200bc7458ebf1aea09ec035804f064a1f8c75d84631d6a12c4270404f9d5208241b887290e4e45f415b82db057100be001809f017202fc046808f012202dc0028015009e36346e6802f017a0cec6dd40bd84120e9c15e873522c246348e28d61228e0dac13d8728805f04146dd832505ce354406f81051b760c9401782090086143c3768e6703fe06ac8dc80bd02060e846ca83e106d61ca4393917d0d860adc21082db0312370a082c27b0a61013e001809f017e02dc002801500d6013c13d8195064a388c788810501421f8c78b82bb1e1506560278003013e02fc0028209012206541068ef6832b08248ce82db056e1cd48b0918d0e520dac8a392170df9013e00a833b009d020e8da8438809f000c04f80bf000a0824046808f0122010c00a804f1dee380478883a701be00bc15e91b90e6a06ac8c686c523560ff4768827322f6111461b8f0a809f027c002827b0006027c0468091016e001400a81950b4e037c0178531009e024405b844d235645e41058f44809f00bc1048043009e0a7c7a2835f01060b6c8bc8087035612c405e8fe90dda1bd43608723084608b2027c04f05520bfc15cc2b90695169e104820d1c3111361a6834f0166020427342b9816648ea0cac209041a400204fc003011e02440028015013e32e40ca8ea9064a11346ba80bb1d7e3a2c17382b9219a37c2173c26d08110ae615c82e71d220dd414e919b1c5911360ca8ea9064a02dc2258e9104e23afc1a6834b05460b6c76287cf0c063b1c212c4d10cc1065621281951aea02ec745817522a6437474882e518b5109604780911be206546ba80bb1d7e3a2c1b882e704e209f474886d11d890b9e15c87291d221cac14e90cb233638b406e812a832b02dc17386570329027e00a833b013d0e8e27c85248577182c38b87ce83db0734859414984da09c48d68cd682030a8c02e409f8292040404f8005000607b468383f1198d07b605b81ed0c1239cc8338e5883db082404880b7074e474c15e8735231a29c413686f30e010526080809f000a000c04881ed029203940b487fd228d07b6048817503da425480041eda2a609b40798209074e474c15e8735231a1944394836b228d040604f80f3000a000c04880b7002a0e8c390810103da3632080c015000a000c048809f035646ac0808cd704e20952080c209012202dc15d82db056e1cd48b08d1304120adc39a918d01e60e8c39081ab0202316c37941018202169a1d1c1ab0dee1bc464581490746095204fc0050412000c0468091016e005404f8425089a178c2ff8e1901be40048548f4504e20824021803b010602f416d86ed010e1b0425883fd1fd2425c1ff8ff48bff082439680df1c29178e2f180df0e5a36ec05d8ef68bc7380405d8d50889b00141048015000602dc048809f089a))) (q (ReplayFast.packedGroup 6 0x28a2271c5010b35128e07381a08373128c42883c903710bc632686ba83730bc40dc87ca85e31a0c27181b985e21c4c03184a310a201940dc87ab0aca24dc0f5882f0afe245438dc5ab0b81138e34187e70e8601a4033867309c61a0c03180670d1a1a3c3488943120622dc2ea871b0442090417a88928e370d9c2fd85230e351a0e34184a389460bc23a9c6890be9128e2518923126e159403280690b521c0628984f78f261642251c06500c6128c38089430d1a0bc4356875311c6067427b861d1af91d4e03280670e7f0ef41ea9237075d1c06251806900c6019c380875311260cf4179873f0e761e143d086091296175417880f30aca1ab42fa841f0a46147448147538e02128c07987530ef2238a3a9c93700ca01a403383d5075e1d4c3aa87590f0a1f0440586092342252c48a85d505e21594356857b0bea240c20f851c8ef3128c27b806500c60674619819d09460194034806300ce13dc6b582c90f9e1d8a380c3c7078a224c32b88b68bff0cac1f345b189f61492273c57b0e39128e406806100ca01a403180670946139c49b8893039a073c0ce819b03ca238c1de83d5075e1d543ac87510f82202c3ae860923420fec4a58915066a1a842808309060a42fc161802b07ca12446dd44e780ca01a403384a31126020447882bb0eee1d3c3d086091296139c0ce88e30a1f0ef42ff44a380c6019c380833d05e61cec3a187450f221df4358868d0d1e250c251890289ef019403480670386139c4a586090c9a1f2c3e0877d057623c4040889309ee120c32c8c43078e1d8a27bce9d1d8e0cb432d44e780ca01a403384e70916167c2ce8e9d0d1218fc19684dd0cc1139e032806900c623c4252877d09ee1f9c6208c3f0996032c27344f789ee0f1c44944f7877a194447142f180d2019c17880f3126e143c48185730b6213dc3d287830f8a145c28e860909de10ac4a58915128617543b0c6a10d1513de49b850f12060bc4079857309ee248c2d880630b9217040f785a30b5621442cd8599122a070c3508dd70ab2132c20990ce8a1f24dc38d852509f613e42878923122a1e4c2d4856d0b211cde3da87c68e3724dc38d8761120610dc4a187371126107c178861d0ef21a343f390c50f5a1c4c11087d304aa19bc42883350fef02041844779878a0f243bc47618e36107c17880f300d2019c49b857309ee14743b089230f0e122c3e7c7c10c12252a39bc2f10e361cdc48183c7083e0bc407989370d1e1e762b987958e62147239bc41f01e610dc3ca89430d1a1cdc45b811910a224dc2e982548eff08841b1473780c6019c11482f50e7e43d43da83610cfe17a238dc41f00c601a447882f10e36129c3bf87150ef61cda3cac3cf07961de239bc737126e09541e2877990a2046445b473781e6019403181bb10a2046445b872d8d221d8a38dc8f105e2107c079806900c6240c25387790f0a14742b9893685e30bc43968903126e15cc031871b0e6e375c25584e08e370bc43968903126e15cc034876109c24132178c72d120624dc178857300d2019c3ca842b084e250c478871b1f5612e417e82fb0bfa3f4c312833f10e51c6e3968903126e15cc1788795084e23c4031871b0976132c27480d5039e363c0f788508e370204256885100ce3ecc71282fd01fe1c6a3cac72d120624dc2b9806900c6409c6e2902b0ed712b427042f18e5a240c347889305e2250c1e38769867a18743a6c7630deb1b2c33742f18e5a240c449868f0dea1da4178874d0be90bc603180670c26189443983390cde0bc439e87d28ed301a403385cb0baa252c31a87cd0e8a1f223a6c72d120624dc2b980630e9a1d8425784ab1bad1d8603480631b9e12c4826474d8e5a240c49b857300d2018c21c840d1b9e41343a0c0cb010d1cde2578735881a10e237ac06900ce088439a85f70baa252c1e3864d0de91cd6110862510e6088c38d47318f121f9a396c71d1246149c27c850f122a1e4c2d687a50e5a170449b472d8ada24da390c5a90b851c7627d85268e370da445b47178f061ecc2f2867d0a29164e2d685928e0b13ec294470187960d9445b46fd81021bde0ce81cc894701a4031850f0a52107c21b84a311e11bd63ef87a10c651bce35285628de31a941c346ed8ec61f0431a46e58d1217d420784388dbf13e429346dd8f421cea36dc19d0db3122c2cf46c5886e17ea359c6a5026e0e1a341c3c910a1195e12083628ca30b241dd46098c9a18ca302c5d50c7d17fe1ea83ae8bc7122c2cc45d38e261f9a2d9c7a10eed16c627b892309da140428b89150b4f1e0c2d585918f4a17022c3c19d0b3514c62ec802a8a2716a42c7450f80ca01a427684fb0b22248a27bc06500d20834278879509e71e1428b44e38c6a252a227c32b07c9113611d8362889717642eb802a888f13ec2cc4445867a0bca211c0ff03750ec6164864087531e642c843a58baa17da1c0c7df06a61d3c1d8437785920ed219dc35307610b9e10a82d2857701a403184a4857304641b4425580ca018c1e4822d83de06e2106c4f10b21082e3bd871083e3010c3b587670d9245d4005825283db01a42618760832b01ac06380b4832303548ff4189808214ec26087690265052601a8041017605243f291570dad05260d98076820b37543058dc6820316cc071c5010b31037e07581a0813f0dcc0954093819e) (q (ReplayFast.packedGroup 6 0x348e3528cf69a33348c22f8d189f9b00442284f7b84de3dea646cd27093e32327e3d03908e240f27d9c4611a293a2634486850abd362e3b887269ae717342f24cb78b32068a64ecc9d1d1206c46c54c9d836606b46b94c95891618fa649c081097532160ec8c9c9907320c64a8c81035e324a641cc83190a06c465b4c83836606b46414fb1845217aa7c6d0770ef13486277851499d71a84026804909f2157a3c5c78b009a012c02480471f62156c7d98d37196633ac69083750a6e3e344624fb38f163ec402680b1014a13a482a846720753ec6058804d009216ec2dc86a10a02157a7d7c15719453e960a78c909f17328c0a58c949bc305840ad81531bc13e2612c914502651e2e3c58145118302c4052820109d223027bbcfa51f123ddc3008f8a9f4b3e94823860320913e96303860b20c91e2e3c58fa49f5b21cc3d1478b8afe16042b28f9f1f5a1e2c4694fad9f3e02c42bf85bb015e012c02483e71c330f6470c4fa59f3e205c412856507b2443c7d0d0d510113e7e02580491f1b1a8c1c44f81997a09e465f4ed784fe0a3476b4e1785f20d1264cce17193209fc70548c18092011c4608f7f995e053c66448c182c2054c71c478b919a23143c588c09efb09ec680478b89de14f42e0878b0f453dee18787f49ef3054c9104f718d12087a7b5c20504a70c741294f67a18e433a778cef104ee3b827adc0a902e208027aac4af1e9b10342494f498b12065a070c1d901c204ca04fc1df01ba052c04f4f458a063cee20d868a9e6302940518f2d881a00aa78bc16902793c4e18a82588203120c080463789ae18dc20d84949e171d8c3e0862e9dd7012c132802101693b8e4be807512a93b6e27c8ed18d4a1a2a763c4fd08753b162158ec38b9e179275dc1370d4a3ad628085990fe2158a74ec5a91d3a19f433c862f1d4744d435c4e9d8b52240c72c4e9b8ae6187474ac42b0e2d144633e85110bd13a4624584b89ce71df43dc4e6d8e6a17d2735c7630ef612a2733c6a50ab1398e24284b69cb316a42c54e538c9617443174e4f81020c12725c3350cd139263da87d49c8301ac03783069c5b0dd47b74e2580e201ac25b43558d1e0d52711c5cd0d1a421a70fc07100da16726b1cd63093e399270cce5d06ea3daa48ec5ad0b56247270aca710b85384683b86ba9c1b0f744714e078cfa0da4079851a99af1e2428a435586aa0f7466b4e018c921aea6f5cdf7035e350a6becd7d044608a44374d7d90be0894459493f8b9e179a494c575109b13c428b484380e201b44264821908624a440a80ff104124a607d80f91149210e407883901fa210a426c4fb0b3d21260168054907f37ac6be883f003e04ec0a180ab07c202b405580a300e201bc2bf8d8f0b7207fc3308643127e24a4424884d10ae16a4326901a9253062c494493f80e201bc0368e9b1d523ab47578e851d6616fc316893e92532474494864d03de3c026f5c3d5107d37963b186cb0ccd375e3e087548faf1f5c3b14dd38ec61edc2f24dcf8ffe1aea66bc3c119ad37363b18d298d9619aa68dcd291a3637ec0d88d869a5334a47424dc589d212da6e1c5a90b1936567568efb035e36f26c7c07100da489a6bec06b00da22f48a381cc917b01ac03681ca907f01ac03688bd107e35f48a381ca9afb22f441f8d2b80d601b40e644f389e61ce2398c7310a2934a66f581b31add346e0d681af1a95344e0d88d8e917b06ac45e807101560f8405680a300da07fc46f922b03de0f6477e859d11bb16a446e4d07865208641324cff8646084c148826499ef04dc27c855d0abe14942058cf189b2433a672c6530f5a200c62c4cd785661f7c3a783aa998f08743454cb98d1608741dd4cad84260a541324765897e100c228876508fd130e26184030c16114264ec0e113dd319e271849a84e709cc102822a98b70ecc0d04c598d2a1aea621c4db08b5310619082f9042a0b42619cc3319fe09ec7af4c3f819a4532619c28b04ea0a2467645538a06154c20b868a966f012459b4c2f8a02161a5e0c5cf0bd12ef68d3858c966f01342ad4a8d81aa031c6a94a8b9cd639b43018e4680ef471c03b4a718f561f9a514c06f065602d24f7c04122bd26ce05480a70cbd0ade186820705ba0ada4a5c0a900b9250e07581428a8f151c49bc4d908b5248e318891587a20abc1da49038f3220243cb87c10c9a18bc478c6770d710d3e0648086868f0d3c053834691c70acc3268f9e916f02040e7456b877a15aa449c4dd214515ae2b583650d461a8434383c5166e2c8c1ec8b3b0d52149c59a83f70ff515ae1e2856a90e741dc35c456b90e60ef42b580f30d461a843498b3716460f6432783c90d76282c40181150f062cd44068b3a90e71a8c8868363077a0f2450e83c713fe08ec1c889ee90a30dcc725482f8b9a179a406c4ef0ace145a400c60f0f3e1ec2341c4ef0d0515ae1de856a8ff7159c3fcc5ab23421f3e2e187c78f562022341c5672342145c3c288048ad71a0c2b5811717711a0e1e28b3e8ad70d942b586a1177a13bc3518b8101e6145c3c090770d061de61ec910e8d071a845de85ab178115ae2b28683145244344d9856b177204643bc46838d422ef41e78ae906c608ec34189b321fe15a45dc47798d0e149a341c56b1772159434386830a4d15ae2b586a117791a0e545868307362cfa341c1190792) (ReplayFast.packedGroup 6 0xee2989c46b08ca407a988c5ad18194c2e27d930aa61f176411985f6a61b0b14183530b8a4a4c26206843aa60f1594079871ca60b194c729913518b14c0e2d68ec4a6031a8c345522fa45e0b4a97ec38d17193b16729913525e9335e7628cd70f714a4e1e483c713f92f7e3478b1525262c6a5ecc68f15ee2f7c97e8bd8a5ff1a3c6108b1f184e4bf692583cb211148be2ec922ea5f715cc2158514a5f3103421e52f787e2170a97ac6530d2a1ae2979c4f10e610d6e1ad9086a5e30f1c3f352ef830e0ee2968d2d10f714bb62d586b8a5d71a8c1c2460d8ca61832298c5310bed4ba61cc89c4a5cf07cc538471b8f561c6a972d2cd090606748e283b706560b4c943801b14514b8e11085f68e631a3c39852e187a2460a943c07d03964a1c0e64a5b872e296a96fcc1113c2140496ec6a5026e157296dc719070948760f781e9133147563298b6c9ce7129c73985e8a39b47345804f3b88323cea8e6c7630f82394a8dcd1cd23721c648ea819d185e072c059859b039a0edc3438f1724394b66343859aa39b009401391cca5ab4b541b052d7810a0c12116c7150ebe07bc1e483bb076a061c1e8822d07f601cc19a8304a5ab1a0428d52d387a20cd41fd52d18f121472967c41b0bbd45b6156916d06114b36284819f0b354b2e2d58e14a593104c2698494a58f07bc5fc52c587b22e2a961c5cf2583430c2f34f0b8b9e3c2a95fcd6f1afe1adc6bd52bd883203bc863849aa57712ac265852509fa13ec24d52b9899613a295bc0a909354ad60f781e913b94ace087802aa56306640e652af8b5a162a956c6970b5a460a955c49b099612ea954c10b005525860f7896094370f1450d52a7804e126a952c5ab180d4a8e30e90c4a5434544155529f8a4a14a42c080e702354a7619082d8a537009401382d90166126a94cc64f20914a5e3298c1ea52b00948905283803a4a0a949d24b0f224a461e287dea51f140c015528d8e721ed43c285730856147428a835f0a214a2e19f866aa5131a641ec86baa50f07dc08f5285841a03cc0c381cca50702c424d52818836126a93fc4e924fb03540e54a0b878a282a93dc6a10ab149e6138860ea4ef1e243dc527389ae0cb49395275843a08542fb527385b200a424d525b969e496c5ab4a1987922862938c6890d0a1562937c0eb034549b61ec8b32a4d70354274526989ae197a933c1ef0379174e0f785d3037949962e686151ba5498e312823d0bf949863e2925f8fa6199a824c5ad2091497634a864f0d71496e74e8b50a4b30aac17c82a8a4af091c18450498892412292ac64f18052f9e2d485ab17cd494e3508f44a49713c472c524380563f1e282868a80ef01dc7e350f989e2083487c8514a48316b4607523f81ca0e22379c50502721bca91dd195030539c61e28e7107f548ce1cb8aa28c1b1124306522f842a17ea911c42b21d148862b380ff03de4346868880ca43b0e241f3521ba3422d8290cc6090c9a485e3e088070d7548563278c58a4231594357520f83de29c239bc7370bcd480e1cb8a9e941f0f141e48a0e8ddb1a3437651f78c3a3b1250dc3c9143506de0f781b6a3eb15b45f551e98ada2fba8f2c1f312a5478610c832905b137e66fc83ef1bf547765ba90fd16c1476e8dd86ba87030efc1c046ed8b9e1bb2505c3c9077a282a01dc1db0075401613d92229fb3039490148018c2a20027bcc69520093bc613d8f789daf3b5c7784d238afa348a0c4c1e103113f5e18791da9f6711a47d94f499fae3f6274ec64d1d391fbe0ee8f4884e700c413947ed81ae48f22c9c4f50b250ad618b82b4898312fc3f740bb86321fb2022c045098100d601a80baa3af185441747e580821f9219dc3bf067533ae2bd8cea8dd30ca437451b9a372021a8eac497092a00a420c858705ad474e21d8524a39b0b4c0598494a38f06742ce51c5833a0eea19dc06500ce0cea8dcc0a701520b4c0148494a36713748d8c32d016946be034891720d2249a8d6c19d22d146963b1877b094941f683e82f2a33f1a5c35c519d864609a28cdc21304cd46560a08407030946460658088a31f135c196863b0cb93c4e102827104a13a3e1048f129af31e0c28b4d13885e2f0264fcd791a263a3a648cde11962052c64f47eb9bc2055c0afc15f192100e6064803880ef01dc3f54fd5819e0d327e3cd3300ef3f547e3402d805a01da88fc54f223d45ee2f58e490cd145be102831b04a145b60628084a2d70854122516989f6166a8b3c40b0e051c6610c8718a2bf0c6c1b887f280ef02e403b8054a29303bc2cb9120a27f058405f8054a27713542ca85b8a273176c244863e8cb7084c13546598cb202cc32d512f85920c0a400c5cd105e193c40050dd8d0a1a2414c911d064609926f3cc9f02a6379a129c60b04a5408e024902308c6399286dc4f10a2943463c190978f4a17227bdc2051ef54246224893494e329c42e4506f8b0a16d2835c1d3018627ba833c50b0d1535e60d981ad1af104b60f0853b0259408621585692041419680f846f207902ee0d980bb00f1411e2fa90338d1214a2811c049008e32ba80dc4af01094026159906ea00b193c3065003809a012434486850ac5400632783d918b13446232846b1a213f667ec902108e2408a7ecc46d08de410a7ebc46308d2119c8194fd588ce11a482b4fd384121fd27e8c31522f5))))) (q (q (q (ReplayFast.packedGroup 6 0x281e8d690d908ea281c5879299144f2c1c9818b188b2718240db82af07a24bbc2c94a0788ea46b41e586910fbe1e4486c838d2532274c5cf8b9709ea4aba4e9c3cb0d221d8c3ef90770f8211d496d83d1036d203632686970d751e761c683991355164e1ec8b9f0b262e5a2f4c58113a50d861cc89de836f193431786770d7501463ce805106c228c457b81b708ea4ca434887df0f22492c58a8a0701fe1ce43c2880d161a1f9c3898e70836f0d84028879d14622bdc23a8a49265a4ca411486910ec61ccc3e482af07761a4439c838d0f6a1f9c38981870b2e06dc51393010b9610ac2f441b781fe06da524d3290d22292497f80ff03de1f9c4298713267e305257bd3290d222c6c613822914731ce43da91d7185128c699486911606300411487390f6a475c601479d80a20d843ce8a3117be2e4c20c840d0b0e125c51c84cb07962c7c57b8b15085e16a48164a3980a211d451c92ff085e2f625efc3c506c24b9423a836100a21e745188a3908564bfa51cc05108ea2f7c23a8a38947f184c3574a39a5be4bfa518c691160630041e5822914621f7c83b90fc94632c0c0ce8c2f238a2fbc15783b707a24684401873d0f911e76028836117fa309c215917b16351d1e15787c880a328e4028841f06c21d1c5189329083e11d43ce8573147d39c627180ff267928fe34887df20ee1ce43c2841f1d7614723cec6910f3a1f7c07f8791249628fa518d3290d222c0c51887e70f5a1eac3e9869103de0cf473885c50d6e19aa3a3d3290d222ff458d8a4501fe1ce43a387850a3a43a496a85651822088c3508ab721a318943574a3980a210341b08b9325ca28e41e2933508ea2f7c257841f0d220cf486880f30f3946962b9851ca1a311d40e781e50d221f7c738879107a20f649259049876a2e9438c92ea94730d84028840d17261a4458d83cb14712e4e24c91b9238928e65fe841f08ea12bc9728c1d09e21ce43ef87850f224a1428d4051a6724ca41b0869108ea412499d805114724ca434887ad0fa61f9c38987390f0a2e4c07f880d03de06dc0de818709c62c3403a8bd49727281c19e866b0c9e292a51ccb03179a28c403a91a490a7159c8684051a6760d8499c9329209201c424392cd17261a443d687d30fce1c4c3ef90770e721e142418ebb101a01440db818718ce305c94f8b0c80a3214c5038a4b14720cf432785010d4219a430980510bf93aee07f91a91496193c92e92890b56289c75d8a38a67f138c99ec187036d2e4e34887df0fce300c83b87130c9e49742d58bef09c6061c51881b7251246a475d8b92a677412499c932900e21a443d687d3259a30a43278b1b12760cf41c686691756184c35185f50bfa1a24028533986c2412499bd1c525ca46e2824c36120914cd63488b0321fa0f2c3ff5049a65a412296dc6a325b54cb623a83c50d221f7c3d690770f221f4c87e8bdf2496308c94fc64f24730cf433550fd97ee4cbc6015049a1b21a4423a8bfd183a2c6c27883cb24721ce43ef8c110f0a1e44106818709ce1a842ac85650afe145c07e89e089cf1a2487085fa86c341248d684fb0b36061c87e8361265a107c99484e7253d4b7e30e822921894a7e5038a490c3a49ee7d887b30e931f4c8384361a1fa41248d693291636309c114861d253e107c7d887b10f761e7c3a4839913c2160438e80f306c219fc1a88bab25be43d461450fda09246b499484fb0d2211d4996841f086e1034964849509c2135c841927b17aa43f45f2532da0924a7e27d91ad0b3613ec94f50f588923de2844c6950c9e18642d590eaa0934cb4849841f2092436423a933521ea49ec1e290891842302c30e85ab0ada416c3569054a1131a4484487390cfa13d43da8c15161a08a42f45335883e2c6c613917b8452187419e917b0c9e30a2996d04921b24cb487a8525266a308493d8c0b0b561a5c30e90eb0c9e308a99ac5650b521a441e290f0a1eb11d427e84f9093602cc05484cb266a302c2d590f516294cd62768691078a4222996d0d90d2211d460e8b1b07964cb460e84fd09f2126c60880b30152132c2d68b1b21eb0d2c19e8fdca093412421b9069881a1262824d0d908ea412487a849908321a448348b1524f64cce1e593319846302c439c7df0d2a193c2d58872a0d31a441e287df20ee1e44834927b182e4cbe2d4925ca1eb412486c869121ea2c541e58c230fbe1a5432790770d7216ac605929989f249ea87ad0d9265e14a40799299079643d294cd27b0cb22c8494c8b0ca1eb1a443ef87910e7243d423a8e590d020d8411093190d894cbe94180710d1213f42fd85f5093602a426584bb22f241cc87181c30d5a14aa824d0d90d2211d460e8b1b0796412424c8419265b49ec608923989ea1f9c2d69238a09330a460e90d90cb2193c824852526324cae35685f4a09330a427c904918214c6621b85292506176420d93170936039c265931903454c1e09d856293a7045429544e78d221f9c38981b7260e1a443f3871303de06dc70a80f301f216ac38e84e70b02274a994c3cd0796281a952c5a925494c9e1ec91a0a64b08a41138a56a4f715ec93d4ec58b563b12991d0f50cfe0d8296dd2db07694c862d48778a63f03248bc5089a1123962567c3c7159d4c761e38acaa6370f1c973531980e200ac20684bb038614a298bc3bb076e0cac169531587a2) (ReplayFast.packedGroup 6 0xf4462c9239163124ee58d893b067a2f7c30987ad18521f4c608c64f0cd12f7e6e292ee97bb0cf419f8a5695ef193498a892315ed222e2b48c108a3306740c3869100a20f1428c87ad0fce1f7c3e988030f321e845ef888b17ba4d045874bdd8d2213c483d8dd917b94cf619083b491172fc475d8bc88a334cf45ef85190c9a0f1434887ad10061f4c944923915b914665ef83c50d221eb43e9806d0c9a146499f93410d46222c98185f5083e484497953418c9a48e299fc6130ccd4cf61e2869100a22bf45fe8919867a19346e64519833a246435192110a312466312839715551466036819d12324c0c587833d267617d42fb851908661e1c96686cb046619a43118aaa8a331a8c0ce8919033201b4028930109da17d42fb841f08661464966850b01fa084c88d89d4a677189435683470cb23f8a491c7d30fa21f1483b86b90d7e19dc49153398c9a457299bc4d509290b2e16583baa66b109c8745333833a4cdc2ce53319cda1b942cf532d87761c6488d522f855e0eea6eccce50ca61744491459189e2109c91790db08ee1e0c6ec8590a45f109c28a84a10ef61e1a165d31700520b2c21c922ea65307240e680c7010d4c660148438a62b49d487085f69b8713c46e153038bb2175c96652efa4ea17d42fb843321c64b32972c5d9046617ea96fc64d25154a0e19c874ca00706640ce806d0bb2175c8639003259949d62ec93169923047c91a47eb8fd632428eec4cf090612ca877d2e5238d420626a85baa09f0cf43a64dc580d601c405180ad1b89413627787309fbb49d41694fa18036087c16580b485a70b4c96648af80da008498b481581aa4462176c0a501624a0c27484b280a3139c176843709c210d47d0849900a23f7427c91010af633ac3508e53259a22bc45c88a1102a22b42bc847720993f76176843709c23e8421a80510b6e43ba457c8b1115e4b327d0c4fb235a06742cf84d51f4137662d48b6897ab470c2d284f695870f1c5644a27878e2b1a2c5c5d10c9618c2176c2ed09f646b40ce859f09aa4202176c2ed09cf04641b242ed89ce17a45ec80510b160bb41cac5790ada2652176c39500a22f64273858b0ea617a45ea84e1205a1704639846108de1e9481d8d310f5a158407a9151019e413c6ec8fdd093e0bb4561439580a22f64273858b0ea617a45ea84e125be416c270858b0c4a477432c85d726024bbc513899f072a2cca96fc4e700a22f645ea84fd23bb1384877c58b0cb211648ee8a278c9a41743a9c5ab0b522d62273c4e70ea643bc25c92df00fa149427486ad0162289c2fa50038b72400a97fc3c715a14bbe5338a6115de29ba2c5cb6316b62d1c5b784770b154b9e1e38a4c85a702bc16952df8d1213f436290e1038644f21dcc06d00de0ee296ac0a3040222f2966c02b03324c5a95dd00d0b7e3be2955c5d9043d289e2eb8a2700d644f291ac1c9246a073289ed2ab097107d625c80cb09d1040e081913d03e9492e3ef879120f5014602884fb033a167c8d684d51f4242065ec85ba9f4310dc206849497ab16dc7d08bd880a301445ea8fa1886a16dc27c90bd0af6149c0878e53218e16e2729c5d90d152f560288bd90b6d2bbe23b8e9c80a3420421b80510d222f542708aef078a1d8c3658fa10ada193433386191ca630227d0cfa1083e39ac538807303ca073c291864d0cb241627d0c4371ca619345e785ab0cb24172577c4370d2216a492583cb1d3a193423b8e5315de1a5c2b68fa10d71492e2d487630fbe1f0483b879124954ace2d5856d1c294abe2bc92e697ab4204028869117aa2c547299332a1ab1f9c2d5856d21a92f5620f86910b520f143ef87e70f221eac5ea8e6b220a01cc0f281cb030e163433c83f123052f5621b8e530b8215b45ea52858ba2194c4918c58a1030f1484080510d224a1432692af0b561a5c8ae52af8d224a143268bd9160a1d8c3659238a50b2f64998508180a20f142d486910ec61f7c3e090770f224204925c64d0d721afc33b91a98cf20f44318858d233f0abc97750818d221f9c3d587df20ee16a492e91050b8215940b2852b022a279a028cbdf00a219348cf8e532101467e3268bd9210342048bdc38d173d4206587833d180a1a5c96d83d10d7634a66948806944f1a242ec85d7256614a2028cbdf00a2289c21b84e121020f2c5798e5308ee2c1c2d6904ea103289c21b8bdf0d2219343b187df0f8241dc3c88ebb2102394e21a84f9253215ec36f810f0ec217647b34a2797be0144729917b07962bcc5ec8477144d45ee348864d0ec61f7c3e090770f223aec5ec908197a23b162d6919e9d77193423b9081036e18bc15783d10cfa0ee40c3907a9ce31a8c2c086ae9ca71a441e284b90c9a394c3b186cb0cce184c87085fc9cb313442744e5383861d4e29585290d5a1d4a5efc69116360f2c3b186cb20e218646144bd989f215ec2924b93a0ee4bd2518c4db08b901460288a0789aa16e2028c35700a1274e1e892da80a3014423a91ad21b2281c4e992991d3a2c147628b1293a7281c8d690d900a21a4423a83cb13a64a6452487630fbe1f0483b8e5317463024326869925d9139e21b8a310bea1ab495d85250a5612ec0e184e695ef184c3344a498fbe1e443b187c10b52144c72c81870cfa19e431a9183055e4c52503ca0700a1162e27a85ad1206162a518c6892631)) (q (ReplayFast.packedGroup 6 0xcf457b4bb18d1e0b4c0ce851900a22f445e38bcf21de168c97f8bb097af02a42dd4bd18d1e0b4c0ce851900a22f1c5e790ef0b461e2c5ef86ad0c4a196470d85730c9a4cec7a883b705020f449738ce514d92f3e16582d2978f0b4c579c19d09ed2bc6281908c95472a5c2e04a938d1e15d498d4a8f847e0d8a52ac33d078e3732380c3c70aea1c02524c23f0bf126e6281868a936b132c24b49198f8a41dc9424591878e2462176cb4122122d3a169c2ed0c4a184c28c805105a61ab42c88b6f16a22b2c98e91d50d1e24ee19e87d68b230d1c32c8591158a2d5c1e3864d067a31943a64591868e19642c88b69159215cc326833d1fc516461a386590b5216445688b750ae60cf43278fe28b231964326857320c6426482c42d385da0b4c353836306ca17bc11c85f321c2070c34592bd09710b4e17686590c4a0144169859117fa1934971459185a60bb4309868f0b222c3c3a4c3c7209d164617682d30d1e164458d83c71275164617682d30c4a443402f83470cb219342c88af3152626e419e80531a011646169805109ee061c886865921f211dc213929f093210e481442d385da13840288625221a017c1a3865905a616443a48bf70c9a3f7a2c8c3470b222c0c4e48aa3078e4abc19e8053185916462d4864d12462bbc54742d380a213dc0c382ed0c4a184c34782d314aa43f2169c2ed0c26189427b81870b220b4c1e38af085a70bb4309862509ee061c2c88199115e109c874925b253e0b4a2c8d07b1b861e5c3658a4889ef43841b142ed8a32014427b8dc505da10cc2c889b516de2d44565931d242126d627b8dc505da10cc2c8851900a226d45628b57169e193419e85a91587248c33549b589ee371417684330b22107c28c868f136a2da45648ac3123126d627885730a2a1e043c885a91b861e2c0c38bde8b233f741dd819905a70d8c11c82d3211913de2c8851900a213dc5a38bc915e62f5c801868f09e20f1c9a18bd10fbe061c2d687910b1913de02885910a3213dc5768bc7168216a48869003262a0f1c4da85b70b0607cc63c8e1489ef164428c868f09ee2d1457883c7200615cc3f3871b179d13de0289343030e13da380c1f31c2913de2b985a909ee370a2c8c51900a212742c8910d2686061c80185b70b061c0491c8be915fa2ff45f889c30b5a13d42b883c718f2422a91cd10d21f22c3c213928b078e48e287cc4f1084e4a2c87c873108ee0f1c58d528b8ad215dc4e64701893a014428c859120064d0c0c3910d25164c0c98a870117aa11dc5f7500380a24d0c0cc88af20064a7c97a801b05a73e7c1694701a62a2f9c38053158ada15e44df5303a0f64a2a97ac439211a17e294fc503253d0b4e457802b05a602bc977c3e7076941ee2d4907aa517014428c8591221a4a2c5fb89c103e615e42e487a50f461f1483b928517e94a2e24e80510a3216449a18199221a109c2b9928b0dca138494f85b70b0604f492d8e752056415421c853b081640e294fc6a120061a2a945c573247143a62b985a78b4e43a292dc3c7160948e634787e70f12147475dc0f306c916462c88b6f16a22d8c98e868f0fbe41dc3c887a11d7516462c88b6915922d3c56192118d1e24622c8c59122132d5c23b925a8b2315cc2c8451986ae146283dc4270ae6442486d4dd98b56497254bc7ab0fb529268e68a48951f19349458a8e94932a5c91c8be48e930cf457d451980a21d2428c819d2666168c3c58bdf266114661e28518920f109c3984519a53e1d2428c89070d222922589c64d251129260289343030e1f7c3d087ad0fa629246ec9341162529263f387990f5a200c52485a91b8611dc97a8bca920f4a7c3a48519120e014483d818724221a443ef87a1071a37645d152118d221eb43f388030f3216a46e192f50c9a4a245c84907a53e1d24483851885db0bb498185f4920f4c540c388af0d22014497787df0f424c8490893032006241a908c6a30bea4c0420f84ed24221cc2990cdd917e94bbe45785a90fce1e2c3cc93030b1a13b4980529f8e924a7c28c507ba0f62f7a94fc691262a061c02890fd8f5a1f9c3e988030f3243f46e18c23253e2c523a4c3c50e92184c34887ad0fa64736326866694ab1f9c3cc87ad0fa647349908a54a39b4bbc8e68aed08ee2bea96fc3bb0bfe0eda483c78b0b56241a52acdc325be2952990c7df0f421f9c3cc87ad0fa637646e18aaf0c9a4cfa977c7ad0fa61934919c33d0cd11d269198749059706741655275804a3242165c051059548ce31285190d2201449198749033a43bc2d18bb18f5a200c93a877924ba2ec293ad2752602438427685fb0ae6107c39847498a32014431292330d4e184c34892ef030e49d49a287ad10061d2458a932115c14d161dd931726021c6401280290712324409b850aa5df1a443d687e70fa61e646e18c23156248e6327928aa0ff1e7c3e8493b8c4a2c6c55b83392471146649d83c50a321a4483f92ef00a24d0e93a90e1262e4c642fc5331a4ea4cc2977c0510c26189432687ad0fce1f7c3e988030f321e8497793330b464bd455a8b19267f0cdc33452ef8c9a19a419e8af31d762c3a971c4e1068e2bf419e8fdea0ff0f1428c869116360cf491c8b1b067a0f1493a869107760abc971907ea473184c3a6507b815e0f9c1db493b8a321a441e2893b0f5a1f4c401864d076e) (q (ReplayFast.packedGroup 6 0xba42c882f512522b3434883c51b9924a602887010c9a16a435083c70c6223c42bd8923147e41c2478d2e916a51c064e989d68b230ba402882f500364434885859113161a3c4788b1f13ca16a438048f1a21a16a43268631078e24a44c446318b521a3c3d68631100623c24c5caff138a300419e81f30c9a2f1c33545919622275c5f983c703e61a3c2c84737830e2c52174c68d05ea262c17485a913961cdc56883c50f5a1f7c40187910ef249745708afb1606370c0c38b1518592bee8808afa8e6f0ba42d4873693970ba42d4898b0d1a0bd41e387ad0d621f7c40187450f221e843bc925d13962c148808c031b86061c58a8b33045248bc3e44b158d424cb2582c5a90f5a200c92e8afba55e279a4e5c5a90b9e193435f91a90d710ba64c582f500360ba45648b150c9a0e644c2910119ca2bea174c98b0d1a0bd4350801b078e0cf4174857f22022c143b189cb0f6e2da411491d718452c165a78bf70c9a276e35786130cd23d443e942e993160bd400d82e917a2272e1e389c98d1a1d8c3db91f685d32f4435089c90af62f6420f86af0c260ba483849c993820e645a7498b85ea006c886910b13b616a44e489cb160a262c494c1f30aea170c3d287830f2624a46e180f3030e48d2582c2f52216006c88689db0b52272458289cb96061cde32687369393443434683c70f5a1ac43ef875d0e8a1e4448a81e503e627244e58dc29393272474e877f1585276e4ed8afb162a2c163268ce493b71a341e38b050f5a1ac43b1875d0e8a1edc48a81f323ee276a582c9c117ee07cc3268b05178f0f1c3e98bc70fb91cde4918b048c6316a43d687df10061e443d086bf1b8618c41e8919e85d3392476142df8b9e19a416f82e90e6e43ba582c61d0ccd2b0e1e3868d0d621d143e4862d14a9272e0c383bb03960abc80145918f5a1ac43ae874512290bd62c8805100360bd40c392a5139644345618b0521f22c22582cac300a24a941e38b05182a2d74326869124721eb496d880324352c1634b91c30f3220243f386b90d2219345b94ac380a24a945888c21067a193456149cba54a2c147d689cb0ce219d42c6879910121de435c86bd0c9a0f4496d8bae960b4a9458889d71842301c1e381f30c9a1a5c35c880310161cf43af891513a70e645b2459185ea061c00d9081221a1a342c89211160a43e45868ac70c9a0f143ff89d2960b48443468b05162a2b2434b864d078a45722c8c68d078e16442d487ad0fbe200c3c891c31b861634276867923ba1ae43268bee8b230f1c34687ad100616443bc904918162e5432692db24370f4435f50498d2e468435c83d10c9a41222c8c68d0b561644605508185ea061c00d90811f5b48447d690f913062c340f9864d13a6440e40487ab2169274e3bc86bf13a62b6287cc69723861e64404877923421ae41e8864d25b62b827d6d211130a2c1458a81f30ade1a5c3268fad0b85420634682f5030e006c4e54bc78e7a1d7c48a4a5ba5c24b6a4e5c3c70fbe1e443d688030eba1d8c39990810ef2272c8e1858d0cf2460c35c83d10c9a4b6c5ce49cb878e1eb4401875d0ec61ccc4e581f31c2a24542b78bc69397272c52d89daa1030f1c8dc81f3122a0e643a94a5b8d2e486a48ac33d07f624543bf87c885eb0bd487c910d003616dc02892a514b61a441e29103163e4204584510380a2006c17a90f90b6e44349528a5b0d220f1492d91032472460c1ec8baea4b71a4435183bb0a160abc08a81cd200701cc80152398d224a948819338a437193435c51038d2e1a645cc50818d2e4ce252dcacd16ba2dcc1e38697067a193435c88030f5a1a3c6308c7d16a6440c71b42f5a1f2006c84092df0d464b6c1dd90e10a160f7c1578719022a17a42c0910306960e240e681c9083e1abc0b780730c260a9417a83c514b61eee34687baa427193487752118b52484a840c68d221a1d4c90886a325b6142c1e885e90b02420420f86af0c263b0c3d89077242f193435f5211a4220f441db5211a21a485c3a9868d210248441e39182a42f1a5c34c8b28a4232afc3bc864d10061f1491790eea3bb04548eac5810a4d46e62d485ab139543e698b83bb043a43e498092dea213485c87750fd87320e341cb8966a1f34c5c012868707761c6484592dea1df173c318508b827a0e22840d21b25fe1ffa00dc19d0036422c78bc19d20fa1a1c28483bb0e324ca484085bb25be02a404383891e2e072a00dc19d0036422e35085011fbb32e498b401b80a23f7427d8507087a006c8ee85ba803706747ee931709f61424845910d250e0edc1dd801b0b3a120c514508b833a3f74648d0e10a1213ec1b18c90a10306748dc859ca0fb06742c39029a102167a3ddd0c31d850bd61e582291f620bd43a287baa0070f1c19e907c9fbb06742cf8587090616ea7a8c69107961eb270dc22512c9373695789889a0339243374ce58c3a3a6c92f4c65871a26a2127c24f0c1d30b693a931697bf04640e74bd196d20e644ed4bcf953e0e744e24bc787322d625d8c38d1711142e98b83bb004a142a5c9c0bd08b9142e014850b198d2bde34692c2914749dc2f5451981e6159428b42d38aba157c26c85b88597109c815405195ee0b4c0ce851900a22f1c4518b5726660b2c2d18bdf0c9a184c3338b5517261f4257bc2d3033a14640288bb1178e2dbc56593330b46) (ReplayFast.packedGroup 6 0x365e6cb82e11e692b4e1ec83d515a546a61ea83aca33f489c928859c868b028c0558344a2f7175c21985f4a26b02940578344962b066c58a4ed18a023b4288dc321064e1902884c21505ad379e6f3815b029632c287cc0eb027543960128242a10302cc168506d877e491a824c32b05b1401620c8492961f17545874af19da2344c5785003826e0d443788fcf865e0992642c53b19093f0e0a990048ffb1ff41c14fad99f23f242318fce9f43118468f4f518a12066c7a88f55a66e167a7a8c5990b3612540cd90c69d873b0c8464f4b87b2476278bcfbf1e8e0b747cd4f0b87123bbe076868a9d8b029c1f24ec3821a0d92708c10d005515362a685450d152c3e58786409b9b3f0c68782771ed9370e198826497e307040e1818497cf2f9c5f84d2987aa0ef435e91bb075d344e3528fc699cb15cc2b68b4c8a7b13d42d6853c99af41cc015810f0a4d324689081cc98bb04dc96e855b0a06433a619c081096d30b6089836898470f541de91db075d0e06348838096f30f541ec8b78983b45441524c1587de0fc47764c0787aa41b25f8cbe90b5a2fc24ead1b913aa16b44e64c058ae64c525fbcbf707de0fe477e4bf79f820fc47774bf398660a3c145827d19bd2fbe87e8a5d072625925e8c0e90d152f1e0548200978307dc05a4bb1839605dc0e64b118402071a587c5d50c8a2c442fa85f7047a08dc5d8840d161e135c0388661015e00ac0cd859b0ec216ea5d8c40d09ae01c42498f551c9e0c9c1a680a501a600ac45b80e703952c462ea864509ae2c442ea864509ae198411b85d50c8a135c03880af064e2f04248802b0a122ec25e0ce4f0baa1914249841917612ef61ea921497631a9c3454b1f98ba1d3258ac5090b352c468518302961f135c0388509005602bc3304b07884e15cc8154b058baa0b2432086451607135c164912b07692bee2c391c70a0e1252579c64d21d52b865d88b4c95a304ec2af4ac384ba3dc252dc521227928e605383e693b7102c22c49c9864a0f9a49fcf1506c524b62818f450839248e8728f4a8d731a5c2d684f5177a1ae2457c0a90b7920361ec87c58ffe485216fc6150c960b7a318c4310a51142e014824489e303cc20f852a86a31a9488d42e3885e4b4468942df8d1a0b7c3d687df25861f4c3d0866905ba43ba16fc2df0fa61ecc3e2893f05c643ba177cf3109750ba615782ee80a30e5c559401b85d201441a88c27162e24c4496833d003630643188ba70c9a13c45fc850b1db62f6420892cd184a087434a8619076a19a41e885199c221f42285c35105d201442738b6b184e19343518b17067a30342d689230cd2184c1cc86af0b022772278c2e900a20d44613864d0d462c5c19e83c70d1e13c43d687390fa61e1433486130a322dac28583990d5e15fc4ee450b8d1e0d4417480510a16303228cc6a30a3118c61a882e900a218c4886839313b918c61c68b6a8a174b6c1e892ac86a30ba41a88b1b0a162dbc11483cb0d1a28e2285c4e706a20ba45798c1d16360f1c88689e10d1a2ff427887ad0ec61ce43ae87330f0a24541b280f302ca145a1a8c50b06a20ba438c86311596272457e91010732261a318c50b06a21a8417486310af62f6420f864d0d5e184c3e1cec30d3f1ecc92f46318e321a343b187b70d3e08a48fb8b508b2715ec357450b86a218c4174910d2216164c3e18b0f15fa142c4c3451986ca146435747c386c6088434fc68d1586193478545938d3e1f0c1e38b0f0a1713c430e842b0aee335a27bc69709ea16b45de86bc86a30ba427b86310a160d4496d83d10e321a343ef87630b2641dc3db880d255a2c1c1148bc1083e17a44ed480d901a2d6a38cc3c52639164e5878719067a193469443518b9e1a342c98acb161e2c1c56e864d09ea4a241a888048b270cf4568864d1a524a247628b968a1713dc31885cf0d1a142c1748acb161e2bf458383c50b5a22bc34b8a5a8a170ba431884f70b261a8c96d850b07a2061c1e3868d25e21f7c3cc90770e322b84278820d0b1a16b45ad822915852b864068be88e33203460245938d1a0f1c38c92f10fbe1e6483b87a115a22b840c3859295c30eec157921295a345ec5b149db873227322c9c20d158608a45898b2c89ef139c31882e913b613dc2c98187161e2bf456e8b070c9a4a2427885ad1779276e88680510d46142c1b18199027a0e2490489d3852a262e2c186ae8b270ba431883c70d1a4bc43b187df0f321f0483b836304422b0c2c948af95962c3c56e8b07078a13c41a887388e334bf45a846318c6214040ce86a11fb918c631884fb20f918c64c58357033a41f478b86890a1222bc1db83bb262e43841e882af0e324a1c7d08483238e168c31849cb8f6a475a318c64d0c61262e0ce82e9076e0eec1e882af131644345ad86970c9a44224c5c19d192241f23e1c3c7130d1a7e1e38afc86a30d4434f87c2925315ec36f47cf8f9e1af239bd21107961d4a318d0ef226a1afa2c8c3c715990bd62bf86ae85d30ba402882f50d42006c2c889290afe44044e58737159a2c7c57f83c50c9a18c239bc5a90afe1a841e3898b16e6300434887ad0fbe200c3c887791b861cdc5d7498b878e0cf4326863113162d4a4e5cb1118422d94326833d13b5262e34887ad0fa628fc33449298b220ba4028801b0e0224a45b98691078a2c12494c0510036)))) (q (q (ReplayFast.packedGroup 6 0x254407f897a99db05840a98e32893f388424f8d52991f07140904c898792483a143c2871e5e0a3c6684287850a0a1c6764c87991e366c6448279190d366e13f828d1b35323e6db8da3191d3a0676b8f81199d32866fb8ca09c1f0f541ec8b7c9bef07cc0f489f8994325cc0f7894e993316e49d280b4992f326464b8ca104ee383a64bcdf704f2325a6f0cde11f4a3e2a6f9d00f07e23c726f8c029087921ee08c8d2a877f0efc44e83c110f522e60898d2a914322b441c88a1117211dc6f84c9f993e37ca43bc8771d8221ba6f8c07100d601b49168df11d1606cc6ba4df180e201ac036922d1be1220621b8fa0877f0efc1e588809c1704f41c340179086005c0358023003e008408e9117023d37de13f828d1c1537be309846920c937ae35186ae9bd302ac051806b00de36161a68304836336140d88e829b0337ac6f44d259b023a040d88df6993b02ac7c783e489eb13d42c648ef91de3b04056807100da48ac2ce8dc50c3223ca577c6071a49253605580a30695252664e8dee924b02ac1f048ef815a02ac038806f00da198491586430b3a371447989250c2a23ba492c61512622524577892091e724e44a6892515de23ca9d3c07100de19129d2c07100da1674056807100da48aa434c87710b60acc43453a38fe230dc25b53a1847630b2819c43720661b129cfc0270a0e4e760d0859ea7334e649cdc2c507694e66015819f076d4e5e218848709713b0603780711d814e562ec82370d894d0630e9340a70f4e1c1b150979d36425a9c9c5950b694e465348b6b044a2b2a992d2450879088e9928b1704462aca9c7c6cd00a94e362588084a71717346e953898192073a9c3c2c9059e0912127c69d049d4e161a18308a1df0cd487753838946167a9c0c2c507754dfe11e85f6a6fb10dc292537b9a2600aa9bcc2850512340668085eaa38f122c8e350058a0240129bbc5a32531183630c860ca6eb0cfc52841038d4a04dc2af40dd81ba074c08150f79a4213bc87b5373826e06023a0c68f0d22264a256c4ad0e814dc607380e90b354dbe30a8eaf8c9e1a5487541d583a2075c0ea8eaea6db1a1c1c2536b865a0b620dbd36b0f8218bc0db86730ffd4dae40387630ce21aea7afc4cd08b50a2e7af828b050e09f47954f5fa6d609c41408f5ea6d73d0c13a8f2e9d0f10a42f24d898d1e1eb26b8cd71036206b46c44d719ae206cc7434def9bde353a6f9cd551be606bc70153699bda06bc6fe4def9bfe06bc6f74da384ee368a141c031050505960a7816102ca32c29b3c02502354d96011843aa6c7331c16853618b0a068a9afc411087538ae0ea8e2a85070a0c02a535d81da050a7d2c15903ca37847d2535b80ce01946b553598be2092265ec0270875290e1ba8cbc92bf290c0f9895ea6af26642d58994a5774aec805535584320ca4131535381d604f29a8c29700b94d3e00680130fe94d362d5895983e607bc4ac50dda1ba33fc2fd534b81ea0a929a4c0e5027d4d1e09b8182a68b045c1b45343805604241b251bba376400a99bc6890b36167c20d9336a68310a4724c6671c92179299fd0730a494cee1e89339849a0e12999c7bd100d4cc62488598a65b48548c091d6a1df173c3db87c121de179a930d2610c5d48960f583c314e10b3616682c10035458e03680d522c547fe0e181a284cf4474133485b80de01ac180885aa387084c131509181a2011c8ff4e4b85aa0b4410e863e9217078491248a78baa19023c5c78b104a229c0258049071a0e2446248259c9620923c5c6a10f162094351890b0b560e34453502388ea18fa730c18b23850d4e1a983bf0759392e2d5878a997b0dcc7b24b3788c640ba49ac04d009601247308e450c16395a485c5ab118923363658e4a90d71a141c44825926a1e2c2d180a50096011c43588cd12162cdc2bf882502a6053c1008cbc90d724d4026804b0092011c6528e4708d221ac72648cd926a1e2c057804d009614ec7cf88cd06e60f9c7b24935a65a0dd48119333104a02c405284e9126a013402380770afe424448550239f3e2334057804d00920dc41f38e56926b02c4052804d009221ac2748e6890d74cc443580b1014a13a449a8625003a408c224843d19d6242a999cf9f07262332877d0ef04420abc181533187224cb67cf88cc90031a544004fd786ea3f5a990c08109714a4e1e29292a4e718ec939531d8d1a38528adc04122b533de2be8cf6a2e3182c261917104ad4c6e0b690f8a62b17043e386bca60b1a343d65303a1ce047297fc78326694bf61e3833d07f54bd60f785c2a5e316a48874fa180d601c425c4d179e92345c7d08d38a5d304e4971c55f19e21572970c13907114b7609a8388a5b7097c1f252cd886e17d2062c0c5010d4b0e2eb84350be94ab685881ce982b30547df83f91df54a7e2fe85f70bae10e294ac5d9046649d2943c685070d49d612e821e93430f544d0525f81a20aaa92dc4fb09fe4482923cd2b022a4b5291cc5d9046e17da917c1cb01ce047a90dc19b020e07326c7cd8f1ea200aa909c02b03320eda908c503083926e635289b8a3ef16ac87851db837e4b7a8ecc2432377084c1a85117839e072c086911695830ef456051b988ee4c1288bc06d00553e3e036806f07753cd694a82d09e5b01c47964dab8226445a6cbcd971f1e36d41728f3e9b2f365c16e82eb1b55) (q (ReplayFast.packedGroup 6 0xc4425e84db09ba135c3758d4f1aae35443ba85890fde100c1d3825308fd0c46330812c84c7009c09680eb1a7e076c032809102623514021818d0dce007c00c84bd016a098c6ab8d53151a48049e34263898a0ac46a7418d8032007c05b9117016904b600c801f1ab6063405b812d0169094e31482531a8d06366ad80eb1a7e076c0988d45008601940488263234645d43648767031a14b47458d4f0c16114400991ec831b3a0c0988d45008603ac69f80650122076c13191a30d92009c0c68d4f0c160dc48af8f1304de09ec6a18d49061b42a4640426381d6009c26484c71aae354c6a790df0e05094e1db82d88263098c09a837d1a960fbc1f88d49009e3502096cd53099e3a0a070c47f07424ee2048c30b004a04b4048826a8137354c06893ba81230dac0708d5b0136353c129812d01220c2c012826504da1cac6a4830d0622351c6a5863906fa0dfc3458d3d01de34fc18b8c810526350c0988d52862f054c8bf80311a8632b49de40e18136353c096830b004a0c4c6a48265052e0a649de8c80813704b404d80910616036c012865506d60c5c6a5837d01c234f418f8d5b06320c4c6a38d491882350c13291bd04da32040a98031228204aa18fc0270de628c218bc253004e0c7c18b8d5b1a8e18e46898a3081c31954096837d004e007c6a980e1099a351c1d980f10a0a117232ac12d0616098e012826a84a704b4185802504a6356c1898d490caa098c395c2991ab24f146a94655825a094c6ad83191a8e478418f8d4b076634fc1d080db06d60df469e80f10a1219546a7911f21b2355c6a887ef0e0e4584392909102a64f4a32ac027025a094c6ad83191a8e478418f8d4b07660df407885090caa354424d86638996354a32ac01f003204b41298d5b0632351c8f0831f1a960ecc1be80f10a0a142469e836b1a7e0c4c6a4830b01b619546ab92011aa519562c4853b031219546054253a22e0c2c331412d9a8a00646a9831d1ab613448f840e1a6a20c546a24011863a14ec30580e0801b35141028d4f04a61cac397918d21961db4006920f1aae14cc29d93a8801b131c18e860b008611440068011025a355c907d3db1aa504b60a2800f1a82075c09691751a7a02dc061817300ba35246aa82a3241d46661939198a7bb05c48c353db899e034427440939dae024a9ecc6c91d1d4f5e66382d8a7ab030c06093d39a82003c64053d181820a0a15bc2b71a994f3e8a68c80a79b05846a053c7a78e35029e5c4691a9d4f261f98d4aa78f0fcc6a453c591de0c2c3f18d4f237a4eee2348c80a6a30c3418c8d491ab6035c26891ea9f4b0fc46a5494b8536252a76bc00f1dad04c69a8800f1a82053c0e98fa51a8a4eec39590cb026214b429d90aea77708141298f131ab60c2c2124fa5801e350484d82971f494d4613882811a8a35248dec0cf26a142be9288d569f130dcc69e412f8d6e356a007c00f1ab204bc8588d5508ca354c15bd0a11a9d04be0078d591a9a42c42358d54801f0adc6a7800f025d0ade06682b71a8a0a6c02e42b79f1204be6a582b71f99003e0978d5b215e3514007911789a2354a857c0cd00ba0a6c6ac91171a9e354c85784651aa9445e02380cd11de0cbc8fd80b49f1347ec007492588de433c2058d4c856f0a8c1f78d48801f03348538d43040a09340238a291a8e0c547e6826d05463524180800f05ba0944393872b22fa432c8de83a1056e353c0978d5b066602d488b806d124a221c69f9151026e4eea15bc047019a28a46a390a71a863f341518d49062a0814136824d001e0944393917d056e3e246ad862d0fe235428fdc4cd1aa5024e0498d489f130ccc15884db004602d2007c0cd1a8a0dd48fd8d3c8017077c020837b001245d48c4918d001e0962004c00900163e229e1c30b06460c946a28d4b04120dec070c259228a03829e0d0ab1aad4efe69e837d1a9542ee09d8d3c8de7009c012832f04d60ac485d86f2a77b11a46ac53bb81c234f29dcc62905b1252e4a590cea76f011c06780b4a1230dac1be90911a794ed606b8d52a767019c18b9174a763354c25e81371ebe353c26285bb1aad4ebe2338d54a3e30c3c18a8d4923e2351a9d6d1b500554eae1d98ec4a75334f40b98d54a71f3e946a0522d84260a4c1324fd7898a3f5c6ab520f88ca3562097d117245a34f40498d49241e05140978d4505363f36066805c825f0c4c263826f0c160dd412b872b0e5e432c3b68fcd025d445e88b922d1a79445e29b9116a45b05bc907d0951aa5445e8588d54a123053c3924fd380ce3f4a7c0c1d703a6355c7c08d3ca0cb095c3f9914f00024e3a368c26f063a182c26386d101a235640dc846522a2355485881731a8234f406181d306ea1fca137c27904de09dc6ac8d4319021b446a94fd7897e35446a9807121213ebe7eb8d3c9f173e2c0a085491aaa119c6a9909519013e2e7c58c8102e605bc6aa8d4108ca35640498fa587f235227c5c4671aaa354c7c0c54924a13cbe85482711a853b5e1fc8d4087ff182c1ff84c708a13a2e2aa8e838d6e355a71dc07b039d38ce29390c10945388681584631a5d368e08e83649b372dc41cc89e295070f545414b7f87b20f545bf4b8187b20f545c0465b8cb609a2500ca011996054c71d4a0182ce3eba32dc65b055927f66cd8da3140203f44fe4da381f203ec5624d9b9302) (ReplayFast.packedGroup 6 0x9bc12b409b805e35140968d4f002634f40208091064e0c846ad8d470c16019c8998e8e805f00246ab802f0652351c1988d5b00ce02441918d4927aa004c69e8041065e352c0ef86eb0eea038405980db013635040f8852d0b7903860088d3f025a353c2c285950982354204dc02f0652351c0338091064635249ea80131a7a01041978d4b03be1bac3ba83311ab602cc0048d57002234fc0968d4f01c214b404d85b51aa2161426040e1805e0c8c6a493d5002634f41978d4b03be0ca46a38067014e00246ab80111a7e024406d89ef028a07e40cd90991aa5026e26a9392805f00246ab80bb002234fc0968d4f002634f4020809101b6009c00c801f004a354c0c884cf1a8202d40e980d119020534070852d0b6a16142ca8d5100d2100c8e486e10ee200cc0188479013635346a1849d005e3562070c0091aae004469f812d1a9e004c69e809101b627bc03484631aa235342ca90928177006400f80b704c602d2004c0bb01c20dac01280091a8a03b6197826a81c300246a280bb065e004c69e81e1025a353c29d80111a7e03bc04880db004a03848c4806700d2351c6a883b323c209ac31e837f0d1503860968d4f004a4f540c681891a9203b46ad40bb801235140968d4f0032007c0128d4b01c202ec05b93d51aa635248cc83231ab60624076c6011ab20a6413240bb9a9604b46a780db002634f4070890b22c200246a281e10a76010404891892766351c19480c3025d00260ee80bb1a9204b46a781971ab6182c07680131a7a078429d809101b60624004918881db04b46a780131a7a036c19083251a8e352c1bd80ed1215065e05d8d49002634f40f0812d1a9e14ec0088d3f0122036c193818d018627bc8c48197028a0dac1bd8d411a96034c1f0819903f1030e0088d3f004e009403380691a8e030c6a8419781763524193818d002634f40f0812d1a9e14ec04880db03e102ee0098d3d03c204b46a7853b0122036c9ea80bb1902003c6a081e71ab6065c0f8c14f13dd065e012806700d2351c6a881970c764daa0f3d3d5002634f40f0812d1a9e14ec04881c78c1609bc0294197802234fc1d993c881774f5405d40c389ae18ec16c819f093502ee0098d3d01220784778405383e24d3c228401180a600446ad82531a8a004c69e81d90122007c193818d01764edc7788c808177004488b8d5a80a7004c69e82531a8a0dd46a4805304a635140968d4f002634f400c801f017612f47eb80b5151a32043ec8d40817735249ea80111ab6004c69e81d900ca04b46a7809101b64624296853b1aae028626e85ba80a74f540088d5b04a635140098d3d03b204b46a7809101b60ccc1968d4b1a8e0dec1d380c303ce065c2628585232e355a008c2531a8a004c69e81d900ca04b46a780910c16131c10280111a924f54050805319020dec0e38d4a80230814059812d1a9e094c6a2860b002634f40ec80db06420c946a38d4b04124f0c1d3837b002214b405d8d570e4e452c8378196840b04b46a782531a8a182c0098d3d040a0dd40c44205802634f41298d4506ea014e0968d4f098e004c69e81d90122019402091a30d92094c6a2860b01b6456c3f9825904de08146a48d4300a60c320c4c12d1a9e004c69e80db0032007c05b80b51aa6133c2658d5703123542129c12d1a9e004c69e80db0032007c0128253016e4f546a98d49064647ac8cc920104d609942658d5b1aae0dac14c8d511ab218040c44253830e094c0098d3d056a0ca419783231a8e352c6a4837303cd0ad603280131a7a07640488041030e094c37390cb025a353c06d802504d60dac8c4890b01e2354c2968d570a1242da129c12d1a9e004c00c801f097a131c2628d5b1aae0cc405a80f10a12141445741e7802634f403281d901b602448ad8145008247248a5875b03560fcc0fe8d4083bb004c1ba8d3c838f0c941958d491a8e4f5413b8fd282bb004c69e8019003e057406b8d4b23d60dec6a2413186ea3512096d1fb0e1103b68a28e8e81c3004c7c440c38e164744383918d04120dec15a833704a102869ea860b1ef6350c3688d528027004c05980a7008713a46a940138142004c3848d4e802703b46ad80c3003e006405080b5016e04b46a581311a8a010c0758d3f00ca024406d860b098e2a346a081d10dce03843f981f10fea45546ab836b002611442d691e3032d03b6050866081c301943f9836b1f15030e00f80a1026235141378d49276e030a050c0a104da04c46a280a900ba030e13d8c808143354c06180e11a8e12f4054812d1a9604c46a280eb1a7e024400f84cd0142133c6a78d5b1aae182c0ee8fd2818704c46a280eb01da06346a984cd099e132c6a785a104a6030c64080bf1a824f749d740c39a7e354c2658d51099e355c2c48d5b001e071c0078d41018635246a28d53099a353c3058a3d155e079c14e89d9001a350a129c26f1a9209ec7978c8081c303ac69f80e103ba0c42070c66301d634fc0328091097a04c46a280430dce4554375877501c2036c0128d5104a60b641d087ef0621094e6a884bd00ca024402186eb0eea18a430282530b120c466ab8263899e354a129c4bd004e11fc23e8401093a10ec6a640e1897a036c01284db09ba135c6a78d571aa216243f7840301c104b60988d45008603ac69f80650122036c01283d103b604b40c6826322aa))) (q (ReplayFast.packedGroup 6 0x28c0ff430d8566162a172c0e9251d0b8607381a285bb02f422c42878c320b7213ec27d050d0b7630e8ab8856f0a1c13d827119b90ad601482d105ae0cb489c42838aaa038a137c0250489098e22585f884b30b241834253a52e3082104cab10b9e2ab2102c42f0bc907c63788139005507b6013811a81f303f451580f9169d03f607d80fd1425010e0218db71b320b746d741e7981216ac60d41e3845220020eec0b30c82126a0ebc1d71c7a054c66641d782c2053c65941c7889218420cbc4771206163a0c6c6150b9a3922004c04b0011062606b90aa82cb0594500415f89f24df20aec57d0dbd04ce20f8475264104c6277842f0a2904a61e39304824f0b2432240e18056177416780db89161912061c4b3014312e40659178813b1a141c240919bce055c0b3815e80ab039c8ff405387b22682021c0431f220b947a1404385d60b8479b40418cb2198426b8644802301ac909400d895e021a004c2132759001e00393b500a6001e6a98091000e353c266804d001a320400880c31a8a09dc9ea809d008628a46a390a11a9a00cc00487732316463402a81270e5100260038d4f099a433c1fe80411aa2356c026809d008628a46a3862d001211ec24e923c813b00440618d45061e4f540208d5100d20034640803f0012001c6a7827721423d7c0508d4d1aaa00cc2a5912d1a7a05140a691871a81010e6a584cd03be078c69e924f1aad010600387f11a9d002625e8042800f0024003809d00820384296813d2762050a003c00d190200242338d550312001c1b581291a7a050c09d854902e2036c6ab4129800e030c098412786d600240a281272175001e0c48d53001a320400880c31a8a0c3c13b80911ab6118c6a68007025245c46a8804589960112094c145001214b40948132800f030c6a28d5302ba0034640801104ee0c3c12b914f0d9a1cbc3b6818927aa119c6aa800900aa001c7c084511a8214b40c68d3d03c242ba0c6c171027906260618d451aa60574008830f001a320413b93d500120104070852d028604f41b5814520c90576305815c81c3062425f84c51aa203846ab41899aa600440618d45061e4f540e3815d8122356a070cd53099e00340708c80808300440618d45001a0102099c13d1a79030e061832f1a960fbc00840c38096354c8b28d510266030c6a741339aa6012c26680b5004630da061cd532782354c008800d1902002423484671ab202446aa8d5b0266030c0eb81e11a8234f40b8813a82670c4c9ea800d190200fc0f686cd195a350c1418145230e4f32008cd531a92427400840e1808a118c6a6404589561392008cd53002213a2009c3211c2d00466a780e10022004c059834c802702cc05880ad1ab20034640826d053e0a646a18d45006205746ad8f6b0e5e453c3b686cd227e35046a992010996355c6a880450986004c69e40e181c235140998d4f0c16356c0aec0911aa504ce6a987ed21421fc425c412f8e461b52096c04d249a02d2070c0111ab20a641918cff1a0e0c1c1a44093a23a0992008c00d190200449e5800d124a3202008c8ef001a320405984690022353a007d22d014e0172006cd5321363b5c6a480cf1aa6427476b8d4901263564477800f1a8200349db83251f4900366a7826d1dae352414e8d43052e35140498d5911de011c6a9800b1ab6180c7b5872f0eda002426584cf1aa2355c26180450a5a34f4006813c81b7075c6a040c383c2078c9df40bb882e18fa050c46708da0ada04dc5d50bf502460178e5900a72a349c740419f5e3202017c4d10033035c2744013801214b4299813d02e23552008c7e31aa5002e06b9198801304b46a780111a7e002426284bf1aae44ec6a84009802234fc0098d3d0122036c00c801f0012355c020800b005e356c06184dd016a354c546920d01a235046a48c81029a41aa017c0091aae002c0088d3f003204bc0968d4f005e351430580091aae002c05d8041002634f40488019003e09bc02981d301363502005c041005e35140968d4f002634f404880a1026603846ad860b0016352c192832b1a92351c1378fd11aa61cbc3b684c307fe35448498d4c826702cc020802f1a8a00246ab812d1a9e004c69e80db011e4f546a98d4902ba0c9c19081331ab6351c37f860b27b10386020802f1a8a004c69e809101b60ccc1968d4b1a8e077c1bd91f8814301040178d450012355c0088d3f002634f404880db0b2a354403480a101c2356c1998d4b03be479a070c0a1002234fc0048d570b2a35442c28041005e35140968d4f002634f4048860b00161d946a5862d0656351a050c0b3008200246ab80131a7a036c04793d51aa635240ae8327064204cc6ad8d470df21dc40704041805e35140048d57025a353c296804127aa02ec6a98d490166057419383210b6a356c6a3860b1d1e362c0704041802634f429680091aae006400f804103a63504889809b8322354a020c0131a7a00bc6a283750a5a00246ab80410142356a020c041005e35140048d57002234fc0968d4f01220064305809b0fe609bc097cd49241a354a04dc0091aae004469f8019003e01a46a884d50b2a22bc05a40418012355c0088d3f0166010403493931aa1010604d8d49014e00bc6a280131a7a010404880db22ea456c8c68145025e356c1968d470e5209b413b93ce825f04b46a780910c16) (q (ReplayFast.packedGroup 6 0x13bc27940af88c63c32052c42b0b9a1394911404d9d0206cc643404b8c9e2952024d01d1ede181c7ff4047990a397200ecf9f015e0f9c3c5882504fa02c4330862707b223441c68393009601240238817105a22d400e82a50476224419e8e5106ea3d6200ec9410c4e02bc052804d003a0a7c1a58c2d16c2213c9a280f3079210f4480842b1fce119c18c48178096205a412c78b015e0f9c13e80b10c4a19841ec804b072221c440bc64f1c5a24d23c5c0af04fa02c4052804b008e1e2c3128861069a234c33088948f17205c41280b1014a0134023801d0f1610f427486e6904b15fc41288c48f170124023858119d6060408b878a902f230440b48958c9e0cfc7be8f6084fb02bc1f3804d0096012413e88951ab223442348a439486395a468c04b0092011c6708375194d2256026804b0092011c6b1837306e232942348e4684fb02bc1f38ced0096011c4688d3b10c20e5c13e8bf3112a090489a4d3b815e0294025804705520aac11e834a99db02c4057804d008e198430e8ced1ac6234c327904b1a76118c0c64ced8162029430e84e9201d334e13a8cd2995333b4654814f1985358e02580491ab70dcc1b88e4c9ab3012c0248a8d951a3db26abca431cae0dc47234d558c96199a6a9cc950d12178a6a8c6410035353e29d8e7c9a9b321472d4d4b8b9a18542f24d498d1a499259bcd33166e40f26a3c63f0c8a0cb49b14acb94ae0e5c5654d45886e411a6a1d05f188640f26a0c57f0d42434269fd01d200e18b47ce4d259ca6490a5b1c5d9042617da111c223272106b60d68d80947728ec2d68a3295af01b405a41ad9a4a06cc0d68d688ea71d4c56b8b628527134c8028454801f0a4c0074d3d88c240e20d8c1b11a3533fe79283f91fc533de03180691ae9215e3268856836f19340db4cada0e614a24dcc9b926f5131603284c4990b321429d85351ff132167fd8537202532061f883f91ca130d63458c218a12141c0154c1b9ac639ba605c16b1813039409e4c05850a44fa5bacf291e1e182c77041df881202cc00c41db8e3620246ec41d9889225220e9c5dd058e19020e8c1d103b2074c0ef8e8483a32dd40e881db1c612dd67158e2896e7054c0a58c9a96df378c0ad8ca696d30b241824b6184760da20d8c3f107a20fbc0d88df892970a6c4a5802900ba029c132488780d60c044434b5780de46ca599cbcb08562f8257ecba908922e5a56bc5ad16b52ae62ed85dd2551245648a90b88b7f16fc78e4a8d86ea397a2dfc5bf20ad29be96f83e2948b0f8457e4a3d80ce018c6d34a3189fa13fc78a82b8840b10bc9688204945714cc29a8e56940345e425b49ff810244f24f7c6170b9a3a1a4f0c2c70bba49d24ecd37d0d121b123c9c6950b521af22c6c58d0af215dc5a8458d933215cc4c9415f8af6057a1d6c7510f260eb4340858c8e3f43ec289422b8e3e08aa4e0c02b0bba3b6a4d0c4d70925267e1f286b292c3009c0904925827203c248accf11d11242e1ea91fc920708bc01548af8d4a44dc37848498172212207cc0f9138203fc4cb467b87aa1f7c8c1874f0cf61c1a3facd890f4a1a3c2138573063217240d98e6a8fe71a3c3488a628b1f163c3bc47ef8baa1fb6312937e8fc718f434545f98bf229140f489e08fb31f64535839912e91f661ce839713351f0e06882a48f2b037c3f8855a86a70f541a9471b8ad21c6a3bac69725d91dce243939e8edb15fc9b94767804a3d423b2c16b21ad1d6e10b93588e5f05ac1c7472b80c64d6a394c0cb27191c8e3528f448e171a3c8414709878e2452262c4c51909108e1e684228e0f0ef48d447038b2e4af237fc45522ce12da37ac63f0c8a136c8d846f3881a12bc21d46eb8d0e0e22373c6e71c42119c22f8d148dcf40e480f846d1a391b8634282dc84d30cbc13445f983e6258226acb750c322dbc26a86950c9e43ac33385f90b562d82098c5cd0262185493b82048bf32dbc3e887db20ee1eac62c85c924da07cc2fc899e8cab16ac98a45bd8d1a1d322c7c7c725e913565b784d516d219545b086a10aca1abc2d485bd0b1e2dca36ac6f50f51135632a8b610d4215945b785790ae6267c5ab85b1083e1abc67b8b3316ea06341c884d516e51b4610a936a8d9316a498a46638c9e11e232ac56d16dd18468c88c348bf30f4435945bd8c2618945378b75067e497432791248b2b1a84357458fa6de2dd2279c68f09e5162e9ae84070a4d15c60f6843a8aab1a3430b85cd21863a1a272d2770bc913563128a6e84c708cc13140ed81da115c1da44c7845220ba261c487086612e204fc27106ea027c8a2916e89834ccc7bc44bf8c9a1f0a23fc6450c7e11ee196866088f31464333418d8c9e063223bcc052516270c2b88be888a3019c8c944038abe039456842f58d420bd2200c64f242a4ccc307421f859e087a1ffc52321ce047a049c38707120cbc04943298c9e0ca21fed1bb06c50f86309857307c24dd43128b0115fe17343278667031a1f5422f87bf1ef10f862b9856d15f215e44c0861307c22c021f9d20906c50f8634a864f0cda1f4483b86bb25120f443598ad6874f172c33b8e010c810dfe3268ea28263159c098437d87aa46821bdc1930c890ade1f88cc284fb09f415b4329a24a1afa0a0c54902810c7e1e383bd13fd0c663478794862f009408e4313804a00a4298843c8623) (ReplayFast.packedGroup 6 0x220408b86c4a3c710dc9ca801ca3a307dc71d43a38afa0e8a127c5d10ca6093a8cccde3233200aa8e4c881272a358c9be4def910210dc9be92e51ac51b1621b86c50c6237bc29451c5858a46fe17083baa37745ec6ba85309eab13ec7aa9168a3730f141e3897aa3670f241e38950a3630f241e2895285d30d8c1da822105d146a62f98c928f171fdc3c58ca4a3470c1c94e8308a33306645375197992636dc619519387920f145045191971a2e443c98b8aa31b0f141e38abea01340046154bcd980627bc5e64a0394060472571c3bd078e2b8a5dccb0120122ee28c5c32304d528761e483bd1439285690e8a14a313358c1628f70a08f0c0c184845726951b163628881208e40ca8bfc33d164143d62e690f4a297116420a8524980b452c94943dd9f1e0f72438ce1f10e1221e0378886862700841894a318062301243dc87b14611d9e013876699ef019467b463189fa18c2896c03f225938ce14793788e17109c3854e11a4b638ca1dcc3b91c21139634d84e49b5f36bc1b15175a56a25740f98a40942b479450a4ae5878e0ef45724aeb878e0ef45754bbb877a2eea03fc07f270945c62148bcca2df3ff468784631fe145961849165060d459e65287f722cb0d0416c516386820a9a8b0d1b5087d457e34591b50a4210e25d9c42b08522eca8adc3c525cd45561e283c71589452e00d8ac0a28b0f145ae4591878a16428a0c3c516d544fe00d8ae6869f19343ba42ff85fe0d3a89bc13f269213fc29348c191820d9250cc3c5143144d60c280e5030544ce1ec89ac8cbf134432f511fa54a3062166c3b5059a02d288bc4570605444631684508cb7196c1554ae9878e0ef457450fb976e2e3c600900915fd401634490050895079e0f390ef8b5249024f4c3c9078e27a2502c3c9078e28121e7c9ed079e293a875c4a306c9437e1b1823121a1435e616836705ca100a868c84f06c92b061e283c715813b8e77189a2a1770f9c1b182e7076942e60138de69eb706646f181cd07760724078807b1eb628a27d9c5a31c9937be27f8d749a4b10d46924d1d9bde3ecc68e415d8afa13e44308e2902b942de76b8364a15f3d2c35d4ae7877a0f1c573509d84260992849c0a90695424619382aaa03f341c80f508f97a20472846cbc1039d41ce2828fd2a0d71a944778613106a344c9878e16a0cb19041ef8040a08f175c2ec8ed6a03f09941918302a00b043c2944d138baa344a7f0cd071b8619027ebc13901253f4e35292e892bf257c0f481ef13bd14c62fe84330a613f467f083ef20253ebe0848d749f4b06047e6817e96c71764714438b96c60e2a7cfc5d712293e7605481fe940743cc5e849bb878e0f24501498992ba26ec03a89889f230ef41e28b3c967f0f1c1de83c515d2113459f4acf878a2b3a7c5d1bf185503fe1e680ff09e53e2604580d89f03368c8798d129efb006c2ed89b897c32f8460d89e293af27944eb91b913753dee8c18f7b18334c4460c4f7ba54a460a725ce4b0c853dbe27d93829ed713ec3454f6183de27d27a8c17107112cd61de8b349e5f0f7c05a4f2d9ac6149c29284311c5116762ce83b69e2b091c1814eef831e12ca18fc3c9063d3b8627d921e9daf04440154ec79e16422a761c25d04620aa2751c36321c20d940a3c0e7023903760a380dc87bb19440cc83b0875b067496f418b87860f7497885a903160eb44014e8f892218fa745c0810395395e2d49182991b395c0408c8c990b19346424e899cb6342c0a68efa9d0f331c16b4dd38d1a374a741cd630a4d3a069b8811a9cdf0d041a180b49cd7029c0ff4c8d8e3a149c27f8c909837306c0a98c8d1a293966763852a86030d341804e578a563b1c2934e51a36a10ea726d30b088d3926181830701920d3202cc2a900b20a9a716d353246932b687c923481130324044401d803a32b25abc01d16ad2b5e00e8ad6986b007461a4c21803a30824dcc01d13712ae600e8ab89a4b007469249c1803a2702715c01d222128c600e8a30920700744814e29803a4aa237ac01d0de90c4e00e831283e300740f842e5803a0b92008c01d0021388600e91649c2f00749d6400b803a002a708c01d2731112e00e844a9933007464c4e01803a4cfa6fcc01d22c5379e00e93429b1f00746c74de3803a484a5e0c01d178136de00e8f2c9b5f00747614af1803a2bc266bc01d19ad369e00e8f148a6300742984a29803a28a26c5c01d23dd065600e8194832300740c84d81803a48026bac01d211935a600e908e816b007405a402b803a00aa6b1c01d20e516769a983868763064c1d84005800a16726acc01d010222dc649932122c6073269dc4ed0b3133b653883f90e9933ae39987b70f92179c15785cb0c8132960408306990b1b2c877866897e70ef46a440e1886203821bdc01d0db2067c24583b306f5250688d893f81920d2a49ac4dd245524063f8859891a7007461093310055038600e843b0db2067c07048d183261a2a462c39909a9064e00e81929183042445ac01d127d225600e82311e2a176c61a489183fe48ea271c4e321f23ad2131c01d04c521c600e91c50b0e0b1461041f9837e07e2430c4310a4906961d981a4909f0074708482d803a2da4164800b0c8520960128817858a44823c5c0d306420d32306ceef027913962e8860c84fb32d40b08e3e8367054c0a78cce8163)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4cb44d641678b9a17944f7842b17660f4c5c1415782ae396c0a98d0a82af055c0b38ca68317343c7fe84672029005e0fe840501463e3c64e915112a2005c41f80ad03fa16e40c58cef03ae0f5446e88de8317206c414881d101e062c4114951907e01ac0368de100a6346c4074405889a25744a88ea312a225744d9836516ea4544067840505420f8c0fe86af0d422f0e23b8c1496eb0f8c0fe838f02ca014c5478659023a43cc5e886a108ee3bec80b864d0bf126ce4d9836495a3187492149b392a22574547811d0b061a84879908e92a325744a8836306ca42ec118823f02223b5c0598d63034626cc43085b11c9a385c35085ba936726cc3548f3a9367111c2bd85ba92a30d8c1108231047e358c85b802712a2454415080d1027643ac4d9831f07c607f435786a117ae149460c841f17860f8c5688b7f24b643124d9c95122a243ac1b18231216e2574068800f0542358c11f8027027626cc05483e303fa15ec5eb845b18322dd45e1c0531fb12dd61f18ad11702496c1f88b7495a3397c4bf8f4892a30d8c11890b712a20d9401382311ac60f8c0fe8bc302ca014c56886a10a4a36dc2188f6f0b6e2754270900c9787009c09f86a1017a3be24a8c363046242dc0138d63047e07f48148bc30c62378404589510e0a36dc9ce4bc38d52148c1b1823f046240a485b8221063e0f8c0fe857b249e33bc05e8f3b17863dbc92889d51a1a3fbc2318ffaa49f2dfc5c0925b232317349215029a16e009c2bd813e95a3014c1f185251b6e10c42058f6f09c22b442db8fd993aa40327a4ce5d029e3bf2795c0a704d538be0599092890313847958481003133be6778161029e329a677ce3102a633024aec44d12b92ed68a880f5019e0c224aec363176a0d944ae811d01d2039c36c90ad047e38bc67792df023a039c074802703fa0f8c7ec8ef908ee3d2484a91909df31a842014cef823a03a407386d9004e160c35092df1fb2158c84c90d322f212ea5dac95d06c608c42708bb51df233bc015845906ca039c7a4c477047e38bc11f86e722a20a845eb905520ae1abc96c897e9df30d8c4ae8bb504621a84677802b06ca141407392df1fb2100a5dac363047e25741188e2f0b061a847a48cef00560d940738bd10b964b7c11f84e1011608840fe83e3249e0a840078bb524b640a477c525b9702185c5bf524f863e0f8c27081fd1786433c05980a90696196c309924322ea2dfc77c52438d1a4b025e1c3e3192e2f0c0294fd9a19e0ac43f880b31c953f2605382d09e933f6409d4c6b8d1a1f7a4aec363046242dc6b1895d18d6009c2ed8f490922234c2dd84dd0c7d3d2601381a298d708fc1188c6b22a2029c2ed82d098d73d24013813f03fa31ac3188de1011625427a4c0271e9131ae18f83e3004e04fc2ed81fd1f921a2c2db86932486014c4ea8c6b2305490e2db81d702ca25fc35581b2a3230594840c053210125761b182312321068e0d192de92a3014c18f83e303fa069c4a88d1b12ba16f619e861d0b79464685b85db1ac61d82868cd0b08c63fe2840c5b713aa404a814c61d22e9397e72f814f1dfd191e22d90810c8d3f262488f6e9eff1dcc9d2802a9e9b0f8458c42d185a201027a4c4912739198e34a86629dc74e9c4dc4e0d8bb634e486386609bb712243224c19a052166a4efd19117f64bc45fa498793a21a0c4e3498593ba18544ef497f92fe079c30a92a492ff079c30a8c188903120420e495192fa25444bf8987031626125dace771f0a3c746ed8375029e3b8a5c3c0bd0abd2bd61b1823521a10d565da8b8717c60d5457a4c27974e2efc6138e0d162d3c8e5fc842717b52bb6214842b15d93876600842717c52f26214842b17912f0e5e18f7e9bfb33c46f6c38f0ab9345e68b85629a2b2cdc68a80769a33110459b4d1782da156267ccfdb19f211b47e44d158a464c0a235d2431e4611c42358d149a23345c7a48d111a31325e7f58d0908c63fda026c04d192d06be4a48c8308c635c40038dfd035e37b26ffcf4d08fd127e24f8e1c9bfb37f42318dfea49b1a6490952439e4640bc2368d32a48311049b2923102323a0a91ec4e1004e121c3b58481224249fa791d02b1a5e11bc82b4aef9e46053c73d464788aa191a303c1b30c0e2bba42bc1af10ad38d60388489118138be21e8cef804e368a577caef19c618046774607836605840a98e350c0e38ba323cc430c8d09ce8b58d38825f04bc13940418082190291ac32d05a148b669c90a30082176c8634d398c82190c0388192829b3c8c69c814d1cf52bbe3018aee8a1717cc285522399ce119c7b94ce999d209d413d8cfa99d333a41448f5c90a321441ba83711cb521464288f6884fb310c20e41b3836609f290ec6e113b617d2285c50b08793cae2668018851f0a3c13d8f849a3b0a24142827b1e552cde68e8b369787054c73284631cd12c7630c861d17fe2eb458e8355178534667a48d18a427193423c520f886e1382906c4e10dcd480630c89e285672edc1598afea3d302cc1f44aa3954619ba856d0ad06c92ff69968c0291172ff42b9888a97fb47a45fe48a38856228c91151ff804e04728fec68f0ec61edc21585e50cfa1cc28fdc61f050d47e62258edaa3e3220421b90049eab13ec7aa840d0b3d47be3fb8ca506424f5a8f6c19b0055479e609837d178547961f786688d8b) (ReplayFast.packedGroup 6 0x4e8411d8bb516c22a3c27084e70a8e45940e1859f2022402c129820515c615dc4eb454789c215942a385830b32152c079901104a6081442687870d962b8c4eb8cef038a306c6aa8be295c73e2c6158e9d184908163278bfe825b005c15c84150816139c3098637082602ec5478a0527422d840798167047608148238341068613841f1900b08ee114c096420582ce15942a3859909c20f8c808820515c610ac7f54ae38c9a2eea0b3c31f00a615dc0b34a05802e18dc15c8413017600a416b86ad07c6005c31b8a8f09ce184c40782b309c20d8c1108ae30d620d543ac8a05184d2b8e4d99010940b402c2b990fa93672bac3258ae8901f2b4c1e3880e90f7180c3008f64883b2e445dc8bfc85732a3c00b887b140a107420780270882046415c8b612652442c8ee89b3039e031404382ff014e196a20eca0510f6005c273836306ca08fc0798ae30d5e1a1c342841c95c713841f18565080a496c0b34a05802e2a3c50286ad2481281627083630d5a0a84373487b951e005c20684e7005221ec5028a4b84764e845da8676940b1384502487b889a138400b840d09ce106443d802907c60b5c3568a4b192e0a846168a43034d292e00b84e715a61b9c15182a1018a290c6cb487b8c6e176c31f84e11496005c20684e7166e21ec11d93a1176921ee270887b140b0f8c5028405a01e10147fb4a0595a60f1c5024a4b8bb6103401480170d5a48341508c2d22a22ed47e44a4386d230b477c847682cf2dfc18f8b8108564b440b34a3f802e0a8461691510b06434c9834637802e18dc4c4d0df117322e496a46378c6e005c32c84170826136c23f487b847e026a209c0710826437a288c76306321cc43db85108c6f21ec31b801713121962512cae50f5a200c5f386be93132a3c51284e7087a00a40138411131208ec8cb802f0fed28967d0932121be176c4f7c2b51bb521ee31b801700e2437c24486588c6f005c886844d13be2a3c31b801713de110465e8087023221ec88593291366073a4f7c9df22a2138400b88df0dcd277e05380a90cc126ce5e391210b76166246fc65909ce160c1b18365046204344ae93a711be437a4aec659032618e40558e0c92a303140bd81ce925b21440ab83d28deb1bd419890908deb1984849865a8c6f18dc00b93a1022601c486f802709ae198432c80a70922021c6484637802e139c26b83e30c6e160c33090a3014e08045e142e3a27e2b9457582e315c50ace34682b28c6f18dc00b80710dea437a3b9c6e70542224237ac40d11bd069e3738891240e1dca0d1cd3508ce40fa00bc9510dea069c7c780171182113449680270346141c2cc85bb0166137489c90ba925b069c7c7801711821bd422686a11259254637a81a71f1e005c4608027090e068a496cf3b236a030a448c891262624b2448c95120ad1bd600b81a7089a3e3c4608365151e43fc448895d082e1fc405e86a108b602cc05486f52175257627084411a3205e4270895d09c2415c496c92d205d257698989519a7a40aa496c45f207922461b18a8f1f1e2304150892d017a1a84355845b01522242496c4e121fe110435686e691bf1a8449647f581ae0d2a0d3c44d034d1dce1518c1489e73c041fc8fc486ab1a3439c8af7218a1ed42158bcc863f0f541ec8b76834f254454781a709e62dfc00b83550fea196418f83e306c608c488487730566309c358875921f615cc80b90f10b52094a279c01712a20d54547831f0d1a1f7c83b87390f6a1fd41b182210462475c3b98b8113be13cc21586a1147e43123fac951151e069c3fa8b7f002e0d5432c857f0aca0c7c1f18363046244243b98c27107e0ace3478c570566300241fd11f21e11fd600b83550afe2a3c1b1822104621dcc279c31f0d1a1ce43da91d7170213ca1aaca8f034e254418f83e308820d8c1109109107e138432c8a050fea31a461386b10eb243ec58383548feb1a3439c87b515a2475c2e78a4b18522f343fa8be4907f005c2bf8565034e0d8c8848221151e254418f83e309c2237c32c883f184e31a43ef9077242a479a41fc31f107d237e5bf883f95a2173c30e90c523fa45c2407cb7f17021a344f74677855a462c15441a7802e069c4d98362834f005c46f8017034e20fc5778a8f12a2110401485db0c8e0d8c4078221002e1384547895108820f8c2db86770dce0a84805931306ca40647f881750b7e3c8a41fc6a1107e237e1b182311bce01bc00f80ab1c1a4e9a41fc029004e176c28182d112ba351c059841322e5069e5778a8f12a2110400b857f107e0d8c118808b1bce007c056845d274a069a41fc0170afe2bbc5478951088200a401385db01160d8c32381a7101f1244283841c834f088427083e3034e19dc64b817902f605cc150800f1a36203c5218a248cef0c7c279c83f0cee237a102c4f30d1a1f7c83b87390f6a179490a89df040a2cca577c951151e0c7c502cb7f0d1a496c5c089efa186059a3b9cf7f0ee6007c6f349b3846238d44c485db1b8a379a4c4c645246a18fa4aed39d00e212444604951a1fe005a46fc8dd0d1a460c41f85cd03cd053e577897f1e42053c73c44f38d1a19f42e687ad09e6200c4ef48dda65a281241fc68d24861eb44bf88032306443c34b86951735208e34493a71ac5207679383f91fc9206e0fe917513123642407cdf3080b11847f543d3935e)) (q (ReplayFast.packedGroup 6 0x206c5748c489037206c27087ad100648545688be0903723744dd41d7963a0d9400b86a303ae0d8c118844d05c23e3c4608b7309c202f411f91610ee613840bc816d07120a5459b41d7963a0d8c1b28231089a0b845b980170b6e1a8c079808b047e08848568b6103fa0e1c0078291052a0f4440e897f03ae261440d89d7130d2dce7c781111ac6064c980801696df1a5c34a8c12963b0a8400b8a25163a005c5478aef1f020a825b0c017215a0e2258ecaef002e0a843598363140a42b457fc25f07ca1bc2577c2a1002e2a3c76d935f17b10a865778017151e1a8c1b2844115d60424270836304622bfc35782a1056a1b9a57fc3630462005c1b28aef15d613840848a8f08821a8c0bc816d07120a5415a8b3695d72bac1b14aef802e1a8c1b28111022e422c12e8363001e0a5415a84e11a292bae35190ad07120a542c18dea8ffb0aac8e087fc85a3097412f82d095d31a3434792c714592b966b89369000d2b4e32086430bb6124a525d1b520cd2926762838494873d147774a3f852a0d8a512c35104be267a502c2310d4a3b8c1c483850bb604e464e8da6903b20740d989d48d671acc5028c9d004e23024f7c19313de00aa502c6b306a2327412e81931371280669c806f03263a3c01549e5993a4e9c09e928693af4cb499d8800936702f408149a3801e06024c4c79f0fbd25762e6860e927711fc4ef84d1140124de26e847e925b1a349c545538fe2111c6788553126d0b861709316815f33240578f0691c70404245847e91bf029c4ef8e4a901f168c3248d528f0f43e496f4761878e24ea173c2e725dd1bd637a816302a2329a37accc102aa38c22a3c5230a8d1b3e059826a8d3f035c01b933d0695179e2f3916e8c6f4c3c33b415982b2326c0b08dfa82b3056c0ac8cc08bcf179c68184691fcd179e23784611a0908ae11586ce8a8f47fc21e44f38bba0ae2240cf3b0055114e240845321a112067f38d0308ce3fb2229c46d08be341220ecef507f23eea20ac8230a51104e7ce926a87a74ae425c42cd87c642020ecc90b16f207645c042b9832625740378d38856b02f48638b9282cf38c41ba8ed8829f0fe477f413f87de0fc465f8ee908c63b9a098cb7316dd02ee02c8f2b22a1005e00b80bb1f1e437c226801b027e0d8c11f8231221a0d942738167056a0b3407682b907a616dc89c838f076e04c40df8477029d0f4e0ce85070922167a166c2b5002e44342738582826316dc4ea8e19134e26944d789a3135a04c44d542b9947200dc95042b58176005c7c790df0567113400d85db0409059e05d8017089a006c7c790df027e44e42ed8365221a0d8c11f84e7053e0a8422084e1040a160c23b81670476094e22d86e6847702cc1f342058a061d820b3c3b7037e305209fc017089a443409f89df22a21bd209fc0170176113400d83651f1e277c8ac83b7059a04fc0e184d11cc504fe00b80bb09ce0d8c11f844113be0a7c7c790df089a006c2ed8365221a0edc1da82cd037e463c26d88df24222f0a05dc01701762622096c0c5255902ee014863707c6005c05d913902ce0ad409f917b040a107c273840b081e04b4159823b13661eb440182b90c3a107211dc3e304a64072096cb8116fe185c09642058c6e02ec00b813f040a0f8c8bd80292272059c27382b505660f4c5738c2704761eb42b987d3100629c415c83f90cd50f4e273913907c60f4c0d3842b0c3a3fc21e9c3e30c3a4072102c01709ce18dc05d91390052059c09f917b16fe1a3418f8b810856496c81b8d731366430a09fc0bb002e00a431b913902ce0ad41f18613040a04fc273843305660f4c31b80bb2272005c0148167027e103c20584e7083e081430983e3083a104c22984151859114e2c18477202d10764d981a7218a47f411085651485104e20f861308261056110869f0bd5104e350840b004600a435690d6827f005c27382050c2602ec01486372272059c15a83e3151e0acc09f83d395ce1d8c3d686cb1006199c15cc64d20122eba11dcbb71802238c57f413f827e005c2098637017644e4014816709ce081430982b507c608ec7f98f931fd226cc0d3862d0572222c8fe42b98d4202f211dc13f082a005c2098637017644e454784e7040a00a40b382b5047624dc2cc842b07c60acc0d38a248477081409f86370176005c229913909ce0f8c21581a7082a105c808848124d613ca0d3c64d24a904fe1f1801709ce00a405d86372272059c10282b5151e184c01381a706c64434110829f05420a5409f82b90476325c8c3813b19de0f4c16fd24d13c90ae67f98fe71f263fa47dc8f630c5a182c8bf413f827e160c23b892c847748442e585e70f661f4c3d8874f08562ff46aa841c834f005c05d84e7040a0f8c20c8487247a069c350823b192d069e1f1801709ce325c1508c2d0b0611dc0d3423b804e008c0148017054228fc86b4205802e18dc05d9139151e2dfc309802902ce139c18f842b0259059e11d9166825b2dfc5c08ad31ae61edc346876305be2baa05dc2b9082e102c05d8a49002e139c20980290c6e04b40b38a4b07c60b5c10282538c3a186458e8c2a840b3fc480e8d3f1c3a10ac92a4167a4b6203c5b093a101e6059a096c2b9082e005c20986370c7d02ee00b86370572104c20584e70c260f8c20a802901762a3c5028b61274203cc0b3812d0826) (q (ReplayFast.packedGroup 6 0x39425f2c4fb0b624d7c9804be38b02178472c91d496431eec862938b09aa08a45904b1b89f6306207ec0fd0bc22c6c561c1150b0247747968c8d045e0b1456140fd81fa26ee3098e7081fb2c6c00b85e101fa26ec1108017158217a420f90c49377006c2f481150c6229045b083df090a12bc4dd4be184ba3dc4227936c81fb16048ee8f2d0d1209747b8936d089e03f400d4bcd831a2b3a5e1c5810e392c6e2f085e923ba48c46b14aff8452386a278c22924f613c457f4b0d96422c6c6ec8b0c95ff1a3457f43f3802e0fca5ddc64919d52ee636d801a976b193426a4bb385520ab412f834b214a4e22492c50512492ebe8f9805d01a212ea457c8af07c92e4e12f916297074b740154b77803e32747054b358d4a0d8c11a836523fe42b40f888b1a24e0e22456c021048d22a62f28d730cfa14545e5489d822a474241cc3c5166910c642188a9107222c444e8e61115909f62189139091209f25bac02504ba422a5b9c081245e22da5b1c2c719492d86124821518a924de49b863e85df02043c58ca50fee22dc0e582c3058e1024073834d05de12da49ac33f22b51b6e36d868912692c7658a88d29623218466b4aff8e724c8c9214aef8166121472584b3890a13442594aeba54e4482574c4cb24d5002e005926918652b8e068911895a344e432082cf005524d62458c95238e067449a4a419482378a501ca031c45200613a8800951f3ff43058f6c9493193c50c480fa512203c3bc4a4385924bba520c2cf0769038627d80e121d928fe9d2837b8916049c1bb868906f50b861b282e1237d285e1e483c5142d2896324915c943709741a84a0587ee1722501c3592485279615292d307090abe1578c068f6b17343da87bf24f220ba263caa1098e29421e6ca41079a2daa2b8c5270ae2149210fc5dd043d275e00b805e93a7009c83949cb802e37a2430c4fd10c119ee1de867a937734ac84649b38776487a052c61d0149234e70f88d284c7008413146558d2e19524c3ce810e392616164804092b7193c33349518d0a4b74225426184c2407a49dc6670942192481148dd8d162d8c29348c1833e3d5207ec25d043d03e628e90db01fa03e44ad48b59436282c9428a1884371a141c28093026a086a049c689012522560908184904717ec80f809c903b13e421a8fd323f1137e4ed906909bd1ff627d87fc8afb043c8fc42d389f215f4352813705a51b7e27c86df03da3f4c08d481b82f225423fece1118311ace5a68dd916a1148e66b8d630056148c7ad400589163254093847f09ba0012338cb7908922e02323c1430301179e245893b1929177e32791e518b115263458f6b104637fc16780b30081151e23a854684c3341c1308e488a8f192430244819a0e0102186c97912c625dc186896888f301ec93e444d80d6028c58842e38baa0b8a1fec01707f910fe1c4816d06c9086e10d844b015609921e1c06b01463612180c06f00d6028c05583008777005c91442e5a2120da2170c017270d0ace084802a854315cc8fe429193f20f0c5434273802e466c1b1423186c608d485b41d784de09ca09fc3911351045e8909328811718748fe4017822e075c45c90df0566075c04581171172437c014910b0d422a3c00b8363027e37ac14a8a43137202f41c292711d8a42aa09fc1170d42075c0458017151e0d8c45c90df221a009c88582e1031e08c43fe825f0522290c05e918707ca04fc2f34231951e045c35081d72216005c1b1818f221a0b8414a829f07120e142a58ec507ca080405984e9015d075e08b86a105423e3c1b1836504620b9400b81d7118215fc4d941d78542045c3508f8f06c608c41b282e50d16075c2268a8f01162d845018147052a0eec357863d0a8e030a150c117002e289400b836503ae045c3508b6104be10fa0ebc117011615ec27c811110c2371445a40af9f5a0fe40574117822e005c27386a3221a0d941b1810d03ad045e547808b002e11343518365022e11e408484810d5e05e40c78ec30541120651f86a3089a2a3c0458363070a08c464e8de7031e3cec0614479802e0d9457581178d4611340458111022e422c12e8363052a1abc29182a0887f1a9408e80e507ca0e1a171ca4b0bf50a860618fa1090108fe4e58738820715e4912408b8116040c7c7836306ca139c86f844d221a08c408680171efa08fa081c08b002e2a3c886836509ce0d8c0868231047e040c92092d509c226e486f84170ee5040e0458017221a0d942738363021a08c411f81030d460b841508d8f0a023d142cc86ad0a922bfc3fe42a1802e022c886836306ca1a8c2268a8f09ce0434118823f05c213842208103044203cc2b282e305424b544dc90df082e2cda170c00f14924542150c2210c260a541aa838507a20a843e2868f0ce2069c23c42a195c6307a11fc6a303af274c84541038116040c00b86b306ca0d8c08682311dc64b540c941038116040c00b844d151e44341b28363021a08c44f28193088213842c186470ee5040e273808b963a3e3c1b18365089a08c411f808b1842005c15086a51372075c87085df017a2bbc0a3857f0205075e58e801706c63e3c11882a113721a940458895033e0eec31e922681172c741b2844d06c6022c11f823104423e3c8df82e103ae005c50286b31dc6003c2e585db0c7a064c85b843f02721bc41e881fd09c2) (ReplayFast.packedGroup 6 0x1ecc5ad44e587321d4c9b744a993aa4dba250c36103ce12842bc81f32639128634689d10ada43c2062c037002e1224062839916a21e845a64489938e0e645aa40c5938603144df4429806e1a8c00b85e101c210a42aa868d09520e645a38b43072a47da214c68d06c212243b187ad0ef61e9421484a108ea111c2d185c10ada15e44e844a98c2e1ecc4db40e189f6178c36c8bd726a642ac1c380e122290d861b08b6c89132d2c1cc89bc852b262427241dd89124c8201bc1dd002e00dc7c783bf1416491c41c842b0951077601b80ad0156028c0ee857f193231720eec0371f1e00dc05180ad09d201c40358023002e178414a843d096a077428c88fd014a243a28cc5190a5f10ac39345198b9a23bc45288f90d3614ba0eec905127207743934295802e00dc47780ad015601c4037868d0bc2210c2c08e710cc20f946e292470c864d9447987df0a4a17343c884ed26da490c21885db052a0a64114869b110d127628c923285ff19545f640fd8b822a5c333403781fa0bfc35f8037002e1ef4215849c8f7b10ac8aa403781fa0bfc35f841f006e10ac00b9155141e20e49908c9309960af49b785bb10e22f9a35fc2ff01fa1ef4215857f05d61afc0d3868d1bc91ef617f80fd08561c5a355c7630fbe185435547178c3a1c5c5fd8be90f6743d43de87bf100e1f542ef47178d1a187428a87168f63159c8fb47a18d1a21ca0f1c1e31aa9176e2e68a0286b713bc1ad80b086a300a412442ff81fa005c2ed82ff179a127435f83511a961ec483b87a104a222d217fc5db01fa0bfa2edc5db0f6615fc17586bf0f7635241508c288f67176c393861d1a92303c2b491fc8ee716ac87b47718b564bdc8d047278c3a1a3439c87850ec61edc2f2867d25f51bfe22a86ff0971176e01b80fd0c3a176c23e8bfa8bb718743dd868d0e4e04dc2bf818d1806176c3f3874d11c61eac1fc90b517e91c9e346818d0e2f43545f646eb9bb246046a546bf826e286c2bf89b90bb7176c48a45e7a5f230ca2e2c48b1a8d14be34687e724861d343d5835907f21714843852f14e100de07e8017006e179c2158429078a2d02355c6cb20ee177a2f3c1dd0a37185434685158c9e37920f1d07f09c900de07e803703c612a617f849d031a0d4224ec01704a2283a17fc61d002e0bfc1a8847d9a960e863d983558fa6256a1a8c017063a0f145b6431d9d3615cc3d28a0485ff0af46a587b120ee0f1435942bd878a2d52128c57f06a237ac14c829b052a0c249b981c5268d078e07e80170d1a0af42bf82eb0f7643143b187391a921edc3bd86cb0f0a17940f185cb0cfa094428d835f0ae62db2128c25118050af695180170c3a1a3439c87850ec61b2c3bd87b71a921eec2f285cb0cfa078c44582510a360d7c15e425192762f2a0f1c5e50cfa172c28a88a91276300a044c7170fa60fd4337403781fa00dc00b82ff049a078c175801701122f3412842eb8c2637aa128c9d309c2178422080171bd60a6414d82950eda33e49a38c8f04a21a343b1938b218a1edc3bd8f4d1f620bac2548b4a85ff0d44044c08903ba10ac2148bc9178a03162d5936e8113005c5e68deb09c2178422080170c2602243b986e7018a0a8c12886130d1a1d8c9c587b71e9a3ec415ecce516d90946346892323fa4e2c580408988aa1b84621863f04a100de07e8037049a005c0f1861d0aca02220f1c1dd15da10ac21481e3168102265e6868d27161d8c8fe87b716aa3ec458040378bc203f42bf80890d460bfc02b817307061bac01b82bc85ff1a8c27085e108820b7459b42bd93660a9a044c6ab011205cc1c4408981fa184c17f8017252602241528221218a46440ee408981fa1aac96e8613002e0bfc9498089053e0af41c283891ea20f440b6831d03ba1a343e2431d8bc2110434690c504a24e2c10f819311a245dc61a86e315c90af6044833525ba005c8e081a1070605b40b8831d03ba0af43658c10863b005c94985e108821a3457290c5271645da17fc81b0d5a0aac15482ff0d460e247a8816d039d0af63468ac10ec509f64ef8e3684a31a341aa87bb0bcd07762f08429166503f60ee87ff17fa09f4691849d021603f4136836b0b021a8c73888611e5a184c22c8903040609741c4838502d60f441528e6f238212f48e282c50b0a16c47b58483060e107c2e584470e52168c2f287b120ee0e8490b82510d7e2784911831d1e261c9c8be8771057a11f47d449e19f060c74789872722fa1dc415e847d1f5509f66918ab913c213f413e49e1821638a448189e08fff07745f185810a4e3cb43fec22f04ba46245f0462f845e27822a9c385094644548b441dd97fa03f42f085530c5e160435188611e5a09741c2838924de05ac3fe89b321c6085c10a852107ca0f5c0ee80c28ffb0a9498f91c11972087c52d462f81fa2ff4691801725261604738852b0a4e3cb4309841f0f76431412e80170d1a08845f0821f0bcf1ffc58645539a46005c2f0836b09f62f0c2a985e70b021a8c7388f2d0a4a3b847b58cc70c26080c12e841f0b9621ac2f2816b0f621ff415290770f420e8498f869f096e11d400b826d180218bc128c6591e9e488c0d1831d04a21c9c8be82bd1e653006586862f8c9a18ba586c4d504522c322f3cab90bcd2ff62c086a309c2348c5f18bfd0a4a358c16e825d0dd605ac3734bfd8bc2)))) (q (q (ReplayFast.packedGroup 6 0x12d438b432986522a7455a80a515490ca61948a6315420f1428d43298d560ca429744b5896a01c2118c5810d461ea2038c231006e19f4038836506c608d435185110bc200dc03889d70d462cd43138af5031e02f479d932109c22cda3d8c61f0d2a193c3da87d50cd20a04400476f878a14523b4c39912d919f611880370f4219f43108769072e16323b4c39708e61d261ce89928cfb1e8440d867d14c60c76215831d0c3a164a33ec3c50732022c4b645938e6219f46e9447388563a6c3b78e3308e508c607e807104620d9401480370bc21a8c31385930a211c8e1ce899c893f127c5324329878a299453683f507d616ac19445198a321eea2dec0931ed5127e1cc896e887f0e5c1ca43e1873a26521aec3bd078a297a0a4c14914ca297c1de91f682930f141cc87ba81fb1a8c01b85e10c4e1abc2b2857b0f421aac07e839d072e0cfc9ab8aa281fb1aac3d0822301fa0522111c977073229b207ec68d06aa193c3d6835d07d603f20bdcab515521ec4550407180e205ec2f08223049700dc31342238d461abc1f9843e82f701c41118723008700dc2f086a306d6010c094c57f0f51010e02186af0c2604a4112817b072e3392094c6130d1a456c112930515ee04a43e9888b0ec60f845dd9232844b0894310839716b6228c5a84225953a2a9430e88a282f71a341cb817b078e4c143d288030e72490c3b887850cfa4bec5a6417b958e228c5624129a2b616f409440438aca0d1c2f0824b008608920a4c3a1105d010e2f086270516341c3108f43051233748f9817302f205ec6cc80431c8638240a48ed4844b17848ad8287093d088e03886a3006e1a342f082230e461da43578613044a1d241f042258d460d1c35786130bc2089449a87bd031e3f2a3b4c0370aca15fc30e85e1044608941e2915507ee0fac3fd8a268e4701c425ac6a3006e17842c087a884df12d418b836704de1c2684591271c1512d61b18365021a482484541298d1a12d4528407180e21c8c384839d0c3e0cfc680866f08561f4c09489808e131c8c3db80370e122a744b98a570c3a15dc3b44709903e15e40f9861d107241c43e987dd15261cf43af870915064bf241cd09714a1207e4b689630ae618743b4c3c723f91c8e03887b7006e1c8c273839d0d1a18848d9833f0e991c8e27389e90d1a1c8c3b48a568e47139c4f4881f194207f435185e10af21c8c2bd84f913663b4a391c9e9103e15e4391481f8d1a1da44b147c5873a0e5c4bd47b7806e01c43db87c5073a0e5c8dc89930b1a022a3e2c7a122b61f1440dc58d073215cc4b647c58d1a1f141cc84b514c51f1634684b512d91ede01b85e100e21a8c3db8037068e178412587c5067e0e741cb93571e822f5c8558f3c8f8b00dc3d0915b0f8a1ffe1ca83990ada25ba3e2c0370f421a3498287a50f7607cc2e447bba3ee25ba3dbc57b0f53189c35747a18f420e741cb89988f4325cc1cc8a688e4f0e741cb89528e474c143d285c9269a1702355c5e123f501c61108363006e1a342f0807104460e748ad92ae862f0c5c288c5111f9e48fc845451198120e1a1e9c3d309c1131e34a869717d912d62158510893f1a343b191fd0f6e131c5314225893e089411391fd1589127e24f91fd04522942250c5e1044608941408285044e2b242d48cfc893f47f453144299e820a2466d42719e720a2466a40c5818a34746698cd0818b0a04138828519bd01c657f8963044e25ea01bc0c500e2005c7c7803725aa282a038c037018a007c00b80a3040222f408d85e111de02b4038806b004600847b384e9094210f441084b5093e10a440f44a1818a02b442184a10b724a62318c3770ca20f7c3d08984818b031435587270e4600dc00b8bb50c620d841f583f50f5118c600b8037176a13541fb83eb07ea1ea4318899c8f5318548928c5881fb0e5435f8b5f0c3a16ac07e47278d56031400b872706ee194416483d107be01043d08a1914921ea430a92150442201c466912e8f530b2400b80410f424cb450c47a18332064a393c0c5167e031430e83eb0cc51c8e1e280c48d57031401b80170d560f4456786bf8c2a198a355c0171582301435183b7070e4d4c5e685550f7918c630e8579190a1ea42e4460d8c1a43cc09e41ed83da18c2321cf3b09310b460e0830485431a2416884e4818b00dc00b82a1018a1874214c68d0d7e145424440c5802e10a415080c50af613e41758525083e1eec46242a1818a10a401b80170d1a190c35582a08c871a342bd82eb17b2107c3dd851513cd176e4308b111c5609746638385194a006c76291c118390a561cc84d5052a2d6a062c0c50941139635186891d8d031601b80c5002e13942ed83990729176e346861d0a331eb440187d30bbe176a272c51906c112a69a98b1a818b00dc00b84e50b060bac25480c489cb10a401b80170d1a187432183a11a96107c2d8856519da1392333c3f914e1190e4f3836113a216ac34b8af2885310a400b86430aaa199c35fc5770115199e3468399255e2d42321c429006e005c2aa851b0541178e215818c85430d8430e82a1138d15562bd84f913a614944e081930e46102c49b8e668853155421445db873247dc5af45558a1a00dc00b858305d612a6254842b08f912a629783608853031421484a1802e00dc25484a089cb1ecc4e644a989ca12a228cc6170732) (q (ReplayFast.packedGroup 6 0x184c2c080370b221a8c09684fb1dc216c438e91dd13b62f94796825d0aa60e240b582a5066a1a7c3a68c3118e2119c636412d806e04b42b68b5d18262c24348804a825b036c2c0803701ca164441f40e58b6e1a443a98c7881c316445668b090d2247da06dc03701c21f6407280db022e1e842b885bd0a3204b460281490c461864111412d8ae2146401b87d90d461754768812d097e1abc2d48613154643c419c915a82934a0c28a8222825b1a8c1df854d07120cbc24041178afa24a206dc0e10a3200dc3ec87a101ca1a8c08b85830ae21abc30980db180a006c21f92830291036e2ea812d0d46422c3848d071fc20b8c04d80db2631045e07280e1006e1f6408b84890d46038401b87d908960c043d0843f006e1f643848f6b13b212fc2db84e10b524152180c6a306021c242fd44c78bda4012244cc050f4210fc872810f206613843b384bf0b6e16a463990f0822f1a8c2ea812d091210dc2a48f6b22be045a244c5d5025a1a8c04d912309121394715448984263f82096c6a3004a3f8478540e181ca0384312930f025a16d400d82d3089626e2169c139115e1bc2096c0e501c204b43518625131504b635186250d5e0b4c802875b086e0ffc0968bb281c300dc150859101c21224263458d8c321452263c2710fce1eac15084c70b1a1722263c2710206097e2bc8a7081c3038401b80e50aaa006c26383990205038601b859101c2097a254cb5d0732273a12fc2710542122412f40e18d462dd401b82a101c2122624481f3133512260f981038d22278c900876e81c3039401b82a10b22038400d84c70d2229c488285650b46447c5888e4c81c300dc2c880e50d460b7401b82a1020613ec070907d098e1a4453891050aca3eca081c5b7223e4414348810318dd039607284890f420d843128deb0c9e12a42bd81230c3216d432c8c7f1c4e1d844fe44a989121e8407286251bd6160c1b0864f0f4218940fe82d30baa1b8432c86191e52412c22489cd03d228ca244c489014a12a427885f98ae232242dec58d0ae60e5c3b445718d1e1d243f945198f8a19f2254c489014a07bc24484a9068e1a8c091929303fa11dc2c186af1c06312c776861313fa0ce428c44a9895210fc052929303fa07bc2b844a98d4612a42de4571897e16dc2d48c4d1c2910fe21f87fe89130394312930f091226e42ea8deb0af6159494981fd0c1a15c42fc460d8c1a29c2244c0e50c4a37ac2c1848901ca18946f5856525261a8c16986890baa3f7428f819f08951226072848925261b7c2b885b50bf317e43d6880312be1a5432983f10d751836627906b0c191b7e07286251bd612242bd8565252607f42da8a710c1b196434781a718a116d6312930f0d46344c70b88348913039494986251bd612242c145718d222852244c6251bd6159416985d50912147e2db86590a3e4d342b88691176a31f22b8d1f712b1147e2db81fd14e21a443a98c4c891312a494392db10d50b4e3128deb060217d2072c0370fb20394150cb6b07322772072c03722ea4a4c07282a109e209c453885650b1a15cc175876f09110a8601b9175054200dc8ba81fd0d460b7428f86a3006e29c43d6856510062dbc2ce83d105a61af42d189868a3f1a44622810396e211245ae40e5806e45d494980e509e209c45388573145a2edc08189c489e315ec36f40e5806e45d494980e5054300dc138825f88ee29c2072c03722ea4a4c263869114e2159407283d1222a261c16940e5806e4a4c8ba84c70d2229c42b28deb04be039414c92ea84bf0a6c1c1936d0eca149a072c6a316ea039412482a481cb00dc9499175098e1a44538856501ca1a8c306838681cb1ba412f86a316ea010415092870ae2149c07289ee898f2dc459e83d509431864331444d8d2229aa218d215184910a63478691169a13540f18b5487e71cc426381a71b9d0efe351854d070d0c06351851f0d150b4e5b78f7a84e31a3c3488b5281fb302c1c14071a23648b2021c491126e2c7201bc04300e200dc2f080ab00de1a8c64e83c307e60e12021c04300e203f41a282d30bc200dc4568301274a09c21a2c0ab1f1e267a021c2d30bc200dc03888ad01fa02ac051834d0602216c6be804284e302b42da85e1004610f4051805d115a0d1425082710852247421588f885a7178401b8071115a03f405580a30d1a210c2c08e4105a63e3c923834d077e11343f38799072e10c2226c5e1115a23bc42f84f110b503f60388021006e178407e8363139609120d6c843015a06b42dc9299213e2f620d6c6a316ed03f638b85e1006e01c445680a3229a01ac00f806d01fa047c100844d0e4e06b41428c828e2f01c401b885f0732204a33ec96307322932137c26f06ca144411a8362897f1c5c33e4133897e04cc9304717872e1c5a355c6ab072e1ea2125c24b0e930e5c3a447a9873a264238bc39d132d1aae4b5839914c119f64b8839914cd092e3b48a62814b1c9c4a7839913d501c603886a30d5e17841254071814a01c41b183650d4600dc0b683288c430ca40b687a8896b1a0c1f88852865322c41c342bd8c422a72052c0710d4600dc2f081290149089e1cb8b4c844b16ac32a83eb21e1029625a803706520af43108225044e2d6c0528b6c8c430e5c5a842bd8bc200dc31384b50652188435186af0aca11cc01b84b5065219f43d882bc8cfb) (ReplayFast.packedGroup 6 0x1fc352862524c604949bf86af0a62107c02c85cb0aca04e416986f122a2093479783d1040204045b98123124a37840d280f906c2186409640f9a3621d0439c86b10f0a03e4116895681ef065401a808501ee0944691857f13a604dc0ff805702421db207bc08509c200dc15081e701ee09c447885731b36193c34a812b0b4616a43808c2f1f2229c41f88dce81ef00dc27c857b17b210ec20582eb1b3603dc73341e7806e0a840fe9175142e3124538857309e223c20cac035010a04940f3857f04a2274c50d81371cd63e749358195096e36dc25d4137826e04840bf41e7806e079c0408b73178e49ac2f384ba83cf0a84478857304e245d450b8a70838f441c42641258d4a13e42bd892913a6348c2aa85db023503fe35292e0810b00d407f823d010a1a8c31292630fde4dfc73886af253e172c20f921d0a6204d4943856507a24b741268125038e079c3478619182e2d7c1e2864d07e619e46e741e78c322fb20e3c429025a303c5af83c519d904b634a8400824b0f4496e824d026a04b440187831a42049430c82ff17f504962148124825b1a5c8d0921505e230a2092c6970cb2069c35d904b1ea639fc40188050a721f843df83590c1e2d5207fc03701fe0494138812d181a2fac5e991450ae620fc38590f1120e11d42d18d3a825b00dc07f812504e204b48a08bdb07c22fe2096c1e7024b03fc0428e710b02184c01b8be5025a138409240e18ada0382092c125038e447c75741c78ada3092092c5b7223e415207fc125006a021401b8ac304e2071c5ae80ff1825071e01a8125010a2b0c04086ff028a09b401b836b06862dac5fc8c250ad213bc30c864f0892071c5df86310cb24114356904a838f112432786190d2e2ef41ea8803100a1d443c687bf06a641b429f86fb038d0d0e01a8125010a2b0c0f3c03704e205241124125824a00dc0f381a3025b2d740968c1283cf0f340f38c24834716ac0a4812b17fe291c9108b70824b1a8c01a80850b023cb4430825d0ffa18bc11784590a4e0e141c48525198e19643b28303060e470425784b1238a111c2d186a3070a0f4401b8b6f0d7a202c3af8343024a15b4612864f03450d0e01b8c0d146a45141a141258d460e141e8803716de1af4402878d071204942a083ff089230921ffc6a3070a0f4432a434383de2792042c035068608f404286a30c4a498c2168b7526fe1abc5c985d707fe160c71692870a460f921a1c037054212a42b680371b3600dc2548301054102162408421006a138411e86a30c4a498c3f78b7526fe1abc32c916d0bae160c1a18085005645942ce88c11e5e16dc26f4481806a1084216c6a30c4a498c35784370b05108601b82a1095245d42b6803709520a842d585c30f4641dc6ec8d9a87c31f9c3c493348673127c1cb83e08447088c1cb8722863347c496642278a02089a17bc5d500810af68ab87e4844f17542e241e38d2a1f3a070c53d0f1e03820bdcc630e9904b634880ff8c321dba072c61903c5036e63a8de4811f15cc9794035806a023c06d82bd0d1e1c643d680e50c460e5c1aa8b6c81cb079c55a40db806e00d40288719068e036c35185810d5e184c17b8d230b6e2b2c19e80e5072e2d6c5b687530d36193c630915c81cb29a40968ab480a301445b5408f81fe00d406d86a3011e03942bf813723b21abc7cf86130bf6107c7d280f31da205ec2b98a4522aa0cf4337874d0fa21a4483b8b55265e2d3a0bdc613068e05ec19e83c718be1d320bdc17b072e0cfc56485a9154505ee8ad831914a10396047803501ca15cc2b682271531039607283c70672188c30c87f302f50ce61e390710fa21f6c83b87ab0b920fc4676868f0d221acc17f40e581ca0ce4311835b867e16ac551408f81fe00d406d86a30b021abc3098d2305ee023a19cca59060316ac095408f8b6e0d1c047856d01ca41c419e83c70d961d8c348875318c10396563839714a5023e072808e85ef13ec2d8843511b908469018b5281ff00d406d86a3025200dc01a8591009615b407f827123ed03fe01a823101b5012e5ae8397154d00d606d814506d6012c6a086251ce203fc38c821103722fec607893316da2c64347803484231c640f3c61903ce1a3c28a41e796a204b6348876e825717043e3925c81ff1a8c02586250d5e159406d8e711a8203fc3478691169a2b145aa85ab067a186455140ff81b6012c6a086251ce21a8c357856501fe04ac6768619261e43c42d185ab1616322452a8a370c92193458a8a01182d04ae5609293180a41f436d86e481ff16dc047868f0d221d4c5aa861918f5023e07f8619159e023a07fc0ff159e1cdc75740ff8a2a023e0f390f08097036c01b804b0afe0bac6918271011e2dac3b78c2481ef168c757408f806e036c025857f1bd6348c13885911a460bac3a6866700f315cc19e8a44809700dc2c880db028a0dac096827100962dac495892f162e30345fc80358ad213bc07f8697067a241c39887e70ec61ac41ad80b1085a10843c787330ebe03dc1af87c905ee084436186c10df21b5c03c8035011e0fec52a874d02561adc230854085c7193c90240e190121e343d38770809700dc0a4859101c2052413890f10b56012c60941498ae647d2096c0db0d4600dc7388613025a309458b8c0d16de0cf43278669093a1f541e887bf2672071a096c0db1ce2))) (q (ReplayFast.packedGroup 6 0x124a01bc0d3069900d6012824880131a345904007801202b40038c9d002e02ac0518eeb25d5001e0038035068a002201ac0091f1e002401b8007006a01ac76080a30156017403783c300a101ae459839710dd00d601a8009015a008c22e80a5001202b405580a300d6008c03686251bd613a46e28f8f176210e494f83e50622498c2fa894d013a003c05740a5801200d447780371166244c49888ff04e20f142b38cec806b00d43128e70806b00244218037122624c449080e11289001e0038009003e06b496a8da2800f002401a8ec1015a02ac05180370cba001c111834d040213a4050864b106213541cd887681433f7c1fc8f1e800f002401a8ec1015602b432e80a3003e189496a8deb04024e946e28f8f0236282c0038565114223cc494851f0d220a544144051814602b427480ab0cba3bac0378021048601441a4887710ea21a43298fb680a30d2412180c4800f23bc051806b00da07ec4108e05000e389c42b8df4806b002401b882b07320e74459801710dd00260048051006a005c1b18239024a2bc2049c44f00b347041824051806a00241fe80350d4a002400b803706ca0d8c07980590d5e017c2bd8bcf031e024c07f8389070a04742a6854b00a2085c15c8b37259e4c8427040938d4a005c357857b031e0d8c893909d04260efc05380b303e2105c2748b3680b3002400b862680a31a9400b916b048a0eec10b84ed00a2419400d405187a21a3c57380510f12145c3ef9077086215d490a89e280a32b9c3f340358012005c01a910d06c60d9408686a30e1100d600480350cae00d40048051002e1a8c02c831702120d8c1948d7502da302c35785f305ba3cec37380a109c10166351801721fe0d94288823906c501461b28008809707bc2e44035801200d4351801706ca18841b14035802e1a8c137836502221c241b1400980b2014400486a50d5e15fc3d080930096045c01a805f0aca48e411180a50c3204ac32784e10dca168c2d4905f1a6612fc06d8dc3051e161c1ae40518012012c01a805900a2037c80140518096024c004811700b201443d0824b014a1aac27086ad160d029602c87a10126002402581170b7a04e2028c04b0126002408b803500b217b42f987a104960144355907b1da212fa028c78b16e5002602880350096016407b8009247202942fa8fcf0435002607b80510d461abc2c0804b006a016491c824d0dca00244a89300801300d402c804b01ee48e4028824d0d461abc2c090e70012098207bc0fd00a200d4025809300b21a8c35680f7025a0c941a684091faa02a4129412d80a21a8c02c80fd006a012c04986ad01ee04b48f98fcd00ba0c149d581ca81ef17b42f9826125ba03dc192834d07ca22745eb8871149503de3fb830306560f9416280f7010503f601a804b0126016409a819503461ab409691f3001e03f40e741b187f233e2096c04b006a024c35180f900b2014409681b1034b3cec99041a38d463f34356838501f20994059845b24d61b9a09ac04b0d4600d402c85f304c20e12094c5691549014602c87a10d460ce411180510d5e1594180405180b2088c35180350096024c0e384c700a217cc1308ec680a303e43568e008097012c02c80370fb21a94094404b8126016401a803700a21f6402582310422068c09a842721d1068e27780510ada1f6404085ab21d2170420f87a519261e0c1e9851703ee03cc71d4135952a0e5c5a440f7886a04b206fc6a5046e037a049c093006a03dc11b80590d46037e13092ab070a0b1415f83e4814b17d42eb81a28127029402c9003045a1384351803500b203dc05281a50542024c357813525ba037c1c283df05ba0e240f391f32166302c7ea830506122da462d85ef186a0b4c128839705da2844506856905950b4e169825195ca327c22f894883cf08b415086a3012606c616e920c81bf0294351803500b203dc11682a101261abc09a92dd034a04847d2803501ee016405281a5045a1a8c04982a10d5e04d496e812109c2037c0f391f321660bac85390a917ae3b149b68c19036209445fb42eb8136468a0f3c1851f3a094a09acd0704ca437405392d681271a8c02c809303ce04d41c441e79a0e3f3c1da409380b2029435182eb054203dc0d28135012617ec2fa812d12c205f40f390a6826b029409a82a101ee112c99542d393e227cc21382d284a3094451d42eb9cd605c4132838885a727cc4fa90e913f10a8605280f7034a08b487386a31c2d08b602c80f7014a08b4356824c84a309441cb8a110b4a284a128c9f50b4a27da126c6a322f604b2116c6a3045a06940968961175e06140ff80d5018e12ea116c433025906966b181a483cf003c7628382834b16048ea8525086a38a2052c0590f4202940d285f8827300d402c82230d4604ac2d185a9097e140475a859902721fc42438e670d5a04da0e3c7a10b7a0c0419c41a580b2088c3d084f1067210fc18041258d12175c09241a38bea1a145c1419581f2208a09bd239005504b6015813525ba3f3c1c341258d4a3f5c01540f98bb208dc2fd40f780b200dc07b8a1700a21f646918271042215cc01b87d90d4a15fc357861319da014207bc03700b21a8c3ec804b00a2189c3578581034502160e3872080b3021407b8d41006a021407b80590d4a1894931937f0d5e175c2bd843880b300d404280f7047a) (q (ReplayFast.packedGroup 6 0x36f41a384a305b6365401640b9a3564c7c7a382db025e28c205bc0c1061e451c00a8e5b1f863ab2027c113009d021e0098031010e46dc1ce806f002600c405b805302260fc405c80e11cd61022070cf8304f634ba05ccedf04f6332a05bcf6904f6342a037c013076a0d8c03782f9068d01be1b28013006201bc7df8f5d06e20c6c05b8c1507b6454c8a391db19f639540a9914301720fb46da40b7802600c41b2808799d2454c60a406f802600c403780b706ca0fbc60a83f91ed2454c8a380c704ea0c3c68588511cb6055c6de8ef1109207843668a7b229e078c12b406f80260d9460a91db03fd004e0188a3907c6021c1b1801300de0174674406f87c6021c64e836500de042451c836307ce0ccc195801301c206c47f140e181c20f9c199806f010e0d940b4822b010e32741b2806f02120f9c199832b03630ae40c9864081c30f8c04385ff25de01bc8868a3901570174735818280df28e41f1808706c6004c1b2823b00624534070838f02ca33a44b3912b00de193c4bb406f9f0e0dd473e4013802601ba048ca6d071a29fa043c08714720172043c1b101220f9c192832b010e0c0c12380ab00da39aa055c3e7064a021c195809103620c0c1238333114e00c4674823b21920ae482c408787c60f9c1958325006233a404880ab066628e412182071b2e45e404391992272006a0d8c03107ce0c946748bef01220cac51c823b24760bd413483031e2a17cc27481b11e3109a61f38031064a33a45f7832b066644d469c809107c628e4121801b040e45e46cb4091804a09a40a2813b01220594144811a84d3009401883e7064a33a4199832b05020e3487e82851a7209a45404285850a0f9a140c03107ce0c946748333065625941428280851306fc5374285804a0c94199832b07c639ac69c8a6f00362fc41824281804a34e426a82698c9a33fa115c3f91e4900c6134919d05024d548cd822b06ae0ed47a58f471e2e0c0c5278393182a00c4685915306cd08ae8cd919d05024d541158f170606081a115c2811e964d541da4207949a0e34527403180623e6c1038fbf1e2e08ac9e84281a33a0a04144828523363cfa140c28100ba3f3451c8c14850333ec1408cd922520fbc68541fba1fa07ea166c007171a0e341c88b51002e2a72165c5bf20b50afe7c2905f0c1640f215cc64f0c9a2af207bc5f101ed0abe1d99048854318ec84241238b0a126a074c123023603a429241338b9e04ca0fbc6a306c6443446885010e1106960408e91034a32540e986851c2d07760ce8650834b066c28486d8826f10f488c4107871a298a005c107064e002a083c7f70da2393a036c107116e3a2c073806d194a393c11b823d03be465a036c137020e22dc74580e700da07740fc84330349077608388b71d16039c03681dd089617ec2198817005507763fb8321020e3a2c03688b701ce14c409b81f7033a4f5c2cb8c330c4a10220e6c007247504de08388b71d16039c03681370d4e14c209bc107116e3a2c073806d03f21a9c8bd4107826e07340fb85d517a2041c3538834820f073409b85d503ee2f440838bc705420abc11e8c3f03ba12ac2f990cf0d5201da157c1370fde0bba0fbc1dd1d8207e45b1802a83bb10cc0ee41cd85a602040e681371d82478c58285d50fde0afc07580ef03363f3434586a10d461aa40c0809108ee0b3209bc081057207dc09b8c93096e389421982cb039a0b5411b823d03f206640cd82af253602cc01b8e4e85ab02040e684b7194a1fdc6c5878b090620948b28199232d0b2e15c8137192610cc7128107057d04de15c8dc505960bac09b82d50f1504de1658dc5247204dc15c82cb05d6020408381cd01d60664077819b234627fc2f8868b0d523e92175c081047a18947209239026e468c08392b085ab02042f981f9243627fa165d17b08664c8426582ca85a7020401480270866465c40a83d285732f1c15082cb22f60ae2150cc3301aa0a8215ccdc5057e2f1c15c849a8597189493591a90f150afe09b81f90c4a1e2a15ccbc70a122c542dd91870d42324c027868b0be21fda157caeb098647b2150c4e9186508b616482f683d707ac116429594860ddc19983dc851f25d4003839314f90a365598aa7051a20243d58ab3154e16ac2b685c0851b0d3c8d0837d15760f441bb8a8884ff001c4d3839112dd09e62558045246232f479842718cb20cc422b8040808f011c6a640f18d1203c2137ce691cee1184732425b84b64bba132c68d04e1094e30e861916e109466ad8a8c849b16142db424b8c9e1a6483b879f242a0dc44ae423192021562116c5750109088e27c857b0d422f642938435043737f42014211800e28e2102c5330a7639ea0fdc98d072225920fcc237005507c6532838d14ed079e7ba85351c8d071e6e681c7051a09fc7ac41c799ea09e467041ad828a017a0d1c55f0ab61404869415580360b520a8c15102aa333a0cad0351fe21adc81b413988d630dc68841358036442204ec09d08c211bc662412d842a092400b916a824b19fc15783a6822f188c337411189f2349207fc5510aae42fa07ec58123ba1a1c35740f797a2047c1028d7481c307e496f40df8dea3a22023ca2b008d036e19f833d14a502be6798fa708c63e8a052c01726aa4bbc19783b4813b3c0c2348cc280df4bbc19283b480d7013c0e740519e76) (ReplayFast.packedGroup 6 0x2cbc2e6800707421afc139925d0bca0f542d1841f08562c8c59391ad17b204ba0dec26d000e05140de415181020f4c649410f97b24404494800709f21a842bd84030816043c88592d502a238ac6638ca5044639421a4c0d707a501be087806f02a20d168e58308868700a419cc5dd058e058a197d3810055058e32089a10c89054601592d5023505360a6815102c50cae9cd801a8653029c8e74163996a058c71f43258a021b8a18ec5f3031d01de03b89db08d5093e2e886690faa1f443df90771ef2093c92e844326ee2c9a00fc01f19790c6e81c90590c163e0a18cc45908b600a436743178ada1952188ccb11a6e14ec68f430f8d1a1132186c0071711021e43084370b62021a0dfc9fb03de2ada08ec0e7037e047213dccc904f63b7217fc4f908050be61ea84f685e316ac34b83d503de15b43e7401f804a007c796920a85db0e3403a42eb867e19ba171c04f05ab005c11340e981d214aa169c5790aee0b32113c28f03b7089c0ed80f712ea25cc273852f12d9089e113896d03b603dc4ba852f12e5089e003894f12ce03dc4ba861d03b61a341ec869912e6322472b8c6b2306484c2b2897120ee168c4bc880f1c99076e0ed80f70c3a25d20edc0f712ea076c1e4894f09ce25b42158227044217ac3dc878906ca03dc4ba842b01e614742b98972844f0d8c0edc3c5009d03de07b86ad03b503de0ed856505aa25b440982e305d601b44b182ed12f20e9441a8583083e1a8407b83c725e625c4169822685db0b8c175806d12c60b544b6868f0c52006c4b483c10ec61f0418642e385c60bae4a7897303b6159416a896d0d1e3222171c96b05aa25b44b988130dca41ec4b882e30b462c542cc844b1cd90b8e4b981db0aca04ac4bb41db85c625bc4bb82d512da076c4b942e392e60b544b685730d4225dc09585a30b5225c4280823085ab204c17182d512dd0b8e4b9908912ed0b562bd822397b2207411141e38b5a4dba04ec09d03c50b4e37e8bb8851f001c5f74289878e1112142c0070f39098e01282628507140c5c342818e8e229a092c3d5024909fe1ec8ba884eb2db430c8007165a4004139c64f09d509a634e864f07b2127212bc247000e29ec1c68a68848f001c1c883971659083e1de86b10eb219ec383850f0b5e1a04107924b08a1090e34883cb0fcd07ee19f811683db001c0fd81ed150d07ee00b8b3b071a2df20f6c39116f907ae30c861d148d078e7878f0908c6333a027c99903c61a84027857b09f2267434a82e30b4616a494c855d132e1fc414141e3932a1a5c9ab82e31339013e3a081eb009e25ec8dc904e809f07ac0f1804f07aa13544c791cd0fa61f4448c899c83d718644ce41e38cc626720f0c00707d106f61ce8bee82c32184015415d82ba07b2099c303058a00aa080c64d026501d6003816100ea1e74596839d002e29ea03ac16100ea04040f08017073a0a3a080c161000e1a3408081f307320e7411585950aca187453885c907ea1b52080c5ab0d2e05842b7868d03e604020a5c3eb0f5903ee003839d14e903963478691164d01d6003807502c20394036917b01f6463418c81f30732078c59340fb917236ba072c16103d6052c348868f00ea001c0f9839d01f62c9c0de81fb0b5603945e390c90b7631ca07dc00701f507ae0038399073a2c9400b8a72829705840f9807502c2001c0f58399073a07ec11585950aca052a115cb29002e29da0a5c5c90f4a1e0c0a541fb800e06f42738b288297058400384e102962c9c00b8a748297001c213851d01e6056c0a58cad1cea32bc8588e3883d705842b785ab0d2e04063e783eb259503ee00b84e714e901d60b0800703fa03ec0de81f3073201d48c98b29072a16ac53880e598924944626407582c20e740f980fb037a03940fe8007002e195c4f68a73079e293c53b807521aa184462440fb81ca0584003839d0202005c32b8a7513da29cc1e78a4f0d1e03ec03a85d2820305841cc8007164e28243478575191103960fe8161000e03940f9839902022c9c8c981e38d1e15d4538410182c20e748bd8007002e29d443289ed01f646ec0f584b5004a29e453b8c210d42040402f868b0baa42b4139865914fe433c30340e5a2f6058400381bd1a8a4b3444085d90baa3b5c1cc8b291662039426a41e1800e0e645974161800e05840de89a70d2e26ac2d582e3135d06f62bd85948363159c34791f682c3001c0b089ad134a26ac2b9868f03621d8c6448a7119da43c4365895507f2188c2d185a90cd6259c4d4864d261e2c744d841b1800e0f141e3898d0cae25f20b0c007134a26ac2b9831c82a71a3486287e71ba608843c48e06825f2ca42d68b2a81c309fc00b89948187001c0fd40b78b2e1b8a043d13d22f24adc061406f81ce070c08d404f87a20f541bb898e805b001c5c7401380de004c01880871e963da40708d0b025e451c05b81571f7e013c016412f80de021c7a5801301c2342c0188efb02c200b40898967071e2142070c087002600c43978851035a259c089802d802600c403780871e9600b468591530e5e3bec42880b993da07bc53d402d802600c403780871e963da40168fbf016e3052016c06f010e3d2c079801300620cd401681e5228e00544288e5b1d5a28744f6872507f6432c3ae86d30e1e21240de402d802600c403780871e963da41ab8efb0172))))) (q (q (q (ReplayFast.packedGroup 6 0x1ae6ea80438d6e3742015c00b04e6058c057400b80020184032806300ce002c0ce81dd19ee072c6b582c5058200ac3b3806b178e01840ce8cf700ca019c0318d6b058a0b040158afb008616ea035cbc1091a431a021c19d266e1a84280868a805706740e586f700da120c2438bc1109e00ac0218191026e3262021c6f7162a047a015c10f1635002e00080610086002c087939709f62c6c8ee819b00560d14035811906c2001c097838d1031002e0218001012e024c005801700c201a40318067091606ac17784b71b5236ec9aa8c4121363d2c6cf8db304ee322a005c0610016024c037848715e901be03480631b7601bc6ea4097808601b40008265012e0184034806300ce122c0d284b71b520cb4212409780860004030806900c6002c05a80970c9a375204bc043016a027c00080972276165c2438098816b019403388e50702135204cc0610016024c03180990c9a370204cc061001601b404b819b00d2018c033864d0c12377c3e085ab0ec602547c886a1020247bc30f890306b9025e032806300ce33dc6b5848b231e113c6bf8d6f00df1adc35a864d00ca019c69488e480870004032806300ce010c0e58d6b089e35bc1978cf700ca018c137848f219235da021c06f012e010c1c3409780ca019c0f682cd077a143c3479236812b0f5446c404380c200040214071820a0a2c6cf4043833613cc021802b068a0b1c88d80408087066c2798029008501be0008061021e13ec8ee8b1b033601c404a85990922123c04b820117be01ba04bc10f012a2c6c0cd80a711a613cc163804080df080405a81cf00de13cc88d40959636066c2dd84dd03a62802038c06900c6019c0388da9088e47845eb8b570b7613646cf8105037101c60388272811b41d415d400181020b6c0468095012e0264032806900ce049c000819711d6246c0f6850f041e1d5c33a83a8832f0194034806300ce0b2a000c001024e0204032806900ce07dc48d8651127a065c30485ad05f21f2a19cc8cf05fb0e3413a41f78ca2078e03481e311d23a7447a4127800207dc040806500ce049c17e8e9f089e3aaa197c3d511ad0bf603280671d3e0bec1f78ea483ef1dac8cf41ab802e0d9408681f6824f01840ee88710ece4cdc2d1832f0a0e4c040348067024e23d445f869907b24862093c2bb04461ddc7c688d480f7019403381ed0a1e00763ac880b177a06e2000c06500d2019c00e8001033a066c03d8127127a07b43048dd70a1d049e0cd807b033a02041c3407b80f613cc31f8645058e2d5c58e4001803a07040e1808105b606ac032806900c6019c09381a900020b2e06e8777094a235c474871f0a1d037603280670e9e037428788da81bb1e4403280690a2500060468001012a025c04c806500d223ac48d81ed041e1a3c6238c3d01ba30e2093c01d0332049c165419780ca23ac49e81971235049e2798126859701940348067059624f448d86090c9a1f2c35c82f98f322434106810f05990b2e04080af03c7078c111892683c7019403485130f2e1dec15d401d8102007413980af00e21264929816380d2018c25282230eee1e448d74071833a0e1a00ec01d22761dac0e0807102c6165c58e90bf0d4e1aa40dc86190595058e038801d05fa2c3c0e1808103c644ec161806502c6238448f82f912210b0e0d485610d4245242b14163868606e41108163261210520b1c69500ca019c1c181630b5634a446b41e380c2066458183b082c701a403185cd1ce610bc47b81e311f501c600e82fd161e44ec04082db011a025404b809900c20194475892f0d1a01c448d8343041e07b40cc802b0372494c0f1890c80e301940338b15033a165c58e8d3903da42fc324869318450076030806500ce00741c4807102c624bc0f6868d0e7d01c604081dd03320b24897834309e601c2145c00708ad058e00e8163004e1244890416380c200741c486f322761dac0e081c301020a2c18182c3163a00ac2b081a902c641e434285630372105484483828587020419c81d3091e428a145c1c1058e0bec161863d00560f9483c868b0d4e1a8c354845705160a9c7a592ba87130204587809b074a0b1c20686ad19ae10e2139c06500d2019c49e86090f9a1f043ac88070a1e2c4c0f688cf033a1a8c321401d8ed6020400e918f04e6113c1c3893d03da19341ea9010870f09bc0574273a592067483486430d4e1aa4448426f80ca01a40318067094a1ddc3a7822301eb143c47240af80ca01a403388f50c123a743e688e90eb2067428788d6803b020489d876b0606007424c8495033a135c8e080671f6e3ed435b8f98813f09cc0f6401d86060204964876b0382070c03080290836103400e85fb013e123473791f30c4e2cda04fc40d0832106c01492c922761dac03384970166135c92993010372250c11d826b015e05fc3568f7712fe10141378e131e6e027c7ab40af88ee03d42c180ae8707244446c88e711ee10bc5f943719b42377c3058dc886cf4a6c8904361825e013a1acc06900c6019c447894705121b74304435390fa0d3634c8d28867722ec1c8886684e701a40338275127a0cec12fcdd70c11088e034806300ce12942d9860883d3001c41d41bd96aa005c550412f87260e64003812f141206f452e814500ea18940f49193165e1a3412f8274825f06f40038a5d028a01d430986251662) (q (ReplayFast.packedGroup 6 0x1ac200ec00b000201840348063003a0dec42084a50eee41dc1bb83d1242a06e2028c837002e20cc003839110750076000883d003a0142006c00b0002018403d837b160a23ac497884b07921a34032806900c61d8c358877b0e2a129c0dd841f085e03cc38282cc8017002c000806900ce003402a885504be014202ac06500d2019c12a87110e1a1f043a7860901e90036005800d12790146000806500ce143c41e400d80d2019c30487cd0eb2019428781ec80170004005800d127a01a403386090f961df415d88ea801b0144111800d1081014642a88f504aa082c15d400d80d2019c1e482550e221c543e080588017000400685070a02002c49e89170b561a5c028400b80d2019c304864d0f82201c00583c910961dd4422400b80d2002c0db400d80de00342d1800100a301a4033805506fe1822006c0010b320144037800d00ab215449e82550e1a41dc3bc805480a30144037c6950371015600388d480a31664000800d10aa24f40f782550b561c5448b87af0d4217242b2802b8fe21562006c48700d2019c90c800b87a20ee2000c007001600ac02880070016000419c803700ca01a443e800d112d00de1ec803680a3232c1c688aa80870a1413a403780ca01a428991a725e1002e00383650016010c88680170056000400d91db00aa01bc038805103e600da038c06100d2018c0338d831b1a0b3c1d98f3b1bc501be00b806900c6019c85e8051006e07cc6c18d911b1a0ecc31d8d870d6e364a028c017119e0e444364043a5be002a01bc81907222042015c0010016006c030802b03560eb2015c00b0002006c36d802b10f2220c34883c5011900ae1e3806900c6019c01582890e861df4252872d113d00ae03180670055003612187990a25002e003800b000201a4031806707c6003443f88bb07b23e5c6dd833d1f7a0c8449f400d8002002c1f1806500d2018c033850f07aa1d547548dbb0e66070477b800d05120142006c06500ce143c3ac880b0eae1e6403485a3001a233c289837d1196038c463400d8b460194033850f0eb2202c3ab87990eaa1ccc034800d111a144c993888901c62212006c3bd00c6019c1fc82f28017001c00585a300020194031806700a2003400b804306750036003800b0b46000403280671582003444d834d112d0036000800b0b46001c028806500c6019c1c6800d117600dc1d7405180ca019c1a9887e8017002c028806300ce001c1f18da50ed63e6202cc6350ce61ac2028c3d9000e00361ea88ba8017002c00080630dd20a84227805106ce066c2cb8e870d421a8c0a18455037200341b880590d6e36743058db880b337046e58d650a762de2006c00102aa0b5c10e80a7026a01a403381c3001a0b942fd8ac106b21bb405a405180b20142035c619057d016632781b880a318f400082a1001601440e0876b12820282028c0010542018c6ee800b0002132c31e82a109d213840538c951e69002e00080590542000402c86e900ca01440aa82d7016600a463381b908aa01ac037913100ca3acc00585ab012901be89886e900ca01bc30586b71d2501be89880650d6e3a9a035cecf1d32182c75e405180b20004028806b06421fd2035c06500c62ba43b58d6d07f2359a028c0590c7a000403280631aee3b3402889411d4a199476583f91d1a031c0e2800d0d5a14ac03c8ec880a30004028405980ca019c3958001095a3a7a028c06500c6019c0f6888d0087143c01bc75500571ccc144400b80ca01a403381ed127a143c6eb86328003002c000803700c601a40338da90056010c6dd8ec51451010e034803700c6000402880431ba901460058001006e01a4031806708f636a2021c0510085002e005802b000200dc028806300d2019c6d480b319ee448401282d901de06a46b08dd107ca36ec02c84db0c72371c345853b0d42025202cc06900c601aa01bc0510056002c0008063006e02cc26b84d307ca016404c81a906ce4524242863d0d160b0c35180710372115c0498370806f0144015800b0002025c02c872b00de018c033806107ae369404f80371c9d027e03380630e5606a46ae8dad0ac20b0c51e853b012900de8908e6f004e039c01b88b7092501be193830480b30004015805900020144037409780a200ac005800100c649cc04f86a10d460f8c0dc845508ae02641b881a9012d027e015800b24e6113c04c91490fc60d9a04cc0510002019403192be812f01c4049c09500c61adc6e5853b1ac901c60318dbf1b72357c29d890d0b522422028c00b0002281c2dc806300d2019c6d484dd09b201c40dc402b801600040158051140e0004005802b00a201940318067012635ac6bd82c1231e35fc00383e70d6e35ba049c02b01260ecc72780071391024e9cd81990002002c01580510126029c6db815081270664000800b0056465c0cc805100c612ac2658df91c422b8c1a48e4f16d2463c86c89ff25021c0c9298f3b2602050c35386a90372115c32d8c870c0e48ec113405180c201a40318067096e36a467b882d058a0b04157865f1b76375484c80428057001c015806900c600040338da9058a0b2467b82af1b76002c0f183d9119d00ae005800100ca018c02882c9136a1264929802b1aed014600580010e56001c02883770932494c01540518476125c0288b690d462722037c06300ce36c46d686b71b49) (ReplayFast.packedGroup 6 0x1a1c003804b071a1abc53c86251741026e1c6800717422e2c02183c50d221eb43e98b9f03622e546a081fb14f1010e1ab812f008501ce0058ab104121874326810126822a42005c0730016028404d8007009604bc05a838d14422dec53c89a905e22e546a080dc816b0284097804b000e01cc005809b14262ce45958a67009e0bc40714073814209d41c68007173d002e050800b05fa01cc005838d018501ce00580a1013601cc1ec80b5009e0c5c071cb591a822d94070cb67018f1a344064073871a002e0638007173e012c53c800b174a026c0508b2b0d221eb4401812f135201cc06ecba10a362e8a039cd41069e2e52005c09b01422cac0258a790d2204bc4d4807317422c143128d4115b620d45ca800b03622e1421b8b8a80e71a443f3871300e608fc5d1407384420d7c114926715b601cc12c40c7800e0284509838d1441030e050809e816b04bc050c017014202d42b9804b155502d606e80c68143037400b80c30136022c05a80170141037687f8007002e012c53c839303b5031e00b80c380962a6a05ac007002e026c0258a79072603dc87f8a9b0d1e203455740af802e015602580548143012c556409b8096026c00b83c913ed026e1e4809a813f012c533409b878a284a04cc64d1855025e2708c76812b1854134409380fa20540e5408da26a225203dd1030f2501e6025828e80e314cc6a74067808e01a4024c067009101be20e83ef07e23ba2034c06f002e01a45af406f80962aa2034c007071a2e6a033c87b151d0196560806d14150006000912c808b277c32c84d1008a11fa005c3c714aa1d8c00586490e6608841404063a3860d8a02cc363046a379a025c39100c6188c00383970096143402c858121fe091c44c8b312112193c19f8b29049e1a8427c84d50a4a17540884059873a01a4031804b072e09b400380c3135e139c0fe8955211207bc07086a102be13e402f84e104ce09ea025c397000e012c0348065073a26bc09590890b4616a407080590d42138a032c2d300e1012e0318623000e01bc02580670d1e15cc0328ba880cf018c025856500de188c00388c3059a2e442b6833f0c9e2e2433686a10fa241dc6b4925d242a168c2d482312589012e03783970c46001c02584e100ce0b34175833f0fb62a8c3d585ab0b922e241fb857f18e21d32033c3970c46012c270806304da001c033833f0cae0d1c56a83c7163d019e1cb862300961384031826d000e109c03c833f00ce045c5cb92ff0fa501e6003857f05ea004c81585f306d101be1cb8623000e091c593857300cf0bac3e987db1b121eac50240638c46001c033807900c62e9c1668e95067e1f4c08b4063872e01e4031806700de15fc03d407980c60e5c00390ff165e1ec4598406380ce01a41ce826d000e030c4d6868d00c6269464484e712a9019e13680670c4e01d2038c573134901a6003839d1355019e1cb806700d243fc13a4069872e188c003856d00d243fc5974069800e1a3487f8b2922020cfc8c9874c80cf0e5c311800700d2019c2b98b8f0d1a0cfc3a683c9221a287a034c3970c46001c13a8ba7059a10ac0a983c9221a288a025c26d000e012c038857f00f201ec034827480f709b4003806900cd01e600390ff220209d45978a090d1a3222038c04b000e01c487f827506b62ca2038c00700de09d45d38b97059a1dfc451406f80ce001c0378b99171e3aec25a406f800e1a3403182251711019e0038b2700c62cba025c00700961b140af827516524224598404b84da001c033857f009601a60098364809709d40728b310c9e0cfc3b0866d157e1f6c03687ab00962822033c00700ce2ca45c48b9b0cae1a3c327876115b1019e0038067059a42245c8406780ce001c5988ba90cae1c6c56f87db20e1019e3478007211209d4032c6570c9e1d8456e40618b5216b45cb40598722001c02c8ba1072e2cac1ce806121fe2e7c0318b8a80b30e44003839716560164032824115b6001c1c88337078e0e5c59586950c36193c24e835507a20f5439e82e916f501961c88007072e0d8c59540638c4615cc2394061800e04fa02cc00707222e8a02ac00714f101460038b2a8087001c63240378c4e0bd200ec0d31b15003632c912b066608b48f4400b81360e9420f86132106151c6f24005890a12cc31f4001800a0004005800710f9002e0008005001621e400b839110b1002e0028001000e0e3443e40018002019403180670016005c00682890e761d0c3a290770e261f7412a827508460b340dc864f200248cc4dd88ce801b002c00b800100c6019c14487430e260954021400b8002002c00681ef10d9003619e80070016218c00083c900ca018c1c6885d07b20fec3ae83650e1e03cc0da400b800e00041e4806300ce0cdc17980010e861c4c12a8391119d000600080510002002a002c00d000a007401b82cd000e233c1c68275072643fc413403792360f24032806900c608343cd8715084606ec75d8274803b0004425800d800a00040068847006e07a2006c3c9000a0034032806904aa1c343c8851311560e3400388ca801b0014000806500d2019c12a870d0f2203742898657123e0b84376892680170e340f4400580ca019c006801d04aa1c343a7850f0e221dec38a83c9001600040348063094a015402c8a3f11c21754002405991ae2c1447640558d1a))) (q (ReplayFast.packedGroup 6 0x7dc02e817917ae1abc44892df0d0e1cd465b415d86ca05b40ae41f783e643fc1b280f30156001c05282011f0a07dc73b420183e643fc1b280f3000e02941008ce703ee32ba100c1f321fe0d9407981e9000e02942348f731cd207de1ba81d483e7028402581e9015606ce00380170f0e275c16a81fd194206cc66484691e190286025910d05aa275c003878709ce07a405580a5014206cc0f98ca908c211bc6718cab06ea01d20f9c1f30d42139c7c791b51b5e063a0f9c04b221a0b544eb80070f0e139c050858302c907a605580071f1e0d8c1b281e90d42165405e85431c56039c96f41e98156005c16e845b1ebe02a402e86a900ed078e19292de823b44cc16f89ac81571a9c0fb8365000e1ab400981e9023a117c0f18109221a43fc1b180f3014a005c05581f303aa4bbc853821514720ad46ab41f783d2078c356836506c63e3c00b86a105063ebc31341e98d5a0d941b18007002e0e3c886815d0d42189c96f8325249105761b2872f071e451c91d411d83d20d940f18109221a43fc00386ad00260d8c07980a51f1e005c05592ef042a0acc0f9909b214e02a451c92df26c2057408e82831e7616ec071411d8096001c00b86a103aa16ec22d8e191aae14cc08e8fea83e70d947c781e306c6001c00b86ad221a02ac9778215056607a40c18f9d03fe035437380bd0d42116a055c0a7015507a60f190ff06c61a9c18e41e38d5a012c4eb82d502ca001c05084e703f907560258007002e0d5c1158a7b096a29d2063cc0d018e2e5a0cfc5a91399062e037845f182900de1f1803682d3015495d414d829a014c0c54161832e06a2085c0770be61b9a082c03b01de42fa05fc13f00161e5407140978ae6436a03fc6230c3a0a32026c04d1292320c285846315c900fe765905b0b12414201dc02526c2438a001c92903e61a842bd800700060bfc5ec91df09f215ec00386a1000637b42bd8861000e1a840018cf105fd00de02a81e88007025c16d810b09f247740fb81f30d4215ec0038205020a0e8c9718dc502d205ac0b08037040608bc663807f060e0c0c88e901b0e5239bc4e484bd076a128c0cf82011e0a46140018cbb007e078c74b8e9f1d7e3b340ea80bf062a4442001c20d007e078c05f80030b1241748068fb50c5a00ea001c0030c9a414a106c20d00061934696420d8b1233341f88d0c8417349c2c48d3084031a842bd800709f2345c449820904023c341f88ff68413402c18d8b80840b07cc3508e5117b108062338cc907e234220fdd25d1431025e27c91dd03ee07cc350857b000e07ec3578613243e2f6420f8201040a477c21d93090abe10440b582a504e218fc94980090132025c6f24205840215ec27c81f703e61a840fd921f021647740828dc525c605840b5911d054908065ec841f0af61a84357861309f247740fb810b03e6001c4a6931f139209f4100810502c24e8c6638d171a720ed40c4820525260022102cb7f01324042100c57b0d4209f419a8bd9083e1abc30984f923ba07dc94981f308764c24208863f0012026404b87d683f715ec2ca81f30c4d07de2bd80070d4243fc49482ff09f22f64205821a83e715ec5ec84f90d4216542f6868a83d34aec12b41e78c4a37aa0f1cf1b1e22162474641dd8ada2f520edc15f076d074e81390310b123ae2058c5690161073e09f80e2838b3c3478e84691991070e51c823b09d106ee0dd86190c3a138421b8007175906ee27084370c3a18643118287002e06e61c68b70836f03bc29341b59f7e360480941b18c32188c53f41ab80d2185c5cc41a981de038a0d2c5852241002e2cd800a833f167c005419d8b42002a0cdc4830015065e245800a8323165c0054163833e002a0afc19d00150576283800a82a71424005413f8a02002a009c017002504d610c8134808704bc0214031800e00c2082c023020902be20780ae81370e3404d413780960e7a09ac25d04b504ae30a824a824f4e9c568411f94ea06c453d411d87b229da038c071023e0474545411f8c020812038c071151614d4822411d83ce14d43019042822f3ef475085891f8104465bc8671063e40845bf410fa3e6017c0b581ce820b00a40ae41018336002a07bd1ad001503d61ec865481e33ac480c8589200d0266327809881df13ec00540e38b32002a070d169001503765a98017153d030e3489290816b08dc16292ab252a0982057c521087902861b2811d25bd027e078844a812b3ee41fc8ef2810f012c113839314f502061f1806716f2383c5c085a51eed01ce8e4808680ab012c7a5404385da013a005c043002e002c02580550726014688681da8087010c0288b5916ce422413a4051808601445b280731a82027a039c04306c1014603980af00e6010c02840738016010c039910d013501ce0218073159202545b3407380e6005c021808116720ef4070408186d6020405082c9076a4bbc11d833315a502860398017008602045a284d50b9e19349a04081801602040218073002e0dac30e810109aa290c1a08b6880e7012c30e80c3016a002c1b585e1153601cc215829501422a12061c00b021e0f6402184e704ea0c5c5ac40b58086027a050c3bd02a5026e025839305c5010e1c6800700862e2c04d83c5173e1a449464043800e026c021800b220217a45ca841f173e1bac5d1409b8086002c04d858123ba) (q (ReplayFast.packedGroup 6 0x3ac04486a10afe095c2b993150d92168c09f802b01c50226084804b00020e3400683d914ca15a432a8256801b0034084838d00020f6412982750ae602243318b70801b03ac084838d000e143400083d91a82189413a8ce50caa01a4327861904d2417c807800d158d0226215861d0112164a084c001000e03ac084804b14ba044c6a08b2f085602fa089c109000209d4003804b045615a41808b308213044c08483c50a1a012c003811e8233022c5d341098226001c2b483c50d1e000408486250232045e29684490c9e18646a141098ad2001c08b810906022e9a08cd1f71751044e1e280eb0226046434781258b1a01a208cc3c501d6000417a8d410c261a3c00381170a2a042208bc42b031a14bc5d441138d1e012c003800114ee0bd412b85730c2633b2058c04b000e02c2086c04b000e02aa084c00703722eb2081c00104ad03ae000800b009e001c0758103071a26bc08680030212269a086c0070bc62692084c449020e030489b90391cd214d49b741078d5a03ee000804281d70004057807881bb4dbc03440db8c9a2e72067c94b05ea37ac18c4099813210ac0d34051815202cc26780508183000c4ed914a817f2cbc0c68b30817b138413a80b90b5615b42e08c710f4a1e8c83b81fb0f5902e6594806907b21282016c02d000e0b3405c85ab0ada163c0008b2681730b340f783c90d224aca058c10714e902ae5c8838d03790296052838d16aa2d4c22490010b9a1302052cb910f662e3a016c04b01560c34055802d000e29d2016c0ab014a00b400b8d41015f189402140ab814a0e341c9800101ba298c5a68d41009d029600083c9000e04bc57080a5134a31ac98282f520ee1f4c30985df172102961c68c6b02562d52043c6950d2e01a2042c24d03b500fe135803e80ff069428280eb0ac501d6189826280c718643118a6c80b318749004055804a00d433b40519c4206a201fc12f00ea028c70c403d83ea1382019c4cb0245005601f8015006611bc1058cba806740942c48eb6802b34c4237902c802732ac1b98d04801704bc000c007002e012c000800300be002c11382f50c26004c16681ed0d1e0ef428a8ab48027012c00b80010016089c17a86130006015400985730cc62a82009c04b002e000400582270afe004c1b2400b80be0f8c00080030096015400b81450066021c2ba80151bee07f477d805919820564677815b263615140a080850015005600b8145010e000400180330aea017c1f1805500b20d94079810d007a33bc0f28015010a04fc00585a30b861f3c3d286791af100f60a2813a80670e4c07d400180fe000420383648003012c00b80a5044e01440578031000205dc8cd83688003005c02580a5044e014402c9355076a02ac02a817d1982044c0318e3101660c2c88983230662128c77e8ee51e02074474280c1099213140008ef5006600f477940af802e012c052822700a24d541da80ab00aa159403180a722260c8c05781ff1dfa3b9471881830a6a003c18180da815f044c4d18c2c8157079400b804b21fe015402c817d01e6044c0578aa5059a0a440584051802e012c052822721fe01540288e45187602ac0f280bd00b205f407981d50d320db405c40bd8156079400b804b014a02f411340ab86ca02ac02880551c62005c02580a5044e044c0bb8f9d002616ec72e90ff002e16ac2b98a988157014402a8e31002e012c052822721fe2a94166836502ee15a4009405180a2005c02580a5044e43fc02a835703ca02ac1ba837906de314c05c80bd8aca01640c140b983ca005c02580a5044e43fc02a805f00b205f40798113015e2a940f682cd052213bc28b878120ee1d3c36390af0756049431581be815f005c05786831ec102be0f789f28157012c53b8a7b026e29d43a582bd0d05014600b804b00aa01440558051002e012c052822700aa21440b3817706c9014602880170096029411390ff00aa02bc0b380170096029411390ff015e3e742dd8e190a6a2a642b98aa4815f29dc53d856714e902ae0558a7a80a3005c02580a500a102ae3fc8a76814b005c0d68055028a055c0988cef03fa04642c14063802e018a051c5ad033d028603485ab1751027622f84631a1501fe02f83e280bb2de418f86710ad243da02cc0172136275c00b91f300b236ac02e4059802e017487f801723e6001c02f83e3014602a406680cf00fe1a842bf90eb014a02fc0508e0f013a1cbc0d1855d017a0d8c6b482b100b210f40eb84bb092a2f7408b40a580be43ac35080a9000e48ac3f881a30e5e0d9204ec00700be0f8c00b8e0f1a36012c4fc407f97ae01fc06690ff002e001c04e80a1059a012c09480128143001c02f83e3002e05a204ec0cd00fe028c003817f0286009485c407f82f20d9202ac05f000e005c02a405f802e3e3c05581e903660d9403f91f300be017487f810902f203448dd88911be23cc425b407f8142029420980a500fe0272052c147000e07cc0ae81f680ff051c1b283630366028402580ab000e02947c780170386328405c8407076a04241288215237601fc122409d828e0d940d980a103d202ac7c78007013a071425592df24a2039c8dd9361015e038a0a3c0ab05ea000c050800706ca051c96f41b38156080417a80ab09c2028402581e90365080627080a103d202ac003801706ca07cc87f810902ba) (ReplayFast.packedGroup 6 0xf8c35786850bea17dc34385950a4e0304907810b0ce24334854806e802f0f8c00b40218052008401140378ad215b4166401780ce2e045bc80711eed00560a18080800b005400282cf004200940c980a70081001600a82112736006c00b8211002a4e6c002803700fe01cc01d4017842200549cd80050006005c309805f00fe0094026923b02860cac949811b01d21fac20f80090239013600b8627000a000c01b801500fe0094351825d21160a940c28115020900ee2708f88800b00dc00b8015015200a48678025009a189c6f886e700ca28e409a86a3054a1384002803b217e438c0c8803c80cb005403282150769019600a804d002e189c01b8135054901360548029002a005c02690cf0dce03e40108025089602a405386a70bf600f487184e10cc2394c093801b016d013601080250896005c3128037002a017c03f80a900524c642f98065095604cc23f801b0099019600b93190c4a005402f807f01b201360468078806f005c00a80a90052433c06b80c90dce00dc6f880750be64c341a34037802e005401b8627068e02d451c939a806f035c03f8003015200a486786e70192005c00a805f0042189414f82991cde48c410f801b096e048c0db81cd26cd005e0148139002e4c6400184e100ed005e0128017002a48e4010844b0152029c33081270a6237ac1734017805204e400a80a91be248c4001807701ae032c25585bb03520d146f580a7004a4b7c9779361059e055200ac03700fe005400b8deb247500de00b80a9002a01dc01481391d8a433c03f8025027a00dc6f881bb000e053201bc077000200a409c803700f201d40dd814c806f1a8c1c54015805202a400b8ec50272107c867807f014e009401080030d42068c1898df1263203fc1098217042a42fc11c81f90466019433082f709da04fc09181a5002a048401b80cb1bd60d1c0268f4b01120ae4078873108ca3ffa026c1c7009a242a01bcdeb00d5005e00380a90052433c01b8625002e10ec906401780fe00dc3128093000648ec0128143002e029c1f480a90052433c03e9367036e1fac83780530146011c06e89ce80fb01fc01b86250126000c91d8025002e184c0548029219e01f407580370c4a09e4047407d80fa12e425b841f0006050c05383e924a206a40d284791582237c07980df008e013c08e927b130503ce5c0892d16fd023e01b86250152023a049c0a90052433c0128df10dce024c00284e0812702a401490cf0dce032c05383e908a6005c03f8025034204840d7890a806f0004054807f012603cc2dd803681e7189c0548029219e024c3738001004a01fc00186a103464c6409d808d01b301b403e834701b1024e313800101520084012844b0052433c03f80cb0126000c35081a3027602340e581a5027e1a2a049c001004a01fc0a1818300f1005605481c90396032c03e915f0dce11742a78293002a04fa03fc0d5001900b60168a2e800b01fc03a80051be2023e27480cb00321a9c01e83450126277c04780fd223a04d48a4408f8052085c10a89b30c82048c0c8407f80ea00146f8802909d2034409c40758c4a08cc03a400589c237c426784cb099a02cc99080050036078403f86a304ba0e1203fcdf1000a4c8400d801704ca30143f3878901660784089814302761a840e7807f01e607240b78453063e383c05e808e81e703cc0b58453063e383c05e91a4822702cc6f89321000a006c0f080a90696005c2ad81130222079408bc18b0129044e2ad82651be24c84002801b180a04443f380470f5601a406385c91116052467285730c2e2bdc1148af8800b13cc00240fd89d200643e1406b80d60f9c9778209170203f42388d0881fb40f42338d3281cb0ae46f240db878a0f244f540bf863e15cc70740bd863e10ac5bf40b98b523032050c5f32649022601689f280472904195400d8112003401183d909420432044c023071a000400183d9011201a418b82748113008c1c6800104ea008c1ec8001071a03ac00385810112402c11d912b0c9e4162044c0030ada02e2011c00d00460434003800d0002008c59383c501ca1632011c0eb0b02008c04486890a4e2ae405040238046389407e4089811202f43128613000e03ac00180870b02000406d80fd09fa43042929193083e4c2405f8691022606a40508061144a18fa089c5a32306043e1f7874c81fb03ac2c08007011202f4312810f0182000c126806101f9043e07791d281fb415481d845f087640b206dc089017a18940758581000e03040018001014203f4126806118e6415481d845f15fa02fc2b683c50249028604480bd0c4a184c07580070006000432c810f01b60284327866306aa31dc0a540db81d619642c080070182000c82a903b20ba2bf42b680da821f000c04385810b46093407790c10a4a464c20f80bf0d22457432680db21aa2eaa07ec197126e058205ec11301d6160435786870a4e03f40038089000600049618def261e02f47148691021e2322089c00101d6160400380c11122107c05f869101fa464c001810f03561454034410f800e000407580fd2326435408b8ba88113000412b8001001a02c40018109000e03ac04485810ada19541f783f11fb61fa478c41098096001c0f840898b02000c08a91dd09fe191c7e6810f1f4900ae0348ba9014215b42e3400d8212000400683d90d32)))) (q (q (ReplayFast.packedGroup 6 0x5c2ca861300060024000801b003e00340028013000e012c0e187f322b6043c2294005801a002400080230056133427480cb000a495a015c023001a13840048001000e012c03c81c308a63d2c0158e4f0fee4c840ed82c9248a00ca015c0030002104c0464023801a13840018009000201b420980070096095c0e180890ae6305200fc009003d006e004801b003f426c006401b8012000c00085950142005c30980c50fe600a400684b1061200668ad904f000e081a00bc009002b077c0064013a142005a004c00700110046097801280130134011801500061a840c78015001a165435080030012008c00b80190152132c26783d3039e49c42ac8fc7242200440d2801b08a60a8c08b401b817e02f40e9401183c600840084019801a002400c84e9182a062c03780d1012a119c15b4017899a1fc401e4015801a005c06890ab001a00247af801500de3054232818b0046006c00f85370a66320471e401f8002017a00dc0230002162c01b805e802f002491d8009002a305400b913708ed005e0048c15001a3d7c03784670316008c0b280170a6e3204651401780d206344e74015801a138400680d7066a3d7c0118015054646f435784e90d0e1a140178189015a02cc2658e2f00ca18fc84a801709620bec29283b5022200ec024804121de06d200bc00d0d5e1a1c03284e9099602b47af80230972007c0a18017076e4e6c0c393611e5a00d200ac0090002005491d8042802b00240008613247646540b2804f050a026c00985ab134d004e04d8eaf135d0026003801501660024212800c8013002420f80151f3a08ec0098023001a132c26684e12642011c04c801b005602f422f8ffe808f13842659321015218fc89c8aef07a61774008402b8132006c05e9016801300ac00a8013001207940118001001a1bbc26884cb099a184c03385c90f4a1e0c023805f1a420292023c1cf24e216a404b863f034e418a015c0150026008c00082650012184c0f2805b00be019c00685730dde132c08681cf00f60fac0874013800e01c400a823b0056004c00180090c26008c0008bc71f3a011c2f481b70302107c126829b00be21442998e18808f2f1c08a8f9c8057004c00480c100060054056861300460004003823b00e200ac02890cd1d0606dc295841f00be3e741268449008e00845c0402b800e01c400a823b0026002406080030c26008c0008463001a017c377802b008d014600380710026000c0048613004600040288cb108be003402f86ef0a6632ca028c00700e2005411d80130012030400186130046000400686ef00a2017c015809c80a314dc188401380e600240608003002a184c011800100a20dac11d80711aae0a6c009846d00d6017a028c015001a134437780c10006001c11d80710056011c7ff864f00d100ae1f78007002a003402880030012184c0f2866f0fb61eac3e8907700c24974015407381820054003823b1ff2003437784d120821adc82240718006162a035c56d04ea0e345d3847d1751019e13a83c5071a2e9c6a48ba880bf01a423e801c80b715a4052401d97320e345ae4015a4d60032004c009178e49ac0048595240e01da007c00f052e445a004c05b00121abc3438deb0b2a008c00e807709c23d7c92880d524d6104c0328151016613448ee801f1be209ac00a401d8d5e016c2b58deb0012007434385950046000406681750a4e099402f803700ce09342d6901324b64182033c6af0d0e1654033405f9bd61abc3438595004601a4063805f00cf0034032d25109d2132c071405f8b2a37ac02d8b790d5e1a4c72b405b9bd61abc004801d0d0e16541bb83b7076a19640c389430582115c1629259019a481c0ba81ff15ae149c04281990382057c01a84cd001901162d684f4806b37ac2ca802300ce00d41e9841f00b60fac022405b80d2077413f40459eee16b46a480b8806b22448cb8440803b0f8c51c823b1452272496f82d103fd002635786851bd600d400483e3147208ec5148d5103fd002601a8deb004600241da8457025a0a9c717801c806b1abc3428deb0046000413e827113be19641538b61001a135c27440099bd6165401180091c5e034c4a691eb0b7600d422d8016806b000402d8055028500266f585950046000400480350286000401183511bd6165412482130556033422c805f002d00260008ac101f61abc34286871bd6079401182ad054e033402d8175019e1ba4293864104ca1f9c3d58009008a017e855800c80132b045bf80bd1702185c00440458d5e1a143208deb0b2a008c023800d00d213a426580c70b92010401d40238046189435786850bea0114006402380be18942ca921d0d5e008c7c786850bea1fb42fb930f00ca01ac20981ff019a042a035c01b1bc6103431f40658c4a16540f386af0046017c1db8943261e03b434285f50fda17dc03280b3015238bc17392a10c7e05fc0738db680cb18940f386af00464c3c07686850fda003434f925f09d1017e0f3804d83860032011c6250d5e1a142fa800d241e18942ca81e707c6008c35786850bea48740069251008a1fb49878687005212ac30282d701c600ec0209015202e404c30090ee8083222c2328d3e80773fe47fa8fff1f2a18b4445402989c20032011c6250d5e1a142fa841f0d2616540f38e0f00460c7c5bc85670ce21dca011c1e70c4a) (q (ReplayFast.packedGroup 4 0x1140b18e6f0336038c2d1805d0d790086002800b00121894987867702f217dc2fe86850b02020c6e2809f030e112c20f83a50022000401081010d7201145da8791018500860008c05000a1594826801f859a0c04016401d8fea196a008c005002201a42bf801980020024057800a802300240058625000a0004008857f008500460088009001618943278619001a0ca42128c7f0b1900460058001078a0f245138a1100da00a2005c005001615fc00880190002007403480010856185c02f4019802200140008565003e09d41e28018803f00142b28301000a159400f80f51759007e00285650856169a008c011059a0014005857f00020024136856515c20c04055400b8002002c02780050aca004400dc38d135a26941e2808a802300142c0800b0002013c14280030aca0164014800d24a2006c029801f002203bc07081a902c609e408d85288023028c008401f800a160400585650002013c14280590052003400192510036014c0e18329004203dc356803e8037000c043866324261b240b089e680330e3408c40178d5a0012004c0050aca000403c8257001215fc180810880270c3c00c4005800e0012004c04b012100160048015000a00240008109020616ac2b6800d038649447e8400580120014001800104ae00c42b980b0800b) (ReplayFast.packedGroup 3 0x70c92883290032003c0b8816d1286005c00082ab0552015406b80391ab24b7c71081af03b206740f580f0801f002c0a18025001e09aa00fc1070009005e00b800b000a05cc07d4011847a004200cc459004e050a008c6250c6d002e005800f86520032005c0090032007c02b80050016003c858829d046600442968625001a13840e1925109d238848bd90c7004216b45fb402182a6038a00fc00d0012002c007823d0c4a0ca400e400f8012002c312930f0cee02ec002800b00121894987867702f217dc2fe86850b02020c6e2809f030e112c20f8689002214b42b28697004201b4007801f054e34843c090770f22))) (q (ReplayFast.packedGroup 2 0x12c2c080010fe6004c0a1801521ca456c1d280e4802b002c002801f0096004c00a800d09c2070c0b88943000201b496f80db1e96053c0bd4013801a001400f8329084a002c0a184e1038649442c0816d0002482c00c804b050e004c0ca828d1ab210ac04440198016001400f800d02861604905935d09c2) (q (ReplayFast.packedGroup 1 0x159400d4009802e003419480090c4a004400e400b800a1ab40078017001a0ca4009800b055600443fa400b8002002c0d8838d00c5002e0058005003e) (ReplayFast.packedGroup 0 0xe0004002800b0afe04bc02780090006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37512 : (runProg 6 (evenMask 217) (s37512,get4 s37512 0) p37512).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1.H1 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z307 := (m.upC 6 0 [4, 2] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z463 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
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
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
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
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5985 := (m.poolC false [3, 23] [57] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6009 := (m.poolC false [3, 39] [57] 0 0 (by decide))
  have Z6037 := (m.poolC false [5, 12] [57] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6077 := (m.poolC false [5, 36] [57] 0 0 (by decide))
  have Z6145 := (m.poolC false [9, 36] [57] 0 0 (by decide))
  have Z6197 := (m.poolC false [10, 30] [57] 0 0 (by decide))
  have Z6209 := (m.poolC false [10, 36] [57] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 39] [57] 0 0 (by decide))
  have Z6289 := (m.poolC false [12, 54] [57] 0 0 (by decide))
  have Z6321 := (m.poolC false [15, 34] [57] 0 0 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 43] [57] 0 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 51] [57] 0 0 (by decide))
  have Z6345 := (m.poolC false [15, 54] [57] 0 0 (by decide))
  have Z6413 := (m.poolC false [18, 30] [57] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 36] [57] 0 0 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6517 := (m.poolC false [23, 43] [57] 0 0 (by decide))
  have Z6521 := (m.poolC false [23, 46] [57] 0 0 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [57] 0 0 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6641 := (m.poolC false [34, 46] [57] 0 0 (by decide))
  have Z6673 := (m.poolC false [39, 43] [57] 0 0 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6681 := (m.poolC false [39, 51] [57] 0 0 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6689 := (m.poolC false [43, 46] [57] 0 0 (by decide))
  have Z6701 := (m.poolC false [46, 51] [57] 0 0 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6709 := (m.poolC false [51, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h32 h36 h40 h46 h54 h56 h63 h64 h66 h79 h89 h94 h100 h115 h124 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u96 := (R u32 Z1606 32)
  have u120 := (R u56 Z2878 56)
  have u57 := Z2931
  have u121 := Z2932
  have u60 := (R u124 Z3071 124)
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u127 := (R u63 Z3211 63)
  have u112 := (R u128 (R u126 (R u124 Z3302 124) 126) 128)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s37512 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3881,(R Z7782 u40 40),(R u1 Z4 1)⟩,⟨(R (R (R Z809 u79 79) u96 96) u112 112),Z4927,(R (R (R Z809 u79 79) u96 96) u112 112),(R (R (R Z809 u79 79) u96 96) u112 112)⟩,⟨(R u1 Z1666 1),Z5775,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2619,Z7076,Z2619,Z2619⟩⟩,⟨⟨Z293,Z4200,Z293,Z293⟩,⟨(R u28 Z981 28),Z5098,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z1898,Z6713,Z1898,Z1898⟩,⟨(R u57 Z2947 57),Z7293,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z461,(R Z4570 u115 115),Z461,Z461⟩,⟨(R Z1123 u94 94),(R Z5272 u115 115),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u121 Z2121 121),Z6838,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3430,Z7460,Z3430,Z3430⟩⟩,⟨⟨(R Z596 u92 92),Z4774,(R Z596 u92 92),(R Z596 u92 92)⟩,⟨Z1386,(R Z5426 u115 115),Z1386,Z1386⟩,⟨(R u124 Z2284 124),Z6932,(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨Z3707,Z7622,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4012,Z7799,(R u65 Z29 65)⟩,⟨Z864,Z4958,Z864,Z864⟩,⟨(R u36 Z1714 36),Z5824,(R u36 Z1714 36),(R u36 Z1714 36)⟩,⟨(R u36 Z2682 36),(R Z7158 u40 40),(R u36 Z2682 36),(R u36 Z2682 36)⟩⟩,⟨⟨(R u7 Z317 7),Z4272,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1012,(R Z5152 u115 115),Z1012,Z1012⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),Z6746,(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,⟨(R u124 (R u121 Z3047 121) 124),Z7344,(R u124 (R u121 Z3047 121) 124),(R u124 (R u121 Z3047 121) 124)⟩⟩,⟨⟨(R Z491 u66 66),Z4628,(R Z491 u66 66),(R Z491 u66 66)⟩,⟨(R u71 Z1158 71),(R Z5303 u115 115),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2171,Z6866,Z2171,Z2171⟩,⟨Z3491,Z7483,Z3491,Z3491⟩⟩,⟨⟨(R Z646 u79 79),Z4799,(R Z646 u79 79),(R Z646 u79 79)⟩,⟨Z1447,Z5482,Z1447,Z1447⟩,⟨(R Z2347 u125 125),Z6968,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3757,Z7661,Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4079,Z7827,(R u7 (R u1 Z99 1) 7)⟩,⟨Z908,(R Z5036 u112 112),Z908,Z908⟩,⟨(R (R Z1764 u66 66) u100 100),(R Z6273 u40 40),(R (R Z1764 u66 66) u100 100),(R (R Z1764 u66 66) u100 100)⟩,⟨(R (R Z2767 u118 118) u125 125),Z7209,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z340 7),Z4330,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1051,Z5194,Z1051,Z1051⟩,⟨(R u7 Z1992 7),Z6784,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3317,Z7384,Z3317,Z3317⟩⟩,⟨⟨(R Z544 u79 79),(R Z4674 u115 115),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1209,Z5363,Z1209,Z1209⟩,⟨Z2214,Z6886,Z2214,Z2214⟩,⟨Z3531,Z7519,Z3531,Z3531⟩⟩,⟨⟨Z680,Z4860,Z680,Z680⟩,⟨(R u62 Z1509 62),(R (R Z5567 u112 112) u115 115),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R (R (R Z2475 u40 40) u46 46) u64 64),Z7008,(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R (R Z2475 u40 40) u46 46) u64 64)⟩,⟨Z3789,Z7702,Z3789,Z3789⟩⟩⟩,⟨⟨⟨Z194,Z4130,Z7849,Z194⟩,⟨Z954,Z5077,Z954,Z954⟩,⟨(R u36 Z1821 36),Z6521,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R (R (R Z2876 u115 115) u120 120) u127 127),Z7264,(R (R (R Z2876 u115 115) u120 120) u127 127),(R (R (R Z2876 u115 115) u120 120) u127 127)⟩⟩,⟨⟨(R u1 Z398 1),Z4399,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1079,Z5218,Z1079,Z1079⟩,⟨(R (R (R Z2077 u100 100) u112 112) u120 120),Z6809,(R (R (R Z2077 u100 100) u112 112) u120 120),(R (R (R Z2077 u100 100) u112 112) u120 120)⟩,⟨Z3382,Z7421,Z3382,Z3382⟩⟩,⟨⟨(R u28 Z563 28),Z4747,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨Z1313,Z5386,Z1313,Z1313⟩,⟨Z2240,Z6911,Z2240,Z2240⟩,⟨Z3620,Z7587,Z3620,Z3620⟩⟩,⟨⟨(R u7 Z723 7),(R Z4885 u112 112),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1600 u79 79) u96 96),(R Z5738 u115 115),(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨Z2560,Z7038,Z2560,Z2560⟩,⟨Z3835,Z7727,Z3835,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3885,Z7786,(R u1 Z12 1)⟩,⟨(R u1 Z823 1),Z4937,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1680,(R Z5791 u115 115),Z1680,Z1680⟩,⟨Z2626,Z7093,Z2626,Z2626⟩⟩,⟨⟨Z297,Z4223,Z297,Z297⟩,⟨(R u28 Z987 28),Z5109,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z1903,Z6720,Z1903,Z1903⟩,⟨(R u121 Z2961 121),Z7300,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z469,Z4591,Z469,Z469⟩,⟨(R (R Z1128 u94 94) u118 118),Z5279,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u121 Z2128 121),(R Z6851 u40 40),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3446,Z7466,Z3446,Z3446⟩⟩,⟨⟨Z602,Z4778,Z602,Z602⟩,⟨(R (R Z1391 u89 89) u92 92),Z5464,(R (R Z1391 u89 89) u92 92),(R (R Z1391 u89 89) u92 92)⟩,⟨Z2310,Z6938,Z2310,Z2310⟩,⟨Z3713,Z7630,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4024 u112 112),Z7807,(R u65 Z33 65)⟩,⟨Z882,(R Z4974 u115 115),Z882,Z882⟩,⟨(R u36 Z1724 36),(R (R Z5843 u112 112) u115 115),(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨Z2719,Z7173,Z2719,Z2719⟩⟩,⟨⟨(R u71 Z322 71),Z4280,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1020 u92 92),(R Z5160 u115 115),(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),Z6756,(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,⟨(R u128 (R u124 Z3103 124) 128),Z7364,(R u128 (R u124 Z3103 124) 128),(R u128 (R u124 Z3103 124) 128)⟩⟩,⟨⟨Z500,Z4636,Z500,Z500⟩,⟨(R u71 Z1167 71),Z5318,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2187 u110 110) u122 122),Z6870,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨Z3501,Z7488,Z3501,Z3501⟩⟩,⟨⟨(R Z651 u79 79),Z4805,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1464,(R (R Z5489 u112 112) u115 115),Z1464,Z1464⟩,⟨(R u63 Z2404 63),Z6976,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3761,(R Z7673 u40 40),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4092,Z7831,(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z915 u66 66),Z5043,(R Z915 u66 66),(R Z915 u66 66)⟩,⟨(R u36 Z1773 36),(R Z6329 u40 40),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨Z2825,Z7221,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z363 71),Z4336,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1058,Z5200,Z1058,Z1058⟩,⟨(R u7 Z1997 7),(R Z6788 u40 40),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3326,(R Z7388 u40 40),Z3326,Z3326⟩⟩,⟨⟨Z548,Z4680,Z548,Z548⟩,⟨(R Z1231 u120 120),Z5367,(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨Z2222,Z6890,Z2222,Z2222⟩,⟨Z3570,Z7540,Z3570,Z3570⟩⟩,⟨⟨(R (R Z701 u94 94) u110 110),Z4864,(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R u62 (R u32 Z1516 32) 62),(R Z5710 u112 112),(R u62 (R u32 Z1516 32) 62),(R u62 (R u32 Z1516 32) 62)⟩,⟨(R (R (R Z2480 u40 40) u46 46) u64 64),Z7019,(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R Z2480 u40 40) u46 46) u64 64)⟩,⟨Z3806,(R Z7707 u40 40),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4136,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z968 u115 115),(R Z5081 u112 112),(R Z968 u115 115),(R Z968 u115 115)⟩,⟨(R u36 Z1828 36),(R Z6581 u40 40),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R (R u56 (R Z2900 u54 54) 56) u64 64),(R Z7273 u40 40),(R (R u56 (R Z2900 u54 54) 56) u64 64),(R (R u56 (R Z2900 u54 54) 56) u64 64)⟩⟩,⟨⟨(R u65 Z422 65),Z4523,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1087,(R Z5230 u115 115),Z1087,Z1087⟩,⟨(R (R (R Z2081 u100 100) u112 112) u120 120),Z6814,(R (R (R Z2081 u100 100) u112 112) u120 120),(R (R (R Z2081 u100 100) u112 112) u120 120)⟩,⟨Z3388,Z7437,Z3388,Z3388⟩⟩,⟨⟨Z573,Z4754,Z573,Z573⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),Z5393,(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,⟨(R u36 Z2244 36),Z6918,(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨Z3647,Z7601,Z3647,Z3647⟩⟩,⟨⟨(R u32 Z770 32),Z4904,(R u32 Z770 32),(R u32 Z770 32)⟩,⟨(R (R Z1605 u79 79) u127 127),(R Z5754 u112 112),(R (R Z1605 u79 79) u127 127),(R (R Z1605 u79 79) u127 127)⟩,⟨(R Z2585 u54 54),Z7054,(R Z2585 u54 54),(R Z2585 u54 54)⟩,⟨Z3854,Z7770,Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3979,(R Z7790 u40 40),(R u1 Z16 1)⟩,⟨(R u1 Z830 1),Z4943,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u65 Z1695 65),(R Z5798 u112 112),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2638,Z7112,Z2638,Z2638⟩⟩,⟨⟨(R u7 Z305 7),(R Z4234 u115 115),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z997,Z5140,Z997,Z997⟩,⟨Z1914,Z6731,Z1914,Z1914⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7314,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z476,Z4599,Z476,Z476⟩,⟨(R u7 Z1137 7),Z5286,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2145,Z6856,Z2145,Z2145⟩,⟨Z3455,(R Z7474 u40 40),Z3455,Z3455⟩⟩,⟨⟨Z620,Z4788,Z620,Z620⟩,⟨(R u32 (R u28 Z1399 28) 32),(R Z5468 u115 115),(R u32 (R u28 Z1399 28) 32),(R u32 (R u28 Z1399 28) 32)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6943,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3733,Z7641,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4036,Z7812,(R u1 Z38 1)⟩,⟨Z892,Z5017,Z892,Z892⟩,⟨Z1743,(R Z6009 u40 40),Z1743,Z1743⟩,⟨(R (R Z2741 u54 54) u61 61),Z7193,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4288 u112 112),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1025,Z5168,Z1025,Z1025⟩,⟨Z1963,Z6760,Z1963,Z1963⟩,⟨(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64),Z7368,(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨Z518,(R Z4652 u112 112),Z518,Z518⟩,⟨(R u71 Z1174 71),(R Z5322 u115 115),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2193,(R Z6875 u40 40),Z2193,Z2193⟩,⟨Z3517,Z7506,Z3517,Z3517⟩⟩,⟨⟨Z657,Z4809,Z657,Z657⟩,⟨(R Z1472 u61 61),(R Z5499 u115 115),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2423,Z6981,Z2423,Z2423⟩,⟨Z3775,Z7677,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),(R Z4103 u115 115),(R Z7835 u40 40),(R u36 Z159 36)⟩,⟨Z938,Z5063,Z938,Z938⟩,⟨Z1791,Z6345,Z1791,Z1791⟩,⟨(R u56 Z2831 56),Z7239,(R u56 Z2831 56),(R u56 Z2831 56)⟩⟩,⟨⟨(R u71 Z367 71),Z4346,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1070,Z5204,Z1070,Z1070⟩,⟨(R u71 Z2013 71),Z6793,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3353,Z7405,Z3353,Z3353⟩⟩,⟨⟨Z553,Z4734,Z553,Z553⟩,⟨(R u57 Z1239 57),(R Z5375 u112 112),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2228,Z6895,Z2228,Z2228⟩,⟨Z3591,Z7563,Z3591,Z3591⟩⟩,⟨⟨(R u7 Z707 7),(R Z4871 u115 115),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1553,(R Z5718 u112 112),Z1553,Z1553⟩,⟨(R u57 Z2518 57),Z7024,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3826,(R Z7718 u40 40),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4170 u115 115),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u28 Z972 28),Z5088,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R u36 Z1838 36),(R Z6673 u40 40),(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R u57 Z2933 57),Z7279,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R Z436 u89 89),(R Z4535 u115 115),(R Z436 u89 89),(R Z436 u89 89)⟩,⟨(R Z1099 u54 54),Z5260,(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨(R u57 Z2089 57),Z6823,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3415,Z7442,Z3415,Z3415⟩⟩,⟨⟨Z579,Z4760,Z579,Z579⟩,⟨(R u28 Z1346 28),(R Z5403 u115 115),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R u36 Z2251 36),Z6924,(R u36 Z2251 36),(R u36 Z2251 36)⟩,⟨Z3663,Z7606,Z3663,Z3663⟩⟩,⟨⟨Z776,Z4910,Z776,Z776⟩,⟨(R u32 (R u28 Z1612 28) 32),(R Z5761 u112 112),(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩,⟨Z2596,Z7062,Z2596,Z2596⟩,⟨Z3873,Z7774,Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3991,Z7794,(R u65 Z25 65)⟩,⟨(R u65 Z849 65),(R Z4947 u115 115),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1703 65),(R Z5817 u112 112),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u56 (R u36 Z2672 36) 56),Z7139,(R u56 (R u36 Z2672 36) 56),(R u56 (R u36 Z2672 36) 56)⟩⟩,⟨⟨(R u7 Z309 7),Z4256,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1003,Z5148,Z1003,Z1003⟩,⟨Z1922,Z6737,Z1922,Z1922⟩,⟨(R u63 (R u57 Z3031 57) 63),Z7329,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨Z485,(R Z4622 u112 112),Z485,Z485⟩,⟨(R u7 Z1145 7),(R (R Z5293 u112 112) u115 115),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2160,Z6861,Z2160,Z2160⟩,⟨Z3470,(R Z7479 u40 40),Z3470,Z3470⟩⟩,⟨⟨Z631,(R Z4792 u112 112),Z631,Z631⟩,⟨(R u32 (R u28 Z1406 28) 32),Z5475,(R u32 (R u28 Z1406 28) 32),(R u32 (R u28 Z1406 28) 32)⟩,⟨(R (R Z2342 u110 110) u125 125),Z6957,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3739,(R Z7655 u40 40),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4060,(R Z7823 u40 40),(R u1 Z42 1)⟩,⟨Z899,Z5025,Z899,Z899⟩,⟨(R (R Z1760 u66 66) u100 100),Z6145,(R (R Z1760 u66 66) u100 100),(R (R Z1760 u66 66) u100 100)⟩,⟨Z2758,(R Z7197 u40 40),Z2758,Z2758⟩⟩,⟨⟨(R u7 Z335 7),Z4300,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1047,(R Z5178 u115 115),Z1047,Z1047⟩,⟨(R (R Z1975 u110 110) u118 118),Z6773,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7373,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z535,(R (R Z4656 u112 112) u115 115),Z535,Z535⟩,⟨(R u56 Z1195 56),Z5332,(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨Z2204,Z6879,Z2204,Z2204⟩,⟨Z3524,Z7514,Z3524,Z3524⟩⟩,⟨⟨(R Z676 u46 46),(R Z4852 u112 112),(R Z676 u46 46),(R Z676 u46 46)⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5546 u115 115),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R (R (R Z2451 u79 79) u112 112) u127 127),Z7002,(R (R (R Z2451 u79 79) u112 112) u127 127),(R (R (R Z2451 u79 79) u112 112) u127 127)⟩,⟨Z3782,Z7697,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4123,(R Z7845 u40 40),(R Z188 u66 66)⟩,⟨Z943,(R Z5068 u115 115),Z943,Z943⟩,⟨(R (R Z1815 u100 100) u115 115),Z6469,(R (R Z1815 u100 100) u115 115),(R (R Z1815 u100 100) u115 115)⟩,⟨(R (R (R Z2872 u115 115) u120 120) u127 127),Z7259,(R (R (R Z2872 u115 115) u120 120) u127 127),(R (R (R Z2872 u115 115) u120 120) u127 127)⟩⟩,⟨⟨Z386,Z4387,Z386,Z386⟩,⟨Z1075,Z5213,Z1075,Z1075⟩,⟨(R u71 Z2021 71),Z6802,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3373,Z7414,Z3373,Z3373⟩⟩,⟨⟨(R u28 Z558 28),Z4742,(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R u28 Z1290 28),Z5382,(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2236,Z6899,Z2236,Z2236⟩,⟨Z3596,Z7579,Z3596,Z3596⟩⟩,⟨⟨(R u7 Z716 7),(R Z4878 u115 115),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u63 (R u32 Z1560 32) 63),Z5728,(R u63 (R u32 Z1560 32) 63),(R u63 (R u32 Z1560 32) 63)⟩,⟨(R u121 Z2542 121),(R Z7028 u40 40),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3830,Z7722,Z3830,Z3830⟩⟩⟩,⟨⟨⟨Z269,Z4191,Z269,Z269⟩,⟨Z977,Z5094,Z977,Z977⟩,⟨Z1893,Z6689,Z1893,Z1893⟩,⟨(R u57 Z2940 57),Z7287,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z452,Z4556,Z452,Z452⟩,⟨Z1103,Z5268,Z1103,Z1103⟩,⟨(R u121 Z2112 121),(R Z6834 u40 40),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3424,(R Z7456 u40 40),Z3424,Z3424⟩⟩,⟨⟨Z587,Z4764,Z587,Z587⟩,⟨(R u28 Z1351 28),Z5422,(R u28 Z1351 28),(R u28 Z1351 28)⟩,⟨(R u36 Z2260 36),Z6928,(R u36 Z2260 36),(R u36 Z2260 36)⟩,⟨Z3674,(R Z7618 u40 40),Z3674,Z3674⟩⟩,⟨⟨(R (R Z805 u79 79) u96 96),(R Z4914 u112 112),(R (R Z805 u79 79) u96 96),(R (R Z805 u79 79) u96 96)⟩,⟨(R u32 (R u28 Z1623 28) 32),(R Z5768 u112 112),(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,⟨(R Z2610 u122 122),Z7071,(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3877,Z7778,Z3877,Z3877⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3882,Z7783,(R u1 Z5 1)⟩,⟨Z811,Z4931,Z811,Z811⟩,⟨(R u1 Z1672 1),(R Z5779 u115 115),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2620,Z7078,Z2620,Z2620⟩⟩,⟨⟨(R Z294 u66 66),Z4211,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨Z982,Z5105,Z982,Z982⟩,⟨Z1899,Z6715,Z1899,Z1899⟩,⟨(R (R u57 Z2948 57) u61 61),Z7296,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨Z462,(R Z4571 u115 115),Z462,Z462⟩,⟨(R (R Z1124 u94 94) u118 118),Z5273,(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R u121 Z2123 121),Z6848,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3441,Z7461,Z3441,Z3441⟩⟩,⟨⟨(R Z597 u92 92),Z4775,(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R (R Z1388 u89 89) u92 92),Z5454,(R (R Z1388 u89 89) u92 92),(R (R Z1388 u89 89) u92 92)⟩,⟨(R (R Z2290 u100 100) u112 112),Z6934,(R (R Z2290 u100 100) u112 112),(R (R Z2290 u100 100) u112 112)⟩,⟨Z3708,(R Z7623 u40 40),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4020,Z7801,(R u65 Z30 65)⟩,⟨Z875,(R Z4959 u112 112),Z875,Z875⟩,⟨(R u36 Z1715 36),(R Z5828 u115 115),(R u36 Z1715 36),(R u36 Z1715 36)⟩,⟨(R u56 (R u36 Z2685 36) 56),Z7159,(R u56 (R u36 Z2685 36) 56),(R u56 (R u36 Z2685 36) 56)⟩⟩,⟨⟨(R u71 Z318 71),Z4274,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1015,Z5153,Z1015,Z1015⟩,⟨(R (R Z1946 u40 40) u46 46),Z6749,(R (R Z1946 u40 40) u46 46),(R (R Z1946 u40 40) u46 46)⟩,⟨(R u124 (R u121 Z3048 121) 124),Z7347,(R u124 (R u121 Z3048 121) 124),(R u124 (R u121 Z3048 121) 124)⟩⟩,⟨⟨(R Z492 u66 66),(R Z4631 u115 115),(R Z492 u66 66),(R Z492 u66 66)⟩,⟨(R u71 Z1161 71),Z5313,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2177,Z6867,Z2177,Z2177⟩,⟨Z3495,Z7484,Z3495,Z3495⟩⟩,⟨⟨(R Z647 u79 79),Z4802,(R Z647 u79 79),(R Z647 u79 79)⟩,⟨Z1450,(R Z5483 u115 115),Z1450,Z1450⟩,⟨Z2401,Z6969,Z2401,Z2401⟩,⟨Z3758,Z7663,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4084,Z7828,(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z911 u66 66),(R (R Z5037 u112 112) u115 115),(R Z911 u66 66),(R Z911 u66 66)⟩,⟨Z1765,Z6289,Z1765,Z1765⟩,⟨(R (R Z2769 u118 118) u125 125),Z7213,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z342 7),Z4332,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1053,Z5197,Z1053,Z1053⟩,⟨(R u7 Z1993 7),Z6785,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3319,Z7385,Z3319,Z3319⟩⟩,⟨⟨(R Z545 u79 79),(R Z4675 u115 115),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1220,Z5364,Z1220,Z1220⟩,⟨Z2217,Z6887,Z2217,Z2217⟩,⟨Z3533,Z7520,Z3533,Z3533⟩⟩,⟨⟨Z683,(R Z4861 u112 112),Z683,Z683⟩,⟨(R u62 Z1510 62),(R Z5572 u115 115),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R (R Z2477 u46 46) u64 64),Z7010,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3801,Z7703,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4131,Z7850,(R u7 (R u1 Z195 1) 7)⟩,⟨Z964,Z5078,Z964,Z964⟩,⟨(R u36 Z1822 36),Z6525,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R (R Z2877 u115 115) u127 127),Z7266,(R (R Z2877 u115 115) u127 127),(R (R Z2877 u115 115) u127 127)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4403 u115 115),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1081,Z5224,Z1081,Z1081⟩,⟨(R (R Z2078 u100 100) u112 112),Z6811,(R (R Z2078 u100 100) u112 112),(R (R Z2078 u100 100) u112 112)⟩,⟨Z3384,Z7428,Z3384,Z3384⟩⟩,⟨⟨Z564,Z4751,Z564,Z564⟩,⟨(R (R (R (R Z1336 u89 89) u92 92) u94 94) u122 122),(R Z5390 u112 112),(R (R (R (R Z1336 u89 89) u92 92) u94 94) u122 122),(R (R (R (R Z1336 u89 89) u92 92) u94 94) u122 122)⟩,⟨Z2241,(R Z6912 u40 40),Z2241,Z2241⟩,⟨Z3627,Z7597,Z3627,Z3627⟩⟩,⟨⟨(R u7 Z725 7),(R Z4889 u115 115),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R (R Z1602 u79 79) u96 96) u127 127),Z5739,(R (R (R Z1602 u79 79) u96 96) u127 127),(R (R (R Z1602 u79 79) u96 96) u127 127)⟩,⟨Z2576,Z7044,Z2576,Z2576⟩,⟨Z3837,Z7729,Z3837,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3886,(R Z7787 u40 40),(R u1 Z13 1)⟩,⟨(R u1 Z825 1),Z4938,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u65 Z1689 65),Z5792,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2632,Z7096,Z2632,Z2632⟩⟩,⟨⟨(R Z298 u66 66),(R Z4226 u112 112),(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R u28 Z988 28),(R Z5110 u115 115),(R u28 Z988 28),(R u28 Z988 28)⟩,⟨Z1905,Z6725,Z1905,Z1905⟩,⟨(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125),Z7301,(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125),(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125)⟩⟩,⟨⟨Z470,(R Z4594 u112 112),Z470,Z470⟩,⟨Z1129,(R Z5280 u115 115),Z1129,Z1129⟩,⟨Z2131,Z6852,Z2131,Z2131⟩,⟨Z3447,Z7468,Z3447,Z3447⟩⟩,⟨⟨Z609,Z4780,Z609,Z609⟩,⟨(R Z1393 u89 89),Z5465,(R Z1393 u89 89),(R Z1393 u89 89)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6939,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3716,Z7631,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4028,(R Z7808 u40 40),(R (R u65 Z34 65) u66 66)⟩,⟨Z885,Z5013,Z885,Z885⟩,⟨(R u36 Z1726 36),(R Z5853 u115 115),(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨Z2732,Z7179,Z2732,Z2732⟩⟩,⟨⟨(R u71 Z325 71),Z4283,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1021 u92 92),(R Z5165 u112 112),(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨Z1951,Z6757,Z1951,Z1951⟩,⟨(R u124 Z3105 124),(R Z7365 u40 40),(R u124 Z3105 124),(R u124 Z3105 124)⟩⟩,⟨⟨Z514,(R Z4649 u112 112),Z514,Z514⟩,⟨(R u71 Z1169 71),Z5319,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z2188 u110 110) u122 122),Z6871,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨Z3503,Z7490,Z3503,Z3503⟩⟩,⟨⟨Z652,(R Z4806 u112 112),Z652,Z652⟩,⟨(R Z1469 u61 61),(R Z5490 u112 112),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R u63 Z2407 63),Z6978,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3762,Z7674,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4095 u112 112),Z7832,(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z916 u66 66),(R Z5047 u115 115),(R Z916 u66 66),(R Z916 u66 66)⟩,⟨Z1776,Z6333,Z1776,Z1776⟩,⟨(R u56 Z2826 56),Z7223,(R u56 Z2826 56),(R u56 Z2826 56)⟩⟩,⟨⟨(R u71 Z364 71),Z4339,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1060,(R Z5201 u112 112),Z1060,Z1060⟩,⟨(R u71 Z2007 71),Z6789,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3335,(R Z7390 u40 40),Z3335,Z3335⟩⟩,⟨⟨(R u28 Z549 28),(R Z4695 u115 115),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R (R Z1232 u96 96) u120 120),(R Z5368 u115 115),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨Z2224,Z6892,Z2224,Z2224⟩,⟨Z3581,Z7542,Z3581,Z3581⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z4868,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R u62 Z1518 62),(R Z5712 u115 115),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨Z2507,Z7021,Z2507,Z2507⟩,⟨Z3808,Z7708,Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4162 u112 112),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z969 u115 115),Z5082,(R Z969 u115 115),(R Z969 u115 115)⟩,⟨(R u36 Z1832 36),Z6589,(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R (R u56 (R (R Z2902 u40 40) u54 54) 56) u64 64),Z7276,(R (R u56 (R (R Z2902 u40 40) u54 54) 56) u64 64),(R (R u56 (R (R Z2902 u40 40) u54 54) 56) u64 64)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4527 u112 112),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1088,Z5231,Z1088,Z1088⟩,⟨(R (R (R Z2082 u100 100) u112 112) u120 120),Z6815,(R (R (R Z2082 u100 100) u112 112) u120 120),(R (R (R Z2082 u100 100) u112 112) u120 120)⟩,⟨Z3390,Z7438,Z3390,Z3390⟩⟩,⟨⟨Z574,Z4757,Z574,Z574⟩,⟨Z1341,(R Z5397 u112 112),Z1341,Z1341⟩,⟨Z2246,Z6920,Z2246,Z2246⟩,⟨Z3649,Z7602,Z3649,Z3649⟩⟩,⟨⟨Z771,Z4905,Z771,Z771⟩,⟨(R u32 (R u28 Z1607 28) 32),Z5755,(R u32 (R u28 Z1607 28) 32),(R u32 (R u28 Z1607 28) 32)⟩,⟨(R Z2586 u54 54),Z7059,(R Z2586 u54 54),(R Z2586 u54 54)⟩,⟨Z3861,(R Z7771 u40 40),Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3980,Z7791,(R u1 Z17 1)⟩,⟨(R u65 Z840 65),Z4944,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1698 65),(R Z5802 u115 115),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2666,Z7116,Z2666,Z2666⟩⟩,⟨⟨(R u7 Z306 7),(R Z4235 u115 115),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z999,(R Z5141 u112 112),Z999,Z999⟩,⟨Z1919,Z6732,Z1919,Z1919⟩,⟨Z3018,Z7323,Z3018,Z3018⟩⟩,⟨⟨Z478,Z4600,Z478,Z478⟩,⟨(R u7 Z1139 7),(R Z5287 u115 115),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2151,Z6857,Z2151,Z2151⟩,⟨Z3456,Z7475,Z3456,Z3456⟩⟩,⟨⟨Z621,Z4789,Z621,Z621⟩,⟨(R u32 (R u28 Z1400 28) 32),Z5469,(R u32 (R u28 Z1400 28) 32),(R u32 (R u28 Z1400 28) 32)⟩,⟨(R Z2321 u61 61),Z6945,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3735,Z7652,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4051,Z7813,(R u1 Z39 1)⟩,⟨Z894,(R Z5022 u112 112),Z894,Z894⟩,⟨Z1744,Z6037,Z1744,Z1744⟩,⟨(R (R Z2743 u54 54) u61 61),Z7194,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z332 71),Z4292,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1032,(R Z5172 u112 112),Z1032,Z1032⟩,⟨(R (R Z1971 u110 110) u118 118),Z6761,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨(R u63 Z3228 63),Z7369,(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨Z519,(R (R Z4653 u112 112) u115 115),Z519,Z519⟩,⟨(R u71 Z1175 71),Z5323,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2194,(R Z6876 u40 40),Z2194,Z2194⟩,⟨Z3519,(R Z7507 u40 40),Z3519,Z3519⟩⟩,⟨⟨Z663,(R Z4821 u115 115),Z663,Z663⟩,⟨Z1487,Z5532,Z1487,Z1487⟩,⟨Z2438,Z6986,Z2438,Z2438⟩,⟨Z3776,(R Z7678 u40 40),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z4106,(R Z7836 u40 40),(R u36 Z161 36)⟩,⟨Z940,Z5064,Z940,Z940⟩,⟨Z1802,Z6413,Z1802,Z1802⟩,⟨(R u63 Z2836 63),Z7242,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4350 u115 115),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1072,Z5208,Z1072,Z1072⟩,⟨(R u71 Z2016 71),Z6795,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3355,Z7407,Z3355,Z3355⟩⟩,⟨⟨(R u28 Z554 28),Z4735,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R u57 Z1242 57),Z5376,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2232,(R Z6896 u40 40),Z2232,Z2232⟩,⟨Z3593,Z7566,Z3593,Z3593⟩⟩,⟨⟨(R u7 Z710 7),Z4872,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u32 Z1554 32),Z5719,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R u57 Z2521 57),Z7025,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3827,Z7719,Z3827,Z3827⟩⟩⟩,⟨⟨⟨Z247,(R Z4171 u115 115),Z247,Z247⟩,⟨Z973,Z5091,Z973,Z973⟩,⟨(R (R u36 Z1844 36) u40 40),(R Z6677 u40 40),(R (R u36 Z1844 36) u40 40),(R (R u36 Z1844 36) u40 40)⟩,⟨(R u57 Z2935 57),Z7281,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨Z440,(R Z4536 u115 115),Z440,Z440⟩,⟨(R Z1100 u54 54),(R Z5261 u112 112),(R Z1100 u54 54),(R Z1100 u54 54)⟩,⟨(R u57 Z2091 57),Z6825,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3417,Z7453,Z3417,Z3417⟩⟩,⟨⟨Z581,(R Z4761 u112 112),Z581,Z581⟩,⟨(R u28 Z1347 28),Z5404,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R u36 Z2253 36),Z6925,(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z3665,(R Z7613 u40 40),Z3665,Z3665⟩⟩,⟨⟨(R u32 Z777 32),Z4911,(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R u32 Z1614 32),Z5762,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2602,Z7064,Z2602,Z2602⟩,⟨Z3874,Z7775,Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3992,Z7795,(R u65 Z26 65)⟩,⟨(R u65 Z853 65),Z4948,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u65 Z1704 65),(R (R Z5818 u112 112) u115 115),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u56 Z2673 56),Z7146,(R u56 Z2673 56),(R u56 Z2673 56)⟩⟩,⟨⟨(R u7 Z314 7),Z4259,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1006,Z5149,Z1006,Z1006⟩,⟨Z1923,Z6739,Z1923,Z1923⟩,⟨(R u57 Z3032 57),Z7334,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R Z487 u66 66),(R Z4623 u112 112),(R Z487 u66 66),(R Z487 u66 66)⟩,⟨(R u7 Z1146 7),(R Z5294 u112 112),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2161 u46 46),Z6863,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3471,(R Z7480 u40 40),Z3471,Z3471⟩⟩,⟨⟨Z632,Z4793,Z632,Z632⟩,⟨(R u28 Z1408 28),(R Z5476 u115 115),(R u28 Z1408 28),(R u28 Z1408 28)⟩,⟨(R (R Z2344 u110 110) u125 125),Z6960,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3741,Z7656,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4063,(R Z7824 u40 40),(R u1 Z43 1)⟩,⟨Z901,(R Z5029 u112 112),Z901,Z901⟩,⟨(R (R Z1761 u66 66) u100 100),Z6197,(R (R Z1761 u66 66) u100 100),(R (R Z1761 u66 66) u100 100)⟩,⟨Z2761,Z7198,Z2761,Z2761⟩⟩,⟨⟨(R u7 Z336 7),Z4315,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1048,Z5179,Z1048,Z1048⟩,⟨(R (R Z1976 u110 110) u118 118),(R Z6774 u40 40),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7377,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z540 u79 79),(R Z4658 u112 112),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R u32 Z1196 32),(R Z5333 u112 112),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z2207,Z6883,Z2207,Z2207⟩,⟨Z3527,Z7516,Z3527,Z3527⟩⟩,⟨⟨(R Z677 u46 46),Z4853,(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R (R (R Z1498 u89 89) u94 94) u125 125),Z5547,(R (R (R Z1498 u89 89) u94 94) u125 125),(R (R (R Z1498 u89 89) u94 94) u125 125)⟩,⟨(R (R (R Z2452 u79 79) u112 112) u127 127),Z7003,(R (R (R Z2452 u79 79) u112 112) u127 127),(R (R (R Z2452 u79 79) u112 112) u127 127)⟩,⟨Z3783,Z7698,Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u100 100),Z4124,(R Z7846 u40 40),(R (R Z189 u66 66) u100 100)⟩,⟨Z944,Z5069,Z944,Z944⟩,⟨(R (R Z1816 u100 100) u115 115),Z6509,(R (R Z1816 u100 100) u115 115),(R (R Z1816 u100 100) u115 115)⟩,⟨(R (R (R Z2873 u115 115) u120 120) u127 127),Z7261,(R (R (R Z2873 u115 115) u120 120) u127 127),(R (R (R Z2873 u115 115) u120 120) u127 127)⟩⟩,⟨⟨Z387,Z4391,Z387,Z387⟩,⟨Z1076,Z5214,Z1076,Z1076⟩,⟨(R u71 Z2022 71),Z6803,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3375,Z7417,Z3375,Z3375⟩⟩,⟨⟨(R u28 Z560 28),Z4743,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R u28 Z1291 28),(R Z5383 u112 112),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2237,Z6900,Z2237,Z2237⟩,⟨Z3613,Z7582,Z3613,Z3613⟩⟩,⟨⟨(R u7 Z719 7),Z4879,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u63 (R u32 Z1563 32) 63),(R Z5732 u112 112),(R u63 (R u32 Z1563 32) 63),(R u63 (R u32 Z1563 32) 63)⟩,⟨(R u121 Z2550 121),(R Z7029 u40 40),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3831,(R Z7723 u40 40),Z3831,Z3831⟩⟩⟩,⟨⟨⟨Z287,Z4192,Z287,Z287⟩,⟨(R u28 Z978 28),(R Z5095 u112 112),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z1894,Z6701,Z1894,Z1894⟩,⟨(R u57 Z2941 57),Z7288,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z453,Z4559,Z453,Z453⟩,⟨Z1105,Z5269,Z1105,Z1105⟩,⟨(R u121 Z2115 121),Z6835,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3425,Z7457,Z3425,Z3425⟩⟩,⟨⟨Z590,Z4768,Z590,Z590⟩,⟨Z1358,Z5423,Z1358,Z1358⟩,⟨(R u124 Z2271 124),Z6929,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨Z3675,Z7619,Z3675,Z3675⟩⟩,⟨⟨(R (R Z806 u79 79) u112 112),Z4917,(R (R Z806 u79 79) u112 112),(R (R Z806 u79 79) u112 112)⟩,⟨(R (R u32 Z1630 32) u64 64),(R (R Z5769 u112 112) u115 115),(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨(R (R Z2611 u118 118) u122 122),Z7073,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,⟨Z3878,Z7779,Z3878,Z3878⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3883,Z7784,(R u1 Z6 1)⟩,⟨(R u1 Z814 1),(R Z4932 u115 115),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u1 Z1674 1),(R Z5789 u112 112),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2622,Z7080,Z2622,Z2622⟩⟩,⟨⟨(R Z295 u66 66),Z4219,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R u28 Z984 28),Z5107,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z1900,Z6716,Z1900,Z1900⟩,⟨(R u121 Z2955 121),Z7298,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z463,(R Z4572 u115 115),Z463,Z463⟩,⟨(R (R Z1126 u94 94) u118 118),Z5277,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u121 Z2125 121),Z6849,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3443,Z7462,Z3443,Z3443⟩⟩,⟨⟨(R Z598 u92 92),Z4776,(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R (R Z1389 u89 89) u92 92),Z5456,(R (R Z1389 u89 89) u92 92),(R (R Z1389 u89 89) u92 92)⟩,⟨Z2295,Z6935,Z2295,Z2295⟩,⟨Z3710,(R Z7625 u40 40),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4022 u112 112),(R Z7803 u40 40),(R u65 Z31 65)⟩,⟨Z877,Z4960,Z877,Z877⟩,⟨Z1717,(R (R Z5838 u112 112) u115 115),Z1717,Z1717⟩,⟨(R u124 Z2707 124),(R Z7163 u40 40),(R u124 Z2707 124),(R u124 Z2707 124)⟩⟩,⟨⟨(R u71 Z319 71),Z4276,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1017 u92 92),(R Z5158 u112 112),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),Z6751,(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,⟨(R u121 Z3060 121),(R Z7348 u40 40),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z493,(R Z4632 u115 115),Z493,Z493⟩,⟨(R u71 Z1163 71),Z5316,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z2183 u110 110) u122 122),Z6868,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨Z3498,Z7485,Z3498,Z3498⟩⟩,⟨⟨(R Z649 u79 79),Z4803,(R Z649 u79 79),(R Z649 u79 79)⟩,⟨Z1455,Z5484,Z1455,Z1455⟩,⟨Z2402,Z6973,Z2402,Z2402⟩,⟨Z3759,Z7667,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4087,Z7829,(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z913 u66 66),(R Z5038 u112 112),(R Z913 u66 66),(R Z913 u66 66)⟩,⟨(R u36 Z1768 36),Z6321,(R u36 Z1768 36),(R u36 Z1768 36)⟩,⟨(R (R Z2770 u118 118) u125 125),Z7218,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z361 71),Z4334,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1054,Z5198,Z1054,Z1054⟩,⟨(R u7 Z1995 7),Z6786,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3321,Z7386,Z3321,Z3321⟩⟩,⟨⟨Z546,(R Z4676 u115 115),Z546,Z546⟩,⟨(R Z1229 u96 96),Z5365,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2219,Z6888,Z2219,Z2219⟩,⟨Z3534,Z7533,Z3534,Z3534⟩⟩,⟨⟨Z689,Z4862,Z689,Z689⟩,⟨(R u62 (R u32 Z1513 32) 62),Z5708,(R u62 (R u32 Z1513 32) 62),(R u62 (R u32 Z1513 32) 62)⟩,⟨(R (R (R Z2478 u40 40) u46 46) u64 64),Z7012,(R (R (R Z2478 u40 40) u46 46) u64 64),(R (R (R Z2478 u40 40) u46 46) u64 64)⟩,⟨Z3803,Z7704,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4132,Z7852,(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z966 u115 115),Z5079,(R Z966 u115 115),(R Z966 u115 115)⟩,⟨(R u36 Z1826 36),Z6529,(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨(R u56 Z2885 56),(R Z7267 u40 40),(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨(R u65 Z415 65),Z4407,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1082,Z5225,Z1082,Z1082⟩,⟨(R (R Z2079 u100 100) u120 120),Z6812,(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,⟨Z3385,Z7435,Z3385,Z3385⟩⟩,⟨⟨(R u28 Z565 28),Z4752,(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R (R (R (R Z1337 u89 89) u92 92) u94 94) u122 122),Z5391,(R (R (R (R Z1337 u89 89) u92 92) u94 94) u122 122),(R (R (R (R Z1337 u89 89) u92 92) u94 94) u122 122)⟩,⟨Z2242,Z6916,Z2242,Z2242⟩,⟨Z3644,Z7598,Z3644,Z3644⟩⟩,⟨⟨Z758,Z4890,Z758,Z758⟩,⟨(R (R (R Z1603 u79 79) u96 96) u127 127),(R Z5743 u115 115),(R (R (R Z1603 u79 79) u96 96) u127 127),(R (R (R Z1603 u79 79) u96 96) u127 127)⟩,⟨(R Z2581 u54 54),Z7047,(R Z2581 u54 54),(R Z2581 u54 54)⟩,⟨Z3839,Z7730,Z3839,Z3839⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z3955 u115 115),(R Z7788 u40 40),(R u1 Z14 1)⟩,⟨(R u1 Z827 1),Z4941,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u65 Z1692 65),(R Z5796 u112 112),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2634,Z7101,Z2634,Z2634⟩⟩,⟨⟨(R u7 Z302 7),(R Z4227 u112 112),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z989,Z5111,Z989,Z989⟩,⟨Z1908,(R Z6726 u40 40),Z1908,Z1908⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7302 u40 40),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z472,(R Z4595 u112 112),Z472,Z472⟩,⟨(R u7 Z1132 7),Z5281,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2136,Z6853,Z2136,Z2136⟩,⟨Z3451,(R Z7469 u40 40),Z3451,Z3451⟩⟩,⟨⟨Z611,Z4784,Z611,Z611⟩,⟨(R u32 (R u28 Z1395 28) 32),(R Z5466 u112 112),(R u32 (R u28 Z1395 28) 32),(R u32 (R u28 Z1395 28) 32)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6940,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3719,Z7637,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4030 u115 115),(R Z7809 u40 40),(R u1 Z36 1)⟩,⟨Z888,Z5015,Z888,Z888⟩,⟨(R u36 Z1727 36),Z5985,(R u36 Z1727 36),(R u36 Z1727 36)⟩,⟨Z2735,Z7182,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z326 71),Z4284,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1022 u92 92),Z5166,(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨Z1954,Z6758,Z1954,Z1954⟩,⟨(R u128 (R u124 Z3114 124) 128),Z7366,(R u128 (R u124 Z3114 124) 128),(R u128 (R u124 Z3114 124) 128)⟩⟩,⟨⟨Z515,(R Z4650 u112 112),Z515,Z515⟩,⟨(R u71 Z1171 71),(R Z5320 u112 112),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2189,Z6873,Z2189,Z2189⟩,⟨Z3505,Z7495,Z3505,Z3505⟩⟩,⟨⟨Z653,Z4807,Z653,Z653⟩,⟨(R Z1470 u61 61),(R Z5494 u115 115),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R u63 Z2413 63),Z6979,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3763,Z7675,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4096 u112 112),(R Z7833 u40 40),(R u71 (R u65 Z127 65) 71)⟩,⟨Z917,Z5057,Z917,Z917⟩,⟨Z1777,Z6337,Z1777,Z1777⟩,⟨(R u63 (R u56 Z2827 56) 63),Z7225,(R u63 (R u56 Z2827 56) 63),(R u63 (R u56 Z2827 56) 63)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4342 u112 112),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1064,Z5202,Z1064,Z1064⟩,⟨(R u71 Z2010 71),Z6790,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3351,(R Z7391 u40 40),Z3351,Z3351⟩⟩,⟨⟨Z551,(R Z4696 u115 115),Z551,Z551⟩,⟨(R (R Z1233 u96 96) u120 120),Z5373,(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨Z2225,Z6893,Z2225,Z2225⟩,⟨Z3585,Z7546,Z3585,Z3585⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z4869 u112 112),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R u62 Z1519 62),Z5713,(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R u57 Z2509 57),(R Z7022 u40 40),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3809,Z7712,Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4163 u112 112),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z970,(R Z5083 u115 115),Z970,Z970⟩,⟨(R u36 Z1833 36),(R Z6633 u40 40),(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R (R u56 (R Z2903 u40 40) 56) u64 64),Z7277,(R (R u56 (R Z2903 u40 40) 56) u64 64),(R (R u56 (R Z2903 u40 40) 56) u64 64)⟩⟩,⟨⟨(R u65 Z428 65),Z4531,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1090,Z5258,Z1090,Z1090⟩,⟨Z2083,Z6816,Z2083,Z2083⟩,⟨Z3412,Z7440,Z3412,Z3412⟩⟩,⟨⟨Z576,Z4758,Z576,Z576⟩,⟨(R u28 Z1343 28),(R (R Z5398 u112 112) u115 115),(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨(R u36 Z2247 36),Z6921,(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨Z3651,Z7603,Z3651,Z3651⟩⟩,⟨⟨(R u32 Z772 32),Z4906,(R u32 Z772 32),(R u32 Z772 32)⟩,⟨(R u32 Z1609 32),(R Z5756 u115 115),(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨Z2589,Z7060,Z2589,Z2589⟩,⟨Z3866,Z7772,Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3988,Z7792,(R u1 Z18 1)⟩,⟨(R u65 Z843 65),(R Z4945 u112 112),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1700 65),Z5803,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u56 Z2667 56),Z7122,(R u56 Z2667 56),(R u56 Z2667 56)⟩⟩,⟨⟨(R u7 Z307 7),Z4254,(R u7 Z307 7),(R u7 Z307 7)⟩,⟨Z1000,Z5142,Z1000,Z1000⟩,⟨Z1920,Z6733,Z1920,Z1920⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7326,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z479,(R Z4603 u115 115),Z479,Z479⟩,⟨(R u7 Z1141 7),Z5288,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2157 u46 46),(R Z6858 u40 40),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3458,Z7476,Z3458,Z3458⟩⟩,⟨⟨Z623,Z4790,Z623,Z623⟩,⟨(R u28 Z1402 28),Z5473,(R u28 Z1402 28),(R u28 Z1402 28)⟩,⟨Z2336,Z6953,Z2336,Z2336⟩,⟨Z3737,Z7653,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4052,Z7815,(R u1 Z40 1)⟩,⟨Z895,Z5023,Z895,Z895⟩,⟨Z1746,Z6041,Z1746,Z1746⟩,⟨(R (R Z2744 u54 54) u61 61),Z7195,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R Z4294 u115 115),(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨Z1044,(R (R Z5173 u112 112) u115 115),Z1044,Z1044⟩,⟨(R Z1973 u118 118),Z6762,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u63 Z3229 63),Z7371,(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨Z522,(R (R Z4654 u112 112) u115 115),Z522,Z522⟩,⟨Z1182,Z5330,Z1182,Z1182⟩,⟨Z2196,(R Z6877 u40 40),Z2196,Z2196⟩,⟨Z3521,Z7508,Z3521,Z3521⟩⟩,⟨⟨Z673,Z4849,Z673,Z673⟩,⟨(R (R (R Z1495 u89 89) u94 94) u125 125),Z5536,(R (R (R Z1495 u89 89) u94 94) u125 125),(R (R (R Z1495 u89 89) u94 94) u125 125)⟩,⟨(R (R Z2449 u79 79) u112 112),Z6988,(R (R Z2449 u79 79) u112 112),(R (R Z2449 u79 79) u112 112)⟩,⟨Z3778,(R Z7679 u40 40),Z3778,Z3778⟩⟩⟩,⟨⟨⟨Z162,Z4107,(R Z7843 u40 40),Z162⟩,⟨Z941,Z5065,Z941,Z941⟩,⟨(R Z1813 u100 100),Z6425,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2838,Z7244,Z2838,Z2838⟩⟩,⟨⟨(R u71 Z369 71),Z4355,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1073,Z5211,Z1073,Z1073⟩,⟨(R u71 Z2018 71),Z6798,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3357,Z7409,Z3357,Z3357⟩⟩,⟨⟨Z555,Z4736,Z555,Z555⟩,⟨(R u57 Z1248 57),(R Z5377 u115 115),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2233,Z6897,Z2233,Z2233⟩,⟨Z3594,Z7572,Z3594,Z3594⟩⟩,⟨⟨(R u7 Z713 7),(R Z4876 u112 112),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u63 (R u32 Z1557 32) 63),Z5721,(R u63 (R u32 Z1557 32) 63),(R u63 (R u32 Z1557 32) 63)⟩,⟨(R u121 Z2538 121),Z7026,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3828,Z7720,Z3828,Z3828⟩⟩⟩,⟨⟨⟨Z267,(R Z4172 u115 115),Z267,Z267⟩,⟨(R u28 Z975 28),Z5092,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z1871,(R Z6681 u40 40),Z1871,Z1871⟩,⟨(R u57 Z2936 57),(R Z7283 u40 40),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z441,Z4539,Z441,Z441⟩,⟨(R Z1101 u54 54),Z5262,(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨(R u57 Z2095 57),Z6830,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3418,Z7454,Z3418,Z3418⟩⟩,⟨⟨Z583,Z4762,Z583,Z583⟩,⟨(R u28 Z1349 28),(R Z5408 u115 115),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2255,Z6926,Z2255,Z2255⟩,⟨Z3670,Z7614,Z3670,Z3670⟩⟩,⟨⟨Z780,Z4912,Z780,Z780⟩,⟨(R u32 (R u28 Z1617 28) 32),(R Z5763 u115 115),(R u32 (R u28 Z1617 28) 32),(R u32 (R u28 Z1617 28) 32)⟩,⟨(R (R Z2607 u118 118) u122 122),Z7066,(R (R Z2607 u118 118) u122 122),(R (R Z2607 u118 118) u122 122)⟩,⟨Z3875,Z7776,Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3996,Z7796,(R u65 Z27 65)⟩,⟨(R u65 Z856 65),Z4952,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1706,(R Z5819 u112 112),Z1706,Z1706⟩,⟨(R u56 (R u36 Z2678 36) 56),(R Z7147 u40 40),(R u56 (R u36 Z2678 36) 56),(R u56 (R u36 Z2678 36) 56)⟩⟩,⟨⟨(R u7 Z315 7),Z4260,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1008,(R Z5150 u112 112),Z1008,Z1008⟩,⟨Z1924,Z6742,Z1924,Z1924⟩,⟨(R u57 Z3033 57),Z7337,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z488 u66 66),(R Z4624 u112 112),(R Z488 u66 66),(R Z488 u66 66)⟩,⟨(R u7 Z1148 7),(R Z5298 u115 115),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2162 u46 46),(R Z6864 u40 40),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3472,(R Z7481 u40 40),Z3472,Z3472⟩⟩,⟨⟨Z635,(R Z4794 u115 115),Z635,Z635⟩,⟨(R u32 (R u28 Z1411 28) 32),Z5477,(R u32 (R u28 Z1411 28) 32),(R u32 (R u28 Z1411 28) 32)⟩,⟨(R (R Z2345 u110 110) u125 125),Z6962,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3754,Z7658,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4067,(R Z7825 u40 40),(R u1 Z44 1)⟩,⟨Z903,(R Z5031 u115 115),Z903,Z903⟩,⟨(R (R Z1762 u66 66) u100 100),Z6209,(R (R Z1762 u66 66) u100 100),(R (R Z1762 u66 66) u100 100)⟩,⟨Z2764,Z7199,Z2764,Z2764⟩⟩,⟨⟨(R u7 Z337 7),Z4316,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1049,(R Z5183 u115 115),Z1049,Z1049⟩,⟨Z1977,Z6780,Z1977,Z1977⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7380,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z541 u79 79),(R Z4659 u112 112),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u56 (R u32 Z1197 32) 56),Z5334,(R u56 (R u32 Z1197 32) 56),(R u56 (R u32 Z1197 32) 56)⟩,⟨Z2210,Z6884,Z2210,Z2210⟩,⟨Z3528,(R Z7517 u40 40),Z3528,Z3528⟩⟩,⟨⟨(R Z678 u46 46),(R Z4854 u115 115),(R Z678 u46 46),(R Z678 u46 46)⟩,⟨(R u62 (R u32 Z1504 32) 62),(R Z5554 u115 115),(R u62 (R u32 Z1504 32) 62),(R u62 (R u32 Z1504 32) 62)⟩,⟨(R (R Z2453 u79 79) u127 127),Z7005,(R (R Z2453 u79 79) u127 127),(R (R Z2453 u79 79) u127 127)⟩,⟨Z3784,Z7699,Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u100 100),Z4127,(R Z7847 u40 40),(R (R Z190 u66 66) u100 100)⟩,⟨Z945,Z5073,Z945,Z945⟩,⟨(R Z1817 u115 115),(R Z6513 u40 40),(R Z1817 u115 115),(R Z1817 u115 115)⟩,⟨(R (R Z2874 u115 115) u120 120),Z7262,(R (R Z2874 u115 115) u120 120),(R (R Z2874 u115 115) u120 120)⟩⟩,⟨⟨(R u1 Z389 1),Z4392,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1077,(R Z5215 u112 112),Z1077,Z1077⟩,⟨(R u71 Z2023 71),Z6804,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3376,(R Z7418 u40 40),Z3376,Z3376⟩⟩,⟨⟨Z561,Z4745,Z561,Z561⟩,⟨(R u28 Z1299 28),Z5384,(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨Z2238,Z6905,Z2238,Z2238⟩,⟨Z3615,Z7584,Z3615,Z3615⟩⟩,⟨⟨(R u7 Z720 7),(R Z4883 u112 112),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u63 Z1566 63),(R (R Z5733 u112 112) u115 115),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u121 Z2551 121),(R Z7030 u40 40),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3832,(R Z7724 u40 40),Z3832,Z3832⟩⟩⟩,⟨⟨⟨Z288,Z4195,Z288,Z288⟩,⟨(R u28 Z979 28),Z5096,(R u28 Z979 28),(R u28 Z979 28)⟩,⟨Z1895,Z6705,Z1895,Z1895⟩,⟨(R u57 Z2945 57),Z7289,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z456,(R Z4564 u112 112),Z456,Z456⟩,⟨Z1108,(R Z5270 u112 112),Z1108,Z1108⟩,⟨(R u121 Z2117 121),Z6836,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3427,Z7458,Z3427,Z3427⟩⟩,⟨⟨(R Z593 u92 92),Z4769,(R Z593 u92 92),(R Z593 u92 92)⟩,⟨Z1384,(R Z5424 u112 112),Z1384,Z1384⟩,⟨Z2272,Z6930,Z2272,Z2272⟩,⟨Z3677,Z7620,Z3677,Z3677⟩⟩,⟨⟨(R (R (R Z807 u79 79) u96 96) u112 112),Z4921,(R (R (R Z807 u79 79) u96 96) u112 112),(R (R (R Z807 u79 79) u96 96) u112 112)⟩,⟨Z1659,(R Z5770 u112 112),Z1659,Z1659⟩,⟨(R (R Z2612 u118 118) u122 122),Z7074,(R (R Z2612 u118 118) u122 122),(R (R Z2612 u118 118) u122 122)⟩,⟨Z3879,Z7780,Z3879,Z3879⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3884,Z7785,(R u1 Z7 1)⟩,⟨(R u1 Z817 1),Z4933,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u1 Z1675 1),Z5790,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2623,Z7089,Z2623,Z2623⟩⟩,⟨⟨(R Z296 u66 66),Z4220,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R u28 Z985 28),(R Z5108 u112 112),(R u28 Z985 28),(R u28 Z985 28)⟩,⟨Z1902,Z6718,Z1902,Z1902⟩,⟨(R u121 Z2956 121),Z7299,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z467,Z4590,Z467,Z467⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z5278 u112 112),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u121 Z2126 121),Z6850,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3445,(R Z7463 u40 40),Z3445,Z3445⟩⟩,⟨⟨Z599,(R Z4777 u112 112),Z599,Z599⟩,⟨(R (R Z1390 u89 89) u92 92),Z5458,(R (R Z1390 u89 89) u92 92),(R (R Z1390 u89 89) u92 92)⟩,⟨Z2308,Z6937,Z2308,Z2308⟩,⟨Z3712,Z7629,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4023 u112 112),Z7804,(R u65 Z32 65)⟩,⟨Z879,Z4962,Z879,Z879⟩,⟨(R u36 Z1723 36),(R Z5839 u112 112),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R (R (R Z2715 u100 100) u115 115) u120 120),Z7172,(R (R (R Z2715 u100 100) u115 115) u120 120),(R (R (R Z2715 u100 100) u115 115) u120 120)⟩⟩,⟨⟨(R u71 Z321 71),Z4278,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1018 u92 92),Z5159,(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨(R (R Z1949 u46 46) u54 54),Z6755,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u128 (R u124 Z3102 124) 128),Z7363,(R u128 (R u124 Z3102 124) 128),(R u128 (R u124 Z3102 124) 128)⟩⟩,⟨⟨Z499,Z4635,Z499,Z499⟩,⟨(R u71 Z1165 71),Z5317,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z2185 u110 110) u122 122),(R Z6869 u40 40),(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨Z3500,Z7486,Z3500,Z3500⟩⟩,⟨⟨Z650,Z4804,Z650,Z650⟩,⟨Z1461,(R Z5488 u112 112),Z1461,Z1461⟩,⟨Z2403,Z6975,Z2403,Z2403⟩,⟨Z3760,Z7669,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4091,Z7830,(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z914 u66 66),(R Z5042 u115 115),(R Z914 u66 66),(R Z914 u66 66)⟩,⟨(R u36 Z1771 36),Z6325,(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R Z2771 u125 125),Z7220,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u71 Z362 71),Z4335,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1056,Z5199,Z1056,Z1056⟩,⟨(R u7 Z1996 7),Z6787,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3325,Z7387,Z3325,Z3325⟩⟩,⟨⟨Z547,Z4679,Z547,Z547⟩,⟨(R (R Z1230 u96 96) u120 120),(R Z5366 u112 112),(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨Z2220,Z6889,Z2220,Z2220⟩,⟨Z3566,Z7535,Z3566,Z3566⟩⟩,⟨⟨(R Z699 u94 94),(R Z4863 u115 115),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u62 (R u32 Z1515 32) 62),Z5709,(R u62 (R u32 Z1515 32) 62),(R u62 (R u32 Z1515 32) 62)⟩,⟨(R (R Z2479 u40 40) u64 64),Z7016,(R (R Z2479 u40 40) u64 64),(R (R Z2479 u40 40) u64 64)⟩,⟨Z3805,Z7706,Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4135,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z967 u115 115),Z5080,(R Z967 u115 115),(R Z967 u115 115)⟩,⟨(R u36 Z1827 36),Z6577,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R (R u56 (R (R Z2899 u40 40) u54 54) 56) u64 64),Z7272,(R (R u56 (R (R Z2899 u40 40) u54 54) 56) u64 64),(R (R u56 (R (R Z2899 u40 40) u54 54) 56) u64 64)⟩⟩,⟨⟨(R u65 Z418 65),Z4519,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1084,Z5229,Z1084,Z1084⟩,⟨(R (R Z2080 u112 112) u120 120),(R Z6813 u40 40),(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,⟨Z3386,Z7436,Z3386,Z3386⟩⟩,⟨⟨(R u28 Z566 28),Z4753,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R (R (R Z1339 u89 89) u94 94) u122 122),(R Z5392 u115 115),(R (R (R Z1339 u89 89) u94 94) u122 122),(R (R (R Z1339 u89 89) u94 94) u122 122)⟩,⟨Z2243,Z6917,Z2243,Z2243⟩,⟨Z3645,Z7599,Z3645,Z3645⟩⟩,⟨⟨Z769,(R Z4894 u115 115),Z769,Z769⟩,⟨(R (R (R Z1604 u79 79) u96 96) u127 127),Z5753,(R (R (R Z1604 u79 79) u96 96) u127 127),(R (R (R Z1604 u79 79) u96 96) u127 127)⟩,⟨(R Z2582 u54 54),Z7049,(R Z2582 u54 54),(R Z2582 u54 54)⟩,⟨Z3841,Z7769,Z3841,Z3841⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3976,(R Z7789 u40 40),(R u1 Z15 1)⟩,⟨(R u1 Z828 1),Z4942,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u65 Z1694 65),(R (R Z5797 u112 112) u115 115),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2635,Z7105,Z2635,Z2635⟩⟩,⟨⟨(R u7 Z304 7),Z4231,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u28 Z990 28),Z5138,(R u28 Z990 28),(R u28 Z990 28)⟩,⟨Z1911,Z6729,Z1911,Z1911⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7303,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z473,(R Z4596 u112 112),Z473,Z473⟩,⟨(R u7 Z1135 7),(R Z5285 u112 112),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2140,Z6854,Z2140,Z2140⟩,⟨Z3452,Z7472,Z3452,Z3452⟩⟩,⟨⟨Z615,Z4785,Z615,Z615⟩,⟨(R u28 Z1396 28),Z5467,(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6942,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3722,Z7639,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4031 u115 115),(R Z7810 u40 40),(R u1 Z37 1)⟩,⟨Z891,(R Z5016 u115 115),Z891,Z891⟩,⟨Z1729,Z6005,Z1729,Z1729⟩,⟨(R (R Z2740 u54 54) u61 61),Z7189,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4286 u112 112),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1023,(R Z5167 u115 115),Z1023,Z1023⟩,⟨Z1957,(R Z6759 u40 40),Z1957,Z1957⟩,⟨(R u124 (R (R Z3121 u92 92) u122 122) 124),Z7367,(R u124 (R (R Z3121 u92 92) u122 122) 124),(R u124 (R (R Z3121 u92 92) u122 122) 124)⟩⟩,⟨⟨Z517,(R Z4651 u112 112),Z517,Z517⟩,⟨(R u71 Z1172 71),Z5321,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2190,(R Z6874 u40 40),Z2190,Z2190⟩,⟨Z3506,Z7499,Z3506,Z3506⟩⟩,⟨⟨Z654,(R Z4808 u115 115),Z654,Z654⟩,⟨(R Z1471 u61 61),Z5495,(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R u63 Z2415 63),Z6980,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3764,Z7676,Z3764,Z3764⟩⟩⟩,⟨⟨⟨Z141,(R Z4102 u115 115),(R Z7834 u40 40),Z141⟩,⟨Z926,Z5058,Z926,Z926⟩,⟨Z1782,Z6341,Z1782,Z1782⟩,⟨(R u63 (R u56 Z2830 56) 63),Z7232,(R u63 (R u56 Z2830 56) 63),(R u63 (R u56 Z2830 56) 63)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4343 u112 112),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1067,(R Z5203 u115 115),Z1067,Z1067⟩,⟨(R u71 Z2012 71),Z6791,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3352,Z7396,Z3352,Z3352⟩⟩,⟨⟨(R u28 Z552 28),Z4733,(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R (R Z1234 u96 96) u120 120),Z5374,(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨Z2226,Z6894,Z2226,Z2226⟩,⟨Z3589,(R Z7557 u40 40),Z3589,Z3589⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z4870,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R u62 Z1520 62),Z5717,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u57 Z2512 57),Z7023,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3823,(R Z7713 u40 40),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4168,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z971,Z5084,Z971,Z971⟩,⟨(R u36 Z1834 36),Z6641,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R (R u56 (R (R Z2904 u40 40) u54 54) 56) u64 64),(R Z7278 u40 40),(R (R u56 (R (R Z2904 u40 40) u54 54) 56) u64 64),(R (R u56 (R (R Z2904 u40 40) u54 54) 56) u64 64)⟩⟩,⟨⟨(R u65 Z431 65),Z4532,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1098 u54 54),Z5259,(R Z1098 u54 54),(R Z1098 u54 54)⟩,⟨(R u57 Z2086 57),Z6817,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3413,Z7441,Z3413,Z3413⟩⟩,⟨⟨Z577,Z4759,Z577,Z577⟩,⟨(R u28 Z1344 28),(R Z5399 u112 112),(R u28 Z1344 28),(R u28 Z1344 28)⟩,⟨Z2249,Z6923,Z2249,Z2249⟩,⟨Z3653,Z7604,Z3653,Z3653⟩⟩,⟨⟨(R u32 Z774 32),Z4907,(R u32 Z774 32),(R u32 Z774 32)⟩,⟨(R u32 (R u28 Z1611 28) 32),Z5757,(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,⟨Z2590,Z7061,Z2590,Z2590⟩,⟨Z3868,Z7773,Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3990,Z7793,(R u65 Z24 65)⟩,⟨(R u65 Z847 65),Z4946,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1701 65),(R Z5807 u115 115),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u36 Z2669 36),Z7126,(R u36 Z2669 36),(R u36 Z2669 36)⟩⟩,⟨⟨(R u7 Z308 7),Z4255,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1002,Z5144,Z1002,Z1002⟩,⟨Z1921,Z6735,Z1921,Z1921⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z7327 u40 40),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨Z482,Z4607,Z482,Z482⟩,⟨(R u7 Z1143 7),(R Z5292 u112 112),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2159 u46 46),Z6859,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3469,Z7478,Z3469,Z3469⟩⟩,⟨⟨Z625,Z4791,Z625,Z625⟩,⟨(R u32 (R u28 Z1405 28) 32),(R Z5474 u112 112),(R u32 (R u28 Z1405 28) 32),(R u32 (R u28 Z1405 28) 32)⟩,⟨Z2339,Z6955,Z2339,Z2339⟩,⟨Z3738,Z7654,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4059,Z7817,(R u1 Z41 1)⟩,⟨Z897,(R Z5024 u115 115),Z897,Z897⟩,⟨Z1755,Z6077,Z1755,Z1755⟩,⟨Z2757,Z7196,Z2757,Z2757⟩⟩,⟨⟨Z334,(R Z4295 u115 115),Z334,Z334⟩,⟨Z1046,(R Z5174 u112 112),Z1046,Z1046⟩,⟨(R (R Z1974 u110 110) u118 118),Z6764,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R u63 Z3231 63),(R Z7372 u40 40),(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨Z529,(R (R Z4655 u112 112) u115 115),Z529,Z529⟩,⟨(R u32 Z1193 32),Z5331,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2198,Z6878,Z2198,Z2198⟩,⟨Z3522,Z7510,Z3522,Z3522⟩⟩,⟨⟨(R Z675 u46 46),Z4850,(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R (R (R Z1496 u89 89) u94 94) u125 125),Z5545,(R (R (R Z1496 u89 89) u94 94) u125 125),(R (R (R Z1496 u89 89) u94 94) u125 125)⟩,⟨(R (R (R Z2450 u79 79) u112 112) u127 127),Z6990,(R (R (R Z2450 u79 79) u112 112) u127 127),(R (R (R Z2450 u79 79) u112 112) u127 127)⟩,⟨Z3780,(R Z7681 u40 40),Z3780,Z3780⟩⟩⟩,⟨⟨⟨Z184,Z4108,(R Z7844 u40 40),Z184⟩,⟨Z942,(R Z5066 u112 112),Z942,Z942⟩,⟨(R (R Z1814 u100 100) u115 115),Z6457,(R (R Z1814 u100 100) u115 115),(R (R Z1814 u100 100) u115 115)⟩,⟨(R u63 Z2842 63),Z7258,(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨(R u71 Z370 71),Z4379,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1074,Z5212,Z1074,Z1074⟩,⟨(R u71 Z2019 71),Z6800,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3372,Z7412,Z3372,Z3372⟩⟩,⟨⟨(R u28 Z556 28),Z4741,(R u28 Z556 28),(R u28 Z556 28)⟩,⟨Z1288,Z5378,Z1288,Z1288⟩,⟨Z2234,Z6898,Z2234,Z2234⟩,⟨Z3595,Z7576,Z3595,Z3595⟩⟩,⟨⟨(R u7 Z714 7),Z4877,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u32 Z1559 32),(R Z5725 u112 112),(R u32 Z1559 32),(R u32 Z1559 32)⟩,⟨(R u121 Z2541 121),(R Z7027 u40 40),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3829,Z7721,Z3829,Z3829⟩⟩⟩,⟨⟨⟨Z268,Z4176,Z268,Z268⟩,⟨Z976,Z5093,Z976,Z976⟩,⟨Z1879,(R Z6685 u40 40),Z1879,Z1879⟩,⟨(R u57 Z2939 57),(R Z7285 u40 40),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z450,Z4555,Z450,Z450⟩,⟨(R Z1102 u54 54),Z5264,(R Z1102 u54 54),(R Z1102 u54 54)⟩,⟨(R u57 Z2100 57),Z6833,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3422,Z7455,Z3422,Z3422⟩⟩,⟨⟨Z585,(R Z4763 u115 115),Z585,Z585⟩,⟨(R u28 Z1350 28),Z5421,(R u28 Z1350 28),(R u28 Z1350 28)⟩,⟨(R u36 Z2257 36),(R Z6927 u40 40),(R u36 Z2257 36),(R u36 Z2257 36)⟩,⟨Z3671,Z7615,Z3671,Z3671⟩⟩,⟨⟨Z795,Z4913,Z795,Z795⟩,⟨(R u32 (R u28 Z1618 28) 32),Z5764,(R u32 (R u28 Z1618 28) 32),(R u32 (R u28 Z1618 28) 32)⟩,⟨(R (R Z2608 u118 118) u122 122),Z7068,(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩,⟨Z3876,(R Z7777 u40 40),Z3876,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4008,(R Z7798 u40 40),(R u65 Z28 65)⟩,⟨(R Z859 u89 89),Z4956,(R Z859 u89 89),(R Z859 u89 89)⟩,⟨Z1712,(R Z5823 u115 115),Z1712,Z1712⟩,⟨(R u56 Z2679 56),Z7152,(R u56 Z2679 56),(R u56 Z2679 56)⟩⟩,⟨⟨(R u7 Z316 7),Z4271,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1009,Z5151,Z1009,Z1009⟩,⟨Z1931,Z6744,Z1931,Z1931⟩,⟨(R u57 Z3034 57),(R Z7338 u40 40),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R Z490 u66 66),Z4627,(R Z490 u66 66),(R Z490 u66 66)⟩,⟨(R u7 Z1149 7),Z5299,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2164,Z6865,Z2164,Z2164⟩,⟨Z3489,(R Z7482 u40 40),Z3489,Z3489⟩⟩,⟨⟨Z644,Z4795,Z644,Z644⟩,⟨(R (R u28 Z1418 28) u60 60),(R Z5481 u112 112),(R (R u28 Z1418 28) u60 60),(R (R u28 Z1418 28) u60 60)⟩,⟨(R (R Z2346 u110 110) u125 125),Z6965,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3756,Z7659,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4068,(R Z7826 u40 40),(R u7 (R u1 Z89 1) 7)⟩,⟨Z905,Z5032,Z905,Z905⟩,⟨(R Z1763 u66 66),Z6269,(R Z1763 u66 66),(R Z1763 u66 66)⟩,⟨(R (R Z2766 u118 118) u125 125),Z7200,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z339 7),Z4327,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1050,Z5193,Z1050,Z1050⟩,⟨(R u7 Z1990 7),Z6782,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R Z7383 u40 40),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨Z543,(R Z4660 u112 112),Z543,Z543⟩,⟨(R u56 (R u32 Z1200 32) 56),(R Z5335 u115 115),(R u56 (R u32 Z1200 32) 56),(R u56 (R u32 Z1200 32) 56)⟩,⟨Z2213,Z6885,Z2213,Z2213⟩,⟨Z3530,Z7518,Z3530,Z3530⟩⟩,⟨⟨Z679,Z4859,Z679,Z679⟩,⟨(R u62 Z1507 62),(R Z5566 u112 112),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨Z2461,Z7006,Z2461,Z2461⟩,⟨Z3787,Z7701,Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u100 100),Z4128,(R Z7848 u40 40),(R (R Z191 u66 66) u100 100)⟩,⟨Z948,Z5074,Z948,Z948⟩,⟨(R u36 Z1820 36),Z6517,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R (R Z2875 u120 120) u127 127),Z7263,(R (R Z2875 u120 120) u127 127),(R (R Z2875 u120 120) u127 127)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4396 u112 112),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1078,(R Z5217 u115 115),Z1078,Z1078⟩,⟨Z2024,Z6807,Z2024,Z2024⟩,⟨Z3378,Z7419,Z3378,Z3378⟩⟩,⟨⟨(R u28 Z562 28),(R Z4746 u115 115),(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R u28 Z1302 28),(R Z5385 u115 115),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2239,Z6908,Z2239,Z2239⟩,⟨Z3619,Z7586,Z3619,Z3619⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4884 u112 112) u115 115),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1590,(R Z5734 u112 112),Z1590,Z1590⟩,⟨(R Z2556 u115 115),Z7035,(R Z2556 u115 115),(R Z2556 u115 115)⟩,⟨Z3833,(R Z7726 u40 40),Z3833,Z3833⟩⟩⟩,⟨⟨⟨Z289,Z4199,Z289,Z289⟩,⟨Z980,(R Z5097 u115 115),Z980,Z980⟩,⟨Z1897,Z6709,Z1897,Z1897⟩,⟨(R u57 Z2946 57),Z7292,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z459,Z4568,Z459,Z459⟩,⟨Z1114,Z5271,Z1114,Z1114⟩,⟨(R u121 Z2119 121),Z6837,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3428,Z7459,Z3428,Z3428⟩⟩,⟨⟨(R Z595 u92 92),Z4770,(R Z595 u92 92),(R Z595 u92 92)⟩,⟨Z1385,Z5425,Z1385,Z1385⟩,⟨(R u124 Z2278 124),Z6931,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3679,Z7621,Z3679,Z3679⟩⟩,⟨⟨(R (R (R Z808 u79 79) u96 96) u112 112),Z4923,(R (R (R Z808 u79 79) u96 96) u112 112),(R (R (R Z808 u79 79) u96 96) u112 112)⟩,⟨(R u1 Z1663 1),(R Z5774 u115 115),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2617,Z7075,Z2617,Z2617⟩,⟨Z3880,Z7781,Z3880,Z3880⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37512 ok37512)
