import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s31892 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 8486457120597125791768) (lf 286725) (lf 286725)) (node (lf 127005875298467) (lf 963886880570130516) (lf 127005875298467) (lf 127005875298467)) (node (lf 14564368595) (lf 16845766760) (lf 14564368595) (lf 14564368595)) (lf 2039929)) (node (node (lf 774704907479523460) (lf 102266796474422) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 16040452267) (lf 1035947773545726042) (lf 16040452267) (lf 16040452267)) (node (lf 1558295504352788506) (lf 972865490509299734) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3490125)) (node (node (lf 84022336846697872777953286) (lf 1080966176425508904) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 13758931139) (lf 9150612001129799385178) (lf 13758931139) (lf 13758931139)) (node (lf 15369789635) (lf 1071975470382039128) (lf 15369789635) (lf 15369789635)) (lf 819738704125280280)) (node (node (lf 14966595743) (lf 125356809224292) (lf 14966595743) (lf 14966595743)) (node (lf 1495237412451287052) (lf 134700241584150) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 9224444022773874507946) (lf 981870490875019288))) (node (node (node (lf 872488965) (lf 9150566928849641881624) (lf 872488965) (lf 872488965)) (node (lf 57727112224777) (lf 1026940573888315482) (lf 57727112224777) (lf 57727112224777)) (node (lf 122610110881991) (lf 1103512763877933126) (lf 122610110881991) (lf 122610110881991)) (lf 2105565)) (node (node (lf 1433759) (lf 1117004868243882060) (lf 1433759) (lf 1433759)) (node (lf 16376045732) (lf 9150611993433217990732) (lf 16376045732) (lf 16376045732)) (node (lf 15101305037) (lf 8191327228716233981974) (lf 15101305037) (lf 15101305037)) (lf 3408225)) (node (node (lf 7896026205551422750854) (lf 8265105207707556298792) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12027664488512300269574) (lf 9150639028225121796196) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1099004218327990436) (lf 118760007336024) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 123156846141536)) (node (node (lf 8264866511433774596240) (lf 1080980470345105492) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 1695947) (lf 137999850668070) (lf 1695947) (lf 1695947)) (lf 1080995317913600174) (lf 8633832914803465977880))) (node (node (node (lf 319495) (lf 94569275555880) (lf 319495) (lf 319495)) (node (lf 96218878664867) (lf 1117019163505655910) (lf 96218878664867) (lf 96218878664867)) (node (lf 66526963769431) (lf 104464343171080) (lf 66526963769431) (lf 66526963769431)) (lf 3318163)) (node (node (lf 1204243) (lf 1117021360918298730) (lf 1204243) (lf 1204243)) (node (lf 8120623129) (lf 8486511196778003169364) (lf 8120623129) (lf 8120623129)) (node (lf 122610245099727) (lf 999917875270238296) (lf 122610245099727) (lf 122610245099727)) (lf 3359083)) (node (node (lf 1269787) (lf 9150593959243499175976) (lf 1269787) (lf 1269787)) (node (lf 1777863) (lf 1130525561388253192) (lf 1777863) (lf 1777863)) (node (lf 1108016365720846534) (lf 1071975465952804952) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 1035927978913873974)) (node (node (lf 95119098552483) (lf 1080987067414872160) (lf 95119098552483) (lf 95119098552483)) (node (lf 1843405) (lf 1103473179177041956) (lf 1843405) (lf 1843405)) (lf 2023669) (lf 102266662223896))) (node (node (node (lf 11342651529) (lf 126455381196902) (lf 11342651529) (lf 11342651529)) (node (lf 97318390243469) (lf 9150548930943806783542) (lf 97318390243469) (lf 97318390243469)) (node (lf 136903762043033) (lf 999903580008464392) (lf 136903762043033) (lf 136903762043033)) (lf 3162407)) (node (node (lf 14295474329) (lf 1035926881616838696) (lf 14295474329) (lf 14295474329)) (node (lf 1597507) (lf 9150566962934502342742) (lf 1597507) (lf 1597507)) (node (lf 17248821471) (lf 104464745562150) (lf 17248821471) (lf 17248821471)) (lf 3424633)) (node (node (lf 981886983818403986) (lf 119858848432218) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 120410282221763) (lf 1130512367516958732) (lf 120410282221763) (lf 120410282221763)) (lf 13282160193960349040680) (lf 1035947767908483083)) (node (node (lf 6641602578041397330052) (lf 1035927981933772854) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 14698586323) (lf 1103500667102363686) (lf 14698586323) (lf 14698586323)) (lf 991351) (lf 8412535036313332006936)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8043744270026546003992) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8486322021408760414342) (lf 1035944474608189524) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 14832804037) (lf 138002266832970) (lf 14832804037) (lf 14832804037)) (lf 141303956299993)) (node (node (lf 139275) (lf 1026920781068402742) (lf 139275) (lf 139275)) (node (lf 97318524526761) (lf 1053968769125007462) (lf 97318524526761) (lf 97318524526761)) (node (lf 122610245001371) (lf 7969741119849947774998) (lf 122610245001371) (lf 122610245001371)) (lf 3473749)) (node (node (lf 100615582834835) (lf 8486421100596199784488) (lf 100615582834835) (lf 100615582834835)) (node (lf 125907840311491) (lf 9150639022727563657306) (lf 125907840311491) (lf 125907840311491)) (node (lf 15504007331) (lf 909834889619652676) (lf 15504007331) (lf 15504007331)) (lf 1035911484024225803)) (node (node (lf 12819095703) (lf 136351925502072) (lf 12819095703) (lf 12819095703)) (node (lf 13758980237) (lf 1130494776270176282) (lf 13758980237) (lf 13758980237)) (lf 7584211047) (lf 1116978479696379928))) (node (node (node (lf 4630814725) (lf 8855446045267516456984) (lf 4630814725) (lf 4630814725)) (node (lf 97318121824393) (lf 1117012566435889242) (lf 97318121824393) (lf 97318121824393)) (node (lf 135804653068487) (lf 134704670769240) (lf 135804653068487) (lf 135804653068487)) (lf 25636552814)) (node (node (lf 1187857) (lf 1117009266290393172) (lf 1187857) (lf 1187857)) (node (lf 135802505322663) (lf 9150666036628746534988) (lf 135802505322663) (lf 135802505322663)) (node (lf 14832738461) (lf 8191327230915257237530) (lf 14832738461) (lf 14832738461)) (lf 3514795)) (node (node (lf 5972893719) (lf 8855401018067335692328) (lf 5972893719) (lf 5972893719)) (node (lf 98531217821735768159698950) (lf 9150666053121420951658) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 61029942616103) (lf 7969885260326791331908) (lf 61029942616103) (lf 61029942616103)) (lf 112162266734668)) (node (node (lf 1008894837687255184) (lf 1035945573582946390) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 13893198023) (lf 16845881504) (lf 13893198023) (lf 13893198023)) (lf 202317723713640) (lf 102266125352984))) (node (node (node (lf 1368199) (lf 981877088213221416) (lf 1368199) (lf 1368199)) (node (lf 129204227498147) (lf 1008908583326974006) (lf 129204227498147) (lf 129204227498147)) (node (lf 53332287332377) (lf 6125057697579801018376) (lf 53332287332377) (lf 53332287332377)) (lf 3227913)) (node (node (lf 1728659) (lf 981879288041783336) (lf 1728659) (lf 1728659)) (node (lf 8120508441) (lf 8634103163766457532500) (lf 8120508441) (lf 8120508441)) (node (lf 1008928926708908190) (lf 130852622024808) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3506539)) (node (node (lf 87421711769747) (lf 9150611973642008690728) (lf 87421711769747) (lf 87421711769747)) (node (lf 1613961) (lf 1130488178260787212) (lf 1613961) (lf 1613961)) (lf 1108016365720617126) (lf 1035940071326973963)) (node (node (lf 125905692565667) (lf 1117018063457157220) (lf 125905692565667) (lf 125905692565667)) (node (lf 15101173905) (lf 1103489671851704356) (lf 15101173905) (lf 15101173905)) (lf 2056439) (lf 981883685014552600))) (node (node (node (lf 352267) (lf 100067639001142) (lf 352267) (lf 352267)) (node (lf 95119165653132) (lf 9150593966940080570422) (lf 95119165653132) (lf 95119165653132)) (node (lf 14564368537) (lf 8191327221019652587528) (lf 14564368537) (lf 14564368537)) (lf 3195179)) (node (node (lf 12147990661) (lf 7527091329569755938856) (lf 12147990661) (lf 12147990661)) (node (lf 13356277955) (lf 9150593984532266614870) (lf 13356277955) (lf 13356277955)) (node (lf 15101304993) (lf 8191327237512327004198) (lf 15101304993) (lf 15101304993)) (lf 3187075)) (node (node (lf 10537361549) (lf 128654941454442) (lf 10537361549) (lf 10537361549)) (node (lf 129206509461699) (lf 134699570495500) (lf 129206509461699) (lf 129206509461699)) (lf 1630363545429098570) (lf 1035951066443415563)) (node (node (lf 1368103) (lf 116560716267604) (lf 1368103) (lf 1368103)) (node (lf 14430134467) (lf 138001461362730) (lf 14430134467) (lf 14430134467)) (lf 974935) (lf 9150404799263056248856)))) (node (node (node (node (lf 1597573) (lf 8634040080386325397528) (lf 1597573) (lf 1597573)) (node (lf 2751782949) (lf 981902378591273046) (lf 2751782949) (lf 2751782949)) (node (lf 52232775720983) (lf 134706147868782) (lf 52232775720983) (lf 52232775720983)) (lf 136905708437720)) (node (node (lf 81605370723245044590002182) (lf 1116992773615976502) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 132503030833321) (lf 9150539935839179931724) (lf 132503030833321) (lf 132503030833321)) (node (lf 9224371956933029609626) (lf 909823891819020310) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3490135)) (node (node (lf 118209782161559) (lf 8043735271623384268840) (lf 118209782161559) (lf 118209782161559)) (node (lf 13758931077) (lf 8634112177562782056544) (lf 13758931077) (lf 13758931077)) (node (lf 1876069) (lf 972886383914582086) (lf 1876069) (lf 1876069)) (lf 116558702633044)) (node (node (lf 88521357631641) (lf 1080976072298594380) (lf 88521357631641) (lf 88521357631641)) (node (lf 990904631520952460) (lf 1130511268944838682) (lf 990904631520952460) (lf 990904631520952460)) (lf 132507192090831) (lf 837761899868520472))) (node (node (node (lf 1155205) (lf 8855464059666025971736) (lf 1155205) (lf 1155205)) (node (lf 792726454291169416) (lf 1080987067951743072) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 9076798002144061571222) (lf 1103512765488545886) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 17249018081)) (node (node (lf 11879456909) (lf 1026943870812586080) (lf 11879456909) (lf 11879456909)) (node (lf 135252682399910) (lf 8486466160781729382484) (lf 135252682399910) (lf 135252682399910)) (node (lf 6510338139) (lf 12752126112) (lf 6510338139) (lf 6510338139)) (lf 3457381)) (node (node (lf 14563877015) (lf 8486484150990983086120) (lf 14563877015) (lf 14563877015)) (node (lf 14430101703) (lf 1130494775062216712) (lf 14430101703) (lf 14430101703)) (node (lf 108203214782563847118798886) (lf 8191327255104513048646) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 126455917895782)) (node (node (lf 11208532131) (lf 1008926174841929818) (lf 11208532131) (lf 11208532131)) (node (lf 16040714439) (lf 134703731703882) (lf 16040714439) (lf 16040714439)) (lf 17248952559) (lf 981879286968041496))) (node (node (node (lf 9739988966106397196292) (lf 1116985077034582056) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 837765199746654370) (lf 8043735279319965663286) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 14564384981) (lf 7305658325498614562824) (lf 14564384981) (lf 14564384981)) (lf 3162383)) (node (node (lf 10537345171) (lf 819754099502661672) (lf 10537345171) (lf 10537345171)) (node (lf 137451504222362) (lf 8855473099850629562452) (lf 137451504222362) (lf 137451504222362)) (node (lf 193520556818520) (lf 1071953479344177188) (lf 193520556818520) (lf 193520556818520)) (lf 3408241)) (node (node (lf 120407060603027) (lf 8855491090059883266088) (lf 120407060603027) (lf 120407060603027)) (node (lf 1663051) (lf 1103475376589717516) (lf 1663051) (lf 1663051)) (lf 57731273498665) (lf 1035944469373550603)) (node (node (lf 125905692598437) (lf 1117021361992040554) (lf 125905692598437) (lf 125905692598437)) (node (lf 1974417) (lf 1103512761596231716) (lf 1974417) (lf 1974417)) (lf 2056403) (lf 1053941279052611608))) (node (node (node (lf 9887797105876965343236) (lf 117659825045590) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 7449468971) (lf 9150639002936354357302) (lf 7449468971) (lf 7449468971)) (node (lf 136904298930329) (lf 7969687071156861091852) (lf 136904298930329) (lf 136904298930329)) (lf 3260743)) (node (node (lf 810733705035399300) (lf 8264961092519480180776) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 13624729795) (lf 8855473100950141190230) (lf 13624729795) (lf 13624729795)) (node (lf 17248821409) (lf 972881984525893674) (lf 17248821409) (lf 17248821409)) (lf 3383707)) (node (node (lf 14832345229) (lf 963870387358842934) (lf 14832345229) (lf 14832345229)) (node (lf 1053955576194228418) (lf 137999447932950) (lf 1053955576194228418) (lf 1053955576194228418)) (lf 131407411962059) (lf 1053968763756265483)) (node (node (lf 88859811120685952419553286) (lf 126456320917606) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 8043744303020015894674) (lf 1130534359763107882) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 7986667575) (lf 1116994972370796568)))) (node (node (node (node (lf 1335443) (lf 8412697165899917639704) (lf 1335443) (lf 1335443)) (node (lf 7046766631) (lf 1053959972629332054) (lf 7046766631) (lf 7046766631)) (node (lf 103367511432038939215151126) (lf 134703328591940) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 2056379)) (node (node (lf 1695889) (lf 126456320720998) (lf 1695889) (lf 1695889)) (node (lf 1080961229026328744) (lf 8634058123372137234508) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 14832853205) (lf 972881983183716374) (lf 14832853205) (lf 14832853205)) (lf 3473755)) (node (node (lf 118209782210711) (lf 8634031081983163662376) (lf 118209782210711) (lf 118209782210711)) (node (lf 125907840311429) (lf 9150639026026098540640) (lf 125907840311429) (lf 125907840311429)) (node (lf 1603336999258325028) (lf 972888582937837642) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 819747500218302504)) (node (node (lf 123705863938201) (lf 1008922876307046484) (lf 123705863938201) (lf 123705863938201)) (node (lf 7449731147) (lf 1130534358689366042) (lf 7449731147) (lf 7449731147)) (lf 131407411994831) (lf 8043537104443686584344))) (node (node (node (lf 1613957) (lf 9150620972045170425880) (lf 1613957) (lf 1613957)) (node (lf 1400875) (lf 1080989266974998628) (lf 1400875) (lf 1400875)) (node (lf 1777753) (lf 720658412878348296) (lf 1777753) (lf 1777753)) (lf 3195139)) (node (node (lf 1187977) (lf 1080989265364385892) (lf 1187977) (lf 1187977)) (node (lf 450601) (lf 8265123246295321624660) (lf 450601) (lf 450601)) (node (lf 123710025195727) (lf 118760007794776) (lf 123710025195727) (lf 123710025195727)) (lf 3424615)) (node (node (lf 14563942553) (lf 8412724196293774934056) (lf 14563942553) (lf 14563942553)) (node (lf 8486466157489704943750) (lf 1130512367248523272) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 135805726941383) (lf 8781623067663315697738) (lf 135805726941383) (lf 135805726941383)) (lf 136351522545784)) (node (node (lf 15235080355) (lf 1117012565899018330) (lf 15235080355) (lf 15235080355)) (node (lf 16174932173) (lf 138003608764510) (lf 16174932173) (lf 16174932173)) (lf 140753663541424) (lf 1053936881006100504))) (node (node (node (lf 11342520453) (lf 112161730035788) (lf 11342520453) (lf 11342520453)) (node (lf 1053944579064422562) (lf 9150539923744552026166) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 136904298930391) (lf 972874285662797832) (lf 136904298930391) (lf 136904298930391)) (lf 3227927)) (node (node (lf 14295474323) (lf 963869287578779688) (lf 14295474323) (lf 14295474323)) (node (lf 105015844192414) (lf 8412697199984778100822) (lf 105015844192414) (lf 105015844192414)) (node (lf 23623114840) (lf 96768164167718) (lf 23623114840) (lf 23623114840)) (lf 3506545)) (node (node (lf 120409073868947) (lf 12483723436) (lf 120409073868947) (lf 120409073868947)) (node (lf 99740291233317385788735498) (lf 134702926233612) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 66528037642341) (lf 1035945571099918422)) (node (node (lf 99517413499013) (lf 963870387895713846) (lf 99517413499013) (lf 99517413499013)) (node (lf 5839167571) (lf 1103489671985922086) (lf 5839167571) (lf 5839167571)) (lf 2007269) (lf 7822239225953552613400))) (node (node (node (lf 112711552868493) (lf 126455918067814) (lf 112711552868493) (lf 112711552868493)) (node (lf 12819243183) (lf 1035944475010842708) (lf 12819243183) (lf 12819243183)) (node (lf 52232909840411) (lf 747685509140365334) (lf 52232909840411) (lf 52232909840411)) (lf 3293515)) (node (node (lf 954862087519223940) (lf 9150404808059149271080) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 15235375299) (lf 8412724223781565628506) (lf 15235375299) (lf 15235375299)) (node (lf 7181475939) (lf 130854635831406) (lf 7181475939) (lf 7181475939)) (lf 3506559)) (node (node (lf 6375596059) (lf 1116992774689718326) (lf 6375596059) (lf 6375596059)) (node (lf 1679437) (lf 1103489670912180246) (lf 1679437) (lf 1679437)) (lf 1126030764498763978) (lf 94568470216728)) (node (node (lf 100617059377319) (lf 1008918478797406284) (lf 100617059377319) (lf 100617059377319)) (node (lf 186922681647172) (lf 138002266718282) (lf 186922681647172) (lf 186922681647172)) (lf 16577781975) (lf 9150503878454858579992))))) (node (node (node (node (node (lf 548869) (lf 8634031073187070640152) (lf 548869) (lf 548869)) (node (lf 127005875364007) (lf 981901279079645268) (lf 127005875364007) (lf 127005875364007)) (node (lf 14295916741) (lf 138004682637422) (lf 14295916741) (lf 14295916741)) (lf 8121147497)) (node (node (lf 918820095555379332) (lf 918834390011314230) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 12819226791) (lf 1053962172055240794) (lf 12819226791) (lf 12819226791)) (node (lf 121510733439179) (lf 999887088273571862) (lf 121510733439179) (lf 121510733439179)) (lf 3375445)) (node (node (lf 84023517438318590189256710) (lf 1116994973444538408) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 14295802051) (lf 8634112174264247173210) (lf 14295802051) (lf 14295802051)) (node (lf 15369789603) (lf 122057602695262) (lf 15369789603) (lf 15369789603)) (lf 963853892201398296)) (node (node (lf 10671579287) (lf 126456320852070) (lf 10671579287) (lf 10671579287)) (node (lf 182524098150412) (lf 1130534358420930582) (lf 182524098150412) (lf 182524098150412)) (lf 1957999) (lf 1026906487148806168))) (node (node (node (lf 2483101701) (lf 8412724187497681911832) (lf 2483101701) (lf 2483101701)) (node (lf 7046766601) (lf 1035947773143072858) (lf 7046766601) (lf 7046766601)) (node (lf 135804250415255) (lf 1130534361642156102) (lf 135804250415255) (lf 135804250415255)) (lf 2007261)) (node (node (lf 1695903) (lf 1008922875233304660) (lf 1695903) (lf 1695903)) (node (lf 1499191) (lf 8634112166567665778764) (lf 1499191) (lf 1499191)) (node (lf 15101304989) (lf 972859989864153110) (lf 15101304989) (lf 15101304989)) (lf 3440993)) (node (node (lf 1253401) (lf 8412679160297501147176) (lf 1253401) (lf 1253401)) (node (lf 12027736546106338197510) (lf 9150666049822886068324) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 134155788124324) (lf 1071975471321563224) (lf 134155788124324) (lf 134155788124324)) (lf 126455380754443)) (node (node (lf 1008894837821505688) (lf 1117009267364134996) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 1695943) (lf 134701584220202) (lf 1695943) (lf 1695943)) (lf 1080995317645164718) (lf 8855193843688383250456))) (node (node (node (lf 581639) (lf 98967322066984) (lf 581639) (lf 581639)) (node (lf 102816082665643) (lf 1080992565509881962) (lf 102816082665643) (lf 102816082665643)) (node (lf 53332287348761) (lf 972865489569775624) (lf 53332287348761) (lf 53332287348761)) (lf 3482023)) (node (node (lf 1812127763) (lf 1117024659453182064) (lf 1812127763) (lf 1812127763)) (node (lf 335897) (lf 8855446078252865290324) (lf 335897) (lf 335897)) (node (lf 122610245099679) (lf 118757994070104) (lf 122610245099679) (lf 122610245099679)) (lf 3391851)) (node (node (lf 1270031589404983306) (lf 8486529186987256873000) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 1630345) (lf 134699302060040) (lf 1630345) (lf 1630345)) (node (lf 1108016365720846502) (lf 1071978764487688286) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 126456320278539)) (node (node (lf 99517145063587) (lf 1117015864433901664) (lf 99517145063587) (lf 99517145063587)) (node (lf 1974477) (lf 1103475378200330276) (lf 1974477) (lf 1974477)) (lf 2056437) (lf 918833290231250968))) (node (node (node (lf 6198790635083801870468) (lf 128654404452458) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 792728653582860428) (lf 8265123229802647207990) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 15101272277) (lf 1071961174046523400) (lf 15101272277) (lf 15101272277)) (lf 3211559)) (node (node (lf 12147957893) (lf 1053941280126353448) (lf 12147957893) (lf 12147957893)) (node (lf 4765294659) (lf 8412724221582542372950) (lf 4765294659) (lf 4765294659)) (node (lf 15101321377) (lf 1071961176059789350) (lf 15101321377) (lf 15101321377)) (lf 3449251)) (node (node (lf 981886983952621714) (lf 123157383315552) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 129206375243971) (lf 1103492968776024076) (lf 129206375243971) (lf 129206375243971)) (lf 13282196226605860044840) (lf 1053962168632688730)) (node (node (lf 8412490009117514285188) (lf 1053942380443287606) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 14295916739) (lf 134701315325990) (lf 14295916739) (lf 14295916739)) (lf 8121147495) (lf 8486322012608304431128)))) (node (node (node (node (lf 1106053) (lf 8265105198911463276568) (lf 1106053) (lf 1106053)) (node (lf 8486322024707362447494) (lf 1053958873117704276) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 9003002018649834406084) (lf 138003206357080) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 1153058410315284696)) (node (node (lf 253969) (lf 1035927980323160118) (lf 253969) (lf 253969)) (node (lf 132503030849709) (lf 1080992565912535146) (lf 132503030849709) (lf 132503030849709)) (node (lf 120410684874907) (lf 8191102048734865047574) (lf 120410684874907) (lf 120410684874907)) (lf 3490133)) (node (node (lf 118207768879251) (lf 8633995053186144632872) (lf 118207768879251) (lf 118207768879251)) (node (lf 125908377182403) (lf 9150666044325327929434) (lf 125908377182403) (lf 125908377182403)) (node (lf 15772442819) (lf 972885284402954308) (lf 15772442819) (lf 15772442819)) (lf 1116976279532273688)) (node (node (lf 14966579351) (lf 963882481986748492) (lf 14966579351) (lf 14966579351)) (node (lf 13758931085) (lf 1130496975293464602) (lf 13758931085) (lf 13758931085)) (lf 7449960551) (lf 774711505085333528))) (node (node (node (lf 9463472261) (lf 9150593950447406153752) (lf 9463472261) (lf 9463472261)) (node (lf 97318121808009) (lf 1026943872423198816) (lf 97318121808009) (lf 97318121808009)) (node (lf 122609976533143) (lf 138003205652568) (lf 122609976533143) (lf 122609976533143)) (lf 25636552798)) (node (node (lf 1140957193) (lf 1026938373254447190) (lf 1140957193) (lf 1140957193)) (node (lf 135802505322647) (lf 8043744303011894837332) (lf 135802505322647) (lf 135802505322647)) (node (lf 8265136760400524181660) (lf 104464746020902) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3375461)) (node (node (lf 5972893705) (lf 9150548923247225389096) (lf 5972893705) (lf 5972893705)) (node (lf 13893165251) (lf 1130488177992351752) (lf 13893165251) (lf 13893165251)) (node (lf 57731273252903) (lf 7969903274725300846660) (lf 57731273252903) (lf 57731273252903)) (lf 117659824873558)) (node (node (lf 1335331) (lf 1053959972092461142) (lf 1335331) (lf 1335331)) (node (lf 14966972619) (lf 134703329050692) (lf 14966972619) (lf 14966972619)) (lf 202317723713640) (lf 918828892184739864))) (node (node (node (lf 1630343) (lf 1008898685977493544) (lf 1630343) (lf 1630343)) (node (lf 129205167038635) (lf 1053944579600760886) (lf 129205167038635) (lf 129205167038635)) (node (lf 66526426865689) (lf 792723703497785352) (lf 66526426865689) (lf 66526426865689)) (lf 3260681)) (node (node (lf 10403111059) (lf 1008900885806055464) (lf 10403111059) (lf 10403111059)) (node (lf 105015911211163) (lf 8855464092651374805076) (lf 105015911211163) (lf 105015911211163)) (node (lf 1008928926440472734) (lf 792724804888477732) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3285391)) (node (node (lf 102815008792731) (lf 8634112146776456478760) (lf 102815008792731) (lf 102815008792731)) (node (lf 14564237449) (lf 134700912967692) (lf 14564237449) (lf 14564237449)) (lf 9076870067985174806694) (lf 963886877550231636)) (node (node (lf 125906229436579) (lf 1080990365949755494) (lf 125906229436579) (lf 125906229436579)) (node (lf 16174915729) (lf 1103490771363348516) (lf 16174915729) (lf 16174915729)) (lf 2023651) (lf 1008905282778824728))) (node (node (node (lf 614411) (lf 12483723420) (lf 614411) (lf 614411)) (node (lf 96768634421388) (lf 9150611981338590085174) (lf 96768634421388) (lf 96768634421388)) (node (lf 136903762026649) (lf 972852293282758664) (lf 136903762026649) (lf 136903762026649)) (lf 3162439)) (node (node (lf 14295474309) (lf 7822239234749645635624) (lf 14295474309) (lf 14295474309)) (node (lf 13624713411) (lf 8634103164865969160278) (lf 13624713411) (lf 13624713411)) (node (lf 17248821465) (lf 8781623047872106397734) (lf 17248821465) (lf 17248821465)) (lf 3219847)) (node (node (lf 14832345243) (lf 131953476337776) (lf 14832345243) (lf 14832345243)) (node (lf 129207314800843) (lf 1103512759985618956) (lf 129207314800843) (lf 129207314800843)) (lf 1630363545429098538) (lf 1053965467167572064)) (node (node (lf 56628540153895) (lf 119859251150938) (lf 56628540153895) (lf 56628540153895)) (node (lf 14430134419) (lf 1130512369530224682) (lf 14430134419) (lf 14430134419)) (lf 974903) (lf 954865385785163800)))) (node (node (node (node (lf 1204359) (lf 8855401009271242670104) (lf 1204359) (lf 1204359)) (node (lf 22542605918217) (lf 1008923976355545174) (lf 22542605918217) (lf 22542605918217)) (node (lf 48934106488855) (lf 138004682752110) (lf 48934106488855) (lf 48934106488855)) (lf 140754200461528)) (node (node (lf 1187975) (lf 116560716070996) (lf 1187975) (lf 1187975)) (node (lf 132503030833297) (lf 8265105227498765598796) (lf 132503030833297) (lf 132503030833297)) (node (lf 9224362949183415074970) (lf 972874286602321942) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3359067)) (node (node (lf 100615985488019) (lf 8265096200508301541416) (lf 100615985488019) (lf 100615985488019)) (node (lf 15369674949) (lf 8855473106447699329120) (lf 15369674949) (lf 15369674949)) (node (lf 57731139018789) (lf 999907981678854214) (lf 57731139018789) (lf 57731139018789)) (lf 117658214260822)) (node (node (lf 123705863954589) (lf 1117004869317623884) (lf 123705863954589) (lf 123705863954589)) (node (lf 1695823) (lf 1130512368456482842) (lf 1695823) (lf 1695823)) (lf 132507192090799) (lf 7527028270378879615000))) (node (node (node (lf 11074117765) (lf 9150611964845915668504) (lf 11074117765) (lf 11074117765)) (node (lf 92919873962120) (lf 1117015864970772576) (lf 92919873962120) (lf 92919873962120)) (node (lf 9076770979996205891734) (lf 1130534363252768862) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 17248952545)) (node (node (lf 1187981) (lf 1035951070067343456) (lf 1187981) (lf 1187981)) (node (lf 135252682399894) (lf 8634040113371674230868) (lf 135252682399894) (lf 135252682399894)) (node (lf 6510338135) (lf 118759068270680) (lf 6510338135) (lf 6510338135)) (lf 3506533)) (node (node (lf 88520954929289) (lf 8634058103580927934504) (lf 88520954929289) (lf 88520954929289)) (node (lf 15503843527) (lf 1130496974085505032) (lf 15503843527) (lf 15503843527)) (node (lf 131407143526599) (lf 999907975907491910) (lf 131407143526599) (lf 131407143526599)) (lf 126455917625355)) (node (node (lf 11476967587) (lf 1026940573351444570) (lf 11476967587) (lf 11476967587)) (node (lf 16040845519) (lf 138002266587210) (lf 16040845519) (lf 16040845519)) (lf 141303419363505) (lf 1008900884732313624))) (node (node (node (lf 9740061023700435124228) (lf 12081004700) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1053937981860438178) (lf 8265096208204882935862) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 136903762043093) (lf 8191102041038283653128) (lf 136903762043093) (lf 136903762043093)) (lf 3211535)) (node (node (lf 12147957907) (lf 102266662354984) (lf 12147957907) (lf 12147957907)) (node (lf 105015911309487) (lf 9150621005030519259220) (lf 105015911309487) (lf 105015911309487)) (node (lf 193520556818520) (lf 1071961175925571620) (lf 193520556818520) (lf 193520556818520)) (lf 3441009)) (node (node (lf 120409073885339) (lf 9150638995239772962856) (lf 120409073885339) (lf 120409073885339)) (node (lf 58829979623499) (lf 1130496974353940492) (lf 58829979623499) (lf 58829979623499)) (lf 66528037642343) (lf 1117009264881107028)) (node (node (lf 99517145063557) (lf 1117024660526923888) (lf 99517145063557) (lf 99517145063557)) (node (lf 16175079569) (lf 1130496976098770982) (lf 16175079569) (lf 16175079569)) (lf 1859795) (lf 1080962876816883736))) (node (node (node (lf 9887797105876965343236) (lf 119858848301146) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 7449468967) (lf 9150666024534118629430) (lf 7449468967) (lf 7449468967)) (node (lf 16711884953) (lf 8191327223218675843084) (lf 16711884953) (lf 16711884953)) (lf 3293511)) (node (node (lf 954848893111255172) (lf 8412535045109425029160) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 14161600707) (lf 9150621006130030886998) (lf 14161600707) (lf 14161600707)) (node (lf 9445746397716005191840) (lf 104465013997610) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3408255)) (node (node (lf 990879889489084556) (lf 981884785868357686) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1053962173398221003) (lf 1103472078725873686) (lf 1053962173398221003) (lf 1053962173398221003)) (lf 131407411962027) (lf 1080990361923141643)) (node (node (lf 88859811120685952352403462) (lf 128655344173162) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1744981) (lf 16845881520) (lf 1744981) (lf 1744981)) (lf 16712130791) (lf 8043699234030272217112)))) (node (node (node (node (lf 1597587) (lf 8486484142194890063896) (lf 1597587) (lf 1597587)) (node (lf 57727112241161) (lf 1080981570393604182) (lf 57727112241161) (lf 57727112241161)) (node (lf 103367511405016791359471638) (lf 1130514570432561222) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 2105595)) (node (node (lf 1302663) (lf 128655343976554) (lf 1302663) (lf 1302663)) (node (lf 1080961229026328720) (lf 9150593979034708475980) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 14832853197) (lf 999903580947988502) (lf 14832853197) (lf 14832853197)) (lf 3490139)) (node (node (lf 6715326495144419672198) (lf 8855392010868080934952) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 125908377182341) (lf 9150666047623862812768) (lf 125908377182341) (lf 125908377182341)) (node (lf 1603338648727093284) (lf 999910180702109770) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 963862688294420520)) (node (node (lf 123705863938193) (lf 1026937274816561236) (lf 123705863938193) (lf 123705863938193)) (node (lf 6375989319) (lf 134701181567012) (lf 6375989319) (lf 6375989319)) (lf 131407411994799) (lf 8264898033328603856920))) (node (node (node (lf 13221798021) (lf 8855491081263790243864) (lf 13221798021) (lf 13221798021)) (node (lf 1342097980609806346) (lf 1117018063994028132) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 53332287348821) (lf 8191029983444245594120) (lf 53332287348821) (lf 53332287348821)) (lf 3219847)) (node (node (lf 11879587985) (lf 1117018062383415396) (lf 11879587985) (lf 11879587985)) (node (lf 450585) (lf 8486484175180238897236) (lf 450585) (lf 450585)) (node (lf 123710025195679) (lf 122058542678110) (lf 123710025195679) (lf 123710025195679)) (lf 3457383)) (node (node (lf 14563877001) (lf 8486511172588747358248) (lf 14563877001) (lf 14563877001)) (node (lf 1630405) (lf 1130514566271811592) (lf 1630405) (lf 1630405)) (node (lf 135805726941351) (lf 8781650089261079969866) (lf 135805726941351) (lf 135805726941351)) (lf 954863185621057590)) (node (node (lf 15235113123) (lf 1026943871886327904) (lf 15235113123) (lf 15235113123)) (node (lf 1843407) (lf 16442982504) (lf 1843407) (lf 1843407)) (lf 974947) (lf 1080958478770372632))) (node (node (node (lf 92919001391241) (lf 116559776546900) (lf 92919001391241) (lf 92919001391241)) (node (lf 97318390292645) (lf 8043744286519220420662) (lf 97318390292645) (lf 97318390292645)) (node (lf 123709622509721) (lf 999895883427069960) (lf 123709622509721) (lf 123709622509721)) (lf 3277079)) (node (node (lf 14295670931) (lf 981883686088294440) (lf 14295670931) (lf 14295670931)) (node (lf 105015844126878) (lf 8486484176279750525014) (lf 105015844126878) (lf 105015844126878)) (node (lf 15101321437) (lf 891817190964641830) (lf 15101321437) (lf 15101321437)) (lf 3252619)) (node (node (lf 837756402579759250) (lf 112162267037772) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 113813212455107) (lf 138001461116940) (lf 113813212455107) (lf 113813212455107)) (lf 62129454227497) (lf 1035945568885194763)) (node (node (lf 125906229502117) (lf 981884786405228598) (lf 125906229502117) (lf 125906229502117)) (node (lf 6107603027) (lf 1103490771497566246) (lf 6107603027) (lf 6107603027)) (lf 2007253) (lf 7896026202248525037592))) (node (node (node (lf 95118293049477) (lf 128654941323370) (lf 95118293049477) (lf 95118293049477)) (node (lf 16040468655) (lf 981902378993926230) (lf 16040468655) (lf 16040468655)) (node (lf 1558297154224275530) (lf 96767761891350) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3375437)) (node (node (lf 954862087519273092) (lf 981886984623177768) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 8338874188302428700867) (lf 8486511200076538052698) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 7181492323) (lf 1071967773800644682) (lf 7181492323) (lf 7181492323)) (lf 756688309341978648)) (node (node (lf 10805829787) (lf 112162669690956) (lf 10805829787) (lf 10805829787)) (node (lf 42336231399437) (lf 1130511268676403222) (lf 42336231399437) (lf 42336231399437)) (lf 1126030764498763946) (lf 98966516727832)) (node (node (lf 127005338443943) (lf 1035940076561678412) (lf 127005338443943) (lf 127005338443943)) (node (lf 186922882998340) (lf 134704671359064) (lf 186922882998340) (lf 186922882998340)) (lf 16577781943) (lf 7896161310237346398232))))) (node (node (node (node (node (lf 286739) (lf 8855392002071987912728) (lf 286739) (lf 286739)) (node (lf 6715398561535624495238) (lf 1008922876843917396) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 14832836821) (lf 138001864179780) (lf 14832836821) (lf 14832836821)) (lf 8121032793)) (node (node (lf 918828891648401540) (lf 954863187030343734) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 16040452263) (lf 1026943872825852000) (lf 16040452263) (lf 16040452263)) (node (lf 121510733373595) (lf 87970997403670) (lf 121510733373595) (lf 121510733373595)) (lf 3391829)) (node (node (lf 84023517546408279781031942) (lf 8043699242826365239336) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 15369543875) (lf 9150621008329054142554) (lf 15369543875) (lf 15369543875)) (node (lf 15772475619) (lf 1071978768916922462) (lf 15772475619) (lf 15772475619)) (lf 981868290710913048)) (node (node (lf 12819095707) (lf 128655344107626) (lf 12819095707) (lf 12819095707)) (node (lf 13758980293) (lf 134700913082394) (lf 13758980293) (lf 13758980293)) (lf 62129856929895) (lf 1035913686403563544))) (node (node (node (lf 4630585349) (lf 8486511163792654336024) (lf 4630585349) (lf 4630585349)) (node (lf 97318121824421) (lf 1053962171652587610) (lf 97318121824421) (lf 97318121824421)) (node (lf 122609976631495) (lf 1130525565817438282) (lf 122609976631495) (lf 122609976631495)) (lf 140754267570396)) (node (node (lf 1695919) (lf 1026937273742819412) (lf 1695919) (lf 1695919)) (node (lf 3691307031) (lf 8855473095452583051340) (lf 3691307031) (lf 3691307031)) (node (lf 14832804045) (lf 8781623039076013375510) (lf 14832804045) (lf 14832804045)) (lf 3473761)) (node (node (lf 1677910025) (lf 8486466136592473571368) (lf 1677910025) (lf 1677910025)) (node (lf 12027736550504384708614) (lf 9150639029324633423974) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1892455) (lf 1071978769856446558) (lf 1892455) (lf 1892455)) (lf 136350985674872)) (node (node (lf 1008894837821505680) (lf 981902378054402134) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 1827023) (lf 138000119103530) (lf 1827023) (lf 1827023)) (lf 1076488969238724782) (lf 9150341748868272947224))) (node (node (node (lf 1122439) (lf 819747501627588648) (lf 1122439) (lf 1122439)) (node (lf 129204361732267) (lf 1117021362528911466) (lf 129204361732267) (lf 129204361732267)) (node (lf 66526426882073) (lf 999887087334047752) (lf 66526426882073) (lf 66526426882073)) (lf 3514795)) (node (node (lf 1237139) (lf 98967590600744) (lf 1237139) (lf 1237139)) (node (lf 991273) (lf 9150593983432754987092) (lf 991273) (lf 991273)) (node (lf 1008928926708973774) (lf 1071975469308297304) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3441003)) (node (node (lf 1270064574955216906) (lf 8634103139577201721384) (lf 1270064574955216906) (lf 1270064574955216906)) (node (lf 14564253833) (lf 137997836943368) (lf 14564253833) (lf 14564253833)) (lf 1071983720075411622) (lf 954875280248963148)) (node (node (lf 125905424130211) (lf 1053967668673855588) (lf 125905424130211) (lf 125905424130211)) (node (lf 1679505) (lf 134702926430244) (lf 1679505) (lf 1679505)) (lf 2007267) (lf 954862087250280472))) (node (node (node (lf 106507) (lf 131952939335792) (lf 106507) (lf 106507)) (node (lf 96768634470564) (lf 8634058111277509328950) (lf 96768634470564) (lf 96768634470564)) (node (lf 136904298930389) (lf 8191246156226359771144) (lf 136904298930389) (lf 136904298930389)) (lf 3227943)) (node (node (lf 14295441541) (lf 1080962877890625576) (lf 14295441541) (lf 14295441541)) (node (lf 5033730115) (lf 8486511197877514797142) (lf 5033730115) (lf 5033730115)) (node (lf 15101305049) (lf 7969885243834116915238) (lf 15101305049) (lf 15101305049)) (lf 3473785)) (node (node (lf 10805813403) (lf 125356406571108) (lf 10805813403) (lf 10805813403)) (node (lf 129207314784459) (lf 1103500665357533196) (lf 129207314784459) (lf 129207314784459)) (lf 1925227) (lf 1026943869403299936)) (node (node (lf 8412526037914533249156) (lf 1080963978207559734) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 14295916691) (lf 1103512761730449446) (lf 14295916691) (lf 14295916691)) (lf 8121147479) (lf 8633895965198249279512)))) (node (node (node (node (lf 1204357) (lf 8412679151501408124952) (lf 1204357) (lf 1204357)) (node (lf 8486322024707295297670) (lf 1080980470881976404) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1761367) (lf 138003609010270) (lf 1761367) (lf 1761367)) (lf 140754200477940)) (node (node (lf 385041) (lf 1053942378832674870) (lf 385041) (lf 385041)) (node (lf 132503030849705) (lf 7896161338824648720460) (lf 132503030849705) (lf 132503030849705)) (node (lf 9224371956933029675210) (lf 882802294054748182) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3359063)) (node (node (lf 100615985504407) (lf 9150503887250951602216) (lf 100615985504407) (lf 100615985504407)) (node (lf 14295867589) (lf 8486529217773582450784) (lf 14295867589) (lf 14295867589)) (node (lf 15772442787) (lf 999906882167226436) (lf 15772442787) (lf 15772442787)) (lf 12080873607)) (node (node (lf 14966841503) (lf 1008918478260535372) (lf 14966841503) (lf 14966841503)) (node (lf 14832738445) (lf 138000521707546) (lf 14832738445) (lf 14832738445)) (lf 110620845065368920025317422) (lf 810740302104297496))) (node (node (node (lf 1122437) (lf 8486529178191163850776) (lf 1122437) (lf 1122437)) (node (lf 792726454291169416) (lf 1035951071677956192) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 9076798002144061571270) (lf 1103512765085892696) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 25636487262)) (node (node (lf 9731940489) (lf 1117010365802020950) (lf 9731940489) (lf 9731940489)) (node (lf 135801968320663) (lf 8265105231896812109908) (lf 135801968320663) (lf 135801968320663)) (node (lf 1826911) (lf 972868789715271718) (lf 1826911) (lf 1826911)) (lf 3391845)) (node (node (lf 10805780631) (lf 8265123222106065813544) (lf 10805780631) (lf 10805780631)) (node (lf 14430036163) (lf 134700912934920) (lf 14430036163) (lf 14430036163)) (node (lf 61029808136231) (lf 8191327254005001420868) (lf 61029808136231) (lf 61029808136231)) (lf 119858848129114)) (node (node (lf 2617548835) (lf 1080981569856733270) (lf 2617548835) (lf 2617548835)) (node (lf 16040714443) (lf 134703463268422) (lf 16040714443) (lf 16040714443)) (lf 24696987758) (lf 954857689203769368))) (node (node (node (lf 1122313) (lf 1026913084487008296) (lf 1122313) (lf 1122313)) (node (lf 129205167055019) (lf 9150503894947532996662) (lf 129205167055019) (lf 129205167055019)) (node (lf 66526963769369) (lf 738665112659066888) (lf 66526963769369) (lf 66526963769369)) (lf 3178765)) (node (node (lf 14161207443) (lf 1080958479844114472) (lf 14161207443) (lf 14161207443)) (node (lf 137451705688234) (lf 9150611997831264501844) (lf 137451705688234) (lf 137451705688234)) (node (lf 1004422578034032798) (lf 747687705076613156) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3309935)) (node (node (lf 120407194837147) (lf 8855473075661373751336) (lf 120407194837147) (lf 120407194837147)) (node (lf 1777801) (lf 137999447851020) (lf 1777801) (lf 1777801)) (lf 62129454243941) (lf 1008922873824018516)) (node (node (lf 99517413531813) (lf 1117019162968784998) (lf 99517413531813) (lf 99517413531813)) (node (lf 1974497) (lf 1103500666968145956) (lf 1974497) (lf 1974497)) (lf 2023635) (lf 1026919681288339480))) (node (node (node (lf 1155085) (lf 112162266906700) (lf 1155085) (lf 1155085)) (node (lf 1433647) (lf 8634112154473037873206) (lf 1433647) (lf 1433647)) (node (lf 16711950553) (lf 792716007184711692) (lf 16711950553) (lf 16711950553)) (lf 3211591)) (node (node (lf 14295670941) (lf 7896026211044618059816) (lf 14295670941) (lf 14295670941)) (node (lf 14161584323) (lf 9150611998930776129622) (lf 14161584323) (lf 14161584323)) (node (lf 15101272225) (lf 999890383721447462) (lf 15101272225) (lf 15101272225)) (lf 3416479)) (node (node (lf 10805813389) (lf 136351522848888) (lf 10805813389) (lf 10805813389)) (node (lf 129207314768067) (lf 1130488178931875862) (lf 129207314768067) (lf 129207314768067)) (lf 1630363545428901930) (lf 1117015861950873696)) (node (node (lf 88858040197222780681601030) (lf 123157786034272) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14698569923) (lf 1130514568553513002) (lf 14698569923) (lf 14698569923)) (lf 7986798679) (lf 963872585039921176)))) (node (node (node (node (lf 1335431) (lf 9150548914451132366872) (lf 1335431) (lf 1335431)) (node (lf 57727112241189) (lf 1026938374865059926) (lf 57727112241189) (lf 57727112241189)) (node (lf 52232641372183) (lf 1103490773510832196) (lf 52232641372183) (lf 52232641372183)) (lf 2056427)) (node (node (lf 1302673) (lf 117660227698774) (lf 1302673) (lf 1302673)) (node (lf 132503030800529) (lf 8486466156383682871372) (lf 132503030800529) (lf 132503030800529)) (node (lf 9224371956382669815962) (lf 999895884366594070) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3391835)) (node (node (lf 118208171532435) (lf 8412670153098246389800) (lf 118208171532435) (lf 118208171532435)) (node (lf 14295801989) (lf 9150621011627589025888) (lf 14295801989) (lf 14295801989)) (node (lf 1603338648727339076) (lf 108864402686022) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 126454307012619)) (node (node (lf 123705863954585) (lf 963886880033259604) (lf 123705863954585) (lf 123705863954585)) (node (lf 5302214727) (lf 1130514567479771162) (lf 5302214727) (lf 5302214727)) (lf 132507192058063) (lf 7822176175558769311768))) (node (node (node (lf 13221601413) (lf 8634112137980363456536) (lf 13221601413) (lf 13221601413)) (node (lf 96768366002312) (lf 1035953270701211748) (lf 96768366002312) (lf 96768366002312)) (node (lf 9076798002144061472918) (lf 134706147213416) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 141303889133792)) (node (node (lf 10805715081) (lf 1117015863360159840) (lf 10805715081) (lf 10805715081)) (node (lf 135252212498582) (lf 8855401042256591503444) (lf 135252212498582) (lf 135252212498582)) (node (lf 6376087639) (lf 122057603154014) (lf 6376087639) (lf 6376087639)) (lf 3359079)) (node (node (lf 119307280507017) (lf 8855419032465845207080) (lf 119307280507017) (lf 119307280507017)) (node (lf 15503909063) (lf 138000521560072) (lf 15503909063) (lf 15503909063)) (node (lf 131407143526567) (lf 8781650087062056714310) (lf 131407143526567) (lf 131407143526567)) (lf 128654941151338)) (node (node (lf 15235063971) (lf 1053962171115716698) (lf 15235063971) (lf 15235063971)) (node (lf 1695949) (lf 134704671227992) (lf 1695949) (lf 1695949)) (lf 16175194289) (lf 1026915283241828376))) (node (node (node (lf 9740061028098481635332) (lf 100067102130230) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1053944579064430763) (lf 8486457137089800208438) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 119311441764505) (lf 747672311913824264) (lf 119311441764505) (lf 119311441764505)) (lf 3244303)) (node (node (lf 14295441555) (lf 918833291304992808) (lf 14295441555) (lf 14295441555)) (node (lf 105015911309471) (lf 9150639019429028773972) (lf 105015911309471) (lf 105015911309471)) (node (lf 23623114846) (lf 8781623046772594769956) (lf 23623114846) (lf 23623114846)) (lf 3457393)) (node (node (lf 102815008776339) (lf 9150666016837537234984) (lf 102815008776339) (lf 102815008776339)) (node (lf 99739700883462732043010058) (lf 134701986709516) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 62129454243881) (lf 981902375571374166)) (node (node (lf 125906229469349) (lf 918834391621926966) (lf 125906229469349) (lf 125906229469349)) (node (lf 1080987069697327248) (lf 138000521805862) (lf 1080987069697327248) (lf 1080987069697327248)) (lf 1126035163149254866) (lf 1116991673835913240))) (node (node (node (lf 95118293082253) (lf 123157383184480) (lf 95118293082253) (lf 95118293082253)) (node (lf 11879702699) (lf 963886880972783700) (lf 11879702699) (lf 11879702699)) (node (lf 9150593986187843240088) (lf 720660612841160726) (lf 9150593986187843240088) (lf 9150593986187843240088)) (lf 3195211)) (node (node (lf 954862087519273106) (lf 8486322021404397453352) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 15235342531) (lf 9150639020528540401750) (lf 15235342531) (lf 15235342531)) (node (lf 1859683) (lf 118760007925848) (lf 1859683) (lf 1859683)) (lf 3441023)) (node (node (lf 1302559) (lf 1008906383632629814) (lf 1302559) (lf 1302559)) (node (lf 1053962173263995074) (lf 138000521674774) (lf 1053962173263995074) (lf 1053962173263995074)) (lf 131407411765419) (lf 1117019159478976523)) (node (node (lf 100616656707747) (lf 131953879056496) (lf 100616656707747) (lf 100616656707747)) (node (lf 1531272257522516036) (lf 134703329181764) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 16712130775) (lf 8265060162915189489688)))) (node (node (node (node (lf 1597603) (lf 8634058094784834912280) (lf 1597603) (lf 1597603)) (node (lf 2751766537) (lf 1117010367412633686) (lf 2751766537) (lf 2751766537)) (node (lf 103367511432038939215052822) (lf 1130525565549002822) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 2056413)) (node (node (lf 1433735) (lf 131953878859888) (lf 1433735) (lf 1433735)) (node (lf 1080961229026295952) (lf 8486529206778466173004) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 14832853149) (lf 1071961174986047510) (lf 14832853149) (lf 14832853149)) (lf 3318163)) (node (node (lf 7895918115861830975622) (lf 9150539916047970631720) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 8412670172895966150788) (lf 8855473108646722584676) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 134155788370116) (lf 111063425941578) (lf 134155788370116) (lf 134155788370116)) (lf 1008898684568207400)) (node (node (lf 123705863905425) (lf 1035944474071318612) (lf 123705863905425) (lf 123705863905425)) (node (lf 7449731143) (lf 137999716450340) (lf 7449731143) (lf 7449731143)) (lf 1080995317913796814) (lf 8412471985918548705304))) (node (node (node (lf 73735) (lf 9150638986443679940632) (lf 73735) (lf 73735)) (node (lf 10994736874783047434250) (lf 1053968768722354278) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 66526426882133) (lf 675614717875765256) (lf 66526426882133) (lf 66526426882133)) (lf 3252619)) (node (node (lf 1319057) (lf 1080990364876013670) (lf 1319057) (lf 1319057)) (node (lf 991287) (lf 9150566961834990714964) (lf 991287) (lf 991287)) (node (lf 123710025162959) (lf 12751994984) (lf 123710025162959) (lf 123710025162959)) (lf 3178857)) (node (node (lf 119307817394313) (lf 8634085125178692206632) (lf 119307817394313) (lf 119307817394313)) (node (lf 14564253893) (lf 1103500665089097736) (lf 14564253893) (lf 14564253893)) (node (lf 131407143297191) (lf 999917871512141912) (lf 131407143297191) (lf 131407143297191)) (lf 963870384875814966)) (node (node (lf 1017906985415508131) (lf 1035951071141085280) (lf 1017906985415508131) (lf 1017906985415508131)) (node (lf 1974479) (lf 134706147623022) (lf 1974479) (lf 1974479)) (lf 974931) (lf 1116987275789402136))) (node (node (node (lf 10268844169) (lf 117659288174678) (lf 10268844169) (lf 10268844169)) (node (lf 97318390292621) (lf 8634040096878999814198) (lf 97318390292621) (lf 97318390292621)) (node (lf 16711885015) (lf 96766150901768) (lf 16711885015) (lf 16711885015)) (lf 3293463)) (node (node (lf 10537345157) (lf 1008905283852566568) (lf 10537345157) (lf 10537345157)) (node (lf 105015575691422) (lf 8634058128869695373398) (lf 105015575691422) (lf 105015575691422)) (node (lf 15101321433) (lf 972881984257458214) (lf 15101321433) (lf 15101321433)) (lf 3375481)) (node (node (lf 981871590655615122) (lf 116560313548884) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 120410416455883) (lf 1103489670241091596) (lf 120410416455883) (lf 120410416455883)) (lf 66527500738601) (lf 1117010364392734806)) (node (node (lf 125905692565637) (lf 1008906384169500726) (lf 125905692565637) (lf 125905692565637)) (node (lf 6107619411) (lf 1130512369261789222) (lf 6107619411) (lf 6107619411)) (lf 2007221) (lf 8043600154838469885976))) (node (node (node (lf 112710479093893) (lf 131953476206704) (lf 112710479093893) (lf 112710479093893)) (node (lf 11745452199) (lf 1008923976758198358) (lf 11745452199) (lf 11745452199)) (node (lf 1558297154224275482) (lf 104464343285782) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3391821)) (node (node (lf 1237015) (lf 1008908582387449896) (lf 1237015) (lf 1237015)) (node (lf 1613893) (lf 8855446081551400173658) (lf 1613893) (lf 1613893)) (node (lf 15504023779) (lf 999917876343980120) (lf 15504023779) (lf 15504023779)) (lf 94568201642008)) (node (node (lf 10805829783) (lf 116560716202068) (lf 10805829783) (lf 10805829783)) (node (lf 182524098199620) (lf 1130514567211335702) (lf 182524098199620) (lf 182524098199620)) (lf 1126030764498567338) (lf 954848893110747160)) (node (node (lf 127005875314855) (lf 1080976072835465292) (lf 127005875314855) (lf 127005875314855)) (node (lf 121510599237843) (lf 138003608895582) (lf 121510599237843) (lf 121510599237843)) (lf 16577650871) (lf 8265096191712208519192))))) (node (node (node (node (node (lf 548899) (lf 9150539907251877609496) (lf 548899) (lf 548899)) (node (lf 8486285992611741450374) (lf 1026937275353432148) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14564368581) (lf 138001998397510) (lf 14564368581) (lf 14564368581)) (lf 1693419988264484952)) (node (node (lf 918828892453732493) (lf 1008906382558887990) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 16040583343) (lf 1117018064396681316) (lf 16040583343) (lf 16040583343)) (node (lf 122610245066907) (lf 1071944682311630870) (lf 122610245066907) (lf 122610245066907)) (lf 3424597)) (node (node (lf 87421443301523) (lf 8265060171711282511912) (lf 87421443301523) (lf 87421443301523)) (node (lf 117111747289283) (lf 8855491117547673960538) (lf 117111747289283) (lf 117111747289283)) (node (lf 15504007363) (lf 130853695766632) (lf 15504007363) (lf 15504007363)) (lf 1008889888475185176)) (node (node (lf 14966579355) (lf 131953878990960) (lf 14966579355) (lf 14966579355)) (node (lf 14832738507) (lf 137999447965722) (lf 14832738507) (lf 14832738507)) (lf 7584211051) (lf 1080949682677350424))) (node (node (node (lf 2483134469) (lf 8634085116382599184408) (lf 2483134469) (lf 2483134469)) (node (lf 92919941079177) (lf 1080983769416859738) (lf 92919941079177) (lf 92919941079177)) (node (lf 118211661586583) (lf 1130534361910591562) (lf 118211661586583) (lf 118211661586583)) (lf 210014640652382)) (node (node (lf 927837191354318982) (lf 1053958871507091540) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 105015642742935) (lf 9150621000632472748108) (lf 105015642742935) (lf 105015642742935)) (node (lf 14832803997) (lf 7969876230037792391194) (lf 14832803997) (lf 14832803997)) (lf 3490145)) (node (node (lf 48929945346057) (lf 8634040089182418419752) (lf 48929945346057) (lf 48929945346057)) (node (lf 12027736550504854511622) (lf 9150666050922397696102) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 61029942616135) (lf 130854635290728) (lf 61029942616135) (lf 61029942616135)) (lf 100067638829110)) (node (node (lf 1008894837821472912) (lf 1008923975818674262) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 1958095) (lf 16845766816) (lf 1958095) (lf 1958095)) (lf 1974385) (lf 98967590469656))) (node (node (node (lf 1237127) (lf 963862689703706664) (lf 1237127) (lf 1237127)) (node (lf 102815948431523) (lf 1117024661063794800) (lf 102815948431523) (lf 102815948431523)) (node (lf 66526963769429) (lf 87970057879560) (lf 66526963769429) (lf 66526963769429)) (lf 3178761)) (node (node (lf 1269907) (lf 102266125484072) (lf 1269907) (lf 1269907)) (node (lf 991257) (lf 8486529211176512684116) (lf 991257) (lf 991257)) (node (lf 1008928926708973726) (lf 122056528953438) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 3457387)) (node (node (lf 10404368998033136959498) (lf 8855464068462118993960) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 1777861) (lf 1103512759717183496) (lf 1777861) (lf 1777861)) (lf 1108012517094375590) (lf 1008918475777507404)) (node (node (lf 99517413499043) (lf 1080989266438127716) (lf 99517413499043) (lf 99517413499043)) (node (lf 16175079629) (lf 138001461313572) (lf 16175079629) (lf 16175079629)) (lf 2007251) (lf 963869286505037848))) (node (node (node (lf 221195) (lf 136350985846904) (lf 221195) (lf 221195)) (node (lf 96768634470540) (lf 8855446061760190873654) (lf 96768634470540) (lf 96768634470540)) (node (lf 16711885013) (lf 8781541966586139164680) (lf 16711885013) (lf 16711885013)) (lf 3309863)) (node (node (lf 14295670937) (lf 1116991674909655080) (lf 14295670937) (lf 14295670937)) (node (lf 5033746499) (lf 8855446079352376918102) (lf 5033746499) (lf 5033746499)) (node (lf 123709890961569) (lf 8191246172719034187814) (lf 123709890961569) (lf 123709890961569)) (lf 3506553)) (node (node (lf 88521223397517) (lf 126455918198886) (lf 88521223397517) (lf 88521223397517)) (node (lf 120410416439491) (lf 1103503963892465676) (lf 120410416439491) (lf 120410416439491)) (lf 61030076604459) (lf 1035951068658057312)) (node (node (lf 8412526040113556504708) (lf 1116992775226589238) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14698602707) (lf 138000521838634) (lf 14698602707) (lf 14698602707)) (lf 974951) (lf 8855256894083166552088)))) (node (node (node (node (lf 1335429) (lf 8486466127796380549144) (lf 1335429) (lf 1335429)) (node (lf 1384489) (lf 1117009267901005908) (lf 1384489) (lf 1384489)) (node (lf 52232775721031) (lf 16845881448) (lf 52232775721031) (lf 52232775721031)) (lf 1153058410315284696)) (node (node (lf 647185) (lf 1080963976596946998) (lf 647185) (lf 647185)) (node (lf 97318390276241) (lf 8265096220299510841420) (lf 97318390276241) (lf 97318390276241)) (node (lf 9224371956933029675162) (lf 891809493309505558) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3424599)) (node (node (lf 118208171548823) (lf 7896161319033439420456) (lf 118208171548823) (lf 118208171548823)) (node (lf 15369609413) (lf 9150612004428334268512) (lf 15369609413) (lf 15369609413)) (node (lf 8634112179769926238370) (lf 1071964476205285444) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 100066028216374)) (node (node (lf 8191210140627843104918) (lf 1026932876770050124) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 121509793800333) (lf 138001461231642) (lf 121509793800333) (lf 121509793800333)) (lf 132507192090855) (lf 6715371531134182948888))) (node (node (node (lf 11074084997) (lf 8634103130781108699160) (lf 11074084997) (lf 11074084997)) (node (lf 96768366002340) (lf 1053965470187470944) (lf 96768366002340) (lf 96768366002340)) (node (lf 8191327264458147414166) (lf 1130534362850115672) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 17249018097)) (node (node (lf 10805715085) (lf 1008926173768187994) (lf 10805715085) (lf 10805715085)) (node (lf 104465886920854) (lf 8412679184486756958292) (lf 104465886920854) (lf 104465886920854)) (node (lf 53332690034775) (lf 999890387479543846) (lf 53332690034775) (lf 53332690034775)) (lf 3424613)) (node (node (lf 10268893321) (lf 8412697174696010661928) (lf 10268893321) (lf 10268893321)) (node (lf 15503777987) (lf 137999447818248) (lf 15503777987) (lf 15503777987)) (node (lf 108203214782563847118798918) (lf 1071964470836527172) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 123157383012448)) (node (node (lf 2886000675) (lf 1117010366875762774) (lf 2886000675) (lf 2886000675)) (node (lf 14966972615) (lf 138001998151750) (lf 14966972615) (lf 14966972615)) (lf 24696987752) (lf 963864888458526744))) (node (node (node (lf 79790579942186610048679940) (lf 1080956280015552552) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 129205167022243) (lf 7896161326730020814902) (lf 129205167022243) (lf 129205167022243)) (node (lf 123709622509781) (lf 792724803009429512) (lf 123709622509781) (lf 123709622509781)) (lf 3244301)) (node (node (lf 14161240211) (lf 1116987276863143976) (lf 14161240211) (lf 14161240211)) (node (lf 137451705688218) (lf 8634112170965712289876) (lf 137451705688218) (lf 137451705688218)) (node (lf 1843297) (lf 96768029949988) (lf 1843297) (lf 1843297)) (lf 3375473)) (node (node (lf 102814874558611) (lf 9150620980841263448104) (lf 102814874558611) (lf 102814874558611)) (node (lf 118760544960648) (lf 1103472078054785036) (lf 118760544960648) (lf 118760544960648)) (lf 66527500755045) (lf 1035944471588290644)) (node (node (lf 95119098552453) (lf 1080992564973011050) (lf 95119098552453) (lf 95119098552453)) (node (lf 1843345) (lf 134701181108260) (lf 1843345) (lf 1843345)) (lf 2056419) (lf 1035926880543096856))) (node (node (node (lf 1206973497100812292) (lf 116560313417812) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 3154468903) (lf 9150620988537844842550) (lf 3154468903) (lf 3154468903)) (node (lf 15101272217) (lf 7453178237092054122508) (lf 15101272217) (lf 15101272217)) (lf 3227975)) (node (node (lf 14295670917) (lf 8043600163634562908200) (lf 14295670917) (lf 14295670917)) (node (lf 15235326147) (lf 8634112172065223917654) (lf 15235326147) (lf 15235326147)) (node (lf 141302345441441) (lf 8781650069469870669862) (lf 141302345441441) (lf 141302345441441)) (lf 3359103)) (node (node (lf 14832378013) (lf 102266796605494) (lf 14832378013) (lf 14832378013)) (node (lf 981897982156300482) (lf 134700913049622) (lf 981897982156300482) (lf 981897982156300482)) (lf 1630361895557480490) (lf 1053968765702455398)) (node (node (lf 88859811084653856798556166) (lf 125356809289828) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14698569875) (lf 1130525563669954602) (lf 14698569875) (lf 14698569875)) (lf 7986798647) (lf 1026922979823222808)))) (node (node (node (node (lf 1597575) (lf 8265123213309972791320) (lf 1597575) (lf 1597575)) (node (lf 2751782921) (lf 1035945574119817302) (lf 2751782921) (lf 2751782921)) (node (lf 103367511432038939215151174) (lf 1103500669115629636) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 2056411)) (node (node (lf 1433745) (lf 125356809093220) (lf 1433745) (lf 1433745)) (node (lf 797232803100295312) (lf 9150548943038434689100) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 15101305051) (lf 891817189890899990) (lf 15101305051) (lf 15101305051)) (lf 3440987)) (node (node (lf 118209782145171) (lf 8486457129393218813992) (lf 118209782145171) (lf 118209782145171)) (node (lf 15369543813) (lf 8855491120846208843872) (lf 15369543813) (lf 15369543813)) (node (lf 1603338648727339044) (lf 1071965575716913222) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 136349911933048)) (node (node (lf 88521223381137) (lf 981901278542774356) (lf 88521223381137) (lf 88521223381137)) (node (lf 6375989323) (lf 137999044902938) (lf 6375989323) (lf 6375989323)) (lf 132507192058031) (lf 7895963151853741735960))) (node (node (node (lf 1351813) (lf 8855473066865280729112) (lf 1351813) (lf 1351813)) (node (lf 96768365985928) (lf 1053967669210726500) (lf 96768365985928) (lf 96768365985928)) (node (lf 9076798001593970114710) (lf 138004682096744) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3187075)) (node (node (lf 11879456905) (lf 1035953269090599012) (lf 11879456905) (lf 11879456905)) (node (lf 1107989974220062870) (lf 9150548947436481200212) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 123710025195735) (lf 11812470888) (lf 123710025195735) (lf 123710025195735)) (lf 3408231)) (node (node (lf 10805780617) (lf 9150566937645734903848) (lf 10805780617) (lf 10805780617)) (node (lf 127008023044291) (lf 138001461084168) (lf 127008023044291) (lf 127008023044291)) (node (lf 127008828350631) (lf 8191327257303536304202) (lf 127008828350631) (lf 127008828350631)) (lf 131953476034672)) (node (node (lf 11476983971) (lf 1080983768879988826) (lf 11476983971) (lf 11476983971)) (node (lf 15101190349) (lf 138003206111320) (lf 15101190349) (lf 15101190349)) (lf 17248952497) (lf 1035922482496585752))) (node (node (node (lf 10268778629) (lf 12483657884) (lf 10268778629) (lf 10268778629)) (node (lf 1053944578930204834) (lf 8855392018564662329398) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 15101272279) (lf 8781397851398063046664) (lf 15101272279) (lf 15101272279)) (lf 3162391)) (node (node (lf 12147990675) (lf 954862088324022312) (lf 12147990675) (lf 12147990675)) (node (lf 105015844192430) (lf 9150666041026793046100) (lf 105015844192430) (lf 105015844192430)) (node (lf 193520556818520) (lf 972874287676063782) (lf 193520556818520) (lf 193520556818520)) (lf 3482023)) (node (node (lf 120409073901723) (lf 100067639132214) (lf 120409073901723) (lf 120409073901723)) (node (lf 99740291179273090748661770) (lf 138000521592844) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 66527500754985) (lf 1008923973335646294)) (node (node (lf 125905424130181) (lf 954863188640956470) (lf 125905424130181) (lf 125905424130181)) (node (lf 1728595) (lf 138001461329958) (lf 1728595) (lf 1728595)) (lf 2040053) (lf 7527091320773662916632))) (node (node (node (lf 112710479126669) (lf 125356406440036) (lf 112710479126669) (lf 112710479126669)) (node (lf 11879702695) (lf 1008922877246570580) (lf 11879702695) (lf 11879702695)) (node (lf 1794139) (lf 792718206879088662) (lf 1794139) (lf 1794139)) (lf 3244363)) (node (node (lf 954862087250788484) (lf 8855256902879259574312) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 14161633475) (lf 9150666042126304673878) (lf 14161633475) (lf 14161633475)) (node (lf 6913040483) (lf 122058542809182) (lf 6913040483) (lf 6913040483)) (lf 3473791)) (node (node (lf 2080595991) (lf 1026920782142144566) (lf 2080595991) (lf 2080595991)) (node (lf 1053962173398212802) (lf 138001461198870) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 129207851638955) (lf 756690509506084888)) (node (node (lf 127004935774371) (lf 136351925567608) (lf 127004935774371) (lf 127004935774371)) (node (lf 186922882998354) (lf 138001998282822) (lf 186922882998354) (lf 186922882998354)) (lf 16712130743) (lf 8633995044390051610648)))) (node (node (node (node (lf 873787397950718084) (lf 8855419023669752184856) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 7046766629) (lf 1008926175378800730) (lf 7046766629) (lf 7046766629)) (node (lf 119311441748119) (lf 134703462809670) (lf 119311441748119) (lf 119311441748119)) (lf 2105589)) (node (node (lf 1695879) (lf 136351925371000) (lf 1695879) (lf 1695879)) (node (lf 1080961228892078224) (lf 8855464088253328293964) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 15101305045) (lf 7969876227838769135638) (lf 15101305045) (lf 15101305045)) (lf 3375457)) (node (node (lf 7896026202252887867526) (lf 8043744278822639026216) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1630279) (lf 9150621013826612281444) (lf 1630279) (lf 1630279)) (node (lf 134155788370084) (lf 999917877283504216) (lf 134155788370084) (lf 134155788370084)) (lf 1116985075625295912)) (node (node (lf 725166411895472272) (lf 1053958872580833364) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 7449862223) (lf 134701315784742) (lf 7449862223) (lf 7449862223)) (lf 1080995317913796782) (lf 8486258962213521129496))) (node (node (node (lf 188423) (lf 9150666008041444212760) (lf 188423) (lf 188423)) (node (lf 10994736874783047434250) (lf 1080990366486626406) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 48934106603545) (lf 7305604282303086018568) (lf 48934106603545) (lf 48934106603545)) (lf 3260675)) (node (node (lf 1450129) (lf 1117019161895043174) (lf 1450129) (lf 1450129)) (node (lf 8120623145) (lf 8412724220483030745172) (lf 8120623145) (lf 8120623145)) (node (lf 123710025162911) (lf 130854635700334) (lf 123710025162911) (lf 123710025162911)) (lf 3211625)) (node (node (lf 972865490711134344) (lf 8855446054063609479208) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 13356277897) (lf 1130522262853320712) (lf 13356277897) (lf 13356277897)) (node (lf 135805189808295) (lf 8781650096957661364312) (lf 135805189808295) (lf 135805189808295)) (lf 1008906381149601846)) (node (node (lf 1351717) (lf 1053965469650600032) (lf 1351717) (lf 1351717)) (node (lf 16175079631) (lf 138004682506350) (lf 16175079631) (lf 16175079631)) (lf 811091) (lf 819754098428919832))) (node (node (node (lf 11342585993) (lf 125355869569124) (lf 11342585993) (lf 11342585993)) (node (lf 95119232770189) (lf 8855401025763917086774) (lf 95119232770189) (lf 95119232770189)) (node (lf 14564384921) (lf 1071953477465128968) (lf 14564384921) (lf 14564384921)) (lf 3195163)) (node (node (lf 12147990681) (lf 1026919682362081320) (lf 12147990681) (lf 12147990681)) (node (lf 860289795624386718) (lf 8855419057754612645974) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 123710025179297) (lf 999903582021730342) (lf 123710025179297) (lf 123710025179297)) (lf 3408249)) (node (node (lf 981886983952629915) (lf 117659825176662) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 129206509478091) (lf 1103490769752735756) (lf 129206509478091) (lf 129206509478091)) (lf 66528037642281) (lf 1008926172358901850)) (node (node (lf 125906229436549) (lf 1026920782679015478) (lf 125906229436549) (lf 125906229436549)) (node (lf 14430150867) (lf 1130514568285077542) (lf 14430150867) (lf 14430150867)) (lf 2023543) (lf 8264961083723387158552))) (node (node (node (lf 112711552966797) (lf 136351522717816) (lf 112711552966797) (lf 112711552966797)) (node (lf 12819226795) (lf 1008926175781453914) (lf 12819226795) (lf 12819226795)) (node (lf 1558297154224209946) (lf 891800697216483350) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3457357)) (node (node (lf 47832447000599) (lf 1053944578661236776) (lf 47832447000599) (lf 47832447000599)) (node (lf 55531042086981) (lf 9150593986731289870426) (lf 55531042086981) (lf 55531042086981)) (node (lf 15772459235) (lf 118759067811928) (lf 15772459235) (lf 15772459235)) (lf 98966248153112)) (node (node (lf 12819112095) (lf 123157785968736) (lf 12819112095) (lf 12819112095)) (node (lf 182524098199564) (lf 1130525562327777302) (lf 182524098199564) (lf 182524098199564)) (lf 1126029114627145898) (lf 963856092365504536)) (node (node (lf 100617059360931) (lf 1117004869854494796) (lf 100617059360931) (lf 100617059360931)) (node (lf 119311307530437) (lf 16443113576) (lf 119311307530437) (lf 119311307530437)) (lf 1117028512710705334) (lf 8412670144302153367576))))))
set_option maxRecDepth 524288 in
private def p31892 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2ddc1528bd713e608941504a898c32185454582d705b6028c0c281890b4237dc5b6858903fa2a225b6cb6d0b92185430c8b89056a0a945254e5f8bd212cc3154e5d98120e646094e5b830a0b7a72cc0c702c5382672c8e089bdb060c6f64e239c46396614382790111395e14382da8ddf1bc43778dc8972b2e2c2b38b949cab02d409980629ca726e425a89ae9ca3172430c82b503120b6a727c5470b4939361d380a69c970ecc2644e47805a389a721c0c71c05389e02280b900c52fae7138b7083e301046f781f10a5a2faa324c6db0c9138fe05182de9c770a945364b618c2e185454e837307122d82713c177170d306e30c85c902fe0ad416f4bdf97be14b460d4e259aaa1aaa6fdc033010137c60e0822e9bab1bac3344bdd8a862c0a331c3af1be1198632886e90c9919061d08dfa8c6f0e641ce8c1a8007198433386370c82191c33980028c7b18f432a80908007000c029463b81220c8c32a83298db619ba16cc04100862f7211ec1ab04b102261078e291bee2f5416c8dd5011238947238be7035e06246f68b8d04e6389c33186670c76190411e867317fa0e9472180410c2e37ec5fc84cd1be210345fb852d05ce0ca2713c2730082392a11ec6690cea38fc6fd8bf90ace08f26fdc6170c2a37ea712ce291bfb18646fe4dff85ce10541944dd59bee390c7148bd504e601041078dd502ea06240c28b75171a019c7124dd585b238a45ea8df71baa391c5f38e3b1bfe389a71dc1af04e601041078e3b1c9707bc2948c009be3185c6f84e3b9bda2e3472182730082185c332863d0caa38ec0484e498a5a159c5444e478c32185413f825504be08ba722c52d0645375630c861500ce01a45c68be71baa09fc00c82589c4f2dd472182730082083c712c0910caa18f433282a50082186430a81ed1bde06ac5f38e1b84fe09626ffce271c362e9a16cc61905b20b5a6f8c42b09990b667148df71c4a2f547098df117ce06bc139820f00820a8c0f686650c7a19542e482d9174e37fc15a4e438c2e18541cc839d1c832fe454e8bf69bff2d5c03286171ada2ff41cf809101562cd409980bd0c2e35b402385d10b92069c27680c51bfe047271fc39f07420e8c5fc8bf71c7b159c173847906b10b6630b82d91bda2e3471dc17917fa38e66b68ba69c6f05fc16d4e35805a018a719c3a1014d38c632c86db0ca938be20a8adc8007000c1914e2d8ace2df2715c06700d22e2a714c2830c32389416d4e27971a05dc5ba4e2582fe2e9a711c6191c43061416d4e1f8c32381a70ec1770201386e0b38e049c3301140314e178dd6197a709c6190c2a099c135827f1c25385630c8ddd812a3772709c1b304b13846374866a9c1f05fc706c6191c1709e416d4e098c320b6a703c28305b5381630c861702bd37a62e4804700920ad46f44e03830a3752700c0c50235195e32b86e90c8d37fe1a1842c9bfb0b6416b4dfb87120dca6fbcdf70c320b6c13c8c029bf319043334df782fe2efa6fac283056937ce37986c38dda1b0a6f6c6190c2e37b26f8c6190c2a09fc12a4def835e07b26f6c0cb02c537ae30b861507360e5c6118a9d184d37a630c809b013a0b7a6f3c095012e0b7a6f2c0490506378e0d882049bc3186c2e485c30c19377e02482830362081a36ac5ab0c87190c36a4ddd812e0b6a6edc5e10c52355e6ab86069bb3004400e81e09baf18742e885c30626102a6eac6190c2e058a16cc5c905690b5e16c80a105ad374e2ed830d094a102a6e8c5db08a6183a0dcc1b90ba9373e2eb84670c15191632286e69b9b018411a4dcb82220ad26e4c5e10c55371e35084d29b8b0b1c3da4db3831a36cc16d46118bae11743084dc38bee36fa6d8cdb109a537062eb862f0c1536fe2eb86109b7b362400f4dbb8886134a6dcc68707ed36de01981e29b6b17ac3154db3814a132a6d8c6850dda1a826d7c3db07ed1a1e37186869b5b175c2f9860c9b571a0c349c6f10d2536a62eb860a9b4f105c6d2c6830d1b1bc434642cf8c320b3a6d1c0190036143a6d0c4a900ee066c0b94d9f83760a041294d9d8be2110c6cdc0ff0831366613f82509b2f09f41294d958c4e364e2d48d918dde1bc436746a38dc21b8c351451d8bb214726c7c2cf05a206cc6c6c27f04a52a7e02280b70456018a21ac2f108692a761d482f106ed1b2e3658a9d0a9a15645534a9d9552153c55246cb95422a7c2a98a9c8c2718c430942d18c320b42338c6710cb71b2c32d4d8b813e007a6c4c1b50ba9361e1d583769b0b17d42624d838766029a6c0c0c907e135fe2e585d3086135f62f986109af70bb417785d49af312c426a4d77818a03ca0d4c093013606920d1c1a9012a068a6bac46d0c2535ce2eb86129ae30a746b7c0a1034913c606981c7003d13a613d85a2886b0ea41b7442f886a173421744e189e213a431244db89c2136c3124d698bba075429144c785d635a2262c4c7014613126b6c18109c635ae1d284c89ad30e141d0836e9acf077c0e5801e9acb12a43124d63836e09426b0c6df0d5b1bb43564d5f894218926aec5cd030606141594d5b86a612026acc3bb079e029a6abc6dd1aab1bc43774d53819e05726a8c5d30b9a151c2a082850409353e6a78ac3087a2b9a6a7c441088e2ad26a6c3e307ca007a6a5c4690fa535260db827d0419351e25783dd08f5351615e82c511ed) (ReplayFast.packedGroup 6 0x186430b80a1014608f40a28669028605f45c18a6314f610442598c2f09da29fa531c23d028605f405080a3028a19a4611818114c52b7611e814302fe3012531c5c90ba20d0421846698c2a168461385b517ed05160a1818102fe05f400280ab047a29740a2865f17d217442e4831f086e185c30a8c0d16ee304c5ad84150c822dec56e465f828606040bf8005015619466068b5b08f239aa11fcbef16a611e43208bec828b17440a181810b9205f418f84370146028430b86150c32168453181450b6a2ff420a8a7a828b00140518615014216840a18181015616d45ab8bfd0c822dd20a1c005015608f452e804d0c2e18545d28b4d0c822ecc0a18bbf0ace05145d78ba903123a2c5b88479024a20741a0813e828b00140558b4d0c822ecc11e8a5d174a050c5df85670c2e172430a85d1063e2ea40c4818d1d162dc421b84791c5d050e05180a10c2a2e9c2d04005847a39ec05180a10c2e1854328800517262a746138b94800b19447448e7b047a297471581750146028401e8005047e05fc0c081431716024432986eb0cbe051211fc0050ca239ec11e8a5d1c5605d405180a1007a185c30a823f031a050c5bf8b91153a051432f86eb0ca63974048423f8ca208f452e80a301422dfc11f8b7d028508fe11e8e890ca22e2c0028e7b14ba38ac0ba803d0122194c375865f1c5605d40a240058ca200140bf81810cb90016328823d0146028430b8615173206340a1800517222a746138e5c828730141388c07184e304a002cb99031606343288e7b047a297471581750146028401e86170c2a024432986eb0cbe19a46038a9d184e30740a18005018608fc7168b82983b063411e8c0594ba2fa25cccbb90c2e185423c8b91153a2eca5c8c651175d2e2e05180a10c2e18547478deb183a30cc6124b7f8ca208f405180a1184e2eba32ec6170c2a301c6068a9d08f23022328ce7b047a29747158175007a3a4474a865117322e2c5c8827101211946748823d14ba185c30a86190ca22a0c32e818d17d2304c6028b7b8ace302232ec6171d0e185430c8651150638f4748831f1cf6173c2e4818f1bee162c2a08a808ca319747438e3d1d2a3a4473d823d14ba38ac0ba803d0ca22dfc04846519d0e2dec06186509d0f38f4748831f047a297430b85c90c2a17440bf81811d162fa46098c0516ee10dc20a8c090ace11e456e4e7f97d209c46094b7f847a297473d818f16fb37dc1388ba496f7195436d86591c7a39fa328ce3d1d2a08f405180a10136185c30a8b7f08f22df41bb865105d62dea71ece951d2239ec11e8a5d1c5605d401e80fd03123a1c5f48c1304e2024432986eb0cea301471e8c08980b39ec11e8a5d1c563a540ba803d1d22304c5f482710122028c050809b0c2e18541bb865105d6301273fc175007a3a2c5b884151d192e4674a8e91047a39ec05180a10136185c30a8b9506ee19441758b90972b08f452e8e7b11fe2e545cc43598ace0d62328c6550db619bc32886e90c8e0b8400e803d004a014c191820f1cfd3a56748839d1d2737dc6094e919d12028c0508e8f8c2a378a746c12502053a2e32e8c0d02fe2ee2744c23d1d0338a45f94c278c2a3a02612ca9d184918de31b8c23072a309a743cc0d03162dda741c651012139ae3208c08974f16d45d34c1b953a301a5dbcc1304e62f5a5bac47917f108f611e817d03122ea211ec23d01422ddc60d8b7094c716d45ba46678ace2a0a11ec0fd1cf6028432e823d171e306c5c3465d830206345d4423d9d06085c05080fd1d0e3a0c2e4823d056e2ea41528b6d018605d401e86170c2a2edc0f686670d3a19747358105024e10546058c07153a302423c84b309da298a5dbc0a3014218541398bf31bc6304a11ece8301fa028c05086150c32306c16b82a3047a09cc5d38de3177d08f601e80c301fa05d4026823d0cce1a7432e8e6b020a2edc20a8341175d3a1e6068c1b17713a160928e6a9d0703f40508ba118362f5a5b6c0a10c2a18640d581af16d9014601e80509867028c0508615072a0e6460e8c331d0314f42d24e7f8a4a081a11ec0a10c2a18646f781ed047a2e926f5c39f1bd52e765d28e35173939f610d8c0e9cf705ec0c28ba89c6b06cc71a4e798cde0c8273bc1b304cd39d630a861904ba0952330c661012139ce0d981e09ce30c146b34e358c2a186412d8256976f38d45db4e6f806e06c40f0464f807a02ac3274e6d812a0a5a327c06f00a21926324864e9cd7030c0804e6987ba12bc23e4e6780922a2a11dc06904752e5e2ca85cf0b920e8c2a04b2b84ee0a5a544c27504b1297630a86191cc123fe47f8ded14ba172430c82b3056a061470348ff971a297447f820f0b922cac022802d016e018c0978a8905652cae5cb8b2a9cc719bc1914b979cc62e5a732c0b104c20a5a731c22311fd37ee05882611bf539860db827d04b138d65b88127165d388e04a809b1c69378e2da85a09713160c2a546458c8a1a2a545c2771bc5299637986958dda1a5252ec8ff0c320b5c2e186170b92186c30a82c505720b0c5388a650fca183c230847114ba131425a8c0c8dc31b8c3704a4b9c1e384a47fc6150c32292c47f46918d221aa437c46858dda1a12525ca4b15162fca5b6c25917d12a2e5258e2317192a267078b869497170c2e486150c322614148828915122e3c6f682b31496)) (q (ReplayFast.packedGroup 6 0x1984039409197d2022c03883430b92173c2a586150c3230245eb8c071c923a4a038cb37000b024403880051c3d01c60a280050c2e185430c807102c6006c1bb80a50c7501c61ac809100e200142e4861904f2383c16f82b51bda2e1a0a2c07111fe07b4048863b04fe0a1c0a2463b8c32001416d809086b301c45c641ed8cce02420a2cbf917ce159c601409180e2001430b86191cb22e3a047ce110c8d022e1d3865e80e3001430b861500e20244054864d011629fc3208a63011e37dc71480890c762f540a28bf6811f0a1c1d38b7a8117193404880ab011e022c04680a900e2019c002803d0c3209e4707866b05be2ecc5a682a30cba37a40538ba507460e9c5d78df706b219dc36d86590cca07b45d082a71d0a2dc2326cbf30ca20014038864d0c2e173c2e486150cc6012413b86691d2619bc60483a30ca6159c60785410a4e2c0a331c651000a01c404880ab0c9a02a430b85cf0b9218545ad8e9317ae190460485670ec6198c1d180a71cfa24cc1468b070b122f72331cbd71d26185c2e785c90c2a152c603852d160519465f980910156049a326c3a70cbe2fca1c9ce170cd9021e0598086810302cc0404091812201c400286170c2a0e4c3268c031c5202245ea863b17ee19440a2c3a3028a2f9c2b382171265051613f81448c7738a431d46518c2e1854720464d8ca20e4a31dc31f0b92173c2a586170c322f54601852d15010e4e5f98091800a18ec024827701220e4c33740918c7609dc002809115ba383c326889a812318ec13b80050c320b6c048863b04ee0124002866f0ca70e8c60340918c7609dc04886190cc5024631d827714ba01c40338005007a194c32f80908ca718ec13b8a5d00e2019c002803d074e024673f80910ca61bac33a8be91d2619a4604835985ce0d6244dc179181907b600282790c320b7c1518e0f007a085c0f68def035a2e72333c61904f2198e00282da8c77001470680710c2e185431d83930cbe39743318c1a8c7718ec26ec4dd181918ee05f8071000a185c30a861902f218ec32f8e930cc6301c0258a9d1812029c13a866717d1198e7498bd70c2e173c2e48619063e14b42a58a808c772f5c033803d07420e8c1d38c09180e2edc74982e70a5a18ea32ac275014d108614980a683e300d4041412796b619745f44071800a07c403880a909ba2c5c13c83a516f501c6002861900e2381c5f98071000a2d84081c0bf16ad01c603881f1000a040c0938bf70cc637f2093c103000a2d8413c8b7c8207049c2c180710c2e18546038103153a3972093c6551d25040e5db807103e2185c0028b61099a1034033803d180e198c2108b771816030c0bb8127012238c4081465596c2197c5f98651800a186472b407180e22c5c0f844dd8c2e35b45d44071863e185c0f8800516c213242668067007a172430c85d100e2194413b864d11363a4c31b8a7b04e22b74048865509ba302256ec1410c322fac5d482a705bd1956173840d007a195436d8e7894f7297430b84c9099a172430c85d117d2137626e82df054e10ca44dc2771d1d01c60f8800500e219345d98ba90cd709e4334464d8c2e35b2038c31f16c22a0c749806703e229ec33586e90c9a050430e86170c2a18641a88b4915ba01b4010807106a6226c6b6817294f70e7418f8617000a1334206803d14f60b841738b7f17be0c9a5bfc6170c2a0dda5bec0bf16f737a40534a7b873a29ea5bac94d0b1625425b0c3a503e12d5e0248277014d2d2618f86170b9e172430a86191506152c6b68bb3177e39245d04b178c2e38e256ec6171ada2e9432e8b4c9507173c2e4861504f6393a53dc005007a185c266840d064119be05f80a68cbf185413d8de28cbb09d473a41f183e2303456e81f183e23a045a481f1000a194613b866884db0f14053423d81320a720f8cb4903e208f4055865104f22d5a11ec65f169207c474986170c2a02941bb82e104da2a746f5817900ce00f404886550db619bc11e827917ee2a0c2968bd4847b197c749803d0cba39145eb41f1969200140f8866916ad07c60f8865f1d2609c430a861716922a746f5817900ce00f404886550db62d845fb80050c2e185425883a1047a0dcc1bb801705c2029c53d83c90b16162458b4b6196920014334c6170c2a19a211ec3a1047919a61d080bf0cd20dda0f8c0050c3207c452e8e0717d107c60f88b6104fe09d45f94b6183e22d2430b86150c3218f612c801d047f0e841bb41f18c2a185c5a48a9d0cbe37ac0bc8067007a2fc45e98be904e62d8411f863d03e12d865f4827917cd07c63328273000a186416f82a3042e07c25abc64114fd08fe00286150c3202a4055823f04b200547194b53804201ca531ca6317652d2623c8bb317f2383c604465f8cbe303456ecbfd1c1e2ee232fc65f04f60a1c5f94a83807a0e6c31e8a7a94ff02ac5ab4a7b807a398a32fc479000a185430c83a70b42197c11ec6170c2a08f2531ce0f17f108f61bb80170479051630a861904b200540a2423d8c2e185411e8372828b185430c825504b2029c0d981448cd3005c053465f85b6302211ec3cb014d0516059826a82870e9c2e785c90c2a29741408e4e800b185405080a31cf600140558143171a2d243208de31729050e0a1817f0302303456e865f000a02ac051814516c2050c0bf86170c2a18645418b7b0cbe) (ReplayFast.packedGroup 6 0xf9c24740f581f6003407a406580ca1c52033c5870c510196032876909462ea43ba863100ce175c6d485c90c49119617e83f480cb11943a880650ec22ecc2248ba688cb03b4399406b8816174c28e406780ca1d845d4877500ce01ac384876908b211943ad87510bd212d4240869b0e471be431547098872019c03584b1176e19f634a8dc680cb2ea43ba85d700ce01ac0328617093a1d243b986250c621da438484390e86054c3918c6f0cfa1a84269845d09661d6a384c74302a61c243994be987c2374a384cba90eea12742eb86170c4a18c43b4806700ca03b406f87510e1211243918c70971709fc16e477187c2102a3a4c49d0c2e35b2391c49d0c2e01ac034816917d21dc46b6877317da1b243408b8b0e9201fc3914d6d97521dd45eec5d717b92fa63918bef0e8519f6361867d00d601a45f68b8b17d1352628a8c338d5e1b125eec62f0c490e065ee8380985f190c2d74c2781660212612cda90b96147a611c5f51b5130762c186289837054c1684c138d0a1ab428a85bf07e9303e1ec868507e930360888c098bfa10da603c5fd056530163198624980712b43134bfd8d8215ba5fcc46308152fde2fe811105652fce0ed82a097e3054c5f7c24b05a12fb62c3856c97d713fc2bc4be98e920d943b84be789360d942464bdf893a2f1a5eec6b50cf52f5e2fe811117ab117c2184bd38bfa044422a8430978f054c2474bbf862614725dcc503003d2ede258847e9767019c035848107b62ebe6dc869697530b1c38a8ba78e66037c3844ba58a06140400f4ba1888e13625cec3e10919108614584208337066c0c980a6973307541504b958ab2181a5c9c33b08152e46125857a971f092c1664b8d8366094a5c5c06b00ca0dfa1e9c3d3014d2e1e27c856e89030f6c2404b8384fe0b2c72d4b7d815e029a5bdc00d03c1023e24d849280a70c8c0478052828b060405e814496ef17742ec81e496e314142bc4b6d804a0c8c0478050805700ac0414b618306032c0ad4487890e354a5adc5050b412d4e30981a4969b0f9c24b84b70919057e0ad815f019e12325a4c17d034d18ee286863a8a6714cc29c85d4968b143c2ea4b4184f20a6a59fc2f505e6175259dc2a101ed2ce60238189014d2cde0c5811a966b13fc28e44dd808e1372599c5b70c492cc616882da95bb063456e4b2f8b461684282857e965711441ef8dd2962f16440534b07818a0482326c189008e1932581c3b315150aae15585d495bb0a1c6c1438d89fe15fa0b8c0b302e20e340414a9f9b12078a545c2870b452a0e06b81c3003d2a066c481e694ff0e8c19c4a7b8312298e062811a91ff0c3c28e489b8d2611ea32bc04f0cae1baa3b1c28705b91bc63178d728ddb02d409b86e9805a3862271c4e3034d1b8e08e85fd056101ce03280728007010c00144f181c613c21cbc3971bfd193e032864e8daf18646c746cd817635c20f6c04b03d91b1e0328b5286af175c6ba4053807a014a027c03d009d015601e8054828f019c0a3432580860c92191c043064501be032806e864f01ac1ab432180860c820f9c043064d010602081f283df01040f74105807e0412080c03f02010d5603583548c17175c30546b98dc61ae2347c6e30d1d1abe37186ae8cfb1bb433e46a98dd23a0a353c6a90d4d1a6e354869a8d171aa434546818d521a02360c6d70d8d1aee36b86ba8cff1b5c33f46b18dae1ac235ac6f10d811a7637886b48c7f1a7436640098c7e0022375c0c3007e387236dc0ad0056386233ac5f31b9d19be2fa8dd08c27175c309466b8bae35f228fc5d90a3d081602482048af718542bd420d80920832104c0490411081e024820684170124105448f8c2e123a2bfc6150afd124630b84908927185c249448d8c2e123208dc047023504860238120823f011c08f411d808e0472291c5d90a4514862ec85208817176c205457d8c2a15f22c0c6150b0115e630a85788c1b175c30642cd8c320b3224ac6170929170e1a885c28cd317cc6e042a18bba0a82333c0491a9100160028b408ccb001459f4663800a2cea330c0051671197e0028b348cbb00145994659800a2cc2329c005165d19460028b448c9b0a1c726464182fa011c0968e008c77142c00f46398c6a1892305c45d0bea182a19cc04b067118de26484cb07ce124a2e1c0270c32170c16b460f896626922e1c02704f2394216cc30105f504f60178a9e80c7006c18e4027804e2ea40bd81651c09009e0138ba917e6001459b80b514ba01242e185c90c3608a416c8637178e09a40158063027a302c30782a1181e087c30288e68c6f08a405d8b2a89bb05f40534359803a0c7216cc229009217240178a8b1caa0aca093c1b103c5024619a8432804f009c5f9408b85021692013cb8f000a009c1a18b36804f019c04580a305b22a0c31b8c0917ae3a4c6038b6d05ce14b40488b7701860d642b38be9024e38d45e38027001218e4375866d1bfe3a2a1acc09116ee172415b8bd701462a0c7498c070a5a173c2a586151c7502460be8ba881172e3c30c80910c2a09d412c801503da024411c81271c6a2f1c0138bd70082022c72e8e931812019c30c861504ea09640d58c0705ce14b41ac8b770186002431c86eb0cda37fc26e43598b92001459b80910c32185413a825900320054158812f023507b605f83a3014d05161d280a680e7))) (q (q (ReplayFast.packedGroup 6 0x3c865228f1f857a278a78ec2af0bfd3c6e4f282bd148d3c6622087fa9e2f090c0ab80a69e2b2fb443e4f13888e10ec50e4f11857a1c9a76ec2c511c53aee22384490fa90c9e1cc83269cb3128c72c4a8383a62a0a6d2c5e51b49322e2f38c8a98e317a46384e35874a38d275ac5e51db93a762c38e9c82f305e475d4ea7858e3ad274cc49b1d3138b62ed8ea6872f09e4716404380860e5a327c0210c9d2fe624f8bf89e0712747814ef789323bda244c187091109be0be826e9e1f15345d34de3850a378a6fec18d0ec5367e24e8dfc86af18c41ab44598c621162243c187090d05c601881708ae715cc6cf4d6384fa358a786c03101053c067808f0901093c2e01981e6978f0dcc1b8801d05ee2f1c12b4f09801e0044783c253014a0dc2782c4fb0add000629680009e07054c2484f01812e0264129801d06e13bfe1d98efd8502029a77dc01d04193be621d83f49def054c7664ef588e635ca779c45108153bc636186d10b553bbe22f842e9ddb09dc1054eeb803200340f24ee983620822733c4ff0a3d000e1128e66800300040014ee7876606be0c684c8808306bc0204ee5806e03e26d2c3d91dba10f46d24ee38d0a0fda770c2c70f813b7e17f8dee9dbb10f41ec841a9db717ec27e85409db308ac05b829c9daf0b4412d86d6885717f421582b4954f2b4c17f8aa6809f00840274ed58a3602b674285aa805702b40154ed3805a031409780f29da3216442f82ff10b53b3e0d981e29d9b0f842474ecb8baa35ec6cbc509003d355e2f08d570c4d01be0db8d96809f02ac037804e89130eac24484c89d93142c1b185789d8f128c6024d9d808e0ab40dc85d505f2007a6a1c18905b9167e0d8820c8b3b1674052859e9a6b092c1324d33887e110c2228ac48e9734cc3a684410e9534ce223843d0ead33be2e385c1086d13ae1ed83f489cb1394275862496ef012c005801516ee2f2a676c5fd056d32be02580490bf2151a645c5890a5d31be02580470ba6172c21b4c658b1238ba322c6450c0d314e270813e9877011432f809f0092011400b8b7f1873170c3314b6d89fa147a2a4c5d30b9610ca2a2c5dd1ac9014e2a485cb0a89001e2f086268003001c0008052834303b40d04b5b87b20fd23acc2e316d91d3e04f809b0096011c265874f09911d060258047008a31a461d841318c9135e26b8dbf09ae1d642fb85f3013a026c02480471ae618bc16e8ced19be1d023acc09f0136012c02384cb099217d43a7c3e708651c660948c3889af1d3c3178c6f08ce026c04f845d0996314c21c804b0092011438d8b5b09ae34cc2da82350eb232bc38c47598246026c04981a68e9f31bc04d809f08ba132c233843919da1c6c5ad84d78e821d9c3a7875907b2135a629c049008e01146298125191533b604f809d0096012429285a319cf34cc6768ce70a4e33ba699cd431a6614a469a4d438a5614b46a14c6f88e6367234fcc6f0d3d2d6e04f809d009601242f9860d0a8e15243178b5a9b3b1c6c380870708721d6c6da471b8092011c2fb82b489af135c38d8d9c995f01240228caf188a086c6634ec584b60a5a761c49d0c493b06024804705693afe02580491d0f13f42a3471b8d1a1a7a38cc71b0e3a027c04e809b0092011c30685f70e320b742658e869d7b2ddc13441ef8aea15dc2a04003800607ba33cc2cf04b118fe07b80f1094e102a2c6c5990a0a1502193c3270b1a18fc33c4ebb88f2051a75cc3e91d6f0be42ea426f825a0472020c26f00813ad616188e69d67115c6f58d589d630b1c3f34e599cb205ca757c3ad0ae20be41b84ead8d821a62755c7e30a9e1f82754c5e30c0d3a9e1ef8ea58bfa175253fca7f069d3a8e2338dd29d4313e428a4e9f82fe374274ec4b11d3a16fc2de85691be6189a74ec4b1053e3a3a74dc5e10c0d3a661b283909d2f13f428e4e958bfa10b2748c5871a9313e46a485689d1f12c423d4e8d8b0a13ec2b44e8b80fe099a744c305062e007a031c00d00c53a1e2598cde9d0b1abc3694e8380c208da66fcc9b054a337a740c46d1b51116622c8c229cff35543144e7d8d160fd273dc06108be0cd41a74e7980c204fa73ac5f9012139ae27c85169cc70d4c23d4e5d889236ba72dc3d9087e0fda6d2cda507ed39561a9856e9ca311846114e4f896211f2363c3e70925192601080510c921b1a724c64507ed391613e81b7040d390613b81b1044a081a71ec61f0c3638ee0dd85d49c7317540dd82d09c6b132c04a83d49c6302fc1ea4e2f8bce18a2716c0bb1c5705fc0534e2984ea096c70fc1b304a1387600d8d8f1a9a03ca706cc5d042e3362702c0b5005e3862377c6ef0db938061f4842905ea17526ffc32d003d37ae0238dea9bfb0f9c5e34def89f214626f6ca6508f937ae025842e9bd300dc07b4de38a7a0832037c64900dd374613f80a69b9f00ec00f4d8f8a0e360e2fd85d49afb026404b85a09aeb0e7429383229ae3060c0658120853f1a6c37c86990d82161c2b485bb0c4d0a6614f8097053135b66b68d7111ce156c51d4d718abe156446f4d6d948e23942ae8a3885bf09e416f4c718eea12cc3418c6f9aaa189a5d9c4710c252ea66c98628974f13dc28b477587b210ec1fb477388761da625987619cbe1d6e26987518d4e1be23a4c6870de91d0e2ae86068e67127c20547158bee1c26317860c81f7) (ReplayFast.packedGroup 6 0x3dbe7d78fb11cc22a7411c83511efe3d0c364869b1ede3d9c4f64f7f80a63dfa31ec3c90c7a27a27b4c2c511ad18f605b83c9078e3ee411c83510c7a27ac7dd8f691f5e28aa31ec3c71f7208e41a889eb1ed23ebc31e4f69970e1b247b489ec8c7b18f451d4fc1801e006407b4fbd802207927dcc3510c7a0f1c7de43c99dba02dc1e44f8d802e3f327c5c5d70c621892747c5d30a81238e1f4801e8c13044477743c9848e090c11c83510c123f2447183c91d1e3e345068f8b141d3e361a88fa517db15bc27d8bed1f3a28fa7c3ca471f0a28ca747ca291f16289a1e4cf8d00fe12a454e83510e6a3f2c5228e8f07420f247dc48e39f923e3425486190bb2189454e83511f0618c47ba8f7f11c63e947b5856c91c73f241a88a2717da161c36186d10b591826121861904720d4430488e31f0e3f047a186c31f4a1b445038a0d141e15647c74f438ade13e47a14fc1944228a4513855917da3e3c35a86ce9f0f3e342548a9d06a2175c31286311eea3dbc7d2856f09f228ac7c38a389f4b01fc25483510d921a6c240814107420ddc00b801b00223e927b7ca21144e287c2c38bed0d821b0c37b86d1172a276c7c7854d0ab6288c7eb8f6e9f1f161c2d44b958bd618a2471c61900fe12a454e8351146e28945058a4311c629147de85e10ab23a3c0a084810d2e1b845ca8607058e0af421c8f8e9d1f3f040b948e3944a282c1ed8a431f1a2a741a885d70c4a18c47bf8a2f09623a3c34d86f91b6a3dc402989e305f207f41bb88e30132156c14e8d029fab283c15e89d69f870af44ed4fa582e603dc3a1c0bd0322029a304c2430c3212a454e823906a22f747e18fd50c12281c5018a0f09f215bc36086f70e860f1c502474389623722304c3c7095218645ee807f06a21d0c1ed86091f7628ac27c856f0d8a1b24343869b090211ec0a084b502e60b3c509817f07ee0b1c16e84391f4a1f2a304ca3b0c1228ca3a1c4a90c322f741a88a211452287c27c84470bc215bc36286e10e863a6c15e88db0a9e276c5118fd783fa014a7eac07f09520eb41bb80170796029c0a581731fa705fc1674fc3944a3f0c5054fd1832e03da7e7c14b02e53f2e7de8f831efd3f2625486190bb2189403f86331f960c247e48fcd813e0dda7e5c3a10a3a0be41bb4fbd944a3ef45054fc989520c2418c8377003e0264051814f02e603440d34ba18dce1a9c5d04fc7817a05ca7e2c2c70f993f0e30c84a906a22f741e38fbc9f8306647dfc2c70fa13ef65228a2f1f77111c7b386950d4213627dcc14b014d3b7676e886a9f6f0844298463d8c5e3ec42dc82750c793ed634586b29f670a441174fb1875a0a047d34faf9e9a096405283771f5b0be47d5c2eb0a393d360dd8f4c9f5317ec1584fa784b200741bb4f7594063dd45054fa5822210ba7d1c5531d513e862fc85409f3f174c2e5842c9f3b0c3c74b4f9b83a2147a7ccc5890aa6376a7cbc183019605727cac2bd13c13e4e15e89dc9edb0af44f24edd9eda3b7411c835110f621f45f685870d821bdc43f85e10c513e462ac85aa9f1f10bc3e8811113c53e361d685a09f172fb42c38f898bc23cfa7c3ce9d14413e1674e8a288c1318247b34f8389fa3dc27c0c1d10a453dfe5178a431416289451e84b11ece29947bec5e70b12189a7baca0d1d3a28127b6c0b71dba0d447ba86311ed93dee2fa845d08593de605f829c9eef0b541594f75816e3b742eb861906a218942508f6c9ee708d412d82329ee317cc2a04f6d90f63db443a4f6f91ca3a7446d4f6d90e63a7443e4aab896212cc5554f6b8b0e162c51f4edd87723b727b4c69b1ecf0f6c7474f65803e3d8e1f585d49b570f6c6d584809ec3355472f4dab9b560fd27afc4b515c93d7606282b49eb723741628a329e630fac08b8c089e5f0b1446f4f15858a210a76ec0b706ee2ff600d801101f1182627c8bfd0d3102de78a836106ba126c03f8f2f1dba05340a883c3016e3cc430489f29e633d5c03f826b0792195276ec173091e0fbc76e826b036600dc7a74edd9eae09d405d82590caa003c0c880f6816f0f0c797849b06ba0d8430b81510916053405b4bbb9dba291205bc07f13e602dc304826a816f3d5c32a80bb051e02dc31a86250bb235b45dd40b78bae02dc312460984720d440df81b31e9e07740e789f513de234c5f684f90ab63cc205bcf5704ea195412c80bb016e003c71e80f70c1217dc2fa8f59960e04fa7abc015013a0962797c07f09360d741b0824302a6091c6cf8173091e032413785cd059e05fc797801f072e3d5601b826a9e5f012479e4f159e5e3c544354f53891e171c3124f518d161b9c74d4f4f84b2027400f4f4d8366147a7a5c6831e9335546324f478936185c3124f458b0e376a79ec2b505b93c5630b849b091e171c31280fb04720d4479e8f150c6221ec43e8bed0b0e1b0437b86290bc217a450e4b959486286451b85e1087a2e5278ac35110f621d478a88710d821bdc72f4f438ada161c51c4f419cbe286279fc6c10dee18a279ec6170936123c2e38625059e090c1ae862f07961c340538f2b85aa3caa79dc2bd13bd3ce618c81dd0a413cde16288e49e6b05ec0534f2f9e5e21aa799c6df1d353cc661985169e5f0d7438683c51e2d3cb636f86069e5721fc794c2bd10d13c9e1a080529e4b003c00682590142056a791c0c701f1)) (q (ReplayFast.packedGroup 6 0x1694258858b06a634ea83dc69512d2256c6ad8960a0c7418c0768240a0f3007c83bc14f1b190f2654e8373079210da11fc23f072141d613a8252a0e70bac1b84ef387be129c779507186a63a72837c3df1de541b625984410eb6001a835c5fb03fa13f42a150698bee419e2338dbea0cb140c2808f4e88d711ac6df5063894e0e440b490618dae148a82fc5890aa616a282ec3131d2d416e0c682cea0b3176480850578bb2186482ac4a90c71414e25984411aad414614f847aa09f0a142d04bed87ba2fb2826c5f70ad9412e2c385690b7618a2824c4730cd5411e21c90458bea36fa1bfc68106fd1a7627b8f0f0d561ac46aa869d0dca3df4645840f1f45410e1758374a0831a3c34b503f838a35327e4c16502b9090681f8241200d3dfe08d843684833f2405b8969048202dc2528fc912d2176c7bf503f816e3bdc7e4887a951312c45444fc9816e3f2431784671ae540f613b85b8980b127c602503b8d361be46da456d8ada0b3281cc4b11b6940de2fd85090ba9402625a84b115d13f267e49008a06b0af416387bea0670b1c3e7502b8ba617348155031858a2362801d003018e0b426c6c2d11b1a0b3a817c0a51db940b63198f54a05708042a54ae3896a2b8a814c503038a147a813cf0710f1409628181c90a3d408e2fc85d49f933f2405b8ef710a53f261e18fc8a0430b4c1664fc9816e3bdc43f80b71dee3ca405b84990bb60f847e68ef70c320d443868f0710f217ec7dc85d506e2142404c801f1e1a00dc7e4826a9e0f162c783901f9be638ba80ec5d70c3217dc2ea4e8f9d1e10b280dc29104d540667838df32019405e7508e7d9cfa1aca80ac3d915c13e4e7c98a32a02711cc07b50118c323592782c58b0bce3c1437986289ffb0b1c3e44f058d2a1b0c2408ffd1e09403e11c82d09f7725844b18f6709623eec34d8a410df240362c585e70c4d402e17f8c129f5307f47d440b7816e40261e1900787420dca802c5fd1d713ff611c8ffca0070b44795815ca00317d42ea4fff8b8217142a04ffd82820b427fdc239170d3f767ee86b29ff312cc3134ff7867a151a5dcc5230a3e0c645dc40b7878602da7fac5fb056937062fa8dc09fa30f9c74a448b891617527a9c61902a63d4a03bc0771fa205ca7f9c5fd022210c27f8c28105993fb614a828d014d3f962fc833508593f6e2fd860c8adb01bc15840b78ada306c05b88529f5b10e43344eb785ee3ada79ec5f70c193c9621e844715c53c2615e89569e0f13ec2c585689e03160c2a04bc79e0e3c040378bc702a6367c0b980a50146123c16785cd04de3cf22b6c56d016e21bc24e83a1178d30ce6198ede8adb02dc783856d04720d444b4896512b6214c17f8b87093a054c362848f0d0e0f5c1fc4f078032006c783456d9e123eb41b88f4d1b1512160198082816f18642b680b717ba121416840b7816e3c947ed886e9fc7153c7544fdb816e3f6c792887a9fb73f9405b8f250ada3fb47e588751fb617042ec887f1fc610e421e842d10e13fbe7ba8feb85ba0b327f2c56d016e3c942678feb1fc93fb624582d09fd721fc78a8fe9852207441324fe5816e3c9443a80b71e4a21ec05b8f2510fe15b405b8f25088e3f8e43b886d09f20bfc7f1855d1fca210a7f3c0b301053f96148826504ce073c1e880829fc714546b08e9a9fbb1a2c1fd4f7b9ec21a0a799cc131e653c8617c850e93ab0af44ea456d816e091c790856d0c5e3f747bd825b0a3e0be47d84fe1846e3f7e015826a9fbb3f7400d8fb09fbb13f428f851d03ba0bac6c5837091ab0b1446a4fdb8c66125c7aa4fd99d1214727e6c3ef02b2123a7bdc5b90742022a790c239016e3f2c792861906a221bc2b68bdd09063dec43d8877170e1b1436086870dee3c8421c86691f133ebc43c4f2190da21c478bc2ff16b515b605b8f251e2e1884311848306a208e443f8fc907420dc42dc858301163ee47908f890ad93ee630c8d8e9e2f02dc7dc82cf07420dc400b83d11e2d3f2e17883a906e13f261488f149f7302dc165848f05ee3ec61d083709f5f162c7174f25893a054c24782d10b8e0fbc17b82471eaa0dc431980990146362c03d817301ba069a05bc0b718360e1c7924fa791ce0ae44f34fa582ba0b427bac2cd030a0b4256cc3db07b22b62795c2d505993c96792861917ba02dc79582cc9e4b02dc1688f7502ba006c7924f8d859a06140ae4f7f8c320e2459982669eeb02dc16881591eea002c07c4f75816e0d74168815708420e241334f558c3218927a7c0d9003d2fb625a847a8483091c1208f5508c63e347a78d4d17d93d561e184a50bb618643128635048e09047c68f4f1a9a3a8a7a7c011047d3c961dc83769dbb028c16e46a389a61a8c3034de98b0e12d46ab4bed894a0e142054a8989662b6231ec6c50d5e3a82120c3e1094a123c31e835d06c22a240a8814d1eae0f1407580a704823d3a544c4a507c2123c31e8f25018e2a2231ec35d06c20f840a981590c7a002c544cdd308d203c231ec159048e3c5c00f8079017e3d521e4c0a3023502de05b8edd095201fc1e4863d1ede3dfc0b18173151206645f683511ee92a266f480f704d6003c5444f7f8032006c12c80a506ed3dbe05080a31f4d3d0e13f8e2097db08e41a88f6f13e627ac7bf8bed1e853dfe03f8fa50142029413a8e5906ee09ac0cc801b1bd1) (ReplayFast.packedGroup 6 0x161c34fc69f09a538e625884b315bd11ae2358e3901be0afc4b2446b8e9e11ac71c49578b0e4142307c4b10c1d11ae2eb846b01be1cc430c84a917ba25a44ab896b1b6a161c738c6f30d86403c828446b8bee11ac7384809896212cc4044e399c721b5c1508fc09e7f3cfc828c4f90ad538e63a78d8d003a00641f8840120c52f1e30c8e391b192cee6c6800f0dae0fbc1f08b3a8e9f1d3c4cbc49d02a6363416882cf001e005413f8997093a054c5e38490a09712740a98bdf0926416c7d1474f82a6175c30c905108e6037482585f51b3e0f9c3a7808f06c238e483c504ba096414423990638b9a36fa828c15311d241447e0cea31f8141461f09098a097054c0478bdf06ba416c26541eb83d614c27e0cfc11b1909b61da826c9f0b3ab42b44f4d87f23ed4750437d86a60df2782c1bf054136ae1a982ff09d636ac34481410d823fec1684ef7922a0b0c3ff4e8d8d6a3a32738c6191b1a0b4400c8e709d7f2cfc19c4e71803a0fc471d4caf85fe13ac7da851a937b10c421983af0991267e0b9803101ed265e613814502e50afe84982be920f026426548e982a6429a40fce310ed702fc052829a8ebf0fa46b34747858a23a2396c2c70f751c8615d88f08d2f028c1ea460b84720b3215fc2bf0786207c15fc7210c1618047c282bf1ce2418c3a687470ebe1dac0a083db06a6420478286970ece36e427e8caf0e951c863968720903f416430586010c691d161f4832d05f51c8630582bf0e4226d4856899e8e430afc30586011f0a39c483181410e0a12c48568dc90e8a1bcc1a98695176d182e3058721145e037c5cc8827058624f2390c60b136a25a45cc80df057e1c8448c82c310051c8606f8dc708921ee2305c7210c16287c06f8b99102e0b0c496460b8e4226e430589608feb1a84851460b857e1fd43178e710c1642723fac9971732037c3fa858701be1ec422485ad0db213623fac9350586207a390cebf0e4201f43fa8f850eda42ba465c5ab21521b3a3fac30f0a3a140c2808f4d1ded1c8675f89c312c60afc4cc87210c5e39c430584d7096a1d5a390cb9901be42d4390890705861fd2390c58707b62e6407482bf0bb218641a9904b20a212d439088cb134e41ec2fa85ab0baa15541f59097137942d649f82c31051418623a8a7e9d7f42d4396c30f20b201f478e90610a3a148c0a7814b0a021cb483d8ebf0e62135a85ad0b51f0a1c9473850b589620afc26b8e7112ba371c21d908f12d618bc305895e9ce303a483d90630a3a39c428f50ab87560dca738c14f1ce1371e25890ab1b8d42ce0ea8520a1630fa42ea4705858e037c38250afa0c6053c074907b0a3a147c1848d66a15b12c41ed84471b721bd46e450ab87b63b8a854cd551f5d429e36b82a09e9b3d3416682d1030a053c1508ebf8396359c38d801f1d7e02747f550a58d2e1a1c27550a389661342850c4b31ef91b6635386d8a133054c84c509f8b0e2e525c5c2d117160b3a84ec4d709661d5284dc3170a4142661f78d8d001e03da84bce97212e0c141f8509789fa3a5c28f8e89066a06c42a346118bea184284ac62f0c15412e36886cf0d863554825509382a6418a848c3ab06e13e164b08f8512d93eee27e908c9f0b0afc4b1896912ba111c15f8f851f762572847d07112b53eee83181411c9e1a5c34384eb12b60bf41a98e971f7542262fc9088a0eb06cc83a508d866a3e82845c5fb21130cd42a3508786fa19fc344508587b611f2841c11119d942061ed8d5aa0c7418c36b851ea0ff176427e8d829c9f0f6c727507d83ae148a83dc5030a0241e2832c2bd058a234218cca9d085901f6254801100fa0c6411f472d829e052c0a985030a02362c3969078a0c7140c6c650578aae259a81fc3a509953e8e1d584ca9f0f0114023813e9e9b3d3475fcebf20f13e1682c8f1d878618d215fc313057d3bde39790789cdf13ec2c2856a9a971f5415d89e69a770b1c3e342bf894e0afc1f08ef702a6102c249905b075611442654c6f8a8e15040fd85a0857f0afc253846700d51cc625984b114210afe253906f057d1cb62648c6e8e533c742ea42bf8e6203b439480e11a761cdc4fc80eb01b20afc3968f850a4239bc6a54f858a0614048328d8b20c5352e253840b0bb2186429085d50dae052c7c386df1a963e8c2af9033207e17ec7c24f878d2a3e1c2a9855f12ce17ec4628f85838a415c166806f04a602741408f84a0af0b7404e828705063e1600f8f41865e014a396c0e10e6203b4394872c9d7f027412942bf8ba60afc2908e6f82821b5a4fcc2c70f951cde39b87cb088a284a396cd3b0e5a1cdc4b1472d8e5a3e1474d86dd1aaa3d047a2896a857f0f5c39480ed01c21cc44fc8f85057e1cde22684410f8d0afe39880ed0e520f5c4fc8f8520f61b7c07085d30b9a036474d85210e6e1b5c75f814b20ae0474737903f1fea157c15f89e493f3287c50989f9145e28c483e8353096a0a7a83eca1f13f2356c517506381260f5282bc1c503ae353281fc2c70f19352e1638d4a8e6f37a439b8fa320653e1e50d8e69144d3e165238a45145227fc1a98f848e6f23940eb88e50e6e40fa6f4c55f0aae28fa69dca45145227fc1a98f868e631ca482b472d943e284c5178a331bd228c2394c4c51d2e418c28e85030a020dd406c80eb01da007c6c5809d0e5a1ca439a872f0e62)))) (q (q (q (ReplayFast.packedGroup 6 0x2cde2fc854293a32e3416647ab934626bc21f87bc8e5b17c41ee8353096a1cb4820847a86bb10cc59b842c802b00541ae85db00ee18cc30c84a30c490d764e887ab06ba25a26d5c54f0ab228fa2b7c2390add366e0a9849293a31eac6e2896c8327064c0b28b8a932f179c57948e99d4e1f522b7c3510add1ee604b809505b90f4e1df83d28f6313e42b447ab81da0052396c4b513a10d766cd896a802b0d7400a8969058e037c3dc40158e5a0d744cb87ab002a25846d5895b078e01da3d5c0770c66177480888e901be1ec46d582c70f55265e1ae8dcb12b9005600a8996a13b09e416e472d8e5a25ac1ae872d2139429e2fd8542a13b366c4b4472d86ba23a439649a185fe3cca396c72d1341423e3ee82a08e5b423c06f872c9c93392474d508f81be423c3d8c2c70f613ae61f48eb905f5423e2f083db0ab2263a4d0c9a101be41de1638802934326846cdc5591e8927461ee8d9a86bb0d7483b89d106ba41e483b908f00ee41ec4dc8dab1325423e1ae9077134541ee25b8d9ea0f30f0403b4759872a1d6283bc45900ed41362c3898a86bb0d746e289a3132e26e44c98dab13a137b62e682b486bb37141ae4da18bd21064313435d93a201dc1ae86330c3215144b6401580ee18cc0a98da1002a36321aec35d1372274c2c389af0bd237b21aec0770946054c16782d104fe0d7425d81931e060e240b9503b8bd217ac5304da18946054c7a982cf05a2368425c84bb1ba139c62f98e809bdb12d46f68627028239c26f6c5e9096a0f746f6862688e318c42388da89f1717dc740c6311d01371603b86191b6f128c7c5435d80ee054c6c68da1002a029c1ae84b91e0511ae1ed83dd156d0afe0d98db680ef11ac03b82bf12ca037c6e24fdb9e4a3c162208aae88d701dc23582bf13910f2685583c89cbb15a4756847e9bdf17e42ea8d978a0e365a4dfc50903ee151a4b9d037003d1a460a982ce80ef01dc4b1869100ee037c4b949b5896a1bba4b9c2c70f651a4603b846b12e628ca20cc691083125ce07689be8e0b1a143fa4077936a1c1403b844d088e257407087a68ec30b1c3d3475b81c240d203bc077136a12c405bc75b1b9101de3b08077016e1c144da83df0bfa176c5e3815301c23ff203bc761016e1c144b0897302a60f9c6cf849d059e363424984c309820b4c0078015003a0dc403b80a6935701841194761936a1c144af84410ed102de4da8705135626d43828761016d26ae7e1863982a626ac6cf40b7936a1c147e1846b0c32054c24e904b1716171c82d8491016e18e23b0c7611f8526d6235870512d926ae2618b8a8e0b03b44df87051cb9206e6f783530d561a4c23f47dd8386074c00f470591d242b44da84470bc226ac3ee854f0aba037c47490ad1e0a0a843828a831f820b1c40d4fc18bf607f4283832f0a8d3c1616387988fbb23a485680df057a1f7276fc2bd11dd39764df8dcb81be0b1c3d64dbb857a23aa6b0c2dd050e0a0c02949bf88d626fc4b64b3b8bfa372a4dfc46b137e270a52dc3e90a0e408a4e7c2ff1fba3b7a4dfc9bf08d6037c3de844911d226e425884d30d421a1472e49c587d2363a4e0c4b12076393a4dfc46b134526ee1638822936301841a749ad85fe3b7c7da84ea93573c144d2463d8c7a41424d4c69508fd269e2a7855d127526963038d611cd52646225843d1015263e72486068fbb0b1c3ee498d857a0aec403489b9f6a3b7a3a7c89b0d5511ae23582bf137611ac4df86110e9d262e2ad80ad1cd525d62f483dd096a37b43154973803241da3a7c74f08d6258a3a7c0ed12ea037c3a7846b136226344b9899892eb03b430c84a917ba1d3c235898b214e05044d8899912ea269c4e08587172a0f6c25a8dec9317413438d82d505a609b24b9c9a70f6610fc6d5483b85761f2a3a7c74f0bae0f9c0a985f5178d1d861f0904a8e9f12740a9846b0c322f7416882390e9e037c5098a310bd2161c79f474f82a62cec825467d8eb618aa316d0511be618b2235c6110ec20afc4b282bf0e9e1d844d9846b01be3f044c789c50cfa1ed23b0c83b08d61d84308895b12d2257c1a990791a8d20ee3b0874f12c11d86847846b01be25cc3b080ed0962262c4c8883b06a640643db87bb0f5a19a421c8daa9077425441d4991932242544e74991a0f642544d0498ba12a26423b0c0df0962262c3b087b90f760d4c31790191b5a1eda3b0c4b10cfa1d844d5467d89620d4c80c89a51b6a19f44d68971135226de3178fda8cfb110c33e8d46934b1bcc37c86950d4e351c26989ad1f5a26a24c5c0df0f5612c43b0898a92e71d3c84789730bea26da4b9c0df211e1d3c52d89a512e617dc4dbc60d0c5e26da4d2cdb50df226943538dbb0f61296e25988091c7218bc79e82bb14b5426601b8126a11f11ac84c908f213942a62de847ca11f423c4b450a3866a3f5a84ec74f12c242663088fc181be11ac3a78fc1096242644d587610f71426625885871d3a0d4c3d5898b08861a7e2f4869ea0f711246d5476188861d82307c55b0b551186230904488d7184423581410e9e183c06f896120f6257a84bc5f7212711cc6df460f88d6050430c84a917ba1d3c3079093135a26dc3dd8e69088619f2849c60f1f8241ec4d585870c5a1bcc34a8e4f08fa26541eb8ea2a0f739a483cc69b0df2397a7e0c60f0f6226944da84430bd2) (ReplayFast.packedGroup 6 0x441c8754deb81a6007a6d2c5d3091e124c17c90909b1f185c24e8bdc933326643d984470f59361e4d189c308921ef24ccc44d089626623d5c9950f5533a62ee8d8e99cb14142a1469d8aa61a72660cd4d081532262c18dda8edb3d2435547679c5e1d9635d86f68eaf0db4246475598ca389478747538cce08ba3a0cef10ad10c666c383188e7f00ec87a473d808e0b3c065801e8e77093412180768e5f05ec0ad4389844e06c4102432184fa029a12ac39505ce0c820ddc25504a206ec2bc408787420e240438083002200cc69a83708e5713fc7cd470389fe15ea380c4991d99027e04f87010092011c15e82b50e4d195e2828b90813f027c32b875d0026002c23390128caf1ce404e84b309ad027e04f809b09960274009800b0e0603e407b872b09661d0426b8753008e32840248ce90246011409f8217054a05940b68ca918e6008605580210cad1c0e39587030e5e027c04d84cb0e82135c04e80470e721104650870d01c21cf2381c09d013e026c26583e10932123c38184d70e561ce4220870d02ca3302380c7010bea135c381c75501391c0638081a90e7e10e4009800b1f0e03c2380c73f0e721c0404e844d08821d2c07087028e03027439f8739089a111c2fe82bd0e760384380473f8e7e1d5c26b87388eaf1cfc3ab87390bea1caa3abc4b301391cfe39f809d1e2217f43aac4b30e551cfe05b809c8e7b049437f472f813a12cc25887548e3b12cc38141a189661cf204ec09d0eae1cbc39f85fd1d81027604e87670e5e44fa04ec04922761c740228233037e068404e876d19121d9427b854f0a2e1aac3588d550dca37242088fe2991344ec672871c8e9b172c15a472f813a0af43b64707893212320d0c09d0eda1c1c3978da5191210e40d0809d0eda1794024804701ce1d341ec83f70d161b9c15e86070e7e14ac15a85fb0ecd369604e876d0e5e039c6d2874c991302743b68c890e0f0b1c3834c89808e011409f872f01be06a20d0c40d013a1db40248047008a06846f5813f19121d2c07081a89bd7012402381a1027231e2672c1d50e5d06860238049013a1db42068707088a322423a80470092026c0498c7903421cba04ec09d0e361cfc26b84ad1bd61d5c89c804b0092105420880ff227a339289cd139054a02726f5c45d1bd5027626b84ad013a026c0258047228a1c1c38d914708e63bbc3ab82dd081e32628a3c71b013a026c025804705ba325a8a2c71b05761cfa8a1c08304d545062fd82b6a27f1cfc2fd8ec0a27b11cc383513b858a0ae43b691398e361cfa3a9c40d0e961d4c21d876ca26f14f457050c380fe430a6cdc49d1b3503ee24b80fa82a312740a8477189321dc2137c0c504dd11c62fb84709c3b007470e51358ea218aa899c291039a08da898c51d20523a223f2c2c70fc944be0e682a08ddf1bbc74d512d8142028c2d0512b822e1522894c1170569449e08482b4a24b089c15a430b8a020c2c28e4d4ba06a352a891c5fd0865383e7078026a2430b6c158511f855e089428f911d8b960aca88dc1f50379265e2f08996a23314ec2ea511787b60fe288ac18d05b5444e2fd8546a013043c09f4aff8b1e165c12c4ab9a0122ae457f5111957a007a887c5030a3d443600f814f059d442e1f482faa16317f485850d384d209ac145825891d3434c47450a5859e05fc5c54f67a14a3d9a884c1e1220f06c459d40fb896e03ea882c3531e0d13262c7857a89131324244905aa203185c880510381be069a193c2e70ace14b4193415182a242da880c3e71d4943fe13a827b0af543f613a8250a1f7060c08e50f980761472736c0a11cd943de6ee8279052d390e0c180cb02352dee00c8b7a9c0730ec0b98e03018e390c01c802721eb0bac00f4e03803a006430b81631c06028c5bfcb7f004d43ce17b836ea1e30ad415890ef831204723afc5d91d4a17647b1875ea1b318ac6da90d8932f17a44cb50ed8b96152406f842d0316035c08d50eb82222cec874cc0721cf0a0c1034fa39f46124a872c2870b492fae27f8beb0afe06cc86e50158b161e82371c6e3055d2af624e83ef02a22af48488492957b127485f848f06e205446c5446b88d6405455e418f82960b540c8810d031d438e06b8d66a1c30ac459c82b4a1bf0ad406685d4a1bb15fc2c98250a1b7035c00f4e07831a381a211c18b027d107e211841f0ba92b861428206957312cc5704aab95562ae27b1c5fd1ec533b677384c9098a062c67650d98bce29ba55ccaad096a2ae2404c809102e12d440550d7896612c448f50d58bfe1752869cea7058a1e32868d0d105720aec3d250d18fd20b0c47c498d931a2962867c2c7057a0b143c750cd829a124a865c1191811383670682230432313a468c8d105761e32864c0c90ba940ee2f0903aa18f026405181a6a18b060426550c389520e42860cd5d02e542fe24e848ca17b062c15750bb80ea05ca85cc19b014e01d472c50b787de123a82cc4bf023210da7d3d0651f4d3eae1258c1b09fe092c2bd857f075a41647d5836ea16b0ae44f2505989fe092c2bf857b00fe12a482c8f391d160d8c134827b0b6607440e4829d012602ec00f814f02e542be0058017008a012c18e834ea0831aac559cd5500cd2046559843d089620426e5c44510093716076875a932b265421e844b0f5d26564ca84450f592ace55984451005)) (q (ReplayFast.packedGroup 6 0x96000807305220a2c01280650b6a2dac1cf839d16ce2ddc0a2402585220004046825b199a01cc2e280250b6a15ec01e8b6307863ec201ec5b516d6096c2e2857b16d22d442e0828b0ace00f40f68b5f0a82149c3b78051877a108201ec17f16b100961488c4f015619241488001011a096c666803d0b8a0a2c1bc806516a22d742da8069004a2da42bd8b6b1f6209c45b182e52316048c02886471c221aa46ba817503da2d7a032c29100c902360008291169e01968c581230c9d005e01880f88003005c130825d178601cc148828b0b6a00045e8827100ca0984083401784c209745e1807305220a4c145808d002e0194083c04b07460e5c5e24065979216d45e88bcf0b8a17045e5854105c635d4032866d040e37540d5823a802f17642ed80350716020c18e83bd002e1d0c8c5407385220a2c03980ab173639945a54101807203e2039c03d0b8a1704148828b0b4e16d40008b9b17562ef4732825b004a2d2c6668ba30af609c40398bb507860d047d88541176239041bd832680e716d45de827116962eac21c85b5177a17642ed83c3077a3ec48578421176205d41cc837b00e501962ec85db179e2f445e08bc90a52086c4a1891707860bfc48440018b6a17642e285c10bba0a4414583c3067615040328207232e2f3c5e88bcb178209cc10d800080cb17642ed800f06b1002614885c1018a17742eb8fa705660a8c47480d10246031c00485d91dd60a4c0328b6f170a2e6c3758023043a015632d864b00a901960bf83cd034900fe2eb85db0bba00fc21d8441141d00fe2eb85dd19ca4632004c291052646c48c5828b001100a6579855d1249002609185dd0bb23bac00980190b8a17042e385b506860d241e683bd07860d342a080a7040e05d40838433001230645bc8c151792305c5ec8bdb0826085449240098b82171c21985c50a8217742ec8eeb0182175c2ed8009179e2dcc5e68bcb17b6104c586917305fe2a52004c5c50b8215040148be1231e30d45c08c1f17c60a8c01f810105c606b4296865b00ca00225f0c51317c22f6e5ed85290a5630825edcbe50a4e2f6a5f0c5d90bae176c4a18b0d042a2f828d8c291165a463c8c58109002617041de91af872e0aca75ec2b31f4d339621e8a32999b00740088ebc989f175c6274c55999e0902627c5dd1d4d312e0ab82ce9893163c672421f843e33341118c48843f087410f8c54975f0654279432387b62ebc23d42138426313c1918c4a989f084c1108215189d1d263a484eaa35b0f7c8114f8586761472665c30f0a45319e18985228cef0f6421e83f6872b0c4c83743938c0223a21aac3531f0a11ea194c1fd04690c8e10d822119950b9e2958c6682f30b9c1ca837b06aa19dc19483228087010c1c98178a3570f9c24a4f5784d209ac7ab8654a28b006c1f6808f228a12328d4c25d04f20b440c280a6a34f45548d2c247059945568aa801e871b13fc00d824b17220e3416883ad02b20dba8d1c24b1a6a468613480b10105467e0e68264a33b0a8401b85eea3370bfc7505199875a2a2a8cbc03b03c946562ec85dd1b5628d42a98a388ebb175c3ae5193866210ca8c8cb570a85463e2eb85dd1f4d46362ed85dd1409462e2eb85dd11d11aee36e8d550dca1aec2e085c719163df418f84ad085945e675980a6975b0d3c5cfc0b3071607c23aec5dd0eba3c4c2ed85dd14011d762ee8a12864f2eb45de8ba3173e0c9c5d8474b8872175c2ed80a722f21d2c3ae51898b82171c0c0817d086145e68bc83bd014d3ace25e8eb2a30f2b042268800a30b111c2258824a307111c2258828a3031534569517f803208328bec285046945ee565854f15a145e62e085c7008e012c2195177851a07e411a51738bae176c8b98ab6a2eb112c40651738bb2176c557855d121d39761a98e5c9c4b019c7128e6aa2e314142bd45ef8496093c0f141eb8bde07aa8b7c5850b5145b62ed82b1056a062486f8e2d0239304e6098f2ca2d7091c168505b83b62db2781cf63003d33661b28f02999f061c82d4c5d89361232109cc5d19b2084c667516987be459e2fe8111086545962ed86170932189220cc5e9083218aa8b1c3d90bd2397c259843b083133062538cc0a2c300cc613515f96fe0bac0134bd387be2f4a3a7c3db09f20bfc28a83530e9d457624f844f22b700e42054da796b60f646d34e6387ba398a8acc5870ad5122e30c848b05a1455e01b80f122ab0564167515387664522264c505099142de06390b69b2b15342c485e71b2945462c78b70a29f2bcc41c843f15a545362e682b0a29717e44df8ecd003d00061ce8000a15342a410f8219199542a6667821119b12c762588d550d2642a4313494d929a452c4a489550a9a253a4a6cb1d129a251c2a98942929b153c2ac894c963b155c2ae855f1639452e8a58b230aaa2c7a8a5c5510ab62c9a8a4c2870b41057e0c282cb02bd451e1738395064541ce1d09072a28b061c0ad4dfb805e14740f24b498f9612cc3e340b5816a2d226b5c18b1ad509f66fd825d037906de0db827d040944fe0628e23023543ee06590fa81ef00b407b513d816a069a586cb0d158e111c58f513b87520bc419c423d84f608f4274513986ca023a883c0c5023d404e142820a9fc7044409f4f8786662ce27a4c2850b3d3c4601d81e69d9b141c19b85469c930f6421e8e489d83) (ReplayFast.packedGroup 6 0x425422e8a430b3a162433884ad0962367c51246718ce234fa728cdff145e12cc3528a3d0bce1cd433e46a58be61a948338a0a9c9b12cc33e47358e6a411c50c4e3d896219f26fbc58917511a963528611143131366268b5a990712b42f08670946f18bc77a4671946e19c2531cf610db928de39a8dff0cfa28ba39acdff145e110c21d8a630fa11a966ff8773145d19c639a87d1143219c43528a45146e37fc517844714c737dc5054a379bfe02dc51747358ce20b1c6418a448d4b18bc728467194321a9451b8611148a290c6ff8a2f0e6a298c51e86710b12355c223844d14161f4418980d501ca2e9428e4a638bf20cd427e8e870a820a146c346a59486286435285590c222912352ca191486365451e8e4d141637fc51786a514c61a8426a4a639bfe28bc19a85f907be1144219818b0e6a1ab443d80e1094e1f44205844d05fa0c5418180d914c6291428d8f4f1b2e19d40df8e3d040206f2726ce4d148539963778a449c9b37fc51786a50892111c3e8904914891a966ff8a2f09a230bc3524e419ad610ca715c5891b2537fe0c78357148934ce6da8c2f0ded063e7df846f0c02063c50c8bbb057a278c08880611a6604fa0c7cd331bee282c21e83d90c022eec0c780fd1cf1063e0c784ad083137de070887a9bab0c0c2054d8787661682236c5f9066a3a3a0c7c46d0c62291439a82c7057a1f444f1887b12d227cc0c78d8705a635626c3c46d0c3e186c39a82cf059a05040a98247144a25d450c85fd0222116c2188d7f07d203747b24c4583a2332a236c46d148a31147df446d88da361a2d6c6291b2216b26e7c3350bf20f7c2164d87988a1f441638a45057636a42fb89e29aeb1dc409c8b9c988b311423784f31a67066443d4ce58be636a2666c3a706b1320e38a82bb13c5313e17f8f17189b3ed428a4c058bb63012622c4a310f52f2e5e586670599308661085870b1228f2610cf6b14852c9e6108b270b162ca2610c5870b122c9260fc49b06c20c241c84c1d8bf210ca153c189054e298a60cc0e31bd514c627d858b0a61305e1e68474982b05c432d4be58b0e02b47504be38afe15e414085a297c316243544bdb894a102a5ecc099012e168c2d0861504352f465bd8ee4979f02ec0d3435d886603141ae4bcd82a63632130c2b3056a0a0c1304bcb850608325e4c18505b92f1601b910897870a840718126978313d42dd8c1d0af52ef622089a496df0e642a145b388763c5a10fc63b0afd061e10f8b6e82c316cc312402380463a5408b8dfe82b7056c0b0818709192ed6007801901e52ec607480d71b2d08a6114820697570bfc7a648e38192238a5d1c4bd074610ba5cdc08b21ca0b324b9cce912e506e619685fd07be176c18a833f0ca2035459d81b9003d2e16063815c970300c47f34b79815e3c325bbc63316c52dce22f8090843f086410f4b6f843e085c1088c4c96d70074128825705023b2220bc527082d2da600c800d03c52d9e12582689363117c4d84b658c66357a497c93309f224ba21ac1cf203507be8a884c9086a07ba5b1c6150c492d7e8989029174a3a2483e4b5d821a3dda5a8c58f0cad2c5e2c98b16969f0bfc28a4b4b89fa426a58fc2a1180e076408b801e961b141c19b854095fb0cd47434afb9bba2ce2556c01b002203c254acd33152a112c2268aac95b746148c34a959a662ba46998449156d264656d84b315f5250e71c8afc8edf1dbc415880708762052484c01b06dd1dbe3b789910ff91dbe2238f188ebb320c0928c448e97173415947198142081a375c61522a637da354c54d09ee16a474285148ce328f42a98a4285c70124171466d8c2e126c32dc5dd0c49193e2e58bbe8c97093c7448b348c930bf41a890c28c8f1574490459f887a3c5a26ec18d09950efe125857e873f0d942bf40818c4202041c8439d82f6031c7e443998b960ac21bdc1d116d90d661438e2a864f09ec2da829a85cb16742d183ad0afd0b8e0d881aa84e709d47624271836e000c13442618372081a12ac28100a507ce05f81f2847714dc29f85d4820b04143388254843b032c15382ce843714d488c4215a05640da0f9c27b1c9906b620a81f2835735ec6e74139870a41ca09bc227024d041e15080f7806e03ca055c2c7105902363e182c713fd01ce148919e80d3117c73c405580aa082a032c06518860494640406582561c6202ac59f046d01464cc8d86809b3aac3f4403f8232008e2fe843080130f741aa40018b820a440008009231e008c15a8047165a05f40284023801200045968291231e1704149828b00920ef426e91ae8013011400485c10bae176c2ee85c7052203dc09b812f02760f345da8fa7056600fc2188433066206342104017876244dc29e801d0671002e5538b1e800317742ed8009001600040b6801680030f340008291043a019414885dd0bae3e9c15188e90246000410e800b004601340988169170a2dbc02a86ea809b0a442ee85d711d23e9c026813f02222ed401fc03f0eb901962ee88428017175c2ee82911d4e175c2ee829111d200040df826900120a44149828b0016193c5a5400b827204b4034817f001606643278b65007e0ef43a5400b8bb6177407c800b00c901a62e085d70bba3af2032c17f1ba20efc0d2402580760c72000c2910002023412d8ccd0bb2176c012803b07860c7201ec0ab0c91))) (q (q (ReplayFast.packedGroup 6 0x24042f08a870b762274591855b015a145a591c5e9125524065918c6d120222742ad8902920315642ae890098db2a1c162884c96472ea444e4a959b2e007c19785410edf0e9c8a4453d844e389c0d883491fd6037c1a68ef5108911e61a48e96882b17f421985490ba2104e8588f02857f2a543b74205840a10542088d10840b344c2098d1e82f32c3c5918b211d3a2c0209dce27025e389c1a48227036208140bc82291dd2439c57090970dda04ec6438c85129a2cd4593860519e905e611386ed02f245140018c7a82f305e40d8822706923fac713802f008a379489a8f1482f306c411383491fd60814713805d008a0a141c48e970a760acc29e828503623de41d3852515ba029c0c285a10c2a44c459782bf18ee323c6468c6d192a324423c8178840b0d24713805d06860ef41e18227036200bc02291371fd63a5c09382050506379415480df170244fc2da8f14a27f06c41338f15014e2d7457f42058362089c89b914500060814142913ea28b17ec159513f869244dc74b8343005e089c09381b11fd6389c1e180451e2a06dc13380df005544de1a48e270786089c0d8802f04523ba472290e7226e037c88e802b0a3a099c0935137a23a37ea89ac32f1bd52ef62f28bbca26333a460c511b9cc2099a86cc6170baa0fbe1f790d8a1cb238c1cd50d987da007a868d0d114d60b1447950d1857a0ae44a44ff3888e246a422c84505720b144484845908a0af44284e27805e089c7134feb805e079427e8dfa99d30bdc6744fa5887a111c4904f2b82fe069278ac5fb03623b6c2a081e50a0e306277ac66b212e3ba26e4c2c50eed242606480d320fe0792381c12f018a388c08e46eb845232da2b8cef517c5100e3758026871f100c6c0435f89fe2f8a043c38f03e101e6429886b04963dd44358853010e2e441af807904963faa1afc59b0b26439443e408780f2214c435824b0a0a0b347ba90e505ba21f4143828b0afa021c83e407990a621ac125870d1e560b3416980791a6a2d9c05880a70916142c28290e510fa2c5c1af857c89170efc1d68b9080f321ac429824b059a0b4c795870d0ae20efc5c8848b075a21fc053807910fa0b9416290d91086074443b407990a621ac125870d084241f403c890921a23c522b8c1bf10d6214c12584ff0a0a21dc43c90e50bce21f42b8857d0b0618a437986ad174e153c38a887e8ae31414872887d0ae21c5443c887f0bc6439443e885310d6092c386857d0e062e4443b85d30a16153c5f78f7502820af4434835f037e2e9c35586b11d0a0b146aa86e5108637243038ec5095a10e40ac8ff310e625d4438435f849634d4210835f06d6468c0068fa4a1cb21e487288790b1221e4884d1090b5544660df8754a2133a9436750e590a615542a688430e5621da86cc86b10a6195c2c1850521b221fc2ac85e1175143662458b9104960b347ba87628917175c1df824b203a17dc795848b1aa62fba7d2cfa501460dba868c28f1a6a024c1b68ec502b22fba484c099012a24247d250af9c06291a6a7cd4f16362bdc21d8ad6a1371434124857aa0fb092c1334dcb887a372a839c4b51425419e285850d1ae941664e489d30eaa2732823d04720b21fa421e87daa0b310fc2258a60a08f1f64527844514b140ae1f083ef01e5406e5c582d69dd73bac8128e889fbb0bfc7ee8b4e992f103c2088c969ff30924286911a9fcf09240de4fd983ea08ca7e4c2490a1a06f27dfc46917d13dde2f384b10c553d8687f8f789dfb117c0888fe31dfa018400c83eb073643aa7a9c30f16693d361ef8455189a35d4174840a80d304440344f19875a0dba01fc4bf007d3bae775851c9dfb3f8c01680f89dc33b844fb4ef58b362dc2775cba503ba148a766d0251fb13b160e081cf003d37d62fe8df5180d3af61ef87329d4f0b1c3e24ea59aaa38ba747cb1b08922b5a742c77b058e21fa73cc8e505861f4a732c9d513fd39460f882629c1f0d1c19d85489c070b1c3e94dff91be0b0c3e64dbd9f8a28ea0adc15b092535d606a80e5003d333624c8d7496e702f466645318bce14c21cdc5f916e506b61cd81ac9a7f17a47fc4ced8bb646b2271c361228902ce0c084e2810f02cc0434a4580322912641c6191c0508a613b8228961b17e458642bf84be0afa09bc02f026d0c9e05f8326826704bc89f40b5826602d2626c45522d1304e2fc8ecc864301241904b9d89322e725bcc16d16f12f5e1ef915c971b18542e485cf0b3a151c1d88617153a452401344898b9e17242a0861b06862e5c30a861707860dcc2dc8e0f0ca50eae1d5848896a7372486c4abd876633b2522c00d1579290e2ee8ea4947b17f482c4a2fa19e4342512c49d1ea528662bc857f07623bf2057c0af03e1282e7e18a288e0f0f7c070870702b927ce01b8dbc85030a042ba8b8c93c703ac06c8d9684170a0c10547d196a63d6239ac4f70a9e10f4626467185fe111c60944d38ce229146ff8a2f1906134c25984b10fa22862269c671148a1cd43028dff145e134c3388a450bc244d239ac671148a37fc51789e314321104259873493c737fc5178671148a27cc641873509621f4651282bd13c60f9c1638bd70fa127ce3388a45190637fc5178447089a282c3e88bd31e3d1cd63388e648d4b13dc2d9854d1f6a2d3a338c6a5147a27cc43d87351bfe28bc2f38e511432) (ReplayFast.packedGroup 6 0x12ec5814fed888a10f43ff480d858e203220cd09122463fb21eec4b507ba0ad407e8418a2630c0c6ba5123883a4444886441b863e03f420d511b8562429e85382b4a2233f040fe85fb00c2449c19482331bd62dbc1e7829a96df17ec5b7510d83fa17ec15a8fa9214f06240d44b6f84f209ec5b75091a122429c87a80df1471429e2a980ab0aa6037c51a5091a21a4244853510d8abe424487190db8c02037c6b6509180263f1420e819903fa17ec2378061027e0ca406e80d1021a356415891130a860a1c0f6441d883a436c84880df21eb0b1c41849478592251a872c2012225004e2fd80df00260a840fe8a8305620ad460990eea1b728e420ed091083a436c8724e5b896636c472d50e58abe037c871c2c70f39436e848841d01be154c1508a831f8202aa3b7c1fd20e6428c282876f07312a062ed8617006e2a0220ec9ef0c0235b42a990910c0218143018a351f8a17ec0fe8fa91f8201845ae8b3b056a0b4c31a8329046603f40848deb053601dc04c85050996444c2a18a25063e160c09b86290dea1a3c20e8a14a1b30a840e985dd0c3217ec0fe82b5018a1c346ac8b3f222542e608b87dca1233fb485c81fd0bf63f04163887721221e0a85cc8b90aa622da853c2c5128d424603080e3056a419c084801ea11f437c878507383fa422a833c1f5038608ca811c4f105413fb645c855f10993fae47190229ecb1f747a7c3e91aa13d3606380f29e6b0db41df4f2d81d22fbc0a78a1e9e2b054c348870f031a2e2a75ec44f1d793c0e1b685789dff01fc25481729deb18d42a246d58b0e1b52775c4a10cb53b362cc859b014d16362cc858d07522dc2556caad21213b2e35586b520a13b161ef8d509d3f0a2414780a69adf025c6b74ca3846e08d4242911a98d731ac0928ca29d1309941348e7d81620a72022c0451dfd38ce0228f34882b011420a4e27808a43621f7c04507dd104e02284129c3b01148724dfb808a419a6f7c0451e9927ce02289f29bd701147624d75808a35d26e8c0451dd528660228a189b2f011476649e3808a278a5b9c04516e530660228c189acf01147f6421f808a087a0dcc0450371192e022864a963f011458f48e3808a238a6acc0451b2d35460228dee976301145d84023808a008a4b9c04512e52c5e0228b169a9b011471941ab808a06aa39fc0450e7d07ce02281f286b301141ac4d49808a46a268fc04522f1347602291a69a2f01148aa4ba5808a2e92679c0451ec933060228cc099b301148a54c95808a37aa5afc04516bd32460229110991f01148864743808a1d0a646c04521e9321e02290e28ebf01143af4c7b808a3d3a1e9c04507a531de02290b884db011413647dd808a1f725dcc045177131b60228eca988f01147444c3b808a3a7a32ac0450ca92f9e0228e1c97b701146e84397808a0e5a210c04508412df60228b7c833701140cd4145808a0512541c04515052b760228adc89e301142784b23808a359a053c045014d2c0e0228d58803f011400f4a95808a353253ec0451aa129de2ee8b64943f18ec5c849a187b210f46dc473585fe1cd2480c5dd16c519c62ac89a08b770bfc33885bb0b7a39f428a4757a0163cb239cc07f04d11c9e1a98d488e4b0f6480b471f808a44e45f38365059615f41e58adc8e3b43fc058829a8e371c6c16591388e370d941cf857d0a0a2c0a0afcbe719b2174c24d8365073e057c2484717808a0fbc3ab801e8e27175431dc0450c751c46069870c8e1f03a437d470d808a423a385c49b0c491bfe02281c30fba142c86c46fd80ea41f236cc6d90b511bee0228c1b17be091c1f7419f82f605940cf4307860e2f6a26bc04501d2436a13ac0bb04ea0a72102c201214d06a6062811c83430494634409f824a311a04ec49716ed024e2c58f3e8097349c671852b1a2d01261028c9a808f01fc135404589ae024c15e80450e4e037c387404589ae01240238ded00960114234846f013a027c06f87130ee61c42022c04700920ad426b8045008e04fc2e086fb01be06840d446fb808a135c023813f009237b4025809f03321c32049c0930df61ce2025c04b008e117c89146fb8126135c06f871689af024c26b82c705861c7c39c912f0e49135e049870b058a1bec37f912f0df9068661d84e0813718cc32d40938e360d5c308809d09ae068404982bb0e39024e30889010136024c022847301be1f42480c3570c22027a398c57b00ed1bae1028c9888f313dc2a685148713093c168406b8626119c6d4862100d508a66938d1d0ace33ca113c5030362147a009c01b00262a0c150413b9cc2099209bc73120e6287a056c5792235017605681b1044e0174873813b01fa1bb471383491dd244746fd822915c20d3477a8389026e2cd423c8cf9164e18146594479844e1bb402e81b10dd50e260ed894d196d02b60d88227069201747748e27027603f4873911d1bf6037c7228229005e1474480812680bb389c1a48227036200bc0228feb01a6037c23c8127015a0174050801f07120cbc2fd8f1516ba16d457f8901878614f202ec02f044e11e409380ad03620d247f58e2701be01741de83c306422d5c29ec02b04cd02b6713813b01fa06c411383491fd614f40178479024e037c069834d1dea06fc02291450bf643946cb801f152a0cbc30a85412262160c1df80ac913b29f433b8a76815b)) (q (ReplayFast.packedGroup 6 0x10ac540858f0b2e11a41e18781199a401c08680271b5645041008535099a0c562348057062a0d3a540c8a303de0ade15b889d8bf622744578540913b08041978d74856f17ec2a182b701ca04246ac46478bb6360a279c30305f513362ed8a951b0510ae19a83df08a2307408c842b0b2e1e02215c3df08a23f9419a8c1d08560f3427944bb8b2a165c244c4cb099a029c319846f033a12ea0f7c1ef0c8e037c18f8013090612242f083cd077a0f446258c0f1fae2afc54085830c521bcc6a78e4d0d0a22726a7c2c5108d312e2fd82b3056204341018780950308042fd8a810a81303e2fd82b5224e19342a180e31ab12afe100832f18311e061de83dc8c8f0c7c00981ef090612242f0860120620f347268f5a87e3303c379423b865e0fc411d4489879a12242a4855d1e0a2afa2a4c90f0882244a25fcaab000d1226792843d088e191a241c5fb066a0444848854883df0c7c1de8d4f0912120c10181ef0bf60c7c1e884dd014e062c15944898906080c0f785fb063e0f440538119031a0aca241c1ef1a9e120c26e90bd0995120e18f833500a6165c25f83dc83df0c7c1de81ee852f091c13241ef8bf60c7c1e183d11146177414b86150a0a13242c79151189207bc2ea8321040a120c8338e271ac6076459990a2852f228c18f83d10786353c300878108ea0afc00985fb214e43841018201014e312c14b801721c6357424490d89abb17742ea8e470cc9122600890da852f080410185dd0f020c7c00985fb091215042ea832f1f963574710829721a6135c8158d80852f0a5c26184911b0135762fd85411f960cbc2ee831f0912175410082030f02004c6ae82b3019a0fc400f849121a60a5c2614c4b8bba17ec30c8fd70baa0b3c62580cf07e2004419790db85da436a870d0a7063e0f442fd85430b2e4382853c8a3063e0f441e18d4f0c021e0423a80130bf6142428390a70a6e438c86c50a7a14e0e62871c00d00c6436e70c834ea1a7076401890d2a14700c41354fd785a63f5a833c15705aa0b3a7ebc2d5014d1e0618f83bd20ce0c7c19a88a31fae14d410085dd04061e042e884131e62428a7ebc33504063f5c7d05067863e004c83383350bf6014c88985970ba6432c8905067877a186419a8f31072617744e290670402436600f90a381d2041a833c33500a6444c2cb8fd78ba61e027aed0c9020d2f9e0088be69d6b17ec6d9cf5d020d34ee6d982d51a7536ce15b90fb059d36ae00b91409a9f0f3418f4d3b83520ad255ec50714492a062838c18944b03bc89a48b987c635d2457c5090a0e35d2451c013072520c62e98537086d202e0ca813e89e7080458683df022e007c8ad84991ad510ae2158052898718842dc441d8ba6109c8894013863e004c0fe90a3083a165c40584bf014e359c27944bf897e130c55e480ba146165c83985d303fa107419a8781a1960f72009c31f079a004a3bec77d0f8a1114500477d887a112c3e3441d8b2a0ccc0294419967204fa1eec3d1014d004e20c877d00260b1c40540138c0a10643be8013083a17ec0fe89f921b20f7415a82b11b6622bc87d87011145004e00989f88efb10643be8781058e1dfa3c0c0131a751df620c841d0bf607f422082c7106222e43bd90d905620ad46d990fb0efa1c043c048b983fa004c3e287c90c2e17ec4f1916c8f0f0d445ce476f87c22a0220ec31f0bf607f47d4841d21b20ad40c48e0b05b60ca42cb83431fad106620c831e883b0c7c20c81fd058e1f1c20e87ca88333f040fe85fb00c2449c8bb832904660a4414a87dd1f5210641488852883317ec20c8b5d00ee1634053441985b6043415a431f8c021dbc4a6831f083215642a78dab232a2894088845f00c2038c45c9067065a10523b7c31f08321e1c848855d0ab21dbc3474787883215742ac876f0d1e0c7c304c3350bfa04442a4c45f073618242a483e70a823b9c5fb476f8ede0c7e20c854f0ab20c7c512831f083215642a78786863f0c7c20c85591a9e15743474d4f8c020c7c20c85590aba35b406f884e863f0c7c8864adf8bf6446a418c5fb07b90c7e88884190a9e156418f8831144b0b1c41b48318832153c2ac831f0f0f22f406f8daa863f10642ae8559063e213c20c855d0ab2436c347c2c70f4510762fd82b501fa458a18fc31f083210742ac82c70f0d107600984190ab2380a18fcfc103fa17ec20c855900c2449c11987dd10fa17ec0fe91271f82018411987dd083215640708a0d03fa01841948b6f0bf6449c7e082331bd60a6c04c80950996180431a85e101c2353c20e80771fea141451280fd2226150c18f85830c521bcc37a86850d1e36bc75a8ade883b01840fe82330bf6449c7e087dd13e91066300841d0832438c418894d21ea451622b80611fc6065458181f91675251e22b806103323f8a418d0e30832107422b9091106244e44a350e38aa6438c0558419083a18048718457129a154c2fe811100c2181451a86650bba038c45c9067167e1052871c41d083242442af845721c544fe08b8414a1c7438c89cc3350bfa07f47e09073214626fc282912b1f3e007c6c3805904f60d3c01d82309fa312dc7e8509182220e6c19a85d30c12444c25f8203160522e60309067183110668488419117144de2858578a26b036c00f44198aa6106484888b6a2470b1c3c144f380be0ca225dc49709e6) (q (ReplayFast.packedGroup 6 0x40a42fe8b9f07d52ee62ec861509fe3d8a5cfc5d90c3201dc27f8cf287d72d7c08b8c07001a37d41f5902905b64454865834100452ce6549801307962be60688b5e95270f2c0098a9315c33e0414881d1173e09aa55ec51d0a4629fc2e591249527004c1e58b9910a522ae223843d152500866398c6919420084654478580260f2c2fd84fd03fa3e1474344839c8a2b842bd43cb80260f2c45581df03962ac400d8c870796004c2418abd058e1ddc2ab87849157004c2418523062e147c455889c957b2af40ef81cb109a14741828c94957b147c071884c9563311c469cba50a390f2e1e5839287eb053c6e843cb957a0384241801307960fd459a82fd15622be21facabd002618041e1848316720f2c4698dd1003629140ee8ab11ed23d6c818884d026e0f6428e82fd1b620fd2469c07720ae234a59cc601167223a255ec601157a23a25b9c11704c12b961038ae120792af60098abd157f0c4c45b4abd89062afc1e58ab195ca2ac42208abc95cb111c21e8ae50aae24821e5c4830796004a5b0c18d13792ce600984830a46147c18b884c95f7117c8c94abf957e0bf4009848307962be63008f691eb640c4571cf7b07f52afe00988531ba20424241889d0a392af6560855712252ac65588557121d2abe08682d5055d2a063008f5b1c9a40c2426c89d02122e92241c5fb0c02004c2ec84fd1d2e0c5c5b68a810396389c1828b23090629dc1de905d109a11d415f84fd0bf617644dd484d866a213476d8f311dce457a540c3930907004c74b830516da120c4d3c0d31645120e00984fd0906269c0688d970c0a004c74b85fb16da29dc332907f00263a5c18b83bd09fa2db42fd81e11ce6089c10284c90b2e01dc15a8afb2299269e30289a694ef0cfc02e8e86934f004c2fd85d909fa269c6cb848316da27c608482b500ba26ee33290c8934f004c82e8bd116d9120e00984831d2e0c5c27e85fb0bb210e419e8e870402389c30085e11eb604dc33e49a19f360a440e8826509fe447411782cb1cc122ce06280f1006e22ca483c48504cd22de185851d0a0635d2459c5230a3e0c6c5d248ab818a2e9244ec5cb1139229659185010ebd228e29183091771227615a82b3044e439a1e5d0eb044e2cea1dcc3cb0772029a44cc09901460692426c4fd0bf6176483f8f6305c6107415a482d9b4643223dbcfed22ea2aba18fc7b7156211144004013863e0f34009480d8c3229da3dbc44b087a203a323c05d069d105e4c1912f13e102de6d18f62815711a48988770802702ac00980b7224603b47e240ab8026038400980b701ce21da009c0b7002626ec05b8013015602dc00988b08157037c51540138c8e02dc42680b7002602ac7ed8647082e2032323c0b701563f6c32380130bc602dc3db80df1c9a28523dbc013082e02dc455441787b212cc2f189a10eea1bd43418d3f0d1a105a323ca0701be22920f7d12f10ad02ae05b81ef063e02ac3db864713751ede3db80ab016e07bc4168fc50c321774150912f03a6070c54180770a16104a416c82d109b0b1c3ff482d858e07bc18f87cd054242b40e981c3020e206400d81171a2e37d43f7c2d50f011ede05581ef0c8e0c7a055c0b701560b1c3f740ab83de0c7c03091770731004e05b8013146a02ac06f88b68e5f0c0c63d464d9f6a146205bc0b70a9e07bc0099033225e0b1c3db459587de125205bc6050026153c05b88b301be28b205bc595063e07bc323864d01be153c0098a17096602da326c54f03de004c43c912f10c1191e03091770bfa2d743c045958a9e004c2ca80df13e116562a78013113114d63808499216e2d84397813e8733018422f8fe31c6e2fda0f7c31f079a004c0f78399002614d40f7c2c503de004c2ca80df109907be00989a70a9e004c2ae85950542039c76089170ee607ba2cac595146a155c46f45958a9e157447045358a9e1574244c2c70f3d0e6616383988857111c48b4401803a00440f143998f3a155c41642b795c62be20f7c6010a9e00a20ddd15b01e1056e0dd857c80af056c0638492802f0254483401383de015c073805703de17ec18f801301de036c6ac84bb002e0cd41ef8451183a0f346b54017879a1312009c05703de004c2fd831f056e0f4407780db1c3235641cc84011b9e0d3c21580170c9a0ad2200c5db068210042a085d507fb16d432f439981de036c6ac83030676439451242b7863e07bc2fd83c3077a0adc2c785b109120e641fe84bb8bb6185c1f085d487fb176c1b980270baa0ff43124399856e14d41cc4489863e0adc2c783bd0786015c0f785db0bf633341b98027031617541f18a25040245b215bc5fb03de015c15b820108562af42a0442b8bf60adc100832f14490ade2a1818b8a122af202bc1ef063e10ac451818b00ae063425d889d056d0c5661c865e80af0c7c00981ef0856228c0c580570b1e165c2ca846907860f445b98ccd06e62ce424482010a6a005c18a813f152a0d2417d8d74891307bc4518489062a444c06a8d5889130c7c0f788a30316015c2ca83d10b2e2ce42348b73068604fa02bc489021a05fc23485fb027e0d0c02b80d51ab21502244c4890f010ade2fd82b6891317ec10182b7915e150a0c5c1ef11460c7c009842b15020adc2ca85970912062c6d583cd22820c5426282010a6a2a5430b8646950307bc451831f0026) (ReplayFast.packedGroup 6 0x16411940138026008403e818f06262cd47c083eb063607842a98966872b0c4c1ca41e1802601f40c7831307d607840108b3506360e4c70143eb83aa1e121f2ca9508150e565fc852307c60f940a44393862601842348a9283c317f41ef8313072a2fe425388b711660414159418f831e07841c985530026063c03e8e6703aa13fc7cd89668727004c0c7807d1cce075427f8f9b08f5063e03e802100260e4c0c783eb0aa62e6450443eb973228320c7c01300fa0e4c1f58553031e17845cc84d3142e10f44b38f8105fa2d6c559868287d7004c010807d07260fac0c78b9909a6286c7b5843d12d63e0417e8b5b1d4a1a0a1f5cb99147d0786009807d09fe2cd430a85d90bf607f474382e921be078218dd06b0bf607f474383b106350e4e03e8021002617ec0fe906b1d0e0ec48a48fa900f9063e009807d044e0e4c0c78553058e2e643e7418f8026008403e844d07320e4c113859d1732063c51f8a0d0fa63dac2258457078215841f590191a7212b47e5837505ee3a522b0cb4d1f963f42226c01300fa0e4c0108227089a0754701855320651136009807d044e1c2c226855305420e64665850109a628b44fd907114462d7c5228878889b00841c9844d054200840098ccb00fa0e6438585010a462d7c17e8a0d1462158451383eb1ecd1586522887c88f700844b5444da3062b0c226880487d727f42698353144d0e662fe85d90c2a399c59a8bb9205206aa1c9c11100fa17f4009839303ae0714030845f027e238c5ea8df502890e4e088807d0bfa008400985d90c024514030845f1d0608cc09f863503f202ec1cc8f5516ba05bc0d2422789fa41ca0f0cb6d029340a40eb801e80fb004c03e814903c2089c189846317f2148c32783e314fe017438182b4844f052482e801283c3127c1ca801282930fac01081490c0600840a483eb12a10526010801300fa05245b681df03962ac41c983eb08f6157c11384fd0a3a17ec53b81e088f7004c010807d02922db40ef81cb15620e4c27e851d0bf6176471382fd07d6416c292851108f60b243dd447b8bc224d448d8561044e24a41ed84eb0d7a12d43418e111b4e1a4c8a3847a87272ee41c943eb8292004c15081df0396034c55843938bf60cd476d8e870776413a0a4c2c5004205245404227844e243c2228794844f10f422583ea829305241c941e183c20d1c33241e1802613f42fd85d9219105260a4807d08de004c27e85fb0bb207846cb860513e1078674b803b0bf60784113833b1d0d05265b6801280fb00840a4807d117a2292301c55f0aae20da03ec9a1002622940ed81490042180c03e4837859220da03ec0130042052445289a100fa01745b08b390aa624ec48b87731249229601081491bd22a02301c55f0857155c4e5407d8042052400985d900fa10e421583130c9e375c1a783a30a46180c4528ebe8c070c4c3018a9394fe00745494603862641bc2538bbf116e22cc44e442b8c062c4c2a9842b12752c4e7f9893e8c07157c2ab8b13088e2b4203ec60300fa00840a488bd81ce03b45cf855f0aae22f25cfc021029225461638b9e914b11446eb80db11491e1629085010a062892301c6030026052403e8393062611a44268bc51bb229fa301c01318ce01f6010807d0f0a180c4a8801303b60a647064b9f8f3e154c3d1495180261e1430181df004205240e589511562185427f875f01a62e7a4a8c951004205243c280130c0601f45b08b9f9672154c3cf893b122e396c4924b399672246a5b0c1df039617f415a811715612546010814912a21e14009860303b63b0406f88650aa6161c49d891718e2249259cc93f0ee624a2301c60307252a06470855311c9254659c89508c0701f43018b3b150121360ee884d0a391e1615087849673154c4a5478587261e1403e80130292176429085d30b9e172c2808261167604c453f4abd81be215a549c01b00222ac24d3c20704ee09924d0c2a10726004c3c2852280fb00840a4801300fa0c3c2a48207036201f43c282a107251e160098149062e2134385c51f002501f60a48021002618043c281b1040e025c05283d50a3a140444e807d0e16045c830470b80261404591839280fb004c0a4851d0a022cd442689a703ba1c2c03e88528e1700843008635002614742e785d90e151e1666585210a06081c2a4c097014a0f521f5c8130abe1e5a1e5cfa50a910c6e8a482b082ef13f418d84cc8293004c0108f9d09fa17ec2ec851d20ba3e1418b83051db63a1c1d38201040616841ea8ab11c4e2ee46c08bd880430f34010403f87be113c01f402180260f2c5af802101b22a4a082d06f08a212645b084308043004c1e58b5f003640a41e18a9309ae00843958a45018a006c3958375018205242f086010522074474182bf08ea13147c082fd054604dc11b89a1194234dc654833f02ee18ac69886f3020a1a145ad8ea682933e047078f9a8043004c1e58b5f018a2ce430083eb0f0a0f2c009902916be006c549800d0042052464782d503430b4c3c0414996be006c23a8abd1cce2fac15f847516be0d24263917702a2445488f8cf480430f2c009902916be006c54984d707d6004c1e58b5f003618041e18a93148a13143c28b3908ea2af415f800d041e0a8c09b8349004245dc0a48780804332846138349034200821f5ca9300260f2c5af801b001a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c9442d4beb8bf607f469d4a7581da44bc3f6c2bd10a91fae3f5843d08961fb23f5c7eb088a29d25eac30113612e7e17d85cd0a8d096639c8047051209625c9c289045d284e01c831c937f030c5fc48f58bba0f7c5eb80db1aa1121e03b8439090e0afa466c61707ce354245bc5fb03fa0ad42ee8117138a1f72447c9bf00ed095638882550541157e22b848688570af4823435b86b631ba12ac32f13e222940fd825481870c0c512408387c6289203ec0c3111e004c3008a130186020c03e896b0abe231203ec083018622dc009888f00fa261c15086d701d2321c06b8153174a10ac23d8305119901f60098083018622dc44785530abe01f415086d701d2321c06b8153174a0c1423d88f5119b2334197900705f5284e5f98fa6916f21942af88408187284c061888f15f2284c45b4ab380ee2562509cb99111d26fe22b83350bf226fc55948f383ee284a447c08300260af447989e5057a004c04188f3111e037c758488f8106004c44748f3857a004c2ac89df0026156415e855f11e620dc06f8559225e217a5b0c1fb225a361c7bf4b4b80ee260257fc5871a7d12de22b84b68e1b325400c870c94fb0c0454148cd819e2c8c00e82f314f910ae21588cc958711446e74ab59eb21e160c4813e8623077c5a540c38186004c18885531f29030e3c280c306f6214a509c2470379075e0eb8b4a896f0f9c25b8fe493c7372c55a844b10251a4e22f8fe48b2b282421e8a168abb277422389d687d7111c21e8a128623004c0418f6c821717e419a89b1137e0c04188801f021638720c2c0c5027d030e04180c282ab0d3411a413b874e1682061c0130c023c6c2ac8f3a8107030c09d80ed00260fac041813b0aba0f0c349413b8f0a0fac041801313962e7a041c0c3010604ec0738ac2828706143b1413b8f0a020e1e183eb0106050c06180130eb6020c1f583d1018604ec0e7848503822a540aa44f388d237546ba415587a20a4457f8787098639840298f27172504ee148813a81070fac1e88291018605540e680ef04d603b4041415587d60ef41e880c302aa10d44f1859509e6091c0e081f7037913ce63d8a95065e0c0c62a82fa82ab0fac1de83d10522030c009878717aa090c3c08b61039e05540c68241206a2a5406a8d751ab20cbc2794155839e2a540aa8deb1ab20cbc18182fb200e02ac8ab4b6185223f82061c3c301852c4e15081c709ad01ce14881cd00e639841174491866a3362061c0c309222d845894bd995120ada5dcc2cf059a052c39d80a682870a440e6826b00e608c4730834300a6050c2d88c1496c30fac89780c381861e12556c33516c22ee2061c3eb0026272c1e880c293970a441bd81d11395030e0618b9e939708bc333826481871814061801307d61804148813b037e3cec7ea89d5139e3c7a4d6c34300ba014a061c3bd07d6124406185958522029c2cb81fb04862ab4117832f05a2053c6f540c380260fac2488291029626b40bf80c3037e3dd411c825f02e6165426140c38026272c03090348087030c02149cb87d60a4411b49ad8922052c167443580f610d2248c3d1092115765f9855c89230ef41f589cb15c21242349c2910d2601ca248c3eb139644bc248413b827608ba248c491116d1a4e33381cd0d2512461f589cb05220f0c3c3823900c244cc0098bd9037e12442cac5830c023cec7ea89d51e3e30cc828415782ae1652248cbd907d6272c5f5829107861e1c12180a700c244cc2618bfd0c0a0dc424881bf0026180479d8fd513aa3c7c4d68fc297b30fac5ec89ca8923055c6678490981f055c2494beb87d6272c1e180610522328a5ecc2911d0508c609d823095ff0a44135826703822bfa5eac00f0382450a0aac2cd059e090c0aa80a6977317e46678f75048e29f421b81891c860b3a5b0c3351503043c6678eee93430d0417d4295852a017c02ac05504691576009855c932326442588f5e87d70fac1e68a8087d72d845dc89a106260fac55f88b6934326845dc8b9f01ce2f4600982bd058e3aaa5cfc013173d1576300855c97732d8442b801313422ee44294bc9818e36325dcc9f1054200dc050828d03861b5c5e58b8502b208d403080f2973f3cec2a78f9496c3215c4d080130c0241944f882a101422e2c5c28b9f0a9e2d848684b9f858a23d22aed0d10026153c2ae88f496c3077c0e586d702b22ac259cc3490cbd0d762fc833508a20f7c1ae4a8395060a82589c0df15852bf6087839a9587004c86749a1879a2682559c0df01d2238c1ae4aad80a607ec3c04a93831a062421749a193422a0603b801313fb0af44b749a19396268400989fd10ad121e2fc8335137e36347218c1d090e10ba4fec2a113e21b5c063859703f63d043ee49f1854227445e486d693a3274415049cb8026269e300884481ef0a845b480f69343004c7944951806e079a49ac4690ee1241e2fc8afc91eb0af447a4787920e09923a9c7531fd11c06256878683771c040dd48c7857a3ac245ec5db1d891c060ac8700916f004c81a4701893e0f843808aad092522ce01c80f2914b0b3436b81851ac120de16387e08f77177430c82a10386074c0698d591fd51e160099064840f06c4103470b81320a6a349cfdf0461180e13d823488f70c2428e444d851e016c11b431b9c8a269a0f0d0c901e5063e21c834e80fb231c2af89868043) (ReplayFast.packedGroup 6 0xc0c63585c3069d34c61a68d309a6f18ec2c790d49a6307bc20284070542074c0e18a95144a328430c846708a233cc0e685dd0b862ccc11a8bcb031607ec17d89f106da0eac3bc81a30eba0b1c55c4cf399e60a840e981cd0386036c42b8a25152a0c1c18187711a33057434bc0950d2d33ce20284670c6a17747aa81ee99e3073442b4ced9056205481d8e4c94d70aec5354cd99e9a2e2a666c7e70fc61d543f045679a3233c42b38d22997732f415b8cba988331f40928c40995f20cc15e87e0995343742bc4ca38142025414d415d82ba2e2a650ce4314f60b3a643c821100e20cc65787f889c7138c00f439d873a3e5c09f4885859e35c41ce813e856f0adc4424c83910a15645ec482f9c5220ba4d7c251151d022604480268be326bc4e189790be2393263fc5e71bed022630a859d011208ac3284c7986c615fa635c45106060cb41a745818a16160210dc21b1d9a017c11a4b619f46123a582c5cd065e14fc17d805f18d5191e1978d7b0c8e151a560c8e319b217e46288b61161914fe11a853f069d2aee41c8ad308922c52544ce8f107d29465288ac120722aea418c8311fd5209640787731001198e58288390cc62c52411c8230a9a209215bc2b71322153454442b79322153415b4c73910a1d7440988050ee620a22e1c32f22760bd42ff85c30ba931ae1b183d498d30da41ea4901967e10ca0b7c07702de2402331c4b10eb9170e331865f0006170a29bc5dd03c2215429b4c598bf235642a543c98792006c1ba4c57910e254a628c6150a0a3faa61ec6150a0a33b2619cc330f411cb65358aed0e5a2c02095cc6b025604a461e4ae785d62892173c09f15ce0b9a619c79b0f261e8c8388798975312941c8470d86c61c32575c5cd05f50b9e1738c510a4e315a573c09f024a31fc2958c7895933b3c40e4a8f85ca15ea417c81d09d20b942858d8a903b18ec2bd42e78a520b9a1c3c3871f61085e66b821718b1200e66e82a51931027e04f8c848fef200c417881d195e1fda546c01b002203ca536c5dd1c4d27be593859d1a8125be12d907492871b0c3d8488d8b0e2ea2442ce39110903fe55b80ff14b1221e4868353126d221657384b51285220e0528e3e90d302f41ea4855854200dc6bb45378a6e0ad241ac83514da03fc57747e5959210ec575475b8a9a13dc7ee456188ae1582297c4fb0b164034207852e8e4f2fa42b045bd9ab2360a190c1110bfa2cec16881f50642238c57d425584aa0af4446855d8fca037c78f8255857a16f42ae888504a916f63f280df0abb0af443487e5151e095615e82550fca037c2de885484ab220c3008fd504aa0af403e855d13aa0f0412a455d9e76180417f919b0d6621a4345859f13b20f344f78f1b0e4e3f0a12ac2bd0aba09543f285bd8c02037c89788448abb25bc42a425584aa18047d3855d188a25ca12ac60111063f545468fa71e76157415e87e500fa095436f86071d5216f42f28f95202e276417e8e7a84ab1b0c35689df12e613e47508e6b05fa06fc12a88688abb1d6c15e87e50aba037c442cbf310a91576441875b057a01f430089730aba3e9c1bd88851f2a1b4c3708ea8910b18047d38c3306f63c6c8b78f9491070af43f280e101ce21a23adc2bd0fca01f43ad8c6901ce221c44188890b762212634c7e501be1d6e15e886900fa1d6c3008f9313aa3cec2dd8fd498ab1ab434285150b7e0fe2625c49d02a6369261cc43d0ead30ce4e58fa68ea70a443a941eb89f6162c0f54a8f8c022be47d347278b0e1c9a4f7c3cd20f62d344f789f506a213e42c38740951b18047c984471fa9217642d843d10b92806547844115190fae1f58a010882281260ec0e11aea30561238beb85a23dd45c24297803a0a446f58296978f10f44c7c3d9131d1f963f282bd058e2fac5e387e097d70b1c15e860100fa40d451780910fc6162c15081bf1cd62f2675286aa978f180481a8b99145d2dbe17f8726956742ac013409b8c2e125c04d4275808e09d439c4a5581d603645d2496f80ee25ba528ca5314aa3ddc528482d905a03ca53ac34d00a91f9615e87e4948b09dc10649fd8bba3b1a4b9cab310a522ce13b8b6e9063172c418488f8c323b0a2ddc4470b7508162848204871f0bb41c744e38936138a059c0bd01651fb600d8a448f6b1874641447b8a0211ea399cc9503c91c962ee89728adf174c876431f863e453a2afcf951481095639c856f21850246048912f157a024489787111f820952243c5e1134902463008725225e157c399809110ae03b4028409188721ed40488601090d02463da85f90bba0f7c5e38e4301211cce2af912f00fa1ccc03b88b28e6744bc39288570f6a1fb22afd12f0e4a1ccc2af80ed111e25de4be844b0f51223e3da888e8abf44bc39288570f6a157a399d12f00fa1ccc42b88b3930a03b44be82a1037e07544c08e6b134a1acc2de868b07ed1cce89787250bba18643da87330542074c36b814f1ec91ed630c88b705411cce897855f0e4b44bc3998725225e01dc3da4725a25e1c94399c85713fa17ec0fe82b1056a035c8774725a25e1c944ca84390542070c0e98a95144a0c0c39944458ef2111442e4725a25e1c9483c912f0f6b2fac3bc82c110a91c968978beb14ea1c945cc80150f6a0b044bb472580fa218c392885f09fa2ed48598bc911651c96288885d1da2)) (q (ReplayFast.packedGroup 6 0x231c2b182c1106d055621c8051008603b423a83e902aa0d2c17d8d690a160f2631582a082ab010c076847507d201441e48155003a10e406081d50b860bbc654862b837e14e22e1c2fb0a160ef4193917d0b490f26028804302aa167428580ed08ea442c1a5815d82ba0a14301415d8b461c2c02a41558022006c16b8051004e010c2ee80ed1e9e11d2028c04301be44bc0218a8305d603b41d68eaf06a2177415081d5043601440aa815d0de219ac2a485a282bb177c2c185ff07920c9c2c78b0482ab06fc00e843908ea17cc0ae81550a732d2c16cc97d130a273c4bd41558b260834193815482bb0eb416b85a30b3a025c050836d034e29aa028c5dd1d5e0eb40218a8304360a840ea815d05b20c9c07682d700a233d216cc5f90bbe0d442c183c905b2164c1938a74879315743148a870de6250c4c242d9887206fc2c18cad20b1086e008801d1d6e389c30a837282bb0bdc1758a810bea185430b83c880df0f5402f834e808701bc1e081ef0c321774021871105b22cfc179821b00de006c89785391d9227c4050815d0c56126c214848c8a730b640f780430e2218642ee83b10a72333c70084ca8a73010c38882d905e6086c0378c5d008607bc037871105b2177400d8619167e14e41d8815d01420f0c2d142d980de0f0416c40459bfa0114166419d80b6067409f42d9843601bc0f780430e22007489780e30b8618ac667815705b20184442462b8036057424d83ed091a132c05283b31d9227c216cc1ef0086170c10d806f0e2244bc05089f10a1618ac2e682d88c5707bc0218711225e02844f8850b00de086c764858301ce038c00e8ccf02ae10e45cc86190bba17541eb862b07862a7455c88a907ee1a1435084d113852a762f08a9d1906189c37a8db9149f0af45274a9d8c0e355c36f8ee31555170e037804317aa1c4210dc06f03de010c388801b225e038c386836113e202840ae406f8542010c38885dd00de01841ab821b008601bc237806103de0a84897861901c617742e18a9d0dae35c46294a9d8086038c0f782a100de0d5c2e18a9d0bfe11bc03087110036177437f888502b92a7602181ef054201bc23780610e2244bc30c85dd0a0e191c1a782eb153a30fe02988a5864e08d22e1c46f00c21c4400d801d0f7605745a68c8d069d01be021912f0c56010c15087110bba0184037821b865a0bcc2e1406f8436010c03081ef0e22007489786190bba30fc1a783bd05d635ec0378bcb0bfe08d43dd8d6680df0a842cb915100a601bc4524c3f8436010c03081ef0e22007489786190bba117c61f8bcb0bfe08d475b828d13e231d62da9136987f010c0f7843904362e640738711225e141c2cb8541068e173417d835114b3216c42f885905fe421c1fd4a4f949e294c8368a588b2f163c2cb89f0950317d475c421b83de010c388801d04362f2c897854900c208d405fc0bf053529a61b682fa8f770cb4540421b83de010c38885070f760074897861901c6177453483ed0a9238d44f8836d02ae15e4193821a953b07ec29d857913e129a60f780430e22006c68c4885910a05fc55a4a618b0e2b5a195c2f106562f8a522c893087a22523e8d1a104c91ece73f86828ef345ec56b435b8a0e2a741ad462b80c2412423986110de234ec7ac80bd0fa1030611b8a450465010e67980c103de0a84650912f03a63d3466c82cf199e0f343bc912f0542074c07986bf02fe028c0ea8f4d151a0b1c1e08357037e018c1b7862b00ca0d0c21788c3035a217c42c885b0eaa0bfc6968d29193e329c0218d2a8c570d5c21c84572076217c4dc885910b60bfc27586831aaa394c31546bf892e3f3235ec86510be2164338885a8ac7231c65744e789de139c32d4387870e125641f88390eaa20ca1c3c2bd199906b615d904682eb09542ce8b271a4604a464e40c1854207343bc82a103a6073467980c114d1051e24783870929030653087b30c22180415081d303aa07340e181bf034633cc2ee820f03de33646508bcb01e62a347a680a302ea333c06082d1067232042d386f10c5e2d8c65d847702ae15d41a6809f0eba0b9c2b186bf0d7a385c708814718ea06b40928c3e99770f0c2554bd997b22aac4c883fb09ee1932640c85f10ca1d544304a6b899632ea530c7b30542074c0e68cf30be636b430d8a6114d33d3436b8cf094c3177428281e08f670a840e68a610ef11ebe3d687b30ee61eba530c1ef19e60a840e98f4d14c2073436b82d119b2333c65081d50386068c2ee8a69179629ac02881a3198632045e880fe9903068c640806494d7074c7a6834d14d532b65e88dda94d707540d1809f195a2f445354cad8346027c23a8439039a21842a78cad06820b9a656c583050238bc8d586f313721a146d7885a94d331442c78475135a0192530c2a103a6073467981ef19b232846678a691a761de4530834d19030d0c2174a6983de0a840e98cf319b2073405089f11946070c0d185dd18a211d415f8cb294c30afc23a81a300ca017416380ff995a320415280ff14d21dcc5304d4195ae2c6c3b98af69a77028465180549a730b1c82c48c78ab2231a698c2bf197133ce15081c303a633cc4dfca95137d33ce15081d3039a070c2ee8cf31a621bc469c822b01b607bc30c8ca1144a2a54181840b0ee2130c0ae80a1199e0d0c4f8842f1a6d34e62ee8a25152a) (ReplayFast.packedGroup 6 0x7540e180df01da02a405f816b179607343dc8c69226d07361288ec90a16328416781cd02ca019402f8c690af109460a9849d07da0db4249416b8086002c8978077150601cc764816b0152010c06f80ed017e2a0c03982a1065e19ac15f8053044a33d20b5d02f0f720f5205fc00b00862a0c89780770a1601cc06f80ed015211d40b5912f00ee2a0c764834d225e02fa0e6c4c51012337c3ed87d90fce1f8c3eb87e10d4a1f7a0b5c32f1ee102a62ee800b0c32010c541912f00ee142c03982a1161a05340ea81bf01be02a208fc11f0ef215648c0414d87d2400207fc99b1b5e26ca054cd39070d01ce021800b150644bc03b850b01be328415081d5037e03b430c80730c2202a42cb862f0de21c246c78bdd02de17346c2816b05a20a0421c89a105fa0d2c5ec875d0f5d02a6021800b0152057401c83a7177102a603986110b06010c0058a83225e01dc28580df19420a840e981c301da18642ee85250b3236b42f9832f0cd618845368d7b0baa3adc2a3843907ae0174054839102da131407f83f70d06355431485e90bd625c2054c4c507aa02a43dc80bd188220246898d0d1a361d6463040ff8f5a2aac3ae4073801644bc150804300ee01cc2cb8593052a2c5c0a582d10502333c2c88bb90b062a0c28580df1942035c0e981d501da18642ee80ff029a0ba41768a931a6d05362c985830a1616d402a834322160bec1eb82bf0be2293c1fb868b0dce2f4474d40ff887211d419683e9221610dc17e85df195a26343d983fa811f027c64340738086002c06f8ca10bba18d40398039225e1ee42ee8a8300ee142c15081d303aa070c06f80ed0c3216647f58475057e191c29d835919860b0407f8cec80e71864167816b0c4900e654582871db9002e0218a830072010c005808f00e6002c0e680430072023c076814d07861bc421c83c8839b0c146b4414d808600e4005808f0aba2622047c3d10022006c00e8ec90a1615e440e836d225e021412890fd0142130c1a2400b8072002c7648043003a073412b806f08f60b5c6938259011e0adc2628d24811f0d841f6808f029a42fa12cc47b1d9215743088258829b053481f4259854206fc82c41cd839a096212bc00b0072010c2838301065e144c114cf710a7d002e897800b05d20bd4859898105ae002c17a801d05de010c01c80510af2095c11442ef865e002a08fcac70b122b2a037c987130a16144c1400ba25e010c01c806f00160bbc1b386110036007462380ed05f20b5c12b852b0542037c08f8527017e08ac11489c7150a1f942c38cf8845308a41d68986845308a44c245279a42348c64c85671a22149c41a452b803600740058c4700de010c17780ed08720d2c31580c086cf006c00e8c470aba0b5c5938d27225e274c1d68a8685df01bc00d801d0016311c177804301da00e47b88fa1225e0a8406f82bf0c55002e02180ed05f201bc01c82a103aa144c005852b06ce36fa295c043054244bc03780ed03aa06fc21c85388a5314a42938cda817f152405f80548a27141c575854086cf17342e582fa8017157459382d71a1e44bc150800b13a6446454342f980de00e417c85131ee214ac02f900706ce0f52295c3a11c62152402a451380860bac07682f906a201bc2ae803905ae1774859853f164e14ac6878d27039a002c6698f070a262c8229fc2eb01da0be40298fa10a820a8406f847500ba089429f452b8aba2c9c749863513a6189424e897f130a3a744dc406f8072142c0378578868b058c881817280df142c01c806f1ee20d1402f8c68868b007406081cd068901be175836900de0d3c05cc0b907a901be021803900de007429581cd069a0302295c043007201bc1a243ad8a9a260a1adcbd11d361b7c4c0897d201625ea1a2c50b003a15244d7406f85d603b41b4850b0bba3e8415080df0436014c1128475160900e60218a83008600e402883b1003a0bd46f1835b075a01bc37887090be616941a2860280df0b5c03743ad995207347d9435b8072010c1ad82f500a20ec41978be286b70cbc2ce406f804e1774196832f0bfe2cfa028c2f1150500e616b804300720144013806f0b621512037c04300720144037835b0b3a17cc2ce8a83074e141c637435b94fa069e86181559506142c5b58c7880df0b5c0288043007212a42ee863516c616746be912d00de010c53e803880df010c06f804301da069c5418507221611d4698405180720f0c0218a8306c60d841d685a10b3a0a1402885f306b5014631a8b8d0a8900e6021805100de2e6401c86f10e1210e42e5912f054206fc0e180ed195214e201cc06f17320b5c0288027008603b40aa8039063a018c00e82ed05de0a840e6856f0bba17cc63641558542070c0e980d702aa170c2e6912f0a56151c2b7c59d17c602944d7452b9ac60a142bf813a82ab35640aa415d812e02642d141558c761672037c04301be44bc0ae834902ba010c0aa806f00a203b415081c300ba14ac15f856f22162a0a295cd6901da2a0c16b870b106e15746888d0b1a423374295800a906f142c654470b8a0e2e7a2e1c2fb15050576021815505ae014401380ed0bba0d3c01c8327046a08dc14281d500aa0c7429d8d7a80df05540ae834900dd158e13d829a82bb0b5c0288027008617741a7815d187e14ec6bd8a8280df0e9c037415580862a0c89781548583))) (q (q (ReplayFast.packedGroup 6 0x144546405b80b608a61e18014839b2c5c2bd405b81ce0a8400581d3002a034c11481cd0e222abc1288591162e359c02d823484a318ec557881d0af209341b483dc839b08a40e6800b01be08a406982a103a6070c00a881d1c3e36641578ed322ed08a606982a1001600540fc822904a216c4129425990b6402c42c42538bba094c5b1425787de29a2129c0df079a1e0483384aa84a3074c31d871100ba037c0e186150bba02242bc83511d6e0aa4167839d08722962114c2a101a6037c0e981c3002a17746b1881d079a16c45b180fb0955073603088a482df018c18e873f106d03ee00f836d043d022631d8f03003d005600580fb02de002c07d81cd002a0a840e180db0bfa004c2ee8a2504522b9c04481aa84530f7c2fe84390bba1dc475e840b0c3a38b44808b3f1ad63e7a0e6c015039a03ec0768444809b036c07785dd003e35ec02641cd81ce03ee00580fb012218540fe85fb0bba141486f819385423f043ee40fb802a002c2ee80fb032626542fe81cd0c320a8436b856d03a620b40a582d3160601da0e6c01512ee064e07d80150872002c2ee80df01c62af430c82a10e22070c05f83ef032617f459f91668327037c42e801482eb2a94578859f15a103ee00a800b0bba185415081c303a6064c4ca84130a162a0c005801502ea0a840e98193133203ec7a69003059e093416a8b0281f7064c00a81750542074c0df81ad01f626620d6c251150503ee3008f4d01f61edc0d3c9e30eaa0c7a0c9c0150016037c2ee82a103a618540e187110a16104c42e41758bba002c00a8abd0fd6185415081c303a6104c21c863b0253003406481170046301c6fa9114802b002c00a812902df17ec0fe80910c2a1414073916c8253005415081bf001603b4094414d8542070c05489d103f21b8a07fc5170d621b940ba8606802b002c0a680df054200542fd81fd1fea024415881890352185445b40158016053415081c3037e05bc26b8013032600545e68e9b0dbe1a1407f4193802609442f086070dbe1a1407f86ad0a2e2e9c2df868507ee26720b7c00b054206fc009816f0bc6260a0b7c6070dbe1ab40b741758bc61794163880e82df261c4c08f0f13050536005816f029a07f475a416f8016004c2ee80e310ae186438880d3029a17ec0fe8d59167e32242a5416b87662f8a0a6c00b054206fc094c0130bc2181c36f86ad10be21947878860824b163c282908c823f0f7c1838a24817f36345c280a98142094c7ba408fa0220f0431a4085907a161c41f407188ae39d202fd0ff0535013607783e4808b3adc00f404388463d6201cc3ef091d002e00583cd00160f040218071225e0a8401c804d01be06fc0ea800b06ae157424a8b2703862f342ce804501da064c66486cb0f5600543968b20807301c430c85dd00862a0c0058357009a01142ff8eb700720b3c166814b049a2c0a01cc039226d011603882a103aa010c076800b06ae013406f8ca1032644bc54186190bba18e41f48457065a24042178ba30bbe12b46678b8b028201142ae859d164e332431386f30d2a0f0436589b908fe11f41a983db15a901166678b8b028212b41ab81bf010a017c02280a7049a16041a88387011e02a45e8811f16a61bcc34a8481137102a666181291909023e6648bd10c521bcc4d489b8810b0d5c0df8065070d01ce63e82a5195501c602180710016013406f80850aba0d5c16b8b270b3a441c3f88175069a01ca042c04300e21574005835705ae01342ce8b2708ae1fc40ba8641197d01ce64e812518c501c60058357008601340398a8301be17fc07682a103aa06fc89786150bba35ec75b81a700e24162039c0431506010c15080df225e18540058457065a0f0425185dd22c201cc26d842e80e7390c320817280e310ac1ad404d80860134541912f00e227c40fd8f41014a45247f8407180860134541800b0542074c89780731d920cbc0c9805303f6128c0384073809a0a840e98043225e2a0c30c800b0bba01cc179853280e716642cd819b09460f04038c071059e052c58140718f7235840428fce809b010c541832f001639c402180730aba0a8489780ed009a037c03880a90fe206b40474071a25e010c1508073015201340058e7101be441c2ae850705ae128c2ee807100ba151c2e68cb102ca137c24789791ca6337a038c4a300e21fc462084ef0c4902a611280531afa158a039c32f00860a84005807300ba08ac02985990b36066c16b8cb080e70a8489785dd00e630fc6b186150a0e191c1a7853b015101ce00584ed00e502a6175858080e7013402180df225e441c039408f85ae33d2039c7a905ae3102026c0430bba0a8406f81c303a6035c54183371581002e02185dd0016186407682a1150644bc06f81c300ee3284285807304a202a42bc835105e23adc1d585df017e2f2c02685ff0c5e1bc42dc816f087208ac04788090cfa1ff41918816811f0b9c4c8875c809b002c15081c3008603b454180df194244bc03b850b00e63b24054857903a6035c40e8369017e2f2c2ee861904a20eac17881d5037e0534217843907a22ee40428c3b170605cc261822b02d6023c02682bd0f79023e0478e9b0dbe1b7435686851aaa07341fb8daf0b7e1fcc5a78818839b1ffc5d38a5082d70b9c04f8bd10cc502fe17882288153010c0058a83225e01dc0398ec90542) (ReplayFast.packedGroup 6 0xa8442943a1858a0f2a1cecf69087a40c21c8cf6920623d445ad42618ba6173c1304387801a1f421bfc3df08aa17f408889bc86d3227428f43679cc2386c158435b862e0c14647408b874e022a1acc2fd0a450d161bf86c883ff39140ff8e888687002c42243239cce01f218fce6704a90c063ca86770f2d0bee30a87128357035c2ee81c709ae06ac67490c285f30b143ce42f580ea3f1a178c00b05e10bce1f7872485e33b0415042ef8ab61e92156c2ad1c590ba600585dd153d0b9e2ad88c2827b1b6c09e826685b32a84580835316410b06005919c856f3b2c7354295853a1e1a128c90d0ab62aa2126c91d159a156c56b408f811e2c820f7c02f1c19075615c8a6e8187030c3b841d392322514485894b0e6a249a0e1c00b1dd20a8205fc0bf153505360a68796835b0a840e38a248327072c558416f858a36ea0a6c43d0f2903ee1e78e18817f10ec54b40b996d22b22054c34f074202e2047cb250aa2254a00ac6d909b1002e00a800b03fa3fd4062819280df2b1417f8a9a808b03bc45e4015811e00542fa8dbf011e117400ac08f0bba01bc30c912f001617dc00a814d15050056047806f001617dc15081d3038644bc30c801501f6011405480bf093605bc1f7836102ab40fc2464045811e002c38a82a103a6005402287110e1a142c76483a717c50116022808f001601bc2fb8015058221540fc82b305aa09b2022c045001501be0478b99002a17740f784a9001644bc38a85f701be0a8407480d703863e2c8788155044a2a0c79e859d0c3601341718eb7072205b403784c519920adc6824045811e17dc89780150bba036c07780e721e207d479e8dbf0c36101c022416f973217740e181d307de2d1207dc357011f03ec89780150bba023c40682d920222a0c03b81298b623b22047c0fb002a177404782d88103092c5f5404d89520fbc1b090bf219a40fa022c045010100562ee804d02521864541912f002a002c2fb814d9d6e1c547c580770a162f8c1d38578802b013409480d70542074c0e180df225e2a0c30c85dd00160054209850b00ee02a40a682d31605005600a8129225e0a840ea804d01be03b430c85dd035a01dc763816e835b013409480ed0542075400a912f01be18640d6816f13fa11d415f84c51572094467e416f8f560a544e94129801603ec2fb8dbf009a002c89780df01d2035c07d845d0bee43c40fc8f3d0c42309c09482b321f609bc0b941299c4238dc0b940fba25e00544c4404d8bba07bc30c82a1225e070c0ea81d302de0fbc005804d0bfa104c07d86d70a1e2cfc09481ef0c32002c02685fd0bba0a840e181d501f602dc0d5816f093241ba07dc1ef00160a840e985dd0386186402684130bfa05bc89781d5037e005407d86ff044a056416885730aee1b1c31084c31e7a4162026c04d03de0a8489782e70dae074c7a6800b002a425c433404d83de0a840b7912f05ce1b5c0ac800b20ce039c0a6824d034207bc0b784990542002c0e1861922ca18d42fb846700990b9e00581ef0542074c0e1816f07de177417382d90bee407437f850b02b2345c16a8f3d0c422d82173d12f002a0d5c433424d8542074c0e189be82df05bc30881ef001605bc15081c3225e02fc0e985dd0c32104c31d8117180e0b542858a2517d6093458184ab0c4a1e0431a416f85b2002c2fb909303de0a8416c81c303a644bc05f82e700160d5c26285f70e2a07540df88550582068c02e8c7302de0adc3ae88230f061d5441242e781b62a5431d901d00150b66897801510cd0b066d9800a855b143451242a985fa2fe214ac993139a268c3ad89c8850315ec2be850b06dd0056897801484a7007c47180c5086102465f7816916cd01468d1803116cd00565cc801500a20244005822b8bf607f462441299e9a117c8b340518016005409480510542070c05486d7018e08ac07381a1029908ae028800b02520a840e180a90dae031c00a822b01be01dc0a682d307a508ae00580150252014415081c301521b5c0e98f4d00c245dc3c04129802a0f0c09442299c12009a094c12900a20a840df885701be25dc16c8980843f44047908b4c80b7181c36f86850d5a26945d38aef15463c5c567405184520a840e981c3002a1854005805101f6016c0768a9504a6289460280db043e400c0e18a250a161774061822b046a0d3420584c305020d0c17d422b84560aa4202834f064e0a52154c61516650a5689d857884a7016c094c0ed10ad016e00582a100a203ec02d80150026180409482518386094450980630e7e31d2128c22b182e0d3c53f913b05ea0c9c2bc40fb83a6070c30a85dd0bfa104c15a850b2171014602d82a103a6070c00a86150016004c2ee805d00a203b454a80fb180a289406d81a30a1638b42ea82ad013e087c2628809198d087e24c80890e2e0db46078591099503ee15081c303a60144005805b0c2a004c00a85dd01f6104c2858a2481f7358c02e81d303860f3407681a3152a18542ee80db043e03ec6ce84c502df331c04f880880a30a84112800b03f2016c0e981c3002a185400986010bba014409484130c76031c3f782ce82530f3423a82bf19fd01462ee82a103a6002c30a81c300a2104c28585d303f2016c54185fd020e21540948c07222a0d0421b4051802a0a840e181d302de017402d8601079a11d453f834f106e)) (q (ReplayFast.packedGroup 6 0xdfc0d78181210601747f1411f8026047c3008f5b206211041d681b8823f086c1e1801304360a4408f83eb1d361b7c3568e83037e146c5d383228437047c1f583ad0026181c37286430b5e168208fc0e100c211a413e80510382047c148917707a212143c38781021a04fc0bf817b0cf241f4435411f90f2165c43e403f8c660a840e385dd01da00fc2278ebd093e301408f8b8115ce3d540138e0b1c25008e22b83351fa20a840e385dd03b231442fe88e3137e1054011853f022e12f426b8bb107821c9410d82a71712100a2f8c61519d22dc22f1c5e105c3269432282e08b871854674915085c30b842e143cb858a0f2a2e1c2c5123114962f0850f0a4a16fe4d2875720ed149656d82ad058e0b1480a44458bfa0a840e38a8d10aa2c7c206cddf0569030e22880c307be0a8401b85dd144a008c1968d6b08290f261708aaa80b7180415f8e9b0dba355436f86ad0bc2143c3ab805b01fe2e9c2228a78864b17841d08607134a1b7c36e86851aaa0b8425f85831d92229a170cdaf0cee0b1448f41d3858a074a020c2a1038e076447185bf0bba31440df8335081a17ec29280130a220a8c2f0853f01ae135c5d8872505c23ee48808367027a197433083250ce637e40208659054e10e44d287f705920f22153c8e3082a008c1538ab28a7f0a840e381d911c60cd4009810710aa3cc473a84ad0a7d16fe19a85fb08a20f7c56180c31c8113c68b8857f0b3243ca26dc8931c92225214ac6010026136c2d8863501a6071c0ec80df0bba17ec2788d59065e389c25586251eaa16d41018a5d052a02646ee821b004d16d62fd8ff50562152c0868e568b6318041f28f5b0b763da226dc0e70c0206fc00985110aba40c47ad8bbd1776185428284db07ba1696070886a8b37002c2cd89471c06165c819459b8016004c300859b064301a406e819782ca06440cb81111bea17f419080a715f60b6c3a54591875a380c3be85908b4328c45d08a0c881f1adc379840e8b2b28342cb8a088a5f14bc2ca85978b123e446c88c64845b002c77e80610b2e420c1cb822c8b3f2e9c43c4581801601440df85808b373a9c04685bb13f1165e2fe800b224e3b922a0c0e10016004c70190330bc6150421c85918c0e30bc372454181d6129c005801309e607d40e08fc909a616140de86a90a82163a0dec5cd0b96102c0de82fd047218f22c7c01903ea43c2279c72f198109f6186893504f90eae54a84f284fb1294186806108d2102c18380d50ba622e46f581f5075608b413e823e8b0321f43aa88788aef092439c41f78a0a002c38e81f7046d15ce0a782d082d705ac2bc424586c6007a0fbc5050e3a3c2c0fb8234808f1ce402382451ef115be24e81510e2d15b62828ecd21190cae197832a8acf3b242bd824f003d157600e8fbc8a830bf4779453f88721bba296cd150a5a338229dc8530b06162432b88788a73092c7f7453386a23fea297ca0d087a286a0afc365077e2e3c2e9815e8a57092c32b859b1fdd112e0058840888b092c5e042bd857a1d1a1c8cf290016269a17cc2c117d50ab65e48ba68553392448a4051854201420ddc2c705f1041630a83df1486142c156405180a20c7c43b407983ea2cea028c051054221b2028c2a100a2004c08288710bca01e443a84410373298c30340798026149c43785db10d6127c816887d08c6179403c887b09f218642c38445001221cc1f081bb09b60aa443c83910a563a82082c051002614bc43a844b0bfa004c3008e8502222fdc0dc81048a5f01e443d80510c02158474282c510e62cec421835303fa409a295c6ab1aaa14ba004c4b50011149e2f28c388a1f0b1c16287928a130b1c6e444ef85fe0fe226fc1b91d79136e2ed83e1206e02aa156c6150559132e2828d828687141483940518c020d0c12a885300a221aa249c2bd13b111fe27b86af0d723edc5d3447d814209fc0e6444b90de16ec43644458d7210c636985a8885f07f44d5440f9efa103c6454039893a00e2215c44f0e4d101e28488f2880b002c76043e38a1631e2183c3e3060d01ae327806a87db38dc329423b866a08ea082c3df020906e60dc8c4c82bf1c7c38d815e87cb23544ff40b1816235220ddc3e1093206ea1eec3bf09160dba1e5c9271c9224621e4c93d121616ec48c435984962e447ba8ecd151d0c8e4fd82ff14110c7e5b6831f06b20c8c52a852086470c4c18fc523063e0a8430083c9064610e41e588e9062e2d7c28f90250ba61df408b912b0046301c198833f031a3a7c11b432385fa0d6415083230c020f2c4748ea72066399c5af85e30fda181c36f868509d63ff21e5c3cb06b10f4e0688c4687930f241ac82a107963a9c22587a687970c5c0688ba50a3d0f261508e6706460f2474d41ff83fe0c6a1e4c6dd1aaa25a47d7896686b3319c1ac43ab83ea3f9a1acc3ab05420f2c1918e67075a0d641c8839d0a3e13d47c083170fa208e41e4843d10dd0f2643d88791436161477891588723181c36e8d5507910d6615083ab15c20f2c191835907210f2e150886b1cce0eac18f82a1064618041e583d308720f747b48b5f0a3e3f8408b912b051e447c1988fd687bb0c8c150831f0756399c30083cb07a6111c269886d10f221d42b0910510e50f4e43d8f4510f90f2e8878ae121d623a21c8c39d07210f267c4887a875b17942f18a168757) (q (ReplayFast.packedGroup 6 0x3fc1e6852f1d361b7c2ca900b12b503fe03085fb03fa356419483270a85016e300903107ca149c7b44059802e004c02c800b01be17841d0860704b21b7a02cc059002e0fac00985b10bf607f44b985051912150a02cc3ad002e0fac009895d0eae256a02bc0e70047005c0708852802f008c1e080168047005c02b83cd00b20a8402d8017037e002c01182c509121d54347405780b60164005850f002e0f3402c805b0bc2015c00b82a1038e06fc00585dd002603fc0aa85bf102238944f141558bf600dc30a85052192007c272817481ff17840aa875701fe13dc40082c9122d055630081a680b7005c1e0805b0026016415081c703a6408c0698057002e06fc01b85dd08de05d41e685e1001605541e541758bf635641978647037a444a0aace6b0d661a2c3558d551f5e38940ba405b80b2034c15080370c76185481180170bba11bc02083cd00b2034c15080370c76005c23781c70016004c0aa873f00b63d8467f415587762f8a02dc01300b20a840e381d300ae034c01b863b20460cac06f851104ae0be45224057802e0164026c2a1038e00dc4df40418bf6191a00bc059002e178415081c7037e00dc300800b0bba004c02d805701da135c02084a9009a17f41e186351dea3d5409ec65106ce04f2026c601057e0134170404180b2005c2f082a1037e002c009850f0a4a16fc02083a082530afc23a8cc280b7016415081c70c02185402b80ed01ae135c02d854502523bd202dc059002e004c30086150bba0a8401b863b21620afc74d86dd1aaa17840e381bf0016143c02d87570be202242c184be816f18542654057802e01640058508802f0164150801701ce037c0e381bf0c02002c009902303a6015c192866d0b6e18d202bc0590542005c12d80d3006e18042ee80570c2a067440e80b702c218d202bc0590016039c00982a1038e074c1d080d3037e00dc02b85e30113185c179401780b2034c07380df0542071c0df80370016004c81181d3002e0c9424d83ef09c60d848338154802f016400580e700260a840e381d30742005c06981bf006e015c04485e30c360bca0e9c0d3006e17742028b3b11c635440dec05d0ca1022600b805901a6039c06f82a1038e00dc2ee801300ae17ec6ac8e270956196c7aa865106ce14f202bc01300b2002c15081bf01ce17842888405074226940e9401780b2408c06980e701be0a840e380370016177400986150c7642c41d0819d0c42178430386df0d0a005c26283a10792340a00bc3ef0e2e0db4044801715ba2e3c02b419d80b2034c15080370c76408c2ee86152162039c06f81bf0016004c32d80b71e8e0c9205bc05901ce034c15080370c76408c2ee86152162037c00984ab06da0efc26d40598c0202dc4748059033a06f40fac3cd08ae44e20dec0b7206606741e685971c05067602c8601016e23a40ce81fd1f8241cc3a681171ab200866f58020833b02dc4fc80130c0240cc0de8ea70b76111c04683c3033906f605b80590c0223a422882530a8203ac14884f303ea37c202cc601016e01641e68e03037a3a9c3be8671078202320dec601016e23a40de85fb0b1e0164231827d01d613ca13ec0b7037a016430088e91f8207f41e080511bd603147fa41bd816e016400983cd0b2202dc819825300b2118c24f8601016e23a400980eb09e607d40e0858f1ff2134c2c581bc84a702dc14a4059816e004c4fc873700b217ec30088e903fa09f412984751d4e30a461585bb011a415414ac6011d0909f630088e90522312411784d3037e121a129c0b70c0223a402c8e85045b3f042fd858f037303ac63d4059816e004c39b860111d2016423a8591052233fa02cc0b70e6e180447481b905220f0c81980130e6e3aa436f86ad09ee1804474851501fe0bf40df822f046e01440fa8059069a33020dcc0b7206606767cc8e02816f02dc0ce9091033a182405b419d833a0f340dc419d833a180481880131eb6081622081ff89661bba0dcc1ff078207fc0ce9031016e004c300851107ca149c7b483cf037222bc2fd855d006e1ccc1028201056a0ac488982871f0d07fe0ce8013206217943008f5b0882181c36e868d0dbe1a1405b81ff045a1dd47b4422d88d2374c45783d7117208046f6841b222507fe0ce8013016e16c414a81b981c201420cec0b7023f17ec0fe91271f8237ac21740b7816e0f340ce81b9023d067605b811f00d2065403081ff0222116c0ce8d1e823f02dc1e6822d206202dc08f83c1002618041f2852701c23da2116c0b7023e086e0cc846f00c204fc0868b0303ff07e41448234839f0b14470411f823e02dc1e0903100a206fc43c869d10f9047e05b83c10b0102de0098601016e038408f8f5b1ed2111c5d08e9a83733b040ff8b3a823f047c05b81b9086a065e0cb80688373047c05b81b9022237d41da874300d106e608f80b701c2166a05bc11f016e06e41e180b7023e06e45958efd1d8235bc44c86cd03fe09ac841817f16f906e67608050835f07e45c94145876a3bf40dc8e82816f144408f81af028a0ed41168efd03723a0c0888d6f0026018432881cf1dca08947918c071c6e2fbc5ff80b683730e5c5fb4145823e06bc0098051037e07040e781450bc2181c36f86ad0b3d051608885fd08723bf46fa8bfd028a094a0d7cb2b00a207046f7849903032f4c62683af08aa) (ReplayFast.packedGroup 6 0x3d6c00b8259000e0d341b083970bfa038459d8bf716ba283c14180dd17760ee41f2919b0d561ad41b28a2909621d3a06ecbf716762d441258bef21d6377c0a980dc872f2874070837f8ee6283a1b2c49d02a60b4429986c681bb0074286873907b9005e12c81a9000e291c519834d01c2283c00381a90042239c12c83590ee6290450e80dd002d0d8600381a913ed0d3600381a910fd0d0e0d4800712d909660d4802111d106a62fb8e810351081e1038197038e0a82116cbe50c921d020f0c34311ad04c60f081311b7d078620682b28353425c11685f7004241a41a682a1037e071c38483650c22065c17a81a9058620a4826882683530d342fb822d20d2008415081c70c22065c384836504b206a42ad82c30ee6204a0d4c5f70c1a186c15081d90bae0bd417681e109ea18440df81a90a2e1acc34587750efd09662fb860d0c360d3411682a103b241a42eb8021038e18440cb82f505da078427a870906ca06fc1b0855b0a2e06a435682590ff50d962fb8021069a08b415081c720d236fc3088439032e0bd4176836510950bb62fb860d0c36184438485d705d90d9601083650ee6211a17ac5f70c1a188430d87090542071c0ec85d70a0a16342ea81e12192389c58981ab05ee0f541df809502c60bd20d4c5f70c1a186c30887090bae06a41b382ed97622c4c2ea908f05ee0bb419782030276144a1b3c2a10346215415a805d013d06a62fb860d0c36184438482a103b2175c282858d211e078402e81ab10d20f5404f809503510d963b4890e86c30b0c402434da0d20084179834d068618443b9832686b3156c2f3858908fe10c21a6d0690042235c17986110ee623621a1c2c30f890cae16187ce864f0b0c3e3422da12e08b2191c95d0ee6257a116c5f700421444834822d0c220c0407b4207860207d208ed0f11bbe081c15980a102390c0615080e901ae049c878422d804208b2179c8dd05861f2a116c7a7058623120facbb5032f065c873911a832f0acc1588719035103163c982ff0f29008606283cd000e002c0cb80c50e2a21fc4b68ee1039a134c14884351466008452081f50459008638a8020845b13e42c5900d0de61b0c828823905a23a2c0a08153011a397451441f5895a12c437d8a28839b0a4483e8b8f17de092c03a82d5064a0732062c1970016001c062887f148e25b4770828f09a608b42c382f303fa3fd47d4818905a607d450e90fb0bd22cc411c8f3e845b001c0058197018a21fc4b68ee1051e134c180802183fa002c7fa896d1f8208b408b8021092108b600581fd1fea03f4519887f143a08b48b18a0e8603001c00582f3948e0c04520428f971e2fbc169832506b20a3c37e40c586ae0bcc062819700160c8c518832b03fa3fd47d48189064d0cae269887d147e30842f38e2f1e7e1be411c86a705a2054c6bc8a268653162c156432385e60c8c7d481fd1fea06240cb83278c2206a2191c00b18420c8c1938a2c8647002c61084d320d218441918a170ee62822191c54d119503160cb800b13ea21ac2698301082e3cf431090690c220312180c54d18ca1b5437b42f38602065c0058323171e2fbc12582d305e62a3c192887d10f214ec193c54d22110c96285814f0c7637ac03d8b6686470c8c180819705e6002c4fa84170a9a16243aa81bf035e0b6c71b80a315163322179c34305e50c8e7d4800b13ea0c0420b854d09ee0c8c3b685168647002c4fa84170b1215340cb81bf035e349c2d190c719790c062eb8197001625644b9896b0c320c042a68c7e8603259c0fe866b05e63fd4282841e82cf059c133426f898a2ae469e40c582ea43ec00580c504de267a179c6150bee175c0fe8505211d0b8644d84ee85930d8c86141b9860e06e213ece9f046903160628174832f065c1e6827c837b17a44464197837a002c003827d0e2a25b443f8a0f052210d408f8e83032e29040df84f705920bfc1e189fe85931934129429587e234fa13ec00b000e09f403c909700b621fa13ec00704fa002c84b896d023e29042a689971bed09f60059097148d09663798e5e84af397c5794253941e07e45ad8a1c83f328cc0fbcf13141d074e0ae8562821b043440541bd81c2002c00384691b8621fa0d3c1c11fb1067671d87d083030cd462c417583fa3fd204ec8ab1401005e088839b1c3a08046f64007800e02740058017058e0b143c5415b858e0b14180409d800e005c3b04007800e005c288809d02ab2cec07fc00b1785027600b8023013a005c429409d8642001a02dc1110bfa117c06880dd003e238c196843280b32cac07080e70bfa004c26f80510ede0602003c00701be005c02bc2c50895008e16288c4800f001c16280171189001e02b83c1002e25cc02b83c300ae008c03080070026005c1f58e9b0dbe1ab402d81bf046607e402c8365013a0ed42e58be280b30fac02c409d86ca0ed413685a316ba056a02dcba712cd016609b86ee800f005c2fd81fd085e06fc030802300ae004c1e0851107d63a6c36f86dd0d5a3554735851b0a2e134c17e84f5189207dc2a18e990b0604dc0034057802e004c02b805900b6037c02881bf0bc203fc42e809c81ff217407f409d8bba14444d2885710c6027417c40ff8a221af202dc01700ae0164009805b01fe0f342c083cd00c20ca41e788b3053503fe009805700b6016400b80d101ba))))) (q (q (q (ReplayFast.packedGroup 6 0x8400b80410a2200fc22280f6807f023c0108017000a01040d48007020a00fc15081bf01850416002808f008210ac2278bd707be008400b85fd0a220a8420082e9024e0c6407d8314811f01042fe8005002e0084288808f01ee177406d83df17ae0bea047c1050889010600281a9002e177401080070a22023c07682a1040e06fc2e480411d8e030a04dc2c3100d01062888021002e023c07682070b96173415081bf01d2035c00284a3035217740038b77035a02e40208b13038e05ac12c809b17220b0481082e48137026c70686db1c0a388c72c409ba1fe20ba020c4a30bba0102047c00503520084003808f05ce06a400380170bba00841bf82a1037e071c0cb85c90186026c5b28c0508d621440aa826f175622a2061c1ad164e02e44c58154811f06a4010800704ae185400280170352177401080070a22023c15081bf03b2071c0cb85cb0906030c5b28c050136215454682f9055e377423e8e1905b6028c1b7857f0af238a42c18e0d055a253a061c017054200840df81a9000e14440d680b90586125204fc12b09ce027a047c005002e06a42ee8021000e144415080f7037e00dc5b4849f0c762ddc0d6808f01731d544a7408f8bba127c020cb7700530a6401481e3090607ba014c00f036202e4706815d1c31001600b85dd049a0a840ec81c70052238c002902302222fdc59d8405066e3ee47038c08800b005c12682a1038e076401488e3000a1774047804101ae135c6a88b0d182601741fe40418082005c01480050352001c42a8c071bea1fbc44f408f802e093415081c703b200a447185fd037e00140d485dd0042001c2888041088a035c17d80c3027a023c3d28941123a11244e783c31219030e06181551cd61aac6aa86b5069a0d94161882b10723ddc41040c3929e0ca44a94041802e093415081c7018600a600b824d0542071c0ec81bf000a06a42ee8021000e00a42fd804101be408c06980e70b86141c04480dd05de131455c81290446227c30c8beb167e25bc889805d18b504a6283889f0c322fac59f82391e020ada020c029002e093415081c703521774010800715be01740948475057e0374332818b0446068c26b8bb10081068e0d18c42831706a40038017049a0a840e38029025211d415f81d90316035c1b0418b8346330a094c0ed031500a600b81a90042001c094834301ce00a21a1c01703520084003813d04ae03b406e4257827a2142094c017049a0a840df81a9000e04a406f902301ce227c04082ef1cd61aac6aa832904ae2c52040c50b01010bbe56a8af50ee62c62094c017049a0a840e381a90042001c0cb85cd05de11d415f80dd068604a41a6c2c30fe10d0e0d48017057e11d415081d91e9a0e845f78ed719fd0bbe01080170352001c076885105861e22137c2c30ff104f62a8813c805303742a88029162a1dcc569424d8352001c00b81b501be219a0dac1a90042001c042c085119d0556161883c827b0b0c41c4129a09609ba06ec94106862472042c2c30f79001600b81a90bba008400385110c6a04a42fe80dd010a03b415080d7006e06b40aa8b13038e0fa417d813d129a156c5868c13138a02244a08937225a392c02e84b1000904f62ee80d7054200dc2fe8b1307d20bec0e381bf01da06d44e28fb9027906d62ce8b27186e35946bd8d2f0eaa2a9a0aac1bf0a22049c0f18ecf036a0554845894c82ab44042fe82b502320ac414c863502aa2cdc2c182870b563b5459882db0d9e0504808806f163a26e20d6c955058620fa0aacc01083e33fc544875515750376088815520460a841f4839b080902160d48021000e037409485fd0352005c2ee8021000e06b415081bf006e071c1268c5101860d9c3d2883f107a02144c5424d8542071c0618444835b00840d6404581b601120d6c299072d04a600b85dd035200842888129129a17ec0d680df01da0a8406b8bb106022b7c23a82bf006e071c00f805d069906b609481a9002e00840038511049a005c0d682a1038e00840d485110252253400381a315be01740c5847510aa350403282ee83170a8456f805d0bf617740c584bb144a131455c800517cd06b609481a9002e00840038511035a09360738d41049a156c4a083438ee624aa0d6c021035204a4288894d15be42641b64129802e06a401080070a2204a406f80ed0542035c23a82bf006e06b458981c706860d86044826e835b0a6467f41298352005c31a800706fe0a840ec81c706c217ec09480d301ce022444f861916ba2fac121865b04da12aa094c361002e0dfc0d485dd000e068c44f861917ce06b40944361802e0dfc15081d90352008400383ad01a6408c1b086cd047a096c40e8b2719910d8644f83610c76020679a808086c316741b043ad804206a400b82a1038e076431a81970b920e841cb825b05a22fac32d84991e990e8600381a9113d0e5e0d18cb686ff06a4003886686db0a8400b4361964e341a1a6c6650c8d0d0e07682bf08ea081c2e5826f13de05ae1b6816b0add096630a87250905005e00b825903520084003851111ce0d341e68d6d148e0d6452085fb212228742f4896d07820f940708a0f13ee2d741a18bbb2082466a1a1c657079e3b3200bc1a9000e096400b802111ce15445208609143a28cc1bf825901c20d32173c8510aa222fa06ec2e710a1005e0d483430042) (ReplayFast.packedGroup 6 0x3e6c7c08ba5046e0d2c19f912a80b701640288715004600141908dbc80b3005c0288ae1002e01441488715004600146de811100f2117c0308e8301363b9460383d10185014600b80510112016a028c059019a008c22c8947215e005c011805b00b20dec22c80510b12027c046845707320e545af856109a6283c7cd8117145213ec6bf83db01df12b41aa40cd804601648a2805b00b20e5407a409f802e311402dc02300b2116400291451b79016600b80590112008c002809f00f2016c43b409f80b200147e24059802e008c02c809f022207445af845f00c2113474180c3223d027e00b802300b20dec04f861107323e045af8a4700a2023426982fd10fe1fb4514837d06a63a3433d409f802e311402c409b989a0cb46ba4059800a28ec3088022806b17f4894402380460f3401a801700b202260e8808880b300d40028a1500260814515403580b2008c00b8f9b0a063e0414881d104d600d4280801f1cce08bc7f48e61043a447416a81af0f010166011871500e1008e00b805903a2008c044cccb063d008e0118017011211c410d887e8113005c02c837b03a2008c04f8089188a3e04395831f05fa291c04d8a1c818706140bf80d10349026e04d86f30d0a094a04dc5e91cbe31940338b1080b3001401180170136030c5038a151472047c51a8059087a3e6202cc00500b1030e04d849f0046005c03080e5034e0eaa05cc01310fd027e84b80228137008c04f80e1000a425c00b811f146a001450a85ed145628e485086f50dc228ec00983eb0c0d008e00b802306ae026c0e8837b188a1cac18f8b5f1f3613d402890af011a2874269858510fe1fb40048a288137008c1ab80051b7901468198a408047005c04d802303a20dec05c8051063e3e043958b5f06263e6c3f684f508d6023450e8a47146629042698a290b0a12bc1aa40b9802e008c2fb8f81068e36fa04dc01700463e0418980f480a3005c6228023800a3f145158a15004610e42218dc31065008e0028a150bd239345154017800a008c04d80b9002e01447974017802e02e48a2809a8173008c05c90310bca026c009885301c23da41ce898e8173026c05c8af910a502e604d80230026001450a85e5013e03845e38a06813f001443b409b8ec2008a047cf8b11d101a619588e080b311c451d4023802e3e2c4b64017802e008c04d405180a22f1418f4051861e3e742ec85fd022209845e28520807f13ec1aa401792c6026c0098051002e40a401f85fd044e0e645af83d1022e301c15a806903d240cc26985310b161d9a01fc09b00a2005c5af803f00260c8c16385e107261cdc5a486a2807f006c2ec85fb077a3e7411581fd09fa05d41b890df022608a200bc01700a20e644b940178136014402c80170c6a004c047808907d63a6c2ec803f12be26d44b0408f9c0640cc2c4905312bd01662ec85fb1f823e740fe84fd20d6023c18f4051813600147e2809f00f2016402d8951028a014204fc0050026081450a406980d2016c795409b802e25b2047c175056205245c680cd05550226234839318ce375c0eb84fd038a1332038c0051475013627f8a8e80833b9c798403f92b2223c4294029896600a200bd097002d00a626887511ef9005e00280291bfe18442fb860d0c36005c4b94029805217dc6f08b5f0bae25cc27f90c8805300144b24025864e236200bc5f70bae399c27f8b3516f60b8c84740078bee175c1ff85d4800b005c0028025000e093406f80d301c6408c00e80890bf600a45f58b5d04862c0a014d0230542141c237832f0b6a080c02e8021821a2c0a003c005079a06a40038017004200941b6824d005206fc06f8b2710a223044c588c28053408c06f8081113d009600280170bba008428880290bf6009401f80d701d22ec4466804116260fa419b8fb9147a013410182b1050e152a026ceb318ed01065d880e901ae0a842fd85dd0802078c0938ff505620464020861905b60a1c59b4041823217ec4f98427042a0a1c581403f804a00a40028017007e0a840ec81c711c6013442a8070807f00940148005002e008428880f70bf623d41ef8bd7187a113c21580fb0542100409383190629009601485fb000a005c0d48021000e144401f802501da0a8406b80e9060206fc0e3808908d601040aa83c1011e026a020c7a51256254c48e843f139e0f044864025807e00a42fd8005002e06a4010800700822b7c150820300ba02e442a82b310a20554012861907d9009600381a90136005c2fd8855151a0a840ec81bf15be017401085110a6e027c012826f031e273a04fc5dd16ca06b42ad809f037a205205cc01700820a840ec802915be08044df80048083005c0108511008203da047c2e104dd01060148017004214441508adf01de049a01fc0290bf6001400b85dd0042144430a8505211e17541018201007e0a8425180d701d20c0426b81ab011233a42f884f1077e166412f819b218231da01fc0290c2a005c2ee85fb0a0a423c1008f5d0bba185428280830ba900a600280170352177401080070a2201042fe803f01da0a840df8029036a071c10f808f027a030c3198ec715ca19441588e150dd1023e4a78953126e24743aa83db12aa0b841e3890c8053005c01f82a1037e03a406b80050946008402085fd03521774003851116ee0bec31d81ad07d202e45898028807f)) (q (ReplayFast.packedGroup 6 0x17641db84e114962dfa095c00b03b609d2059c12b08f601c4863837701660542095c30f218502de7d580b6825343fc3c34113800a157c089800b129d049e002902e823f090c133411d82ba13a43c341198e9240e2089c00503a9044629c8b8f050e3cb2086c00521a104262ce82850cce2a3a083c00b011d04160028fd48083010437540ff800a3cea07ec4b30d3d03ee0028493143903de3e68be10fa503d6518854d1455038e3178523068e309206dc477098903360758a94816f13fc2ec815f04962e441df82cd23322fbc7ba852b1aa602da064c00505ad030e3df82b90f1902fe0ee8d1c817307740e4801e815f0014832409f800a3e9a04dc0bf1521023e0028a2e811b00146e24089800a0e4202ec03700b9020e0028d4a80f3001412a4069800a157a02ec1b303ce002c767405b9ab61a6433f837c80b30bfc2ad8be4804f0b5c01340578bb2357a024c429084a362201ac0a1006901160cf90a48083325c0244035812a0a72012c00b036e3fbc14182cc8047005c7f74013979e028400940218c623baa00bc2790599004e05d829c801b0e9c2d14007803200340f34005800e17740098023000a174430c82a1006e005c01081cb0c2e18547ce8335120e3eec74b9043054e311c01384570081005e5fb8b3b0406080488a8c19066e3032002c0230026001c00284fd0ebe0a82002c013000e177401189c5000a2cec81180fe800b004c00385dd004627142fe800b000a005c03c8045006e00940e38b13003e3fac29b845d22550096003800b0046004c03c80370bfa0ba4093841d1fe9008e00380130046002c01285cf0542072c01a851c804b001c01180130542002c01b81cb00b61d7a011c013000e0bc4010c013000e002c0028611002d004e003800b002600840118bf31d2e009430c8b9722be43dc59c4025802617ec01184fd000e17745b68e970076072c713838f20fd008e00380050016004c01089b7002e039c1e680688043001c005802117e60a6400980230542009402e865e804b002c7fa87030cbd008e0128021002617ec00385dd00ae306459f80231d0d015e0e582a0804b001c005802117e60a640098adf0542017432f80238bf613f42ee82010622389c101907f2192020c1c7823b0045008602b800701a6004c0718d5901be17ec012902300420ac419785b50a960204169813a8043001c005805701ce022403480130542080c02e80210016039c2378068804b001c02b80e70026002c00282990112016404680251fe9023607f80068113015c824801280af004c003800b000a005c738800700ae004c2fd800b0602001400b80ed010b0bd41764057800a001c0058017002617ec02b8ef71f16041c42a860d1b7e032406382b30c4210e444b82d516c22b641fb86850d42136445840578026001c56f8201000a002c00b85dd144a2f9c30d867480473b6c59a813a802b0b640bc4013802a001c005802301be03b400982c5058e0532009c2a101be002c06b811d0026177c07686070dbe1a140ad4015800e002c01180df0542035c08e85f7002a2fcc04240258e063832011c007004a008c5f98056804b008c003802517e6219a012c023000e002c2fb806b212e07d2011c00700160014011802500b20b1445d40798542001a02cc94900260162034c00500d20b145768acd0ee62c3a034c92312721dcc48a405992460aa44a44025800e039c00a4023800e00542fb800b02620a8200ac00b000a005400bc1bb12920b0c4194015801617dc10380db023a0a82003c005002e008c003801508e20164012809f0046001c00a8471000a01640128069002d009600a800708de005c00284710046016403c8089004901e62fd8e971f3a2db427e9025062e29dc6cb8109030a0acc0578a4b121100960118007002a11c400b800500b2023403c8024811b0f3400340798046001c00a8471000a016418980c300f20f6417e809b011a3d2c1fc40599e5e28ea00ac0070046023a003c023002e016400380150c12022681280350a4614740ee805a806b00d46234015804623a43088007802e016400a80070112027e27e902507a61472044c007002e016400a802300d340941e98025909a148a003c059004623a417980250bee01a427e8e971b7e0bf430684390c36001c0f0833d011101a601182f311d21c5473c85f7004a01a46df84390051005601180150e2a23a404f8609013e008c02c80150e2a23a400b902521d5027e0118059002a1c544748f5b00f22afc066876880f340c450e4015802e0164812801700b217640118079013e17ec27e909720ba2db474b8f5b011a18246cb8a77019a26ec19e8edb0b0602e400a40c39ed2283a04fc079004643ac0118079212e027c06180cd9eb60fac0fb40c3804601e484b808d1eb6008c84b809b1f3200a450e409f80f201641858d748137073c520408d9e6e291a03cc059004623a417985f700f23a5c17e860d1b7e186c21c817703c2184419e802501133e0c2c1829480f3008c1798e7911d217dc02c85d900d21844035802503c20f6421d84b30b12368414a80fd05fa098428e405b8bb2174c2e7850100b501c6812801f03ba228a02dc5fd16e6007a01ac11721d200d202cc023000a3cbc0388023000a425c6ff40519f7e02ac1f0800f1b120672011c051079a005c02882910046016421a805b03a2) (ReplayFast.packedGroup 6 0x311c168814f10e9038e0e880e280fb258c2a9807d0aae153c518824b11ba3fa451540f5946e03d20cfc19d033e28c4632819f1c5628c20d1d0490101067e3788473010106760028f92832f237400282b913b9047e145811e82b700c4005815b12a9064e4f6800b000a292415c88fc831f0184032418b80c2027a0c3c19900c905e62c380fc82ef28a450e817713fd03de233846900c9004e0c5817900261f4c03587cd06ae03da009c01302f3062c1ab81868027004c0c587c300d61f341ab8179212a01920c5c0830fa9061e04187d50c221f143e387730f9505e63e387cb01061f5472f86f30d0a16cc3e2846701ee1bc43e940f781061f543e580f702f1053617f84f70a9a11e462786ad081d03de07b87c908b21f2c2588d950f9e114c33540f78a22114c2eb85a707be185c24c877122b60bf407b87cf066a0d740a685bc82f31f1c72f86f90d4e133c5a484d482ef398c2694175836e3794132416f9fae09520b6c58b03d61d945ca416b8f261e6400487a082cb43e428f4163800a39920adc2b9022d0556073806482a300141c88866829318bc04f41458c1a027a09cc5d70bba027a096c153201e255a068c58701a1046e0e8837b000a1d4a08bc00513ce045c3f480df1121045e091806481e30cd42fc843719de17442e98fea810303c40478081107503c60478081001603c415c879a81e30aec047c081000a023c07889dd0586002c47841158982367a083c61100c903c6032808f000a03c4161861113b2002c47640f1811e110c3b440dd80d60192047c065011e119c002808f01961f6c04087df1ae61bc46df866b0c421f9c2e687e30816428417e86f30d5a11e403587e08197114c82240c386920152047c065000a1f6404087df0c221dcc3ed40838c020192040c35700cb041c04140458c0200c60028f1a8027020c31785d70ef640443e0400f803a00440f34003801e302c0228cf5002600c40078003008a19044018880808b003c65c401381be023c3788db7002500c600782cd05420b3c01b80c7006225bc0c985ee806333d4007c0030f720b5c00782a1005a00c467f821919ad00c616b800f00621ee4022812d054200b46594045801e0b5c01880df0f720a84016800300ca3fbc14380c30196408c04082551a02335c6498045054a412447c40cb801e00c406f88408187003c01880df0de22112032c00f05ae00c406f80e7054200dc3dc902f17b606cc64a87bb00ca1bc41e6839101b901963dc82d7001e0a84018902f187604fc06980c300ca45244d640c381861ee416b800f054200c48178bdb006e06cc64a87bb005a18648c78a8b0bfe340475b804506be0b02061c7b905ae003c1508031205e034c01690491516340402280658c960b02022c14916e900c63dc82d7001e0a840168037205e000c70c808f008a29ec03282170f1e1bc433587a315161e7c2c48ceb054a3292016c2730045003e04f86f10062003c04f87b9205e000c0168e1920922a2c06188e511c2162466240c3818642d42c4809f057219ac4f040c399d6084466a8d0104f23b62018c6ed001f0b5c00180c304fe09e410b800f0062032a02bc07b04cd00c604f8031118a186402b81e504c9015e133816d16f235bc31880568197000c0618279042e2344050809f08c23d62018c0370062098c462400f8186028400780190196048c08d8065022e03c2065c003018609e410b828704fe028404f878d019604546b9411782ca406a08ac0a10c62406c0b28d6e819700640078f59184618bc40e88e509a6161c68040c385ba350c0bf813f0185000e00180cb0cd6082a065c003022a33d2001cfa70196045c0018cf4822f0a847d341159dda09dc3348e7d04e20a62065cde50541030e03280c2810f001452982b9140a002c489402f8a46147c5b68317005e0da408b8ba4805f021c28f850316da00bc1048186810f1844043845f011d021e3088ccb063e05147338523062e0c141e688cf0a3e2e9428185cf067604e41e88e0f077a3e7c08a80cb1ad6108431b8c91010e09aa0a2cccb063e18440a288cf16da0544733861119960c7c5934151805e05541098151000a404a0aac145053105466838c5f044233420a2c61119960c7c733802f204a148c28f82fd062e311c27a84fd02260c6c0a2806d02a21f443f6818712a6255448688870b0a0e042b4415180da08e412e821312a625544868e6f0d921a041c14145a04a147c27e831b063e044c73382690472061c4a989551cde161480f402f805e1844150809e807f2ca4554803f161500be0178305028a2c8c308809e805f051401788d2829b006489f41458c220514017809f0036006464a41498b12161c4a541458c22023a09ec09704f6464209dc477098d04c659180f882570fac0fc40d189f208b2059c0051faa002c0b74071800a379200bc5d900fe01c400b8d650b9e1ed428e4017802e186c0388eff018e176405980b906123adc86140b380e23bfc06388a2802f172c00b830f0a41005e1e1801700e23bfc06380b300fe02e41848c1f218603447b7816281a301c477f83c3002e090c0a5826c802f01c477f80c700fe1ce474581d1017200d460f8f79002e058a059c0b309fe3ce405c8577003d02ce18482c880e33d4c23d80b301a201c2059c3c3016604ac098801b00220c2486184ed05ee18fa098c0b300fe))) (q (q (ReplayFast.packedGroup 6 0x1cf46e881ad019e1ca205bc4fd016e0b340938ae1034205260a4808a834302dc0938ae1059e37440ac8c67199606b404f4127816e0fd416740b7824e13f42e585d30482186481283cd0bb22e6c75f81c10c4218bc246816f0342095405b416f9736025416a816f016f2f2c05b41c189fa2e6c2e585b9052205120decd6f113238cc7e981a4837713fc1c68d96836b1bdc321860e836706cc0058a168367004c49241af8a5214b20d6c61917ba0f342554117a2e2044a057d02f09b9023e54b8a910ee62a6a016c2d70f7200b2009c2b900260b1408b4013811e02bc00980e7000a18442398bb30de2299c52b877314bd04c6187851d0b9636fa057c08f015e4124009800501be222c1ac8888815f004c035808f08e60a846df81df0b96037c28e80d3060a04c2009c0050152004c05789e7209211cc4f086f113ca0d642c489df00d618445d989d713b231c403e40af841e02ba0d4c00511dd069e00289da82f3241417f891082e303dc1868307047d05ae05d865482c309fc61d841882bb05744dc8b09161628a42c3800b126e039408981610d120fea0b0c6c10f62416c580415da10e13aa0a6c7b10e02189a0a1cead1ca903962aa88ca816f2ae46738112809b092c05b804c81af185c2ee8153183603a406b824707de03946cd9005209504be5db8a6520710496002909c824702a4009411d8c760efa08cc027010d0236002808d0c0203fc082819d088e02bc12a839100ca046417e82ff034e12a408e8e9b03fe03ec22f8e7b035213dc1e180450c6a1aec5b1411d81fe0234300810502320bf40578065033a111c2a780691cf61da407d411981fe1804002808d020a067422382550232153c2ac80690062049457180fa823303fc300808d020a06742238f3281ff0014300839101bb037c032408d800a02341c840d581c20192054c2bb0246023a024c0ff147500ae73b826a804f032c0328b2b01c2009c837893501ce00ac8038049015203546ba8c1510d5035619680dd0aba05c413540a980c231ac015802701c2018402480d5126a35d46f58c15046101260248331004e41bc31080e71d7a2cac718866f00a1012601389b108a2009c024812f069d01261ef845101ce10cc2fa809e8057039c024909500560146148809e8057009c5958935005637ec6ba874520de01442ba817104cd01460138049098641ba015c01d005501260138935165601240158d748093009c75e845116560cb46fd80a90e89009e2048026805714340a1402780920c0c070802708a22cac00285db023a37ec6ba8249213604642c9816100a2099c29c802b175a10a429a411d80920c0c6fd8d7500920c0c07080271656176c124909b0afe04641b580510bf204720a1c24902310126024913101ce46942d240e5a2d6007a024c0e108a22cac0028049152603940a688830285053602480e508a22a4c18180e1165600146ba82470f72427472841298f721e1a072c451208a0c0c06a80e71bd6027a024c451067e01240bf8784809303945958fcb0606009c00285db1aea00640248707203503960028b2b01c20cc40948143060635d459580e501c2091c3e841439bce0b7c0f88bdb04c504a65958fcb060600140c68b9d183a0b5a013cb2b000a186430a86170c3a41bc8218026823315ec78c857e81bb140488540c5a34a01da048c5590225021624f84a11425013627f857b009a05740944083829e18ec16681430af500a6009800b004300843ca801301da1dda010c0850122020c3d2801300521e7401087770f221e5c074909508ba035c0a38dc30a9a00943cf8d5921110216014879d010a1e7c27b809101061e942a68147212a1e5c0b583f3018a03746db877681bb0fcc3cd81af08761c12042c0830f4a0fcc0098e710eee1e2c042878f0026020c3d287910f161ddc738879b07e600a43ce80c502223c543cc8c331f5a0462048c09101061e92048c0130bba00a43ce87770f161e44074861901ba1e5c84a8147029a034406b87a10c76044404881c7082505361f9879101ba1e5c84a81470f161ddc00980290f3a031462a8be50da21e842d481078b063cb206ec7910c321ddc1f980130bba00a43ce80210f26031462a86f31cbe1e6c7388ec70f3e05340a340218f22186400980210ee61e6a014c06506ae06b43cd80dd087201940838797005205e407e879f0f42160c59a833d1f0506b603281470f3603740d690950f2d037606e879500ca1e6c0d981471b8218bc3cb8da907b210ec2e587f50a3a1a1423241b380ca19ac3cd80dd0f2a041c3cb843b00521e7a0d7c79b0f2a0f6477c416b8c2a185c3d0858b02d506b62f484b3087219f20a3c8e501eb051c4aa80f5127e18444948773123603b442741ab800a0af20d4c0051f29069e00289d48347006414b419f8382101a0c9c005141503d60c987a3057603d20c9cbb312aa051e0028d4481eb001447b40e38c3213f42ec902502ca3faa045c25b011616e2040c29f1cc501f60ce807d034628b203ec005033e064c03e8a3301ea020403e8a3312c6038c0d38a310d821bdc63240f581ea12b40cf819300fa28cc4b188dd0aaa15445188a2b0c5e42546e8860d026e006c2e683c302b20e340a340f5833e064c4ee81971b6a1bcc361807d1466069c040c0f50101069e03e8a3312c61cac8128f8109a6038c5188e6f0472) (ReplayFast.packedGroup 6 0x4270407f8002189203bc0130e42008200ec01d08ce418c751401d80ca007407380d510d500761868089078202dc06c80eb003a06e4066801f010601fc03b83630c762682041c089094a0c341e080b7003a03ac06c8ba9048a05c200ec0eb061a1294002801d017208fc1278083071102e603f8169071201da044c08900ca039c43f40b781ee2fa2052c49b008d025e3008163001606aa023c047001602dc00980cf0576013e06f8020808f02fc30881231422011c51080bf00d6280c027877300f9013e5d980be808f011c07181a7008f011c4b0804700160292023c047001627ac151804f012e027612582cd1fde40bc1438280812f011c005811b144e17ac26985870b59013e05b807f0236011c0058a27054600a402780d109a614e4144907c809f02fc2a690491445011e023811b009d011e0008103017e02dc04b809d020602dc08d85eb054602e40098905008e24cc2c38f3f047223ec0118e8a808f000405b8047037e07640e3875518a224c205cc0b9002624b44888773123d02e605b802701da236c09b855b1a65025e3188097078202e209ac58709a502e648280b91531040e0098102825f06d45ca410386f2046c05f85eb016e051c46d812f123e04e409a854d126217cc740892d020619f421d80ed122104e605b80ed02f104d646d811b028e23ec05b85eb05461444088892f1266410428a412f8c2202fa093c55102d9046e08d802980260aec014411b946e02fa015c00100fe047c254861916660ee4745802b02960b5433c40bf8026001405f819300163b7a05fc0bf0325045e2c18589022d02fe00580be8207435c49640e38016033e00981a8817f004c49b40b9a13e161c0da40b7802621cc0058848814b004c464409d8026236a04dc50d0032093c1c4839f1f1902660058091000a23e41688141059a18640118fef0f72099c1438099090a27f47968c1b128224dc62b812e81330014011800b1d162142048c2d104ca09a4149816907863c3203cc2ff1035017e06890788003026c00085d70bba062a00ac00505b9000604d80150002187c2eb85dd013e0f342dc8235050a0274067404f8026051a01ec54d0121005600a80010bae177404d8e83013d00ee5308ad4802b005401d800117e900ee19d8139013600042ec85db007600f41a382351ffe2cf40fd83a7009e018c05f87431659013e2eb85dd0bb6041404d83c102163c4c0ce403d827200140008347046a2d0c59e8f490c0a02645a3403b8076017c09c8005000217642e285d70bba00f402a80a50ae200c4024806900f2153405b403d827200042ec82350bba00f4007803b00be0cec054801303f63ffc1d3804f0172097c59740bf8bb6177408040b980022d5201ec03b0136177405480010bb2176c18e834706f20e2c1e283b5046a06c47888267007a05845ac405f8bb2176c17583850639005609c82fd0bb2175c2ee801500be01241e0819d011a175c2ee85db020a176402480310136000411a80b9186a15340898e7b1ffe03ec1a0843b185902e62eb85dd0bb6041404d80050002026473d8fff01f60d0421d8bfa813317142eb86670af62c9a00ac001046a0a140d880150b060bf42eb85dd000a026c106834f08de39ec21c819d01fa03ea02fc5d90bae176c2ee8049007f041417f8162802b000411a81b1000a378a000c5d700ca04e4000805f0776028c04c80a50c4617642e285d70bb6171c1de83a5017209b40f98d4d1ffe12342bc8079002a044c2358ab9016e2c9c2a6803e8173028c04c86230b8a175c2e3833307520ec42468a1900f22ae45938c3080bf17142e080e3079e0f3405f810319462d0402f8b570171040e071846f00c2188c30f8102817f038c23783cd079e0184311861f017e040e74f819508462eba05fc5c50b82175c651829b1682158c02f813d017d038e00080cf8bae176c2ee80cf01f61dcc08240cf8bae17740ce40018bae019400080cf000217142e3908d21122bf41d98102819f175c03285c70d2502fe5938c10816f175c2ce8b271869000605f80cf0bae02dc08980010bae177463f8a46819f175c2ee80b7022600042a68030816f175c2ee8069016e02fe2ec85d70bba012205bc5c5000201e487f854f016e003461a40b7800217742c480448003170430f85dd000202dc0a2828d1ace0e940f68cee816f000405b85c10bae171c09c828d1ace07b41d2842d026a0192000c0011cda02dc2eb818e816f175c05b806481730ac412a40b78bae177404f828d013b117c3c091892011026e2eb806480f7050c727404d9f56013203ac07500f62e3c7eb8bef0916053c31d407197e601c204bc4a316c5012e04e809a808301040d981af0095022e0bf909c805f00bc667808b0c32038c1d284211736130c5ee807081170f340178ccf207d01c608d809e805f00144e58071005e022c04b80a10486047c05b801b1ba102de05c82cd2036053c1e18484811701c407181491fdd01c605b851f1f3618640458071059e0b346e880cf1c8a41fc0db408b816e147404580bf0c5e17cc7fb8ce4817f3e6c04f408b816e147428f9025017e37441ad814f05a2090c045825f0c4205cc0bf8780817f02dc28e8305177e23fc0b28241204a0f3405f8005205e1ee419c81f1023e0b740ab81ad02dd02fe28e8305177e23fc0b2851f0c3240942ec82cf017e)) (q (ReplayFast.packedGroup 6 0x1444e0897500d901f603e8025020501f60388049000213e403d86990d82182c72a407b86a62edc5f690810232065202bc057143d01e678e80ce80e32fcc004406d8316009c0c94065876a0f145dc8065014e2f6c13c8e8a80cb052c7ba8c3b1dfd01662c3817880a705246a38198809b11dc1b9404b88ee0dd2023c48f008d00fe0ac8046807b054c0234039893a011a017c497008d00b61f380468007002c001402b801600b2011c43b0529005e00580f48013002401881650056014c0b2400982ca00e40b18023008e169c00b80490012014c082803f0206025c88283db16de13e4017835300be044c6b6835500fa057407d84ad087217e419a846d01de151c89681fb160500e6011804702ca014c081802f078201f2011c02302c600e40b28103007a185c0118163093601fc2d38017009204dc02580fb0bd20192025c4b70c6900f60118163002e012401e80390206034409b403982be0592011c3790072008c0b2403982ca044c00b8049001200fc5f0400982c6169c00b804900a6040c04b84f9004e03ec2f48009008e008c025803d0d9e3e3a011c0590b4e013401380fb07c2008c17e8bf90ee201f421c80fc8047005c02485a7009a009c07d85e900a6040c01c8d6d033e008a02cc0170092014c081806d02c6169c08280170092014c081833500b204d409b85f9022a312c637406d81f617a409b8065825a1b0437b8066809b160c32b8096802f01c4018804d002d017e1a984b5010101361bd809e802f044c0b280170b4e0134081805f026a1624072405f8226040c27d858902c6017c07d8009008e019437b8aff1efa01f425686bf16bd01962c484fb0012011c0e886c11cde08e45af8c1b070d017e081811302c6017c882804680bf044c1f3805f06a2366c09b405fa03212b45ef8136805f41c40b1802f002f005c09b402f82ca00bc082804920e2058c2b284cf0b4e04dc02f8dc7007a35b475d810b025500be838801d02c500ae09b8001059a000434880470c3202dc0bb8105018a01f411c873b005605844e081410cf100ae0008691008e186405b8177020a01f4081802f009213e4167802b028201ec0b1405380a600940184053826e169c032805306a203dc5f740658de61b447d580490496045c5ca860f02c201a409a405380a6011c34a8bed01f6009c082848102822fba029cbf1026d0146002818e8097355435a814c807313e428a8e910d560d446aa8c03173900960008b8e804702ac0324001804a0074002802502ee009400080ed004500960008039004a014413240258072009400083cd009606ec2648113009206fc27b803f00fa146409b86ab17e235547bb8046809700e40128001026e012c08981031836011c783835302c5012e01c81370002306c0008039026e15cc0258435013d012e0818039005e012401283cd037e000416881410096067408e80528097186401c8d5901d6068c04f4039804a0f3400086190132024416881bf03b607640e38141009200e406b814f008e007c002809d020625d4025811301c6014e023819d031601e40cd404b8aa20ca201cc001004a0014011c02302510096000802500260262012c0010c3204dc74585b701710006125800112de0a840288000802b004c0ab40018002002c1258103048e09fc11c8bf300920f443c083bd1fae009400a811300722ab42c1903b1e7d00e6029832f1832019200ac5e701250006165808300023bfc09b4001826e092c081802f009213e412382cb04fe0f3404180c9086a000412f8173094e127426187811dce160c05182d503122e6c078804a8003032421a824b020600bc02484f9048e0b2c11c83cd0c3209ac03680d5002a0b540c4818d045e00e45e58001008e023c1a983451ca9005613f80148193092c017824704fe03243f78175215204d2064c03703c9020e0bf812502fe020c05e81a50192068413f811f1d162de20d0c17f0029020e04186190191012e023819d207606841aa8171009638f20bbc0d5026d04760bb869b0bd21c8a081c013023a002c2694045808a040a01dc0450075069e02282508133011404c4117808a045a0aec04502b9023e022808e82ef01140bb415b808a056a089c045022501be022806e83430114235419d808a2ae20cdc045156d06660228af6832b01145744193808a2a420c7c0451499062e0228a9682f301145544171808a2a6a0b7c04510a105b602288a082d3011445a4165808a27da0b0c04513cd055e02289408293011458d4145808a240a0a1c045121904f6022896c827301144674137808a21fa09ac04511cd04760228952821f0114456410d808a224207fc0451239037602288a88167011456b4097826a00c2046c2cb1e8501a60e6828e808b03fc086800504aa0114300804917e61cac04f40458c0200141c880dd000a09541c8808d0c0201941e6819908de027c02280610ab2038409f80b30782025c17f852718aa03ec368810f079e417c2b6806882371234023410d800a3c22081ca7314e241c452640ef89ea03bc7cf40d7893a054c60d86911e2a1c3c12180d70972066c85d8fd681ef053c125811d077e15f402b8505064a08f2024c10d00160122000c001106103ae0008fea81c7000452d40d9800240b2067c001202103360008b64817f00046a840b98002359205bc0011d8d02260008f548107) (q (ReplayFast.packedGroup 6 0x364c69f400b80060004002801900460084015800b0b96065c00a851c801b004c47040078026237a002c007001a0fcc0128621005a009c00b8005005e000c0308f59003e061434b800f071605cc080400f805e009c34b8095014200341f9802d002e0014004800300c2007c53f805517fa3bfc14d400d800600842e680250c4200b40138017000a00bc006801d08161a5c1a48f59024500360168017000a000c09180611eb2007c55a82cf13d1001600380210b9a00943108001005600240178061017a0034002800f076a431408d913b070a0d3a007c5490d2e38d46a6811a801b038400e889910d1001601780090056000400280610006003489d833b074629fc434801b0022430c07c400d800200ac06d802d005e0024019800f00c20d3c01a85490d2e018c006812100623bec5094035805a00bc004802b00020084002800f00c20d3c09d80db017a172c00183b507162f8c2ce8035014205f40c8803122fe040201ac02f001200842e58be30b3a3d5c13e82250159003e015802d000a003c00482cf059a05ec3338f7300c244f2007c2d70f7240bc61d808b214a059c0de40058042172c016802b001e001416b87b9205e30ec3988f2a800b003c0168033001200bc00282cd059e199c0bd805d045e1dac0b5400f800e00842e5802d001200bc0e981091b990016003802d000200ac0198009005e000c01a8ca30ed602ec5ab90c5000a00c419c8061001e08ca002c003016a00140904035806a000c0198007006e079c0d88dcc806b3a0c0034033805a008401780090056172c28e8f9b11fe152440f80c280630b5c0204001a08a0002017c6f1000100b66e180008057184c000402988e60002012cd73000100866df80008033004c46c40178c220002005c01311ad001e0018122800b006400380c08007001400086110002004c013800b002e1ee481782d7015e0a84015803700421bc400183d5003a04c401980310052412406f80d315163cac6df802d004a32d2016c0a50026002c0a385cd0b96177c08d856706a2016401740218002009c009800b087211cc0108077057600b2018c923122a10ec49c402f8026249c49e87731231005e000802f08e628dc00b8d710026009c005803900622c1c0218dbf1ae600d42e68621008e009467b4039801604ca018c02f002e009c0be80bd01be0692017d107002f000400580130152008400b90490385005e01c802f18fa002c00980a90042009c06f88991ade431464d8001096628dc82480170b4600c40d94039800200bc63e800b002602a4010802701be22646b78a372092005c2d1893b0063162464e402f804e002c0098031005e0004018800b002602a40108473100500c6018800b002602a401080e7004e00cc03980010016009c00980a90042039c01982a5113235bc8628cdf082228dc82480170b4606cc2c48ce2806723b4478843b11d500c600580130152013a017c8f1005b1da4476402786ae0002012c00b096a12c4490402380d60002004c66b00030024000813c80130024000c00b002604e400580130002051200fc18302f604fa00ac2fd00450006038801f004a009c01780330012002c00a8001059e00fc01c802d0062002c0b780010206012401d81d9054100ee0188619017e03cc0898bf7024e043201cc03101ba1dcc087403382aa05da017c02f01b1009e002803b003e0004004800b006605040388049004a040c018861902de0434093802702da25d40898c0501b20d4c08780e3007202140258d08807700cc0a0801f00621864066810d004f05a44ba89c1021e009c06e403380a2007a012c025003f0014022803d0f7200c401d824b009a34d43c3803301360f8c00f80c717dd0136022803d205e02c2022c03d0076092c83e8f75213900f65c7803b82b601c408180490062001409b800b0b0e05bc097810c8073037417f816c804f009c06580390196009c04f80ed02a100e6005813c8063186401880b70072052c0a7803b011a00f4081804505a601d40348f7920f9011684e876300ad00f601c80310076023401e814b0c3202dc03880490aca0014817909d22923a2c0268053008901662c380671be61ec2029c58700a6063c097814300160022029c58706a633ea022c039006200ec046814b000a427474582dd0506159430c80b7205e45240a7803d028205e402283531e0e002408980e9030101164ba81988077035401c803d0282186401880b700e201245c782cd020608e427c803b0012002c1e080450d921b0c34d86d11ab6069c0bc80590b5500ee08183db016600ec4ab86c30da2183c07f800b020900e60188187007101162b58e5500b100e601884a302e60b4412f82a1001100c6018803d00a200c401c8635011100c60228bef008a00c4028c001059d00c60388049020601e402880450c3205240bc84b106a6406408982d10472091c5c386c900621a6c0748053176203aa028c5a700ca0114038804900a2040c2c3805b02e20d4c02f87b1032a1b14013868700de445c043405b8206161c038804909620b4411c862c80a32fbc022c051008a05240a08635019e002407680710092002c0ab855b02e201bc04383db18aa016c3688103020e183a022c0450011019631a80ce808b00140288141022201942588103008a40e43798695210a39a403d806c80a305041e1807d02e2) (ReplayFast.packedGroup 1 0x40018029024500060178003000a002400680010032004c0a385890016001c2a6802b032e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31892 : (runProg 6 (evenMask 217) (s31892,get4 s31892 0) p31892).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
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
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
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
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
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
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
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
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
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
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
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
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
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
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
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
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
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
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h32 h46 h54 h63 h64 h69 h74 h89 h94 h96 h100 h104 h116 h118 h127
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u92 := (R u28 Z1394 28)
  have u31 := (R u32 (R u30 (R u28 Z1607 28) 30) 32)
  have u24 := (R u32 (R u30 (R u28 Z1617 28) 30) 32)
  have u16 := (R u32 (R u30 (R u28 Z1618 28) 30) 32)
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u29 := (R u62 (R u32 (R u30 Z1504 30) 32) 62)
  have u26 := (R u62 (R u32 (R u30 Z1513 30) 32) 62)
  have u22 := (R u62 (R u32 (R u30 Z1515 30) 32) 62)
  have u14 := (R u62 (R u32 (R u30 Z1516 30) 32) 62)
  have good : Claims4 f s31892 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z4863,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z958,(R Z5373 u26 26),Z958,Z958⟩,⟨(R u74 Z2166 74),(R (R Z6528 u24 24) u116 116),(R u74 Z2166 74),(R u74 Z2166 74)⟩,Z3071⟩,⟨⟨(R Z294 u69 69),(R (R Z4952 u14 14) u29 29),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u71 Z1171 71),(R Z5561 u29 29),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z7198 u16 16),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3677⟩,⟨⟨Z514,(R Z5112 u29 29),Z514,Z514⟩,⟨(R u100 Z1739 100),Z5826,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R u121 Z2541 121),(R Z7729 u24 24),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3990⟩,⟨⟨(R u71 Z740 71),(R (R Z5229 u22 22) u29 29),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z6226 u116 116),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,Z2771,(R Z4743 u14 14)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4881,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z986,(R Z5391 u26 26),Z986,Z986⟩,⟨Z2220,Z6650,Z2220,Z2220⟩,(R u126 Z3202 126)⟩,⟨⟨(R u71 Z330 71),(R Z5010 u14 14),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R (R Z1336 u89 89) u92 92) u94 94),Z5741,(R (R (R Z1336 u89 89) u92 92) u94 94),(R (R (R Z1336 u89 89) u92 92) u94 94)⟩,⟨(R u126 Z2388 126),Z7287,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3759⟩,⟨⟨Z545,Z5158,Z545,Z545⟩,⟨(R Z1787 u36 36),Z5858,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R Z2611 u118 118),(R (R Z7792 u31 31) u116 116),(R Z2611 u118 118),(R Z2611 u118 118)⟩,(R Z4226 u22 22)⟩,⟨⟨Z806,(R Z5274 u22 22),Z806,Z806⟩,⟨(R u104 (R u71 Z2007 71) 104),(R Z6300 u16 16),(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,(R Z2875 u127 127),Z4764⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4904 u14 14) u22 22),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1050,(R Z5410 u26 26),Z1050,Z1050⟩,⟨Z2248,(R (R Z6784 u16 16) u31 31),Z2248,Z2248⟩,Z3326⟩,⟨⟨Z387,(R Z5052 u14 14),Z387,Z387⟩,⟨(R u28 Z1404 28),Z5769,(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨Z2438,(R Z7483 u16 16),Z2438,Z2438⟩,Z3801⟩,⟨⟨Z599,Z5176,Z599,Z599⟩,⟨(R u104 (R u100 Z1849 100) 104),Z6020,(R u104 (R u100 Z1849 100) 104),(R u104 (R u100 Z1849 100) 104)⟩,⟨(R Z2660 u116 116),(R Z7851 u116 116),(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z4350⟩,⟨⟨Z891,(R Z5295 u22 22),Z891,Z891⟩,⟨(R u104 (R u100 Z2067 100) 104),Z6350,(R u104 (R u100 Z2067 100) 104),(R u104 (R u100 Z2067 100) 104)⟩,(R u121 Z2949 121),(R (R Z4785 u26 26) u29 29)⟩⟩,⟨⟨⟨(R u100 Z187 100),(R (R Z4932 u14 14) u22 22),(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z1114,Z5479,Z1114,Z1114⟩,⟨Z2278,(R Z6853 u31 31),Z2278,Z2278⟩,Z3498⟩,⟨⟨(R u74 Z479 74),(R Z5083 u26 26),(R u74 Z479 74),(R u74 Z479 74)⟩,⟨Z1659,Z5794,Z1659,Z1659⟩,⟨(R u104 Z2488 104),(R (R Z7603 u31 31) u116 116),(R u104 Z2488 104),(R u104 Z2488 104)⟩,Z3860⟩,⟨⟨(R Z650 u69 69),(R (R Z5200 u22 22) u26 26),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z1902,Z6076,Z1902,Z1902⟩,(R Z2689 u36 36),Z4631⟩,⟨⟨Z911,(R Z5322 u26 26),Z911,Z911⟩,⟨(R u121 Z2115 121),Z6434,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u63 (R u57 Z3019 57) 63),Z4807⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4868,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z967,(R Z5377 u26 26),Z967,Z967⟩,⟨(R u74 Z2180 74),(R Z6580 u31 31),(R u74 Z2180 74),(R u74 Z2180 74)⟩,Z3103⟩,⟨⟨(R u7 Z302 7),(R Z4960 u14 14),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1209,(R Z5577 u29 29),Z1209,Z1209⟩,⟨Z2336,Z7223,Z2336,Z2336⟩,Z3712⟩,⟨⟨Z522,Z5143,Z522,Z522⟩,⟨Z1744,Z5833,Z1744,Z1744⟩,⟨(R u121 Z2548 121),(R Z7770 u31 31),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z4031⟩,⟨⟨(R u71 Z748 71),(R (R Z5233 u22 22) u29 29),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u104 Z1954 104),Z6244,(R u104 Z1954 104),(R u104 Z1954 104)⟩,(R u63 Z2830 63),(R Z4749 u14 14)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4886,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1002,(R Z5395 u26 26),Z1002,Z1002⟩,⟨Z2232,(R Z6694 u116 116),Z2232,Z2232⟩,(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64)⟩,⟨⟨Z334,(R Z5019 u14 14),Z334,Z334⟩,⟨Z1385,Z5750,Z1385,Z1385⟩,⟨(R u126 Z2394 126),Z7392,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3763⟩,⟨⟨(R u28 Z556 28),Z5162,(R u28 Z556 28),(R u28 Z556 28)⟩,⟨Z1791,Z5869,Z1791,Z1791⟩,⟨Z2620,Z7799,Z2620,Z2620⟩,(R Z4270 u26 26)⟩,⟨⟨(R Z810 u96 96),(R Z5280 u22 22),(R Z810 u96 96),(R Z810 u96 96)⟩,⟨(R u71 Z2016 71),(R (R Z6316 u16 16) u31 31),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R (R (R Z2899 u40 40) u54 54) u64 64),(R (R Z4770 u22 22) u29 29)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4913 u14 14),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1056,(R Z5424 u29 29),Z1056,Z1056⟩,⟨Z2255,Z6793,Z2255,Z2255⟩,Z3353⟩,⟨⟨(R u74 (R u65 Z422 65) 74),(R Z5065 u22 22),(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,⟨(R u28 Z1414 28),Z5775,(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨(R Z2451 u127 127),(R (R Z7488 u16 16) u116 116),(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3808⟩,⟨⟨Z626,Z5181,Z626,Z626⟩,⟨(R u104 (R u100 Z1857 100) 104),Z6040,(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,(R Z2664 u116 116),Z4535⟩,⟨⟨Z897,(R Z5301 u22 22),Z897,Z897⟩,⟨(R u104 Z2071 104),Z6370,(R u104 Z2071 104),(R u104 Z2071 104)⟩,(R u121 Z2954 121),(R Z4791 u26 26)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4937 u14 14) u26 26),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1127 u94 94) u118 118),Z5492,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u100 Z2283 100),Z6878,(R u100 Z2283 100),(R u100 Z2283 100)⟩,Z3519⟩,⟨⟨(R u74 Z483 74),Z5091,(R u74 Z483 74),(R u74 Z483 74)⟩,⟨(R u65 Z1689 65),Z5800,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u104 Z2495 104),Z7627,(R u104 Z2495 104),(R u104 Z2495 104)⟩,Z3866⟩,⟨⟨(R u74 Z683 74),(R (R Z5204 u22 22) u26 26),(R u74 Z683 74),(R u74 Z683 74)⟩,⟨Z1909,(R Z6094 u116 116),Z1909,Z1909⟩,(R (R Z2740 u54 54) u61 61),Z4655⟩,⟨⟨Z917,(R (R Z5330 u26 26) u29 29),Z917,Z917⟩,⟨(R u121 Z2123 121),(R Z6460 u31 31),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u63 (R u57 Z3030 57) 63),Z4811⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4872,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u28 Z972 28),(R Z5382 u26 26),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z2196,(R Z6598 u31 31),Z2196,Z2196⟩,(R (R Z3121 u92 92) u116 116)⟩,⟨⟨(R u7 Z317 7),(R Z4964 u14 14),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1221,Z5715,Z1221,Z1221⟩,⟨Z2345,(R Z7242 u24 24),Z2345,Z2345⟩,Z3722⟩,⟨⟨Z529,Z5149,Z529,Z529⟩,⟨(R u100 Z1751 100),Z5843,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2560,(R Z7778 u31 31),Z2560,Z2560⟩,(R Z4082 u14 14)⟩,⟨⟨Z785,(R Z5265 u22 22),Z785,Z785⟩,⟨(R Z1975 u118 118),Z6264,(R Z1975 u118 118),(R Z1975 u118 118)⟩,Z2854,(R Z4754 u29 29)⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z4891,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R Z1019 u116 116),(R Z5400 u26 26),(R Z1019 u116 116),(R Z1019 u116 116)⟩,⟨Z2238,Z6706,Z2238,Z2238⟩,(R u126 Z3302 126)⟩,⟨⟨(R u71 Z363 71),(R Z5036 u14 14),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1389 u89 89) u92 92),Z5756,(R (R Z1389 u89 89) u92 92),(R (R Z1389 u89 89) u92 92)⟩,⟨(R u63 Z2404 63),(R (R (R Z7435 u16 16) u24 24) u31 31),(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3780⟩,⟨⟨(R u74 Z576 74),Z5167,(R u74 Z576 74),(R u74 Z576 74)⟩,⟨(R u100 Z1796 100),Z5980,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2635,Z7827,Z2635,Z2635⟩,(R Z4294 u26 26)⟩,⟨⟨(R u65 Z840 65),(R Z5285 u22 22),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u71 Z2022 71),(R Z6326 u16 16),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u104 Z2912 104),(R Z4776 u22 22)⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z4919 u14 14),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R Z1070 u69 69),Z5465,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R u100 Z2270 100),Z6811,(R u100 Z2270 100),(R u100 Z2270 100)⟩,Z3382⟩,⟨⟨(R u74 Z467 74),(R Z5073 u26 26),(R u74 Z467 74),(R u74 Z467 74)⟩,⟨(R (R Z1498 u89 89) u94 94),Z5780,(R (R Z1498 u89 89) u94 94),(R (R Z1498 u89 89) u94 94)⟩,⟨(R (R (R Z2475 u40 40) u46 46) u64 64),(R Z7521 u24 24),(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R (R Z2475 u40 40) u46 46) u64 64)⟩,Z3827⟩,⟨⟨Z632,Z5187,Z632,Z632⟩,⟨Z1871,Z6054,Z1871,Z1871⟩,Z2670,Z4571⟩,⟨⟨Z903,(R Z5308 u22 22),Z903,Z903⟩,⟨(R u104 (R u100 Z2075 100) 104),Z6398,(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,(R u121 Z2959 121),(R Z4795 u26 26)⟩⟩,⟨⟨⟨(R Z269 u14 14),(R (R Z4943 u14 14) u26 26),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u7 Z1145 7),Z5504,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2287,Z6928,Z2287,Z2287⟩,Z3647⟩,⟨⟨(R u74 Z487 74),Z5095,(R u74 Z487 74),(R u74 Z487 74)⟩,⟨(R u65 Z1698 65),Z5808,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u104 Z2500 104),(R Z7656 u31 31),(R u104 Z2500 104),(R u104 Z2500 104)⟩,Z3881⟩,⟨⟨(R u74 Z696 74),(R Z5213 u22 22),(R u74 Z696 74),(R u74 Z696 74)⟩,⟨(R Z1920 u69 69),(R Z6176 u16 16),(R Z1920 u69 69),(R Z1920 u69 69)⟩,Z2757,Z4695⟩,⟨⟨Z942,(R (R Z5335 u26 26) u29 29),Z942,Z942⟩,⟨Z2131,Z6492,Z2131,Z2131⟩,(R u57 Z3034 57),(R Z4824 u29 29)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4877,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u28 Z979 28),(R Z5386 u26 26),(R u28 Z979 28),(R u28 Z979 28)⟩,⟨Z2212,(R Z6622 u116 116),Z2212,Z2212⟩,(R u126 (R u121 Z3157 121) 126)⟩,⟨⟨(R u71 Z322 71),(R (R Z4974 u14 14) u29 29),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1230 u96 96),Z5728,(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨(R u126 Z2380 126),(R Z7261 u31 31),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3738⟩,⟨⟨Z538,Z5153,Z538,Z538⟩,⟨Z1757,Z5848,Z1757,Z1757⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z7783 u31 31),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z4130⟩,⟨⟨Z797,(R Z5270 u22 22),Z797,Z797⟩,⟨(R u7 Z1993 7),Z6292,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z2863,Z4760⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z4896,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨Z1023,(R Z5405 u26 26),Z1023,Z1023⟩,⟨Z2242,(R Z6749 u16 16),Z2242,Z2242⟩,Z3319⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R Z5044 u14 14),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R u32 (R u28 Z1399 28) 32),Z5761,(R u32 (R u28 Z1399 28) 32),(R u32 (R u28 Z1399 28) 32)⟩,⟨Z2429,(R (R Z7457 u16 16) u31 31),Z2429,Z2429⟩,Z3787⟩,⟨⟨(R u74 Z585 74),Z5172,(R u74 Z585 74),(R u74 Z585 74)⟩,⟨Z1817,Z6004,Z1817,Z1817⟩,⟨Z2656,Z7839,Z2656,Z2656⟩,(R Z4306 u26 26)⟩,⟨⟨(R u65 Z853 65),(R Z5290 u22 22),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u104 Z2059 104),(R Z6340 u16 16),(R u104 Z2059 104),(R u104 Z2059 104)⟩,(R (R Z2926 u116 116) u118 118),(R Z4780 u22 22)⟩⟩,⟨⟨⟨(R u100 Z183 100),(R (R Z4926 u14 14) u22 22),(R u100 Z183 100),(R u100 Z183 100)⟩,⟨(R Z1075 u69 69),Z5471,(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨Z2274,(R Z6835 u24 24),Z2274,Z2274⟩,Z3425⟩,⟨⟨(R u74 Z473 74),(R Z5079 u26 26),(R u74 Z473 74),(R u74 Z473 74)⟩,⟨(R (R Z1602 u96 96) u127 127),Z5790,(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,⟨(R (R (R (R Z2480 u16 16) u40 40) u46 46) u64 64),(R (R Z7586 u24 24) u116 116),(R (R (R (R Z2480 u16 16) u40 40) u46 46) u64 64),(R (R (R (R Z2480 u16 16) u40 40) u46 46) u64 64)⟩,Z3831⟩,⟨⟨Z644,(R (R (R Z5194 u22 22) u26 26) u29 29),Z644,Z644⟩,⟨Z1897,(R Z6066 u31 31),Z1897,Z1897⟩,Z2677,Z4602⟩,⟨⟨Z907,(R Z5318 u26 26),Z907,Z907⟩,⟨(R u57 Z2086 57),Z6418,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u126 (R u121 Z2996 121) 126),Z4803⟩⟩,⟨⟨⟨Z289,(R (R Z4947 u14 14) u26 26),Z289,Z289⟩,⟨(R u71 Z1163 71),(R Z5546 u29 29),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2310,(R Z7189 u16 16),Z2310,Z2310⟩,Z3668⟩,⟨⟨(R u74 Z491 74),Z5100,(R u74 Z491 74),(R u74 Z491 74)⟩,⟨(R u65 Z1704 65),Z5817,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u57 Z2512 57),(R (R Z7704 u24 24) u31 31),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3885⟩,⟨⟨(R u7 Z720 7),(R Z5220 u22 22),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1924,Z6202,Z1924,Z1924⟩,(R Z2766 u118 118),(R (R Z4734 u14 14) u22 22)⟩,⟨⟨Z948,(R Z5366 u26 26),Z948,Z948⟩,⟨(R (R (R Z2161 u10 10) u46 46) u58 58),(R Z6512 u24 24),(R (R (R Z2161 u10 10) u46 46) u58 58),(R (R (R Z2161 u10 10) u46 46) u58 58)⟩,(R u121 Z3058 121),Z4857⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4864,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z961,(R Z5374 u26 26),Z961,Z961⟩,⟨(R u74 Z2171 74),(R Z6532 u24 24),(R u74 Z2171 74),(R u74 Z2171 74)⟩,(R u28 Z3080 28)⟩,⟨⟨(R Z295 u69 69),(R Z4955 u14 14),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u71 Z1172 71),(R Z5562 u29 29),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2326,(R Z7199 u16 16),Z2326,Z2326⟩,Z3707⟩,⟨⟨Z515,(R Z5113 u29 29),Z515,Z515⟩,⟨(R u100 Z1740 100),Z5828,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R u121 Z2542 121),(R (R Z7730 u24 24) u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z4014⟩,⟨⟨(R u71 Z742 71),(R (R Z5230 u22 22) u29 29),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),Z6232,(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,Z2825,(R Z4745 u14 14)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4883,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u28 Z990 28),(R Z5392 u26 26),(R u28 Z990 28),(R u28 Z990 28)⟩,⟨Z2225,Z6652,Z2225,Z2225⟩,(R u126 Z3205 126)⟩,⟨⟨(R u71 Z331 71),(R Z5014 u14 14),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1341,Z5743,Z1341,Z1341⟩,⟨(R u126 Z2390 126),(R Z7288 u116 116),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3760⟩,⟨⟨Z546,Z5159,Z546,Z546⟩,⟨(R Z1788 u36 36),Z5860,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R (R Z2612 u116 116) u118 118),(R Z7793 u31 31),(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩,(R Z4235 u22 22)⟩,⟨⟨(R Z807 u96 96),(R Z5275 u22 22),(R Z807 u96 96),(R Z807 u96 96)⟩,⟨(R u104 (R u71 Z2010 71) 104),(R Z6302 u16 16),(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,(R Z2876 u127 127),Z4765⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4905 u14 14) u26 26),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1051,(R Z5412 u26 26),Z1051,Z1051⟩,⟨Z2249,(R Z6789 u16 16),Z2249,Z2249⟩,Z3335⟩,⟨⟨(R u1 Z398 1),(R Z5054 u14 14),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u32 (R u28 Z1411 28) 32),Z5771,(R u32 (R u28 Z1411 28) 32),(R u32 (R u28 Z1411 28) 32)⟩,⟨Z2440,(R (R Z7484 u16 16) u116 116),Z2440,Z2440⟩,Z3803⟩,⟨⟨(R (R Z620 u14 14) u29 29),Z5178,(R (R Z620 u14 14) u29 29),(R (R Z620 u14 14) u29 29)⟩,⟨(R u104 (R u100 Z1851 100) 104),(R Z6022 u116 116),(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨(R Z2661 u116 116),(R Z7852 u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩,(R Z4403 u29 29)⟩,⟨⟨Z892,(R Z5296 u22 22),Z892,Z892⟩,⟨(R u104 (R u100 Z2068 100) 104),Z6354,(R u104 (R u100 Z2068 100) 104),(R u104 (R u100 Z2068 100) 104)⟩,(R u121 Z2950 121),(R Z4788 u26 26)⟩⟩,⟨⟨⟨Z188,(R (R Z4933 u14 14) u22 22),Z188,Z188⟩,⟨(R Z1123 u94 94),Z5481,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u100 Z2279 100),(R Z6855 u31 31),(R u100 Z2279 100),(R u100 Z2279 100)⟩,Z3500⟩,⟨⟨(R u74 Z480 74),(R Z5084 u26 26),(R u74 Z480 74),(R u74 Z480 74)⟩,⟨(R u1 Z1663 1),Z5796,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u104 Z2489 104),(R Z7604 u31 31),(R u104 Z2489 104),(R u104 Z2489 104)⟩,Z3861⟩,⟨⟨(R Z651 u69 69),(R (R Z5201 u22 22) u26 26),(R Z651 u69 69),(R Z651 u69 69)⟩,⟨Z1903,Z6078,Z1903,Z1903⟩,(R Z2691 u36 36),Z4634⟩,⟨⟨Z913,(R Z5323 u26 26),Z913,Z913⟩,⟨(R u121 Z2117 121),(R Z6442 u116 116),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u57 Z3020 57),Z4808⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4869,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z968,(R Z5378 u26 26),Z968,Z968⟩,⟨Z2183,(R Z6588 u31 31),Z2183,Z2183⟩,(R Z3118 u116 116)⟩,⟨⟨(R u7 Z304 7),(R Z4961 u14 14),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1212,(R Z5581 u29 29),Z1212,Z1212⟩,⟨Z2339,Z7224,Z2339,Z2339⟩,Z3713⟩,⟨⟨Z523,Z5144,Z523,Z523⟩,⟨Z1746,Z5835,Z1746,Z1746⟩,⟨(R u121 Z2550 121),(R Z7772 u31 31),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z4042⟩,⟨⟨(R u71 Z749 71),(R Z5259 u22 22),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u104 Z1963 104),Z6248,(R u104 Z1963 104),(R u104 Z1963 104)⟩,(R u63 Z2836 63),(R Z4751 u22 22)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4887,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1008,(R Z5397 u26 26),Z1008,Z1008⟩,⟨Z2233,(R Z6696 u116 116),Z2233,Z2233⟩,(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64)⟩,⟨⟨(R u7 Z335 7),(R Z5023 u14 14),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1386,Z5753,Z1386,Z1386⟩,⟨Z2396,(R (R Z7414 u16 16) u31 31),Z2396,Z2396⟩,Z3775⟩,⟨⟨(R u28 Z566 28),Z5163,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R u100 Z1792 100),Z5968,(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨Z2623,Z7804,Z2623,Z2623⟩,(R Z4278 u26 26)⟩,⟨⟨Z811,(R Z5281 u22 22),Z811,Z811⟩,⟨(R u71 Z2018 71),(R Z6318 u16 16),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R (R (R Z2900 u24 24) u54 54) u64 64),(R Z4773 u22 22)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4914 u14 14),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1058,(R Z5427 u29 29),Z1058,Z1058⟩,⟨Z2258,(R Z6795 u24 24),Z2258,Z2258⟩,Z3355⟩,⟨⟨(R u65 Z424 65),(R Z5066 u22 22),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1487,Z5776,Z1487,Z1487⟩,⟨(R Z2452 u127 127),(R Z7490 u24 24),(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3823⟩,⟨⟨Z628,Z5183,Z628,Z628⟩,⟨(R u100 Z1859 100),(R Z6042 u16 16),(R u100 Z1859 100),(R u100 Z1859 100)⟩,Z2665,Z4554⟩,⟨⟨Z899,(R Z5304 u22 22),Z899,Z899⟩,⟨(R u104 Z2072 104),Z6374,(R u104 Z2072 104),(R u104 Z2072 104)⟩,(R u121 Z2955 121),(R Z4792 u26 26)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z4938 u14 14) u26 26) u29 29),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1128 u94 94) u118 118),Z5497,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨Z2284,(R Z6879 u116 116),Z2284,Z2284⟩,Z3642⟩,⟨⟨(R u74 Z484 74),Z5092,(R u74 Z484 74),(R u74 Z484 74)⟩,⟨(R u65 Z1692 65),Z5803,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u104 Z2497 104),Z7629,(R u104 Z2497 104),(R u104 Z2497 104)⟩,Z3868⟩,⟨⟨(R u74 Z685 74),(R (R Z5205 u22 22) u26 26),(R u74 Z685 74),(R u74 Z685 74)⟩,⟨Z1911,Z6098,Z1911,Z1911⟩,(R (R Z2741 u54 54) u61 61),Z4658⟩,⟨⟨Z926,(R (R Z5332 u26 26) u29 29),Z926,Z926⟩,⟨(R u121 Z2125 121),Z6468,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u63 (R u57 Z3031 57) 63),(R Z4816 u29 29)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4873,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z973,(R Z5383 u26 26),Z973,Z973⟩,⟨Z2198,(R Z6600 u31 31),Z2198,Z2198⟩,(R (R Z3123 u92 92) u116 116)⟩,⟨⟨(R u71 Z319 71),(R (R Z4969 u14 14) u29 29),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1224,Z5718,Z1224,Z1224⟩,⟨Z2346,(R Z7244 u24 24),Z2346,Z2346⟩,Z3733⟩,⟨⟨Z531,Z5150,Z531,Z531⟩,⟨(R u100 Z1752 100),Z5844,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2576,(R Z7779 u31 31),Z2576,Z2576⟩,(R Z4086 u14 14)⟩,⟨⟨Z788,(R Z5266 u22 22),Z788,Z788⟩,⟨Z1977,Z6268,Z1977,Z1977⟩,Z2855,Z4757⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4892,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1020 u92 92) u116 116),(R Z5401 u26 26),(R (R Z1020 u92 92) u116 116),(R (R Z1020 u92 92) u116 116)⟩,⟨Z2239,Z6708,Z2239,Z2239⟩,(R u126 Z3304 126)⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R Z5037 u14 14),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R (R Z1390 u89 89) u92 92),Z5757,(R (R Z1390 u89 89) u92 92),(R (R Z1390 u89 89) u92 92)⟩,⟨(R u63 Z2407 63),(R (R Z7440 u16 16) u24 24),(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3782⟩,⟨⟨Z577,Z5168,Z577,Z577⟩,⟨(R u100 Z1797 100),Z5984,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2651,(R Z7830 u116 116),Z2651,Z2651⟩,(R Z4295 u26 26)⟩,⟨⟨(R u65 Z843 65),(R Z5286 u22 22),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u71 Z2023 71),(R Z6328 u16 16),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z2913,(R Z4777 u22 22)⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R (R Z4921 u14 14) u22 22) u26 26),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R Z1072 u69 69),Z5466,(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨Z2271,Z6815,Z2271,Z2271⟩,Z3384⟩,⟨⟨(R u74 Z469 74),(R (R Z5074 u26 26) u29 29),(R u74 Z469 74),(R u74 Z469 74)⟩,⟨Z1590,Z5781,Z1590,Z1590⟩,⟨(R (R (R Z2477 u16 16) u46 46) u64 64),(R Z7538 u31 31),(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R (R Z2477 u16 16) u46 46) u64 64)⟩,Z3828⟩,⟨⟨Z635,Z5188,Z635,Z635⟩,⟨Z1879,Z6056,Z1879,Z1879⟩,Z2671,Z4582⟩,⟨⟨Z904,(R Z5310 u22 22),Z904,Z904⟩,⟨(R u104 Z2076 104),Z6404,(R u104 Z2076 104),(R u104 Z2076 104)⟩,(R u121 Z2961 121),(R Z4796 u26 26)⟩⟩,⟨⟨⟨(R Z270 u22 22),(R (R Z4944 u14 14) u26 26),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R u7 Z1148 7),Z5506,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u100 Z2288 100),Z7031,(R u100 Z2288 100),(R u100 Z2288 100)⟩,Z3649⟩,⟨⟨(R u74 Z488 74),Z5096,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R u65 Z1700 65),Z5809,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2503,(R (R Z7658 u31 31) u116 116),Z2503,Z2503⟩,Z3882⟩,⟨⟨(R Z702 u94 94),(R Z5214 u22 22),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R Z1921 u69 69),Z6178,(R Z1921 u69 69),(R Z1921 u69 69)⟩,Z2758,Z4699⟩,⟨⟨Z943,(R (R Z5336 u26 26) u29 29),Z943,Z943⟩,⟨Z2136,(R (R Z6500 u24 24) u31 31),Z2136,Z2136⟩,(R u121 Z3046 121),Z4851⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4878,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z980,(R Z5387 u26 26),Z980,Z980⟩,⟨Z2213,Z6632,Z2213,Z2213⟩,(R u126 Z3195 126)⟩,⟨⟨(R u71 Z327 71),(R (R Z4975 u14 14) u29 29),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1232 u96 96),Z5736,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R u126 Z2382 126),(R Z7262 u31 31),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3739⟩,⟨⟨Z540,Z5154,Z540,Z540⟩,⟨Z1758,Z5850,Z1758,Z1758⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z7784 u31 31),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z4154⟩,⟨⟨Z799,(R Z5271 u22 22),Z799,Z799⟩,⟨(R u7 Z1995 7),(R Z6294 u16 16),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z2864,Z4761⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4898,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1044 u22 22) u29 29),(R Z5406 u26 26),(R (R Z1044 u22 22) u29 29),(R (R Z1044 u22 22) u29 29)⟩,⟨Z2243,Z6761,Z2243,Z2243⟩,Z3320⟩,⟨⟨(R u71 Z368 71),(R Z5045 u14 14),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u32 (R u28 Z1400 28) 32),Z5763,(R u32 (R u28 Z1400 28) 32),(R u32 (R u28 Z1400 28) 32)⟩,⟨Z2431,(R (R Z7458 u16 16) u31 31),Z2431,Z2431⟩,Z3789⟩,⟨⟨(R u74 Z587 74),Z5173,(R u74 Z587 74),(R u74 Z587 74)⟩,⟨(R u104 (R u100 Z1845 100) 104),Z6008,(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨Z2657,Z7841,Z2657,Z2657⟩,Z4330⟩,⟨⟨(R u65 Z856 65),(R Z5292 u22 22),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u104 (R u100 Z2061 100) 104),(R (R Z6342 u16 16) u116 116),(R u104 (R u100 Z2061 100) 104),(R u104 (R u100 Z2061 100) 104)⟩,(R u57 Z2939 57),(R Z4781 u22 22)⟩⟩,⟨⟨⟨Z184,(R (R Z4927 u14 14) u22 22),Z184,Z184⟩,⟨Z1103,Z5473,Z1103,Z1103⟩,⟨Z2275,(R Z6836 u24 24),Z2275,Z2275⟩,Z3427⟩,⟨⟨(R u74 Z476 74),(R Z5080 u26 26),(R u74 Z476 74),(R u74 Z476 74)⟩,⟨(R (R Z1603 u96 96) u127 127),Z5791,(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨(R u104 Z2482 104),(R Z7598 u31 31),(R u104 Z2482 104),(R u104 Z2482 104)⟩,Z3854⟩,⟨⟨(R Z646 u69 69),(R (R Z5197 u22 22) u26 26),(R Z646 u69 69),(R Z646 u69 69)⟩,⟨Z1898,(R Z6068 u31 31),Z1898,Z1898⟩,Z2679,Z4603⟩,⟨⟨Z908,(R Z5319 u26 26),Z908,Z908⟩,⟨(R u57 Z2089 57),Z6422,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u126 (R u121 Z2997 121) 126),Z4804⟩⟩,⟨⟨⟨Z290,(R (R Z4948 u14 14) u26 26),Z290,Z290⟩,⟨(R u71 Z1165 71),(R Z5551 u29 29),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z2316 u46 46) u61 61),(R (R Z7191 u16 16) u24 24),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3671⟩,⟨⟨(R u74 Z492 74),(R Z5107 u29 29),(R u74 Z492 74),(R u74 Z492 74)⟩,⟨Z1706,Z5818,Z1706,Z1706⟩,⟨(R u57 Z2518 57),(R Z7722 u24 24),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3978⟩,⟨⟨(R u71 Z733 71),(R (R Z5224 u22 22) u29 29),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1931,Z6204,Z1931,Z1931⟩,(R Z2767 u118 118),(R (R Z4735 u14 14) u26 26)⟩,⟨⟨Z950,(R Z5368 u26 26),Z950,Z950⟩,⟨(R (R (R Z2162 u10 10) u46 46) u58 58),(R Z6518 u24 24),(R (R (R Z2162 u10 10) u46 46) u58 58),(R (R (R Z2162 u10 10) u46 46) u58 58)⟩,(R u121 Z3059 121),Z4859⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4865,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z964,(R Z5375 u26 26),Z964,Z964⟩,⟨(R u74 Z2175 74),(R Z6572 u31 31),(R u74 Z2175 74),(R u74 Z2175 74)⟩,(R u28 Z3091 28)⟩,⟨⟨(R Z296 u69 69),(R Z4956 u14 14),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u71 Z1174 71),(R Z5566 u29 29),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2330,(R (R Z7200 u16 16) u116 116),Z2330,Z2330⟩,Z3708⟩,⟨⟨Z519,Z5140,Z519,Z519⟩,⟨(R u100 Z1741 100),Z5830,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R u121 Z2544 121),(R Z7731 u24 24),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z4018⟩,⟨⟨(R u71 Z745 71),(R (R Z5231 u22 22) u29 29),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u104 Z1951 104),(R Z6234 u16 16),(R u104 Z1951 104),(R u104 Z1951 104)⟩,Z2826,(R Z4746 u14 14)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4884,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z997,(R Z5393 u26 26),Z997,Z997⟩,⟨Z2226,Z6664,Z2226,Z2226⟩,(R u126 (R (R Z3210 u94 94) u118 118) 126)⟩,⟨⟨(R u71 Z332 71),(R Z5015 u14 14),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u28 Z1349 28),Z5744,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R u126 Z2391 126),Z7289,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3761⟩,⟨⟨(R u28 Z554 28),Z5160,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R Z1789 u36 36),Z5864,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2613,(R Z7795 u31 31),Z2613,Z2613⟩,(R Z4246 u22 22)⟩,⟨⟨(R Z808 u96 96),(R Z5277 u22 22),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R u104 (R u71 Z2012 71) 104),(R Z6304 u16 16),(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,(R Z2877 u127 127),Z4766⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4906 u14 14),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1053,(R Z5413 u26 26),Z1053,Z1053⟩,⟨Z2252,(R Z6790 u16 16),Z2252,Z2252⟩,Z3337⟩,⟨⟨(R u74 (R u65 Z415 65) 74),(R (R Z5057 u22 22) u26 26),(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,⟨(R u32 (R u28 Z1412 28) 32),Z5772,(R u32 (R u28 Z1412 28) 32),(R u32 (R u28 Z1412 28) 32)⟩,⟨(R Z2448 u127 127),(R Z7485 u16 16),(R Z2448 u127 127),(R Z2448 u127 127)⟩,Z3805⟩,⟨⟨(R (R Z623 u14 14) u29 29),Z5179,(R (R Z623 u14 14) u29 29),(R (R Z623 u14 14) u29 29)⟩,⟨(R u100 Z1853 100),(R Z6024 u116 116),(R u100 Z1853 100),(R u100 Z1853 100)⟩,(R Z2662 u116 116),Z4514⟩,⟨⟨Z894,(R Z5299 u22 22),Z894,Z894⟩,⟨(R u104 (R u100 Z2069 100) 104),(R Z6366 u31 31),(R u104 (R u100 Z2069 100) 104),(R u104 (R u100 Z2069 100) 104)⟩,(R u121 Z2951 121),(R Z4789 u26 26)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4934 u14 14) u22 22),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1124 u94 94) u118 118),Z5484,(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨Z2280,Z6866,Z2280,Z2280⟩,Z3501⟩,⟨⟨(R u74 Z481 74),(R Z5085 u26 26),(R u74 Z481 74),(R u74 Z481 74)⟩,⟨(R u1 Z1666 1),Z5797,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u104 Z2491 104),Z7614,(R u104 Z2491 104),(R u104 Z2491 104)⟩,Z3862⟩,⟨⟨(R u74 Z679 74),(R (R Z5202 u22 22) u26 26),(R u74 Z679 74),(R u74 Z679 74)⟩,⟨Z1905,Z6086,Z1905,Z1905⟩,Z2719,Z4650⟩,⟨⟨Z914,(R Z5324 u26 26),Z914,Z914⟩,⟨(R u121 Z2119 121),Z6446,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u57 Z3021 57),Z4809⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4870,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z969,(R Z5379 u26 26),Z969,Z969⟩,⟨Z2189,(R Z6592 u31 31),Z2189,Z2189⟩,(R (R Z3119 u92 92) u116 116)⟩,⟨⟨(R u7 Z305 7),(R Z4962 u14 14),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1215,Z5708,Z1215,Z1215⟩,⟨Z2342,(R Z7240 u24 24),Z2342,Z2342⟩,Z3716⟩,⟨⟨Z525,Z5146,Z525,Z525⟩,⟨(R u100 Z1749 100),Z5838,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u121 Z2551 121),(R Z7773 u31 31),(R u121 Z2551 121),(R u121 Z2551 121)⟩,(R (R Z4058 u14 14) u26 26)⟩,⟨⟨(R u71 Z751 71),(R Z5261 u22 22),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u104 Z1965 104),(R Z6252 u24 24),(R u104 Z1965 104),(R u104 Z1965 104)⟩,Z2848,(R Z4752 u26 26)⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z4889,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R Z1017 u92 92),(R Z5398 u26 26),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨Z2236,Z6698,Z2236,Z2236⟩,(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64)⟩,⟨⟨(R u71 Z361 71),(R Z5027 u14 14),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1387,Z5754,Z1387,Z1387⟩,⟨Z2401,(R Z7419 u16 16),Z2401,Z2401⟩,Z3776⟩,⟨⟨(R u74 Z573 74),Z5165,(R u74 Z573 74),(R u74 Z573 74)⟩,⟨(R u100 Z1793 100),(R Z5970 u16 16),(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨Z2632,Z7812,Z2632,Z2632⟩,(R Z4282 u26 26)⟩,⟨⟨(R u1 Z814 1),(R Z5282 u22 22),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u71 Z2019 71),(R Z6322 u16 16),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R (R (R (R Z2902 u24 24) u40 40) u54 54) u64 64),(R Z4774 u22 22)⟩⟩,⟨⟨⟨Z141,(R Z4915 u14 14),Z141,Z141⟩,⟨Z1064,Z5462,Z1064,Z1064⟩,⟨Z2261,(R Z6804 u116 116),Z2261,Z2261⟩,Z3372⟩,⟨⟨(R u65 Z428 65),(R Z5070 u22 22),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1495 u89 89) u94 94),Z5777,(R (R Z1495 u89 89) u94 94),(R (R Z1495 u89 89) u94 94)⟩,⟨(R Z2453 u127 127),(R Z7499 u116 116),(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3824⟩,⟨⟨Z629,Z5184,Z629,Z629⟩,⟨(R u104 (R u100 Z1862 100) 104),(R Z6044 u16 16),(R u104 (R u100 Z1862 100) 104),(R u104 (R u100 Z1862 100) 104)⟩,Z2667,Z4562⟩,⟨⟨Z901,(R Z5305 u22 22),Z901,Z901⟩,⟨(R u104 (R u100 Z2073 100) 104),Z6386,(R u104 (R u100 Z2073 100) 104),(R u104 (R u100 Z2073 100) 104)⟩,(R u121 Z2956 121),(R Z4793 u26 26)⟩⟩,⟨⟨⟨Z247,(R (R Z4941 u14 14) u26 26),Z247,Z247⟩,⟨Z1129,Z5499,Z1129,Z1129⟩,⟨(R u100 Z2285 100),(R Z6906 u24 24),(R u100 Z2285 100),(R u100 Z2285 100)⟩,Z3644⟩,⟨⟨(R u74 Z485 74),Z5093,(R u74 Z485 74),(R u74 Z485 74)⟩,⟨(R u65 Z1694 65),Z5805,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u104 Z2498 104),(R Z7630 u116 116),(R u104 Z2498 104),(R u104 Z2498 104)⟩,Z3875⟩,⟨⟨(R u74 Z689 74),(R (R Z5206 u22 22) u26 26),(R u74 Z689 74),(R u74 Z689 74)⟩,⟨Z1914,Z6172,Z1914,Z1914⟩,(R (R Z2743 u54 54) u61 61),Z4666⟩,⟨⟨Z938,(R (R Z5333 u26 26) u29 29),Z938,Z938⟩,⟨(R u121 Z2126 121),Z6472,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u57 Z3032 57),(R Z4817 u29 29)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4874,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z974,(R Z5384 u26 26),Z974,Z974⟩,⟨Z2207,Z6602,Z2207,Z2207⟩,(R u126 (R u121 Z3155 121) 126)⟩,⟨⟨(R u71 Z320 71),(R (R Z4970 u14 14) u29 29),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1227,Z5720,Z1227,Z1227⟩,⟨Z2347,(R Z7245 u24 24),Z2347,Z2347⟩,Z3735⟩,⟨⟨Z532,Z5151,Z532,Z532⟩,⟨(R u100 Z1753 100),Z5845,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R (R Z2581 u54 54) u58 58),(R (R Z7780 u31 31) u116 116),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,(R Z4103 u14 14)⟩,⟨⟨Z791,(R Z5268 u22 22),Z791,Z791⟩,⟨(R u7 Z1990 7),Z6272,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z2857,Z4758⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4894,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1021 u92 92) u116 116),(R Z5403 u26 26),(R (R Z1021 u92 92) u116 116),(R (R Z1021 u92 92) u116 116)⟩,⟨Z2240,(R Z6710 u116 116),Z2240,Z2240⟩,(R (R Z3315 u96 96) u127 127)⟩,⟨⟨(R u71 Z365 71),(R Z5040 u14 14),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R Z1391 u89 89) u92 92),Z5758,(R (R Z1391 u89 89) u92 92),(R (R Z1391 u89 89) u92 92)⟩,⟨(R u63 Z2413 63),(R (R Z7441 u16 16) u24 24),(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3784⟩,⟨⟨Z581,Z5169,Z581,Z581⟩,⟨(R u100 Z1799 100),(R Z5988 u24 24),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2652,Z7831,Z2652,Z2652⟩,(R Z4298 u26 26)⟩,⟨⟨(R u65 Z847 65),(R Z5288 u22 22),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u104 (R u100 Z2057 100) 104),(R Z6334 u16 16),(R u104 (R u100 Z2057 100) 104),(R u104 (R u100 Z2057 100) 104)⟩,(R u104 Z2914 104),(R Z4778 u22 22)⟩⟩,⟨⟨⟨(R Z165 u36 36),(R (R Z4922 u14 14) u22 22),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R Z1073 u69 69),Z5468,(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨Z2272,(R Z6816 u116 116),Z2272,Z2272⟩,Z3385⟩,⟨⟨(R u74 Z470 74),(R Z5077 u26 26),(R u74 Z470 74),(R u74 Z470 74)⟩,⟨Z1591,Z5784,Z1591,Z1591⟩,⟨(R (R (R (R Z2478 u16 16) u40 40) u46 46) u64 64),Z7563,(R (R (R (R Z2478 u16 16) u40 40) u46 46) u64 64),(R (R (R (R Z2478 u16 16) u40 40) u46 46) u64 64)⟩,Z3829⟩,⟨⟨Z637,Z5190,Z637,Z637⟩,⟨Z1893,(R Z6058 u24 24),Z1893,Z1893⟩,Z2673,Z4590⟩,⟨⟨Z905,(R Z5316 u26 26),Z905,Z905⟩,⟨(R u104 Z2080 104),(R Z6408 u24 24),(R u104 Z2080 104),(R u104 Z2080 104)⟩,(R u121 (R Z2964 u89 89) 121),(R Z4797 u26 26)⟩⟩,⟨⟨⟨Z287,(R (R Z4945 u14 14) u26 26),Z287,Z287⟩,⟨(R u71 Z1158 71),(R Z5542 u29 29),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2291,(R Z7173 u16 16),Z2291,Z2291⟩,Z3663⟩,⟨⟨(R u74 Z489 74),Z5097,(R u74 Z489 74),(R u74 Z489 74)⟩,⟨(R u65 Z1701 65),Z5812,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2507,(R (R Z7701 u24 24) u31 31),Z2507,Z2507⟩,Z3883⟩,⟨⟨Z705,(R Z5215 u22 22),Z705,Z705⟩,⟨(R Z1922 u69 69),(R Z6192 u24 24),(R Z1922 u69 69),(R Z1922 u69 69)⟩,Z2761,Z4703⟩,⟨⟨Z945,(R (R Z5337 u26 26) u29 29),Z945,Z945⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z6502 u24 24),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,(R u121 Z3047 121),Z4852⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4879,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u28 Z984 28),(R Z5388 u26 26),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z2214,Z6644,Z2214,Z2214⟩,(R u126 Z3198 126)⟩,⟨⟨(R u71 Z328 71),(R (R Z4976 u14 14) u29 29),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1233 u96 96),Z5738,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R u126 Z2384 126),(R Z7264 u31 31),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3756⟩,⟨⟨Z541,Z5155,Z541,Z541⟩,⟨Z1763,Z5854,Z1763,Z1763⟩,⟨(R (R Z2607 u116 116) u118 118),(R (R Z7785 u31 31) u116 116),(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩,Z4162⟩,⟨⟨Z802,(R Z5272 u22 22),Z802,Z802⟩,⟨(R u7 Z1996 7),(R Z6296 u16 16),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R Z2872 u127 127),Z4762⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4899,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1046 u22 22),(R Z5408 u26 26),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2245,(R Z6762 u116 116),Z2245,Z2245⟩,Z3322⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R Z5048 u14 14),(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨(R u32 (R u28 Z1401 28) 32),Z5766,(R u32 (R u28 Z1401 28) 32),(R u32 (R u28 Z1401 28) 32)⟩,⟨Z2432,(R (R (R Z7459 u16 16) u31 31) u116 116),Z2432,Z2432⟩,Z3793⟩,⟨⟨Z590,Z5174,Z590,Z590⟩,⟨(R u100 Z1846 100),Z6014,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2658,(R Z7849 u116 116),Z2658,Z2658⟩,Z4334⟩,⟨⟨(R Z859 u89 89),(R Z5293 u22 22),(R Z859 u89 89),(R Z859 u89 89)⟩,⟨(R u104 (R u100 Z2062 100) 104),(R Z6346 u16 16),(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,(R u57 Z2940 57),(R Z4782 u22 22)⟩⟩,⟨⟨⟨(R u100 Z185 100),(R (R Z4928 u14 14) u22 22),(R u100 Z185 100),(R u100 Z185 100)⟩,⟨Z1105,Z5477,Z1105,Z1105⟩,⟨(R u100 Z2276 100),(R (R Z6837 u24 24) u116 116),(R u100 Z2276 100),(R u100 Z2276 100)⟩,Z3428⟩,⟨⟨(R u74 Z477 74),(R Z5081 u26 26),(R u74 Z477 74),(R u74 Z477 74)⟩,⟨(R (R Z1604 u96 96) u127 127),Z5792,(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨(R u104 Z2485 104),(R Z7601 u31 31),(R u104 Z2485 104),(R u104 Z2485 104)⟩,Z3858⟩,⟨⟨(R Z647 u69 69),(R (R Z5198 u22 22) u26 26),(R Z647 u69 69),(R Z647 u69 69)⟩,⟨Z1899,Z6070,Z1899,Z1899⟩,Z2681,Z4614⟩,⟨⟨Z909,(R Z5320 u26 26),Z909,Z909⟩,⟨(R u57 Z2095 57),Z6424,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u126 (R u121 Z2998 121) 126),Z4805⟩⟩,⟨⟨⟨Z291,(R (R Z4949 u14 14) u26 26),Z291,Z291⟩,⟨(R u71 Z1167 71),(R Z5552 u29 29),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2318 u46 46) u61 61),(R (R Z7193 u16 16) u31 31),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3672⟩,⟨⟨Z493,(R Z5108 u29 29),Z493,Z493⟩,⟨Z1712,Z5820,Z1712,Z1712⟩,⟨(R u121 Z2535 121),(R Z7727 u24 24),(R u121 Z2535 121),(R u121 Z2535 121)⟩,(R Z3982 u22 22)⟩,⟨⟨(R u71 Z736 71),(R (R Z5225 u22 22) u29 29),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),Z6212,(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,(R Z2769 u118 118),(R Z4741 u14 14)⟩,⟨⟨Z952,(R Z5370 u26 26),Z952,Z952⟩,⟨Z2163,(R Z6524 u24 24),Z2163,Z2163⟩,(R u121 Z3060 121),Z4861⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z4866,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z966,(R Z5376 u26 26),Z966,Z966⟩,⟨(R u74 Z2177 74),(R Z6576 u31 31),(R u74 Z2177 74),(R u74 Z2177 74)⟩,(R (R Z3092 u58 58) u64 64)⟩,⟨⟨(R Z297 u69 69),(R Z4959 u14 14),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u71 Z1175 71),(R Z5575 u29 29),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2334,(R Z7201 u16 16),Z2334,Z2334⟩,Z3710⟩,⟨⟨Z520,Z5141,Z520,Z520⟩,⟨Z1743,Z5832,Z1743,Z1743⟩,⟨(R u121 Z2547 121),(R (R Z7732 u24 24) u116 116),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z4022⟩,⟨⟨(R u71 Z746 71),(R (R Z5232 u22 22) u29 29),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u104 Z1952 104),(R Z6236 u16 16),(R u104 Z1952 104),(R u104 Z1952 104)⟩,(R u63 Z2827 63),(R Z4748 u14 14)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4885,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z999,(R Z5394 u26 26),Z999,Z999⟩,⟨Z2230,Z6672,Z2230,Z2230⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z5017 u14 14),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨Z1384,Z5745,Z1384,Z1384⟩,⟨(R u126 Z2393 126),Z7373,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3762⟩,⟨⟨Z555,Z5161,Z555,Z555⟩,⟨(R Z1790 u36 36),Z5866,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2619,(R (R Z7796 u31 31) u116 116),Z2619,Z2619⟩,(R Z4254 u26 26)⟩,⟨⟨(R Z809 u96 96),(R Z5278 u22 22),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨(R u104 (R u71 Z2013 71) 104),(R (R Z6308 u16 16) u24 24),(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,Z2878,(R (R Z4768 u22 22) u26 26)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4912 u14 14),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1054,(R Z5415 u26 26),Z1054,Z1054⟩,⟨Z2254,(R (R Z6791 u16 16) u116 116),Z2254,Z2254⟩,Z3351⟩,⟨⟨(R u74 (R u65 Z418 65) 74),(R (R Z5059 u22 22) u29 29),(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,⟨(R u32 (R u28 Z1413 28) 32),Z5774,(R u32 (R u28 Z1413 28) 32),(R u32 (R u28 Z1413 28) 32)⟩,⟨(R Z2450 u127 127),(R (R Z7486 u16 16) u116 116),(R Z2450 u127 127),(R Z2450 u127 127)⟩,Z3806⟩,⟨⟨(R Z625 u29 29),Z5180,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u104 (R u100 Z1855 100) 104),Z6026,(R u104 (R u100 Z1855 100) 104),(R u104 (R u100 Z1855 100) 104)⟩,(R Z2663 u116 116),Z4526⟩,⟨⟨Z895,(R Z5300 u22 22),Z895,Z895⟩,⟨(R u104 Z2070 104),(R Z6368 u31 31),(R u104 Z2070 104),(R u104 Z2070 104)⟩,(R u121 Z2952 121),(R Z4790 u26 26)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4935 u14 14) u22 22),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1126 u94 94) u118 118),Z5491,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u100 Z2282 100),Z6868,(R u100 Z2282 100),(R u100 Z2282 100)⟩,Z3505⟩,⟨⟨(R u74 Z482 74),(R Z5086 u26 26),(R u74 Z482 74),(R u74 Z482 74)⟩,⟨(R u1 Z1672 1),Z5799,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2493,Z7615,Z2493,Z2493⟩,Z3863⟩,⟨⟨Z680,(R (R Z5203 u22 22) u26 26),Z680,Z680⟩,⟨Z1908,Z6090,Z1908,Z1908⟩,Z2735,Z4654⟩,⟨⟨Z915,(R Z5325 u26 26),Z915,Z915⟩,⟨(R u121 Z2121 121),(R Z6452 u24 24),(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u63 (R u57 Z3029 57) 63),Z4810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4871,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z970,(R Z5380 u26 26),Z970,Z970⟩,⟨Z2194,(R (R Z6596 u31 31) u116 116),Z2194,Z2194⟩,(R Z3120 u92 92)⟩,⟨⟨(R u7 Z306 7),(R Z4963 u14 14),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1220,Z5710,Z1220,Z1220⟩,⟨Z2344,(R Z7241 u24 24),Z2344,Z2344⟩,Z3719⟩,⟨⟨Z526,Z5148,Z526,Z526⟩,⟨(R u100 Z1750 100),Z5841,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2556,(R Z7775 u31 31),Z2556,Z2556⟩,(R Z4062 u14 14)⟩,⟨⟨Z754,(R Z5262 u22 22),Z754,Z754⟩,⟨Z1968,(R Z6260 u31 31),Z1968,Z1968⟩,Z2852,Z4753⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4890,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1018 u92 92) u116 116),(R Z5399 u26 26),(R (R Z1018 u92 92) u116 116),(R (R Z1018 u92 92) u116 116)⟩,⟨Z2237,Z6700,Z2237,Z2237⟩,(R u126 Z3301 126)⟩,⟨⟨(R u71 Z362 71),(R Z5029 u14 14),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R Z1388 u89 89) u92 92),Z5755,(R (R Z1388 u89 89) u92 92),(R (R Z1388 u89 89) u92 92)⟩,⟨Z2402,(R Z7420 u16 16),Z2402,Z2402⟩,Z3778⟩,⟨⟨(R u74 Z574 74),Z5166,(R u74 Z574 74),(R u74 Z574 74)⟩,⟨(R u100 Z1794 100),(R Z5972 u16 16),(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨Z2634,(R Z7817 u116 116),Z2634,Z2634⟩,(R Z4286 u26 26)⟩,⟨⟨(R u1 Z823 1),(R Z5283 u22 22),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u71 Z2021 71),(R Z6324 u16 16),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R (R (R (R Z2904 u24 24) u40 40) u54 54) u64 64),(R Z4775 u22 22)⟩⟩,⟨⟨⟨Z162,(R Z4918 u14 14),Z162,Z162⟩,⟨Z1067,Z5464,Z1067,Z1067⟩,⟨Z2269,(R Z6807 u24 24),Z2269,Z2269⟩,Z3375⟩,⟨⟨(R u65 Z431 65),(R Z5071 u22 22),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1496 u89 89) u94 94),Z5779,(R (R Z1496 u89 89) u94 94),(R (R Z1496 u89 89) u94 94)⟩,⟨Z2454,(R (R Z7520 u24 24) u116 116),Z2454,Z2454⟩,Z3826⟩,⟨⟨Z631,Z5185,Z631,Z631⟩,⟨(R (R u100 Z1868 100) u116 116),Z6046,(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,Z2668,Z4570⟩,⟨⟨Z902,(R Z5307 u22 22),Z902,Z902⟩,⟨(R u104 (R u100 Z2074 100) 104),(R Z6394 u116 116),(R u104 (R u100 Z2074 100) 104),(R u104 (R u100 Z2074 100) 104)⟩,(R u121 Z2958 121),(R Z4794 u26 26)⟩⟩,⟨⟨⟨(R (R Z268 u14 14) u22 22),(R (R Z4942 u14 14) u26 26),(R (R Z268 u14 14) u22 22),(R (R Z268 u14 14) u22 22)⟩,⟨(R u7 Z1141 7),Z5501,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u100 Z2286 100),Z6926,(R u100 Z2286 100),(R u100 Z2286 100)⟩,Z3645⟩,⟨⟨(R u74 Z486 74),Z5094,(R u74 Z486 74),(R u74 Z486 74)⟩,⟨(R u65 Z1695 65),Z5807,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2499,Z7631,Z2499,Z2499⟩,Z3880⟩,⟨⟨(R u74 Z691 74),(R (R Z5208 u22 22) u29 29),(R u74 Z691 74),(R u74 Z691 74)⟩,⟨(R Z1919 u69 69),(R Z6174 u16 16),(R Z1919 u69 69),(R Z1919 u69 69)⟩,(R (R Z2744 u54 54) u61 61),Z4694⟩,⟨⟨Z940,(R (R Z5334 u26 26) u29 29),Z940,Z940⟩,⟨(R u121 Z2128 121),Z6484,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u57 Z3033 57),(R Z4820 u29 29)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4876,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u28 Z978 28),(R Z5385 u26 26),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z2210,Z6614,Z2210,Z2210⟩,(R u126 (R u121 Z3156 121) 126)⟩,⟨⟨(R u71 Z321 71),(R (R Z4973 u14 14) u29 29),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1229 u96 96),Z5723,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u126 Z2377 126),(R Z7258 u31 31),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3737⟩,⟨⟨Z535,Z5152,Z535,Z535⟩,⟨(R u100 Z1754 100),Z5847,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z7781 u31 31),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,(R Z4114 u14 14)⟩,⟨⟨Z795,(R Z5269 u22 22),Z795,Z795⟩,⟨(R u7 Z1992 7),(R Z6288 u116 116),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z2858,Z4759⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z4895,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R (R Z1022 u92 92) u116 116),(R Z5404 u26 26),(R (R Z1022 u92 92) u116 116),(R (R Z1022 u92 92) u116 116)⟩,⟨Z2241,(R Z6712 u116 116),Z2241,Z2241⟩,Z3318⟩,⟨⟨(R u71 Z366 71),(R Z5042 u14 14),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1393 u89 89),Z5759,(R Z1393 u89 89),(R Z1393 u89 89)⟩,⟨Z2428,(R (R (R Z7442 u16 16) u24 24) u116 116),Z2428,Z2428⟩,Z3786⟩,⟨⟨(R u74 Z583 74),Z5170,(R u74 Z583 74),(R u74 Z583 74)⟩,⟨Z1805,(R Z5996 u31 31),Z1805,Z1805⟩,⟨Z2655,Z7837,Z2655,Z2655⟩,(R Z4302 u26 26)⟩,⟨⟨(R u65 Z849 65),(R Z5289 u22 22),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u104 Z2058 104),(R Z6336 u16 16),(R u104 Z2058 104),(R u104 Z2058 104)⟩,(R u104 Z2924 104),(R Z4779 u22 22)⟩⟩,⟨⟨⟨(R u100 Z182 100),(R (R (R Z4923 u14 14) u22 22) u29 29),(R u100 Z182 100),(R u100 Z182 100)⟩,⟨(R Z1074 u69 69),Z5470,(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R u100 Z2273 100),Z6817,(R u100 Z2273 100),(R u100 Z2273 100)⟩,Z3422⟩,⟨⟨(R u74 Z472 74),(R Z5078 u26 26),(R u74 Z472 74),(R u74 Z472 74)⟩,⟨(R (R Z1601 u96 96) u127 127),Z5786,(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,⟨(R (R (R Z2479 u16 16) u40 40) u64 64),(R Z7584 u24 24),(R (R (R Z2479 u16 16) u40 40) u64 64),(R (R (R Z2479 u16 16) u40 40) u64 64)⟩,Z3830⟩,⟨⟨Z641,(R (R Z5193 u22 22) u26 26),Z641,Z641⟩,⟨Z1894,(R Z6060 u24 24),Z1894,Z1894⟩,Z2675,Z4594⟩,⟨⟨Z906,(R Z5317 u26 26),Z906,Z906⟩,⟨Z2083,(R Z6416 u31 31),Z2083,Z2083⟩,(R u126 (R u121 Z2992 121) 126),Z4802⟩⟩,⟨⟨⟨Z288,(R (R Z4946 u14 14) u26 26),Z288,Z288⟩,⟨(R u71 Z1161 71),(R Z5544 u29 29),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2295,(R Z7177 u24 24),Z2295,Z2295⟩,Z3665⟩,⟨⟨(R u74 Z490 74),Z5099,(R u74 Z490 74),(R u74 Z490 74)⟩,⟨(R u65 Z1703 65),Z5814,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 Z2509 57),(R (R Z7702 u24 24) u31 31),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3884⟩,⟨⟨(R u7 Z716 7),(R Z5216 u22 22),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1923 u69 69),(R Z6200 u31 31),(R Z1923 u69 69),(R Z1923 u69 69)⟩,Z2764,(R Z4733 u14 14)⟩,⟨⟨Z947,(R (R Z5338 u26 26) u29 29),Z947,Z947⟩,⟨(R (R (R Z2159 u10 10) u46 46) u58 58),(R Z6508 u24 24),(R (R (R Z2159 u10 10) u46 46) u58 58),(R (R (R Z2159 u10 10) u46 46) u58 58)⟩,(R u121 Z3048 121),Z4855⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4880,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u28 Z985 28),(R Z5390 u26 26),(R u28 Z985 28),(R u28 Z985 28)⟩,⟨Z2219,(R Z6646 u116 116),Z2219,Z2219⟩,(R u126 Z3200 126)⟩,⟨⟨(R u71 Z329 71),(R (R Z4977 u14 14) u29 29),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1234 u96 96),Z5740,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R u126 Z2386 126),Z7268,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3758⟩,⟨⟨Z543,Z5157,Z543,Z543⟩,⟨Z1765,Z5855,Z1765,Z1765⟩,⟨(R (R Z2608 u116 116) u118 118),(R Z7791 u31 31),(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩,Z4182⟩,⟨⟨(R Z805 u96 96),(R Z5273 u22 22),(R Z805 u96 96),(R Z805 u96 96)⟩,⟨(R u7 Z1997 7),(R Z6298 u16 16),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R Z2873 u127 127),Z4763⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4901,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1049 u29 29),(R Z5409 u26 26),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z2246,Z6772,Z2246,Z2246⟩,Z3323⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R Z5049 u14 14),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R u28 Z1403 28),Z5768,(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨Z2434,(R (R Z7460 u16 16) u31 31),Z2434,Z2434⟩,Z3794⟩,⟨⟨(R Z597 u92 92),Z5175,(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R u100 Z1848 100),Z6016,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2659,Z7850,Z2659,Z2659⟩,Z4342⟩,⟨⟨Z864,(R Z5294 u22 22),Z864,Z864⟩,⟨(R u104 Z2064 104),(R Z6348 u16 16),(R u104 Z2064 104),(R u104 Z2064 104)⟩,(R u57 Z2945 57),(R Z4784 u26 26)⟩⟩,⟨⟨⟨(R u100 Z186 100),(R (R Z4931 u14 14) u22 22),(R u100 Z186 100),(R u100 Z186 100)⟩,⟨Z1108,Z5478,Z1108,Z1108⟩,⟨(R u100 Z2277 100),(R Z6838 u24 24),(R u100 Z2277 100),(R u100 Z2277 100)⟩,Z3443⟩,⟨⟨(R u74 Z478 74),(R Z5082 u26 26),(R u74 Z478 74),(R u74 Z478 74)⟩,⟨(R Z1605 u127 127),Z5793,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2487,(R Z7602 u31 31),Z2487,Z2487⟩,Z3859⟩,⟨⟨(R Z649 u69 69),(R (R Z5199 u22 22) u26 26),(R Z649 u69 69),(R Z649 u69 69)⟩,⟨Z1900,Z6074,Z1900,Z1900⟩,Z2684,Z4622⟩,⟨⟨Z910,(R Z5321 u26 26),Z910,Z910⟩,⟨(R u121 Z2112 121),Z6428,(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3018,Z4806⟩⟩,⟨⟨⟨Z293,(R (R Z4950 u14 14) u26 26),Z293,Z293⟩,⟨(R u71 Z1169 71),(R Z5559 u29 29),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z7195 u16 16),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3675⟩,⟨⟨Z503,(R Z5111 u29 29),Z503,Z503⟩,⟨Z1729,Z5821,Z1729,Z1729⟩,⟨(R u121 Z2538 121),(R (R Z7728 u24 24) u116 116),(R u121 Z2538 121),(R u121 Z2538 121)⟩,(R Z3986 u26 26)⟩,⟨⟨(R u71 Z739 71),(R (R Z5228 u22 22) u29 29),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),Z6224,(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,(R Z2770 u118 118),(R Z4742 u14 14)⟩,⟨⟨Z954,(R Z5371 u26 26),Z954,Z954⟩,⟨Z2164,(R (R Z6526 u24 24) u116 116),Z2164,Z2164⟩,(R Z3069 u127 127),Z4862⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31892 ok31892)
