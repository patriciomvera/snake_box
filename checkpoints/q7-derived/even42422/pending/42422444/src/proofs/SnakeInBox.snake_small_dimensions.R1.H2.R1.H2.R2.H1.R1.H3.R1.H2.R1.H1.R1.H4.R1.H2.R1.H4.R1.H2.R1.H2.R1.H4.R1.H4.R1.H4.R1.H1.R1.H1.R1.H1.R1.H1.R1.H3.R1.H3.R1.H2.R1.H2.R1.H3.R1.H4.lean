import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1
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
private def s31737 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9060401163) (lf 57349) (lf 57349)) (node (lf 95668720124038) (lf 954868679890862144) (lf 95668720124038) (lf 95668720124038)) (node (lf 44535120437257) (lf 7453205256490795139080) (lf 44535120437257) (lf 44535120437257)) (node (lf 1007699) (lf 828759099599880230) (lf 1007699) (lf 1007699))) (node (node (lf 109960357789828) (lf 1026930675263766600) (lf 109960357789828) (lf 109960357789828)) (node (lf 4228243495) (lf 1117009263874326612) (lf 4228243495) (lf 4228243495)) (node (lf 1728595) (lf 6272559594774731063308) (lf 1728595) (lf 1728595)) (node (lf 140203773386943) (lf 8560262136579375169606) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 12013707411) (lf 1053947873035026456) (lf 12013707411) (lf 12013707411)) (node (lf 9076653868811560468630) (lf 1103469879568367636) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122610245066955) (lf 6494001592850987663380) (lf 122610245066955) (lf 122610245066955)) (lf 3457321)) (node (node (lf 2214846487) (lf 8634031084182186917932) (lf 2214846487) (lf 2214846487)) (node (lf 869299194036617376) (lf 122058139721822) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 65427854647335) (lf 747682205907861530) (lf 65427854647335) (lf 65427854647335)) (lf 3424599))) (node (node (node (lf 1597573) (lf 136348502523928) (lf 1597573) (lf 1597573)) (node (lf 1333122667527847944) (lf 8634103152771341254720) (lf 1333122667527847944) (lf 1333122667527847944)) (node (lf 119310502109321) (lf 6494001586253917896712) (lf 119310502109321) (lf 119310502109321)) (node (lf 1108019663920054450) (lf 8560181054193896308774) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 11610988677) (lf 1117009264881107028) (lf 11610988677) (lf 11610988677)) (node (lf 11215908654132681342992) (lf 1144042956669141078) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 12544200349672429731908) (lf 828747003226963980) (lf 12544200349672429731908) (lf 12544200349672429731908)) (lf 3547567)) (node (node (lf 116558232961156) (lf 1144030862041055256) (lf 116558232961156) (lf 116558232961156)) (node (lf 104466222563498) (lf 101165137092630) (lf 104466222563498) (lf 104466222563498)) (node (lf 12913288357382309134366) (lf 1044936278552674324) (lf 12913288357382309134366) (lf 12913288357382309134366)) (lf 3473717)) (node (node (lf 12819095703) (lf 1053936877919060012) (lf 12819095703) (lf 12819095703)) (node (lf 15235375299) (lf 5903588682303826657288) (lf 15235375299) (lf 15235375299)) (node (lf 16712016101) (lf 8781650062872800903194) (lf 16712016101) (lf 16712016101)) (lf 3391845))) (node (node (node (lf 4630618117) (lf 864791193073483830) (lf 4630618117) (lf 4630618117)) (node (lf 26941055131661) (lf 1117002666804428872) (lf 26941055131661) (lf 26941055131661)) (node (lf 15772246211) (lf 882806691161735176) (lf 15772246211) (lf 15772246211)) (node (lf 16712130743) (lf 909831590682116158) (lf 16712130743) (lf 16712130743))) (node (node (lf 1302663) (lf 125351171489803) (lf 1302663) (lf 1302663)) (node (lf 3422855189) (lf 1103463281693196296) (lf 3422855189) (lf 3422855189)) (node (lf 52232641372183) (lf 828753600296828940) (lf 52232641372183) (lf 52232641372183)) (lf 3293455)) (node (node (lf 18143619768341) (lf 1117021358502264856) (lf 18143619768341) (lf 18143619768341)) (node (lf 12953575599) (lf 1103475378200330276) (lf 12953575599) (lf 12953575599)) (node (lf 6913040483) (lf 7305631311597431685142) (lf 6913040483) (lf 6913040483)) (lf 3522881)) (node (node (lf 11476967587) (lf 954863182332723254) (lf 11476967587) (lf 11476967587)) (node (lf 125908377215173) (lf 7453151213295266594824) (lf 125908377215173) (lf 125908377215173)) (node (lf 130857656139978) (lf 7305766425083811184672) (lf 130857656139978) (lf 130857656139978)) (lf 3285391))) (node (node (node (lf 73735) (lf 1026926274868150283) (lf 73735) (lf 73735)) (node (lf 97318390243469) (lf 9372062992111659581512) (lf 97318390243469) (lf 97318390243469)) (node (lf 6375989323) (lf 7453376393276635529224) (lf 6375989323) (lf 6375989323)) (node (lf 1007707) (lf 1071978769453793374) (lf 1007707) (lf 1007707))) (node (node (lf 5436219409) (lf 1053936877918584856) (lf 5436219409) (lf 5436219409)) (node (lf 105015777091751) (lf 1103503963624030216) (lf 105015777091751) (lf 105015777091751)) (node (lf 12691760790363645214744) (lf 828747003763834900) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 3326235)) (node (node (lf 14698111123) (lf 864785693300752428) (lf 14698111123) (lf 14698111123)) (node (lf 1441187619047604256) (lf 1071947979034574886) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 13134568226422340206628) (lf 101165136740374) (lf 13134568226422340206628) (lf 13134568226422340206628)) (lf 3244363)) (node (node (lf 6778298373) (lf 8634103147273783115830) (lf 6778298373) (lf 6778298373)) (node (lf 109964519030918) (lf 5903651732698609958920) (lf 109964519030918) (lf 109964519030918)) (node (lf 17114718415) (lf 8560081973902582349860) (lf 17114718415) (lf 17114718415)) (lf 3187075)))) (node (node (node (node (lf 548871) (lf 100059182202891) (lf 548871) (lf 548871)) (node (lf 3288653861) (lf 9150539929242110165056) (lf 3288653861) (lf 3288653861)) (node (lf 57730333810761) (lf 6125057697579801018376) (lf 57730333810761) (lf 57730333810761)) (node (lf 679987) (lf 855785095410728998) (lf 679987) (lf 679987))) (node (node (lf 106507) (lf 1117002667811340360) (lf 106507) (lf 106507)) (node (lf 11879702695) (lf 9372062998708729348180) (lf 11879702695) (lf 11879702695)) (node (lf 6107619411) (lf 7231790286609372577804) (lf 6107619411) (lf 6107619411)) (lf 140203706269886)) (node (node (lf 14161207443) (lf 981894675969933336) (lf 14161207443) (lf 14161207443)) (node (lf 136352328261814) (lf 1103475377126588436) (lf 136352328261814) (lf 136352328261814)) (node (lf 122060489244874) (lf 7969741118750436147220) (lf 122060489244874) (lf 122060489244874)) (lf 3326251)) (node (node (lf 4228112411) (lf 1026915279752052780) (lf 4228112411) (lf 4228112411)) (node (lf 5570601027) (lf 134703328395332) (lf 5570601027) (lf 5570601027)) (node (lf 1908841) (lf 7453250302382673575962) (lf 1908841) (lf 1908841)) (lf 3342681))) (node (node (node (lf 1204363) (lf 900814488306286599) (lf 1204363) (lf 1204363)) (node (lf 90068884478223274941366282) (lf 9372062987713613070400) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 972888033719779464) (lf 7969741112153366380552) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 2023543) (lf 828759099868315690) (lf 2023543) (lf 2023543))) (node (node (lf 385035) (lf 9060532310) (lf 385035) (lf 385035)) (node (lf 12953460909) (lf 9371972930014716657754) (lf 12953460909) (lf 12953460909)) (node (lf 12544200349672429617172) (lf 8781343810401557757964) (lf 12544200349672429617172) (lf 12544200349672429617172)) (lf 3227913)) (node (node (lf 1237015) (lf 128649974693912) (lf 1237015) (lf 1237015)) (node (lf 104465551409306) (lf 1103509462121775126) (lf 104465551409306) (lf 104465551409306)) (node (lf 14967070879) (lf 8560172037099036901396) (lf 14967070879) (lf 14967070879)) (lf 3424567)) (node (node (lf 4362346527) (lf 7822284278442500816950) (lf 4362346527) (lf 4362346527)) (node (lf 55531042054213) (lf 7305541231908302716936) (lf 55531042054213) (lf 55531042054213)) (node (lf 136355080077512) (lf 6494001599448057430048) (lf 136355080077512) (lf 136355080077512)) (lf 3539301))) (node (node (node (lf 9463472261) (lf 100064618528822) (lf 9463472261) (lf 9463472261)) (node (lf 59926672416781) (lf 8634058121173113978952) (lf 59926672416781) (lf 59926672416781)) (node (lf 13624713357) (lf 972878683709308936) (lf 13624713357) (lf 13624713357)) (node (lf 206716307161192) (lf 107764488208452) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 1695903) (lf 1144039658134208523) (lf 1695903) (lf 1695903)) (node (lf 20669825044) (lf 1103469878763061256) (lf 20669825044) (lf 20669825044)) (node (lf 103367511432038389123694614) (lf 101164465651724) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 3227927)) (node (node (lf 48930482233367) (lf 819749695953223724) (lf 48930482233367) (lf 48930482233367)) (node (lf 140200686117039) (lf 1103489671851704356) (lf 140200686117039) (lf 140200686117039)) (node (lf 6913024067) (lf 6493992586751244533782) (lf 6913024067) (lf 6913024067)) (lf 3227973)) (node (node (lf 12013854883) (lf 9150539923744552026166) (lf 12013854883) (lf 12013854883)) (node (lf 125908377182341) (lf 8559955857719852957704) (lf 125908377182341) (lf 125908377182341)) (node (lf 7315742821) (lf 828753601907441700) (lf 7315742821) (lf 7315742821)) (lf 3359091))) (node (node (node (lf 1122439) (lf 1116998269764829248) (lf 1122439) (lf 1122439)) (node (lf 792728653582860428) (lf 1053958868151484500) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 7449862223) (lf 7969903241739952013320) (lf 7449862223) (lf 7449862223)) (node (lf 208915397443676) (lf 7969876249829001691198) (lf 208915397443676) (lf 208915397443676))) (node (node (lf 10805715081) (lf 900819985864507416) (lf 10805715081) (lf 10805715081)) (node (lf 135802102669479) (lf 666609718919331852) (lf 135802102669479) (lf 135802102669479)) (node (lf 136903762026697) (lf 828750302298767380) (lf 136903762026697) (lf 136903762026697)) (lf 3473693)) (node (node (lf 1812111373) (lf 7822320301741961707564) (lf 1812111373) (lf 1812111373)) (node (lf 106115691421881) (lf 134701583564842) (lf 106115691421881) (lf 106115691421881)) (node (lf 128108474425541) (lf 882787995705966614) (lf 128108474425541) (lf 128108474425541)) (lf 3211601)) (node (node (lf 125355869642914) (lf 1116992771199909942) (lf 125355869642914) (lf 125355869642914)) (node (lf 44535120453701) (lf 7305604282303086018568) (lf 44535120453701) (lf 44535120453701)) (node (lf 1144045712696787118) (lf 101166076264484) (lf 1144045712696787118) (lf 1144045712696787118)) (lf 3416479)))) (node (node (node (node (lf 286739) (lf 116557292929048) (lf 286739) (lf 286739)) (node (lf 7046832167) (lf 105559962075200) (lf 7046832167) (lf 7046832167)) (node (lf 99135754527527676485861384) (lf 7010501413119470108680) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 2007251) (lf 101166210482214) (lf 2007251) (lf 2007251))) (node (node (lf 1155211) (lf 116557292945492) (lf 1155211) (lf 1155211)) (node (lf 12819226795) (lf 1144034160575987798) (lf 12819226795) (lf 12819226795)) (node (lf 14698586323) (lf 7969660049559096819724) (lf 14698586323) (lf 14698586323)) (lf 3227907)) (node (node (lf 1220629) (lf 1117002666804314136) (lf 1220629) (lf 1220629)) (node (lf 12819341491) (lf 1103489670777962516) (lf 12819341491) (lf 12819341491)) (node (lf 999919527894007962) (lf 7305703368091958116372) (lf 999919527894007962) (lf 999919527894007962)) (lf 3457325)) (node (node (lf 6375858207) (lf 981879283612598316) (lf 6375858207) (lf 6375858207)) (node (lf 13356277955) (lf 1103500669249847366) (lf 13356277955) (lf 13356277955)) (node (lf 66527500755017) (lf 8781442897289941483546) (lf 66527500755017) (lf 66527500755017)) (lf 3473755))) (node (node (node (lf 1597587) (lf 954857688062918700) (lf 1597587) (lf 1597587)) (node (lf 11611234467) (lf 954873079011115080) (lf 11611234467) (lf 11611234467)) (node (lf 1663051) (lf 8781415865796572561416) (lf 1663051) (lf 1663051)) (node (lf 8121147447) (lf 909828291610361904) (lf 8121147447) (lf 8121147447))) (node (node (lf 81605370723245044590002182) (lf 139647037456470) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1466419) (lf 9371999951612480929882) (lf 1466419) (lf 1466419)) (node (lf 1098997070630109380) (lf 6125057699778824273932) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 3195149)) (node (node (lf 84023517438318590189256710) (lf 119853613269016) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1564735) (lf 747685507328426016) (lf 1564735) (lf 1564735)) (node (lf 1144036915530023070) (lf 8191246162823429537812) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3309887)) (node (node (lf 12953329809) (lf 7822320307239519846454) (lf 12953329809) (lf 12953329809)) (node (lf 11953940565910847266820) (lf 5903624711100845686792) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 109412288176133265261609002) (lf 7305676353091263610912) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3457383))) (node (node (node (lf 10000375941) (lf 1053942377691824182) (lf 10000375941) (lf 10000375941)) (node (lf 11068532857727317475340) (lf 8634103157169387765832) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 13557596300) (lf 7305766411889671651336) (lf 13557596300) (lf 13557596300)) (node (lf 136905775325369) (lf 972886383511928902) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1140957193) (lf 1117021358502264843) (lf 1140957193) (lf 1140957193)) (node (lf 34638307581975) (lf 1103475376321282056) (lf 34638307581975) (lf 34638307581975)) (node (lf 48934106603545) (lf 6124994653782087483412) (lf 48934106603545) (lf 48934106603545)) (lf 3408153)) (node (node (lf 48929945329673) (lf 8633895976193365557292) (lf 48929945329673) (lf 48929945329673)) (node (lf 17114325175) (lf 1103503965503078436) (lf 17114325175) (lf 17114325175)) (node (lf 15369789603) (lf 828753600967917590) (lf 15369789603) (lf 15369789603)) (lf 3211591)) (node (node (lf 8338730055520019054755) (lf 100062403936310) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 47834058006599) (lf 6124994647185017716744) (lf 47834058006599) (lf 47834058006599)) (node (lf 69826438324327) (lf 8560036937906308562980) (lf 69826438324327) (lf 69826438324327)) (lf 3252619))) (node (node (node (lf 1122313) (lf 954873081225707592) (lf 1122313) (lf 1122313)) (node (lf 1433647) (lf 8634058127770183745620) (lf 1433647) (lf 1433647)) (node (lf 14966972615) (lf 8191327221019652587528) (lf 14966972615) (lf 14966972615)) (node (lf 69826438225983) (lf 891820483728162884) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1204243) (lf 1026920777309929496) (lf 1204243) (lf 1204243)) (node (lf 135802505322663) (lf 1103475376589717516) (lf 135802505322663) (lf 135802505322663)) (node (lf 51133398212635) (lf 8560009907512451268628) (lf 51133398212635) (lf 51133398212635)) (lf 3244321)) (node (node (lf 6241296397) (lf 900814490319781932) (lf 6241296397) (lf 6241296397)) (node (lf 106115691323553) (lf 1103500667773452336) (lf 106115691323553) (lf 106115691323553)) (node (lf 1099005867797004452) (lf 6125039693076896153626) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 3375445)) (node (node (lf 125355869642884) (lf 7822320312737077985344) (lf 125355869642884) (lf 125355869642884)) (node (lf 48933703852103) (lf 8559982879317617229832) (lf 48933703852103) (lf 48933703852103)) (node (lf 1949872) (lf 882795692287361060) (lf 1949872) (lf 1949872)) (lf 3539325)))) (node (node (node (node (lf 1106053) (lf 5771558923) (lf 1106053) (lf 1106053)) (node (lf 7046733833) (lf 981890278728876096) (lf 7046733833) (lf 7046733833)) (node (lf 128107668906183) (lf 738665111048454152) (lf 128107668906183) (lf 128107668906183)) (node (lf 2023603) (lf 1071957877524906022) (lf 2023603) (lf 2023603))) (node (node (lf 1155085) (lf 116557293076564) (lf 1155085) (lf 1155085)) (node (lf 16040583343) (lf 128649974825046) (lf 16040583343) (lf 16040583343)) (node (lf 14698569875) (lf 5682272791614206427148) (lf 14698569875) (lf 14698569875)) (lf 3326211)) (node (node (lf 5704458261) (lf 1026937269984591896) (lf 5704458261) (lf 5704458261)) (node (lf 12684976283) (lf 1103469879702585366) (lf 12684976283) (lf 12684976283)) (node (lf 1826911) (lf 891813891221798932) (lf 1826911) (lf 1826911)) (lf 3326257)) (node (node (lf 14966595743) (lf 1026915279886385196) (lf 14966595743) (lf 14966595743)) (node (lf 13624729795) (lf 134704670638160) (lf 13624729795) (lf 13624729795)) (node (lf 8121032805) (lf 101165405175834) (lf 8121032805) (lf 8121032805)) (lf 3318163))) (node (node (node (lf 1409359877) (lf 1026915279751708683) (lf 1409359877) (lf 1409359877)) (node (lf 15771984035) (lf 981894675970048072) (lf 15771984035) (lf 15771984035)) (node (lf 99740291233317385788735498) (lf 792708306576998408) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7986798679) (lf 8560181059691454447664) (lf 7986798679) (lf 7986798679))) (node (node (lf 1433745) (lf 1053962166686400523) (lf 1433745) (lf 1433745)) (node (lf 1499315) (lf 9150639028225121796196) (lf 1499315) (lf 1499315)) (node (lf 52232775721031) (lf 7305649320498383061004) (lf 52232775721031) (lf 52232775721031)) (lf 3162383)) (node (node (lf 86871553228934) (lf 1053967664244621336) (lf 86871553228934) (lf 86871553228934)) (node (lf 11732696719620923834398) (lf 891800695404544032) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 1818784) (lf 1044916484390387732) (lf 1818784) (lf 1818784)) (lf 3408193)) (node (node (lf 2886000675) (lf 900819987877920822) (lf 2886000675) (lf 2886000675)) (node (lf 125908377182403) (lf 828743704423596040) (lf 125908377182403) (lf 125908377182403)) (node (lf 131407411962059) (lf 891813892027105312) (lf 131407411962059) (lf 131407411962059)) (lf 3441003))) (node (node (node (lf 13221666949) (lf 105558888153099) (lf 13221666949) (lf 13221666949)) (node (lf 97318390292621) (lf 1117002666804559944) (lf 97318390292621) (lf 97318390292621)) (node (lf 5436465223) (lf 7305793433487435923464) (lf 5436465223) (lf 5436465223)) (node (lf 1121531563521802424) (lf 111063023091786) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 3288473609) (lf 94563771711512) (lf 3288473609) (lf 3288473609)) (node (lf 11437512784544503578646) (lf 1103489669972656136) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 66526426865737) (lf 675621313334919188) (lf 66526426865737) (lf 66526426865737)) (lf 3195163)) (node (node (lf 10330573015638421438472) (lf 7822284272944942678060) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 140200551833759) (lf 1103490771497566246) (lf 140200551833759) (lf 140200551833759)) (node (lf 1876069) (lf 7453250300183650320406) (lf 1876069) (lf 1876069)) (lf 3342663)) (node (node (lf 368677) (lf 8634058111277509328950) (lf 368677) (lf 368677)) (node (lf 98531217785703672605851654) (lf 7305586267904576503816) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 110621361574202983892762670) (lf 7305703376888051138596) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (lf 3449251))) (node (node (node (lf 79791760533807327459983364) (lf 981894675969933319) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 7449485359) (lf 8634103163766457532500) (lf 7449485359) (lf 7449485359)) (node (lf 1513254010252492816) (lf 5682263784414951669772) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 14093884496544365527102) (lf 1044942872669454404) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 3422740499) (lf 954868679756480536) (lf 3422740499) (lf 3422740499)) (node (lf 9076653869361651925158) (lf 134699570298892) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 104576584825608357357961242) (lf 7305649324896429572116) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3309863)) (node (node (lf 1279072873453092876) (lf 954857684774584364) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 106115288670369) (lf 108864000188486) (lf 106115288670369) (lf 106115288670369)) (node (lf 61029942616103) (lf 7453223280784909303834) (lf 61029942616103) (lf 61029942616103)) (lf 3490133)) (node (node (lf 6912598055) (lf 900825485436059712) (lf 6912598055) (lf 6912598055)) (node (lf 48933166964745) (lf 6493974564656153624584) (lf 48933166964745) (lf 48933166964745)) (node (lf 974947) (lf 8560181053094384680996) (lf 974947) (lf 974947)) (lf 3441023))))) (node (node (node (node (node (lf 90117) (lf 9060532235) (lf 90117) (lf 90117)) (node (lf 100066766635142) (lf 8412670166292385923136) (lf 100066766635142) (lf 100066766635142)) (node (lf 57730333745221) (lf 720650712538939400) (lf 57730333745221) (lf 57730333745221)) (node (lf 1007667) (lf 7305703377987562766374) (lf 1007667) (lf 1007667))) (node (node (lf 109960827576454) (lf 109960223309896) (lf 109960827576454) (lf 109960827576454)) (node (lf 7449468967) (lf 1144030862041202772) (lf 7449468967) (lf 7449468967)) (node (lf 5839167571) (lf 6493920523659648335884) (lf 5839167571) (lf 5839167571)) (node (lf 140204243271902) (lf 1044953867785797712) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 14161191059) (lf 1116998268757737496) (lf 14161191059) (lf 14161191059)) (node (lf 136902151184567) (lf 1103472078591655956) (lf 136902151184567) (lf 136902151184567)) (node (lf 122610245066907) (lf 828753600833699860) (lf 122610245066907) (lf 122610245066907)) (lf 3522857)) (node (node (lf 4228128799) (lf 9150539918246993887276) (lf 4228128799) (lf 4228128799)) (node (lf 1597507) (lf 134705745166440) (lf 1597507) (lf 1597507)) (node (lf 108203214782563847118798918) (lf 8191102050933888303130) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3490135))) (node (node (node (lf 1204359) (lf 136347495104523) (lf 1204359) (lf 1204359)) (node (lf 1333122667527831560) (lf 9150611986836148224064) (lf 1333122667527831560) (lf 1333122667527831560)) (node (lf 128106595131529) (lf 828753600028393480) (lf 128106595131529) (lf 128106595131529)) (node (lf 2040053) (lf 972868784883367974) (lf 2040053) (lf 2040053))) (node (node (lf 774698310208405636) (lf 1117009263874179083) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11879702701) (lf 1144050653250650198) (lf 11879702701) (lf 11879702701)) (node (lf 12544200349672429731860) (lf 7305604284502109274124) (lf 12544200349672429731860) (lf 12544200349672429731860)) (lf 3383707)) (node (node (lf 14228299922) (lf 119852807929880) (lf 14228299922) (lf 14228299922)) (node (lf 104466222563482) (lf 1103486372377247766) (lf 104466222563482) (lf 104466222563482)) (node (lf 105785658223678075989245982) (lf 1071957876316946452) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3506485)) (node (node (lf 14966579351) (lf 1116987273641771052) (lf 14966579351) (lf 14966579351)) (node (lf 1613893) (lf 6051162634893771505672) (lf 1613893) (lf 1613893)) (node (lf 15638241481) (lf 6125057710773940551712) (lf 15638241481) (lf 15638241481)) (lf 3424613))) (node (node (node (lf 2483200005) (lf 900819990092513334) (lf 2483200005) (lf 2483200005)) (node (lf 24741897609229) (lf 1144024264971305032) (lf 24741897609229) (lf 24741897609229)) (node (lf 15772377291) (lf 891813890416492552) (lf 15772377291) (lf 15772377291)) (node (lf 17114783927) (lf 104465953325118) (lf 17114783927) (lf 17114783927))) (node (node (lf 1433735) (lf 1053967664244621323) (lf 1433735) (lf 1433735)) (node (lf 20669939748) (lf 666607519896076296) (lf 20669939748) (lf 20669939748)) (node (lf 65426780905495) (lf 828755799320117260) (lf 65426780905495) (lf 65426780905495)) (lf 3326223)) (node (node (lf 13745439023113) (lf 7084369473998944649260) (lf 13745439023113) (lf 13745439023113)) (node (lf 12953575583) (lf 1103478676735262756) (lf 12953575583) (lf 12953575583)) (node (lf 7181475939) (lf 7969714098252183502870) (lf 7181475939) (lf 7181475939)) (lf 3547567)) (node (node (lf 12013838499) (lf 8412670160794827784246) (lf 12013838499) (lf 12013838499)) (node (lf 15369674949) (lf 666607517010395144) (lf 15369674949) (lf 15369674949)) (node (lf 130857656139946) (lf 8560181050895361425440) (lf 130857656139946) (lf 130857656139946)) (lf 3309935))) (node (node (node (lf 188423) (lf 105562176798784) (lf 188423) (lf 188423)) (node (lf 103915728511117) (lf 981901273039814740) (lf 103915728511117) (lf 103915728511117)) (node (lf 7449731147) (lf 891787498379329544) (lf 7449731147) (lf 7449731147)) (node (lf 1007725) (lf 1071984267011932264) (lf 1007725) (lf 1007725))) (node (node (lf 9731940489) (lf 1116987273641295896) (lf 9731940489) (lf 9731940489)) (node (lf 105015777091735) (lf 1103509461182251016) (lf 105015777091735) (lf 105015777091735)) (node (lf 12691900403601361141784) (lf 7453178241490100633620) (lf 12691900403601361141784) (lf 12691900403601361141784)) (lf 3375389)) (node (node (lf 981871590588432522) (lf 8633941012189639344172) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 175926223028272) (lf 134702523826218) (lf 175926223028272) (lf 175926223028272)) (node (lf 13134550210374361710628) (lf 972878684648833046) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 3293515)) (node (node (lf 125905692565667) (lf 9150611981338590085174) (lf 125905692565667) (lf 125905692565667)) (node (lf 113263121064070) (lf 6125012661583527231496) (lf 113263121064070) (lf 113263121064070)) (node (lf 17114718383) (lf 855785095276511268) (lf 17114718383) (lf 17114718383)) (lf 3219847)))) (node (node (node (node (lf 155659) (lf 105557411430411) (lf 155659) (lf 155659)) (node (lf 2617548809) (lf 9371900858127027437632) (lf 2617548809) (lf 2617548809)) (node (lf 48933703852041) (lf 6272631650169745866760) (lf 48933703852041) (lf 48933703852041)) (node (lf 13651140118577370775602) (lf 882806693175001126) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 221195) (lf 1144024265575612488) (lf 221195) (lf 221195)) (node (lf 12819243183) (lf 1026940568519524438) (lf 12819243183) (lf 12819243183)) (node (lf 6107586627) (lf 7305577262904345001996) (lf 6107586627) (lf 6107586627)) (lf 3162371)) (node (node (lf 12013756563) (lf 1026930672914726936) (lf 12013756563) (lf 12013756563)) (node (lf 16644513974) (lf 1103478675661520916) (lf 16644513974) (lf 16644513974)) (node (lf 122060489244826) (lf 8560036929110215540756) (lf 122060489244826) (lf 122060489244826)) (lf 3375405)) (node (node (lf 6375596059) (lf 94564845797420) (lf 6375596059) (lf 6375596059)) (node (lf 5033746499) (lf 1103500669115629636) (lf 5033746499) (lf 5033746499)) (node (lf 66527500755045) (lf 828759098794573850) (lf 66527500755045) (lf 66527500755045)) (lf 3359067))) (node (node (node (lf 1335435) (lf 900814492534374444) (lf 1335435) (lf 1335435)) (node (lf 10994736874783047434250) (lf 954873077937373256) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1044945627757707400) (lf 8560036922513145774088) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 8523817079) (lf 7453376411968333201450) (lf 8523817079) (lf 8523817079))) (node (node (lf 385031) (lf 6845808651) (lf 385031) (lf 385031)) (node (lf 11879686289) (lf 1053962166686498906) (lf 11879686289) (lf 11879686289)) (node (lf 119311307530437) (lf 6051252709085342334988) (lf 119311307530437) (lf 119311307530437)) (lf 3260681)) (node (node (lf 47830836387863) (lf 136347495612440) (lf 47830836387863) (lf 47830836387863)) (node (lf 1581245) (lf 134702523695130) (lf 1581245) (lf 1581245)) (node (lf 17114587343) (lf 7453376399873705295892) (lf 17114587343) (lf 17114587343)) (lf 3522871)) (node (node (lf 4362346521) (lf 864791189785149494) (lf 4362346521) (lf 4362346521)) (node (lf 55531042021381) (lf 7969624018563054534664) (lf 55531042021381) (lf 55531042021381)) (node (lf 1925227) (lf 828753601639006240) (lf 1925227) (lf 1925227)) (lf 3359079))) (node (node (node (lf 10000343173) (lf 1026920777309929483) (lf 10000343173) (lf 10000343173)) (node (lf 59926403915789) (lf 9150566955237920948296) (lf 59926403915789) (lf 59926403915789)) (node (lf 1654980) (lf 999900281473581064) (lf 1654980) (lf 1654980)) (node (lf 206716307161176) (lf 972885284000301124) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1695919) (lf 128649974824971) (lf 1695919) (lf 1695919)) (node (lf 1499191) (lf 1103472077786349576) (lf 1499191) (lf 1499191)) (node (lf 1777753) (lf 8560181039900245147660) (lf 1777753) (lf 1777753)) (lf 3277079)) (node (node (lf 48929945346057) (lf 8043600165833586163756) (lf 48929945346057) (lf 48929945346057)) (node (lf 140200686117023) (lf 1103490771363348516) (lf 140200686117023) (lf 140200686117023)) (node (lf 6913024035) (lf 828752501456273430) (lf 6913024035) (lf 6913024035)) (lf 3260741)) (node (node (lf 15235080355) (lf 9371900852629469298742) (lf 15235080355) (lf 15235080355)) (node (lf 8412670170696942895236) (lf 8781316786604770230280) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7315742765) (lf 7305658340891777351716) (lf 7315742765) (lf 7315742765)) (lf 3391859))) (node (node (node (lf 1237127) (lf 1116998268757737483) (lf 1237127) (lf 1237127)) (node (lf 846773498580123788) (lf 1117009263874195540) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 13893198023) (lf 8560199052099731406856) (lf 13893198023) (lf 13893198023)) (node (lf 2007229) (lf 891817185193279550) (lf 2007229) (lf 2007229))) (node (node (lf 11879456905) (lf 954863182198259736) (lf 11879456905) (lf 11879456905)) (node (lf 135802102669463) (lf 1103466580496564236) (lf 135802102669463) (lf 135802102669463)) (node (lf 16711885001) (lf 7305631310497920057364) (lf 16711885001) (lf 16711885001)) (lf 3490077)) (node (node (lf 2214764557) (lf 900814489246040108) (lf 2214764557) (lf 2214764557)) (node (lf 106115691421857) (lf 134702523875376) (lf 106115691421857) (lf 106115691421857)) (node (lf 128108474425509) (lf 972859988790345750) (lf 128108474425509) (lf 128108474425509)) (lf 3244369)) (node (node (lf 1026915284114751620) (lf 1144014369366786102) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 48933166964805) (lf 7453178234893030866952) (lf 48933166964805) (lf 48933166964805)) (node (lf 16040927409) (lf 1044936279626416164) (lf 16040927409) (lf 16040927409)) (lf 3441021)))) (node (node (node (node (lf 548883) (lf 116553869885451) (lf 548883) (lf 548883)) (node (lf 7046750217) (lf 1053947873035206720) (lf 7046750217) (lf 7046750217)) (node (lf 119310502125765) (lf 7231862342004387381256) (lf 119310502125765) (lf 119310502125765)) (node (lf 2007219) (lf 972878685722574886) (lf 2007219) (lf 2007219))) (node (node (lf 1269899) (lf 981901273039798283) (lf 1269899) (lf 1269899)) (node (lf 16040452267) (lf 125351171489878) (lf 16040452267) (lf 16040452267)) (node (lf 14295916739) (lf 8191020978444014092300) (lf 14295916739) (lf 14295916739)) (lf 3260675)) (node (node (lf 172051) (lf 1144024264971190296) (lf 172051) (lf 172051)) (node (lf 12819341483) (lf 1103492969312894996) (lf 12819341483) (lf 12819341483)) (node (lf 6241869909) (lf 792714903646765076) (lf 6241869909) (lf 6241869909)) (lf 3506477)) (node (node (lf 10805829787) (lf 8634058105779951190060) (lf 10805829787) (lf 10805829787)) (node (lf 13624713411) (lf 972886379418288198) (lf 13624713411) (lf 13624713411)) (node (lf 8121032807) (lf 855785094605422618) (lf 8121032807) (lf 8121032807)) (lf 3490139))) (node (node (node (lf 1597603) (lf 954857684640038923) (lf 1597603) (lf 1597603)) (node (lf 15772000427) (lf 8634031099575349706824) (lf 15772000427) (lf 15772000427)) (node (lf 12175256455500754599946) (lf 828759097586614280) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 8523800679) (lf 1044936280431722544) (lf 8523800679) (lf 8523800679))) (node (node (lf 1187979) (lf 139646433148939) (lf 1187979) (lf 1187979)) (node (lf 450611) (lf 9372063002007264231514) (lf 450611) (lf 450611)) (node (lf 1098997070630109332) (lf 6272631652368769122316) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 3244301)) (node (node (lf 84023517546408279848181766) (lf 1117012562409111576) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 69823350956087) (lf 134702523744288) (lf 69823350956087) (lf 69823350956087)) (node (lf 14967054497) (lf 8560181044298291658772) (lf 14967054497) (lf 14967054497)) (lf 3326271)) (node (node (lf 105563922088080) (lf 900819986804178998) (lf 105563922088080) (lf 105563922088080)) (node (lf 13490495683) (lf 6051198663690790535176) (lf 13490495683) (lf 13490495683)) (node (lf 109412288176133265261412394) (lf 7453250305681208459296) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3309929))) (node (node (node (lf 11074117765) (lf 900825487650652224) (lf 11074117765) (lf 11074117765)) (node (lf 11068532859376786243596) (lf 9150611991234194735176) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 1605772) (lf 855758701360300040) (lf 1605772) (lf 1605772)) (node (lf 136904835801273) (lf 999907981276201030) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 3288473613) (lf 819749693805658136) (lf 3288473613) (lf 3288473613)) (node (lf 65425170161703) (lf 1103478674856214536) (lf 65425170161703) (lf 65425170161703)) (node (lf 66526426882121) (lf 828744804740546580) (lf 66526426882121) (lf 66526426882121)) (lf 3490073)) (node (node (lf 48930482233353) (lf 9150404810258172526636) (lf 48930482233353) (lf 48930482233353)) (node (lf 17114325167) (lf 1103478676869480486) (lf 17114325167) (lf 17114325167)) (node (lf 15772442819) (lf 747680006884605974) (lf 15772442819) (lf 15772442819)) (lf 3227975)) (node (node (lf 1351717) (lf 1053942375477067830) (lf 1351717) (lf 1351717)) (node (lf 56630687899719) (lf 6493929528659879837704) (lf 56630687899719) (lf 56630687899719)) (node (lf 13503516619794991923246) (lf 828755800930730020) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 3375481))) (node (node (node (lf 1677795333) (lf 954873081494143048) (lf 1677795333) (lf 1677795333)) (node (lf 3288719403) (lf 9150566961834990714964) (lf 3288719403) (lf 3288719403)) (node (lf 16040714439) (lf 8560262102494514708488) (lf 16040714439) (lf 16040714439)) (node (lf 14093884496544902529118) (lf 7969885260326791331908) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1543675923) (lf 1053942375476805656) (lf 1543675923) (lf 1543675923)) (node (lf 135802505322647) (lf 134702523580428) (lf 135802505322647) (lf 135802505322647)) (node (lf 52232909840411) (lf 6125057704176870785044) (lf 52232909840411) (lf 52232909840411)) (lf 3277089)) (node (node (lf 1279039888104259596) (lf 8633977040986658373676) (lf 1279039888104259596) (lf 1279039888104259596)) (node (lf 106115557171377) (lf 1103503966308384816) (lf 106115557171377) (lf 106115557171377)) (node (lf 1099004218327990436) (lf 828750302701420570) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3391829)) (node (node (lf 1368103) (lf 900825484362317888) (lf 1368103) (lf 1368103)) (node (lf 57729796874311) (lf 8781343808202534502408) (lf 57729796874311) (lf 57729796874311)) (node (lf 15973810352) (lf 8560172045895129923620) (lf 15973810352) (lf 15973810352)) (lf 3359103)))) (node (node (node (node (lf 1138821) (lf 125353386082328) (lf 1138821) (lf 1138821)) (node (lf 7046832137) (lf 9150566950839874437184) (lf 7046832137) (lf 7046832137)) (node (lf 119310502125705) (lf 7969732104954111623176) (lf 119310502125705) (lf 119310502125705)) (node (lf 1859795) (lf 882796791798988838) (lf 1859795) (lf 1859795))) (node (node (lf 9887652990688889487364) (lf 116555078336523) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1450033) (lf 136347495743574) (lf 1450033) (lf 1450033)) (node (lf 981901281160872082) (lf 6051225687487578062860) (lf 981901281160872082) (lf 981901281160872082)) (lf 3350935)) (node (node (lf 696341) (lf 116555078336536) (lf 696341) (lf 696341)) (node (lf 12819259563) (lf 1103472078725873686) (lf 12819259563) (lf 12819259563)) (node (lf 69825364451415) (lf 101165002522644) (lf 69825364451415) (lf 69825364451415)) (lf 3375413)) (node (node (lf 10671579287) (lf 8634103141776224976940) (lf 10671579287) (lf 10671579287)) (node (lf 14161600707) (lf 134705744511056) (lf 14161600707) (lf 14161600707)) (node (lf 7047258185) (lf 8191246166121964421146) (lf 7047258185) (lf 7047258185)) (lf 3342687))) (node (node (node (lf 2483101701) (lf 94564845453323) (lf 2483101701) (lf 2483101701)) (node (lf 8633859947400709554314) (lf 1026930672914841672) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14698537163) (lf 7969786148149640167432) (lf 14698537163) (lf 14698537163)) (node (lf 7986798647) (lf 972874282441506864) (lf 7986798647) (lf 7986798647))) (node (node (lf 1695889) (lf 1117012562409111563) (lf 1695889) (lf 1695889)) (node (lf 12282388627) (lf 1117021358502264934) (lf 12282388627) (lf 12282388627)) (node (lf 52232775720983) (lf 7453223273088327909388) (lf 52232775720983) (lf 52232775720983)) (lf 3211535)) (node (node (lf 100065692762246) (lf 1117018059967332376) (lf 100065692762246) (lf 100065692762246)) (node (lf 96114251527134608588390430) (lf 134700912476192) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 14899937440) (lf 1071938082557263892) (lf 14899937440) (lf 14899937440)) (lf 3440961)) (node (node (lf 3422871587) (lf 8633977046484216512566) (lf 3422871587) (lf 3422871587)) (node (lf 14295834821) (lf 7010429355525432049672) (lf 14295834821) (lf 14295834821)) (node (lf 131407411962027) (lf 909828290536620064) (lf 131407411962027) (lf 131407411962027)) (lf 3457387))) (node (node (node (lf 13221798021) (lf 981890277923356683) (lf 13221798021) (lf 13221798021)) (node (lf 95119232770189) (lf 1144024264971436104) (lf 95119232770189) (lf 95119232770189)) (node (lf 6376005711) (lf 882780299124572168) (lf 6376005711) (lf 6376005711)) (node (lf 1121530463204868280) (lf 118759604551760) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 5435957257) (lf 981879282806915096) (lf 5435957257) (lf 5435957257)) (node (lf 11437512780695877238806) (lf 1103490769484300296) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 48933972287513) (lf 7969669061156398088212) (lf 48933972287513) (lf 48933972287513)) (lf 3244315)) (node (node (lf 1269787) (lf 864785692227010604) (lf 1269787) (lf 1269787)) (node (lf 9371810785588483047582) (lf 891803993939427366) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 57731139018789) (lf 792716003158392854) (lf 57731139018789) (lf 57731139018789)) (lf 3457353)) (node (node (lf 6778363941) (lf 9150566945342316298294) (lf 6778363941) (lf 6778363941)) (node (lf 98531217821735768226848774) (lf 675614716265152520) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 17114718443) (lf 7453277329477995986980) (lf 17114718443) (lf 17114718443)) (lf 3473785))) (node (node (node (lf 79174032212100) (lf 981894678989979720) (lf 79174032212100) (lf 79174032212100)) (node (lf 3154468903) (lf 9150611997831264501844) (lf 3154468903) (lf 3154468903)) (node (lf 184723389923344) (lf 5903624713299868942348) (lf 184723389923344) (lf 184723389923344)) (node (lf 140204310388959) (lf 8560262135479863541828) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 5570224147) (lf 105558888153112) (lf 5570224147) (lf 5570224147)) (node (lf 9076653869361651925142) (lf 1103503963892465676) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 104576584825608357357895706) (lf 738671708118220820) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3375401)) (node (node (lf 1279072873855746060) (lf 8043735273822407524396) (lf 1279072873855746060) (lf 1279072873855746060)) (node (lf 869299194305118384) (lf 16443179088) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 57731273252903) (lf 6272640667264605274138) (lf 57731273252903) (lf 57731273252903)) (lf 3539285)) (node (node (lf 6912663591) (lf 8633977051981774651456) (lf 6912663591) (lf 6912663591)) (node (lf 57729259986953) (lf 828750301493461000) (lf 57729259986953) (lf 57729259986953)) (node (lf 974931) (lf 972867685371740196) (lf 974931) (lf 974931)) (lf 3506559))))) (node (node (node (node (node (lf 155653) (lf 94560952975371) (lf 155653) (lf 155653)) (node (lf 100067236438150) (lf 954868680964603968) (lf 100067236438150) (lf 100067236438150)) (node (lf 48933166948361) (lf 7969714090555602108424) (lf 48933166948361) (lf 48933166948361)) (node (lf 811091) (lf 7969786164642314584102) (lf 811091) (lf 811091))) (node (node (lf 109960827576452) (lf 109958008471563) (lf 109960827576452) (lf 109960827576452)) (node (lf 7449600047) (lf 9150639019429028773972) (lf 7449600047) (lf 7449600047)) (node (lf 6107603027) (lf 828743704692031500) (lf 6107603027) (lf 6107603027)) (lf 140204243271870)) (node (node (lf 10403111059) (lf 954873077803057176) (lf 10403111059) (lf 10403111059)) (node (lf 12886417590) (lf 738671711003901972) (lf 12886417590) (lf 12886417590)) (node (lf 122610245001371) (lf 7305658332095684329492) (lf 122610245001371) (lf 122610245001371)) (lf 3195179)) (node (node (lf 6375612447) (lf 9371900847131911159852) (lf 6375612447) (lf 6375612447)) (node (lf 4765294659) (lf 134706147819630) (lf 4765294659) (lf 4765294659)) (node (lf 108203214782563847118798886) (lf 6494019610548032061466) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3178841))) (node (node (node (lf 1335431) (lf 819749693805658123) (lf 1335431) (lf 1335431)) (node (lf 1400875) (lf 1116998268758048832) (lf 1400875) (lf 1400875)) (node (lf 128107668906121) (lf 7305658325498614562824) (lf 128107668906121) (lf 128107668906121)) (node (lf 2007269) (lf 1044926379995037734) (lf 2007269) (lf 2007269))) (node (node (lf 139275) (lf 1144030862645379156) (lf 139275) (lf 139275)) (node (lf 12953460911) (lf 1026940568653824090) (lf 12953460911) (lf 12953460911)) (node (lf 12544182333624451366932) (lf 7453178237092054122508) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 3178761)) (node (node (lf 116558232961156) (lf 125351037157400) (lf 116558232961156) (lf 116558232961156)) (node (lf 104466222497946) (lf 134700241387542) (lf 104466222497946) (lf 104466222497946)) (node (lf 14967070927) (lf 7305793440084505690132) (lf 14967070927) (lf 14967070927)) (lf 3522869)) (node (node (lf 14966841503) (lf 9150638997438796218412) (lf 14966841503) (lf 14966841503)) (node (lf 55530236715075) (lf 6124949611188743929864) (lf 55530236715075) (lf 55530236715075)) (node (lf 136904835899593) (lf 828752502127362080) (lf 136904835899593) (lf 136904835899593)) (lf 3457381))) (node (node (node (lf 4630683653) (lf 954863185621057590) (lf 4630683653) (lf 4630683653)) (node (lf 26941055082509) (lf 8412697192288196706376) (lf 26941055082509) (lf 26941055082509)) (node (lf 129207314768067) (lf 909828288926007304) (lf 129207314768067) (lf 129207314768067)) (node (lf 2039929) (lf 1044939579503476798) (lf 2039929) (lf 2039929))) (node (node (lf 1695879) (lf 1117018060974129252) (lf 1695879) (lf 1695879)) (node (lf 20669939732) (lf 1103464381204840456) (lf 20669939732) (lf 20669939732)) (node (lf 103367511432038939215151174) (lf 7453250294686092181516) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3162391)) (node (node (lf 48929945346069) (lf 7379517379178834346028) (lf 48929945346069) (lf 48929945346069)) (node (lf 17114341567) (lf 134702523777060) (lf 17114341567) (lf 17114341567)) (node (lf 6778806339) (lf 8560009908611962896406) (lf 6778806339) (lf 6778806339)) (lf 3178821)) (node (node (lf 15235063971) (lf 954863183406465078) (lf 15235063971) (lf 15235063971)) (node (lf 14295801989) (lf 7969660047360073564168) (lf 14295801989) (lf 14295801989)) (node (lf 130857655943338) (lf 1044923081460154400) (lf 130857655943338) (lf 130857655943338)) (lf 3342703))) (node (node (node (lf 319495) (lf 105559961894923) (lf 319495) (lf 319495)) (node (lf 103915460010125) (lf 1026937269984608340) (lf 103915460010125) (lf 103915460010125)) (node (lf 6375989319) (lf 7969885227341442498568) (lf 6375989319) (lf 6375989319)) (node (lf 1007709) (lf 7305793463174249873470) (lf 1007709) (lf 1007709))) (node (node (lf 10805715085) (lf 1144008871808172056) (lf 10805715085) (lf 10805715085)) (node (lf 135802505339063) (lf 1044909888595886088) (lf 135802505339063) (lf 135802505339063)) (node (lf 14564368585) (lf 6051252713483388846100) (lf 14564368585) (lf 14564368585)) (lf 3391773)) (node (node (lf 2214813717) (lf 9150449846254446313516) (lf 2214813717) (lf 2214813717)) (node (lf 175926223028256) (lf 1103490771766001706) (lf 175926223028256) (lf 175926223028256)) (node (lf 13134568224772871192612) (lf 1044936278686892054) (lf 13134568224772871192612) (lf 13134568224772871192612)) (lf 3342667)) (node (node (lf 125905692565637) (lf 9371972910223507357750) (lf 125905692565637) (lf 125905692565637)) (node (lf 113263053914246) (lf 6272586614173472079880) (lf 113263053914246) (lf 113263053914246)) (node (lf 140203773485263) (lf 882806693040783396) (lf 140203773485263) (lf 140203773485263)) (lf 3375485)))) (node (node (node (node (lf 286731) (lf 109960223064088) (lf 286731) (lf 286731)) (node (lf 7046750245) (lf 981890277923536960) (lf 7046750245) (lf 7046750245)) (node (lf 57729796874249) (lf 6493992579054663139336) (lf 57729796874249) (lf 57729796874249)) (node (lf 2023669) (lf 891813892429758502) (lf 2023669) (lf 2023669))) (node (node (lf 352267) (lf 1144024264971190283) (lf 352267) (lf 352267)) (node (lf 16040468655) (lf 119853613269078) (lf 16040468655) (lf 16040468655)) (node (lf 6107586579) (lf 7453151215494289850380) (lf 6107586579) (lf 6107586579)) (lf 3187075)) (node (node (lf 14161240211) (lf 109958008471576) (lf 14161240211) (lf 14161240211)) (node (lf 136352328261814) (lf 134702523645972) (lf 136352328261814) (lf 136352328261814)) (node (lf 122060489179290) (lf 7453250299084138692628) (lf 122060489179290) (lf 122060489179290)) (lf 3391789)) (node (node (lf 4228112407) (lf 1053936877918928940) (lf 4228112407) (lf 4228112407)) (node (lf 5570617411) (lf 1103509465208782916) (lf 5570617411) (lf 5570617411)) (node (lf 57731273498697) (lf 7305703371390492999706) (lf 57731273498697) (lf 57731273498697)) (lf 3391835))) (node (node (node (lf 1597579) (lf 900814488306286603) (lf 1597579) (lf 1597579)) (node (lf 11745468587) (lf 8043735289215570313288) (lf 11745468587) (lf 11745468587)) (node (lf 1044953874296258696) (lf 828755799051681800) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 8121147495) (lf 909820588586516522) (lf 8121147495) (lf 8121147495))) (node (node (lf 647199) (lf 136348502523990) (lf 647199) (lf 647199)) (node (lf 12953460881) (lf 1144034160576086106) (lf 12953460881) (lf 12953460881)) (node (lf 117112149942421) (lf 828750301761896460) (lf 117112149942421) (lf 117112149942421)) (lf 3326217)) (node (node (lf 47832447000599) (lf 139646433148952) (lf 47832447000599) (lf 47832447000599)) (node (lf 1548461) (lf 1103509462390210586) (lf 1548461) (lf 1548461)) (node (lf 17114587295) (lf 891794095449096212) (lf 17114587295) (lf 17114587295)) (lf 3244351)) (node (node (lf 10625612834976808763408) (lf 8412580088802280210486) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 11953868501719538221060) (lf 8559919828922833928200) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 61030076604459) (lf 7305658338692754096160) (lf 61030076604459) (lf 61030076604459)) (lf 3408231))) (node (node (node (lf 11074084997) (lf 100062403674123) (lf 11074084997) (lf 11074084997)) (node (lf 11068262641749675245580) (lf 9371927884122838220872) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 13557596300) (lf 1044936277747367944) (lf 13557596300) (lf 13557596300)) (node (lf 206716307046488) (lf 909835988728627270) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 7600842271574581133446) (lf 136347495743499) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 34638307680295) (lf 738665113934135304) (lf 34638307680295) (lf 34638307680295)) (node (lf 48934106603593) (lf 1044912086343876620) (lf 48934106603593) (lf 48934106603593)) (lf 3293463)) (node (node (lf 18143619751945) (lf 8412535047308448284716) (lf 18143619751945) (lf 18143619751945)) (node (lf 12819292335) (lf 134701180911652) (lf 12819292335) (lf 12819292335)) (node (lf 15772459235) (lf 7969732112650693017622) (lf 15772459235) (lf 15772459235)) (lf 3342661)) (node (node (lf 12013887651) (lf 981884780365398070) (lf 12013887651) (lf 12013887651)) (node (lf 1630279) (lf 5903633718300100444168) (lf 1630279) (lf 1630279)) (node (lf 7315693613) (lf 7453232293481722200100) (lf 7315693613) (lf 7315693613)) (lf 3424627))) (node (node (node (lf 1368199) (lf 1144019867529101376) (lf 1368199) (lf 1368199)) (node (lf 846771849111306380) (lf 1144030862041071700) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14966972619) (lf 972852292208951304) (lf 14966972619) (lf 14966972619)) (node (lf 1999036) (lf 7969885257028256448574) (lf 1999036) (lf 1999036))) (node (node (lf 11879587985) (lf 100061329932312) (lf 11879587985) (lf 11879587985)) (node (lf 100617327796375) (lf 1103469879031496716) (lf 100617327796375) (lf 100617327796375)) (node (lf 136354006204616) (lf 720657309608706068) (lf 136354006204616) (lf 136354006204616)) (lf 3522845)) (node (node (lf 6241394709) (lf 8043681230626878980140) (lf 6241394709) (lf 6241394709)) (node (lf 106115691389105) (lf 1103490772168654896) (lf 106115691389105) (lf 106115691389105)) (node (lf 128108474179749) (lf 1044917583902015510) (lf 128108474179749) (lf 128108474179749)) (lf 3342673)) (node (node (lf 125355399856260) (lf 9150639002936354357302) (lf 125355399856260) (lf 125355399856260)) (node (lf 57729259987013) (lf 693629114774667272) (lf 57729259987013) (lf 57729259987013)) (node (lf 1949928) (lf 1071957877390688292) (lf 1949928) (lf 1949928)) (lf 3473789)))) (node (node (node (node (lf 548899) (lf 116557561364504) (lf 548899) (lf 548899)) (node (lf 3288637449) (lf 1116998268757917760) (lf 3288637449) (lf 3288637449)) (node (lf 128106595147973) (lf 7305649318299359805448) (lf 128106595147973) (lf 128106595147973)) (node (lf 2023651) (lf 999900283486847014) (lf 2023651) (lf 2023651))) (node (node (lf 1400971) (lf 1026937272333533268) (lf 1400971) (lf 1400971)) (node (lf 12819226791) (lf 1053967664244621398) (lf 12819226791) (lf 12819226791)) (node (lf 14295916691) (lf 8559955859918876213260) (lf 14295916691) (lf 14295916691)) (lf 3293443)) (node (node (lf 204821) (lf 116554004594712) (lf 204821) (lf 204821)) (node (lf 12819341467) (lf 1103500665894404116) (lf 12819341467) (lf 12819341467)) (node (lf 761947) (lf 855785094202769428) (lf 761947) (lf 761947)) (lf 3522861)) (node (node (lf 10805829783) (lf 9150566939844758159404) (lf 10805829783) (lf 10805829783)) (node (lf 14161584323) (lf 1103509465343000646) (lf 14161584323) (lf 14161584323)) (node (lf 7047274569) (lf 891813891624452122) (lf 7047274569) (lf 7047274569)) (lf 3539291))) (node (node (node (lf 7158066364012550996100) (lf 981879282806915083) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11745452195) (lf 9150539933640156676168) (lf 11745452195) (lf 11745452195)) (node (lf 12175328513094792527882) (lf 7305703361494888349704) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 8523800663) (lf 1071957878195994672) (lf 8523800663) (lf 8523800663))) (node (node (lf 1187975) (lf 1026940568519524363) (lf 1187975) (lf 1187975)) (node (lf 417827) (lf 1117018059967348836) (lf 417827) (lf 417827)) (node (lf 1098995421161226388) (lf 828752500785184780) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3293453)) (node (node (lf 84023517546408279781031942) (lf 1144034160575987736) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 69823350956079) (lf 1103489671583268896) (lf 69823350956079) (lf 69823350956079)) (node (lf 1818840) (lf 8781541973183208931348) (lf 1818840) (lf 1818840)) (lf 3350935)) (node (node (lf 2617548835) (lf 8043681236124437119030) (lf 2617548835) (lf 2617548835)) (node (lf 14295802051) (lf 6124985639985762959368) (lf 14295802051) (lf 14295802051)) (node (lf 109412288167125515646877738) (lf 7305703374689027883040) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3359083))) (node (node (node (lf 13221601413) (lf 954868679756480523) (lf 13221601413) (lf 13221601413)) (node (lf 97318390292645) (lf 9371972920119112007752) (lf 97318390292645) (lf 97318390292645)) (node (lf 1695823) (lf 7969849198544423469064) (lf 1695823) (lf 1695823)) (node (lf 1121531563521933528) (lf 1044943977549987910) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 5435957261) (lf 900814488306286616) (lf 5435957261) (lf 5435957261)) (node (lf 65424633159703) (lf 134702523547656) (lf 65424633159703) (lf 65424633159703)) (node (lf 48934106505241) (lf 7231799298206673846292) (lf 48934106505241) (lf 48934106505241)) (lf 3522841)) (node (node (lf 10330573015638421454868) (lf 9371765739143089799212) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 17114325151) (lf 134702523793446) (lf 17114325151) (lf 17114325151)) (node (lf 15772442787) (lf 7969741119849947774998) (lf 15772442787) (lf 15772442787)) (lf 3260743)) (node (node (lf 303139) (lf 1116992771199778870) (lf 303139) (lf 303139)) (node (lf 56630687883331) (lf 828744803935240200) (lf 56630687883331) (lf 56630687883331)) (node (lf 13503584176538449985582) (lf 7453250307880231714852) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 3408249))) (node (node (node (lf 40133852274697) (lf 109960223178824) (lf 40133852274697) (lf 40133852274697)) (node (lf 3288719399) (lf 9371927890719907987540) (lf 3288719399) (lf 3288719399)) (node (lf 16040845519) (lf 8781623031379431981064) (lf 16040845519) (lf 16040845519)) (node (lf 14093884496544902529086) (lf 8560181070686570725444) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 5570207763) (lf 1116992771199516696) (lf 5570207763) (lf 5570207763)) (node (lf 135801968320663) (lf 1103489670241091596) (lf 135801968320663) (lf 135801968320663)) (node (lf 50033349713947) (lf 6493992585651732906004) (lf 50033349713947) (lf 50033349713947)) (lf 3227943)) (node (node (lf 1279072873855795220) (lf 9150485875051465343020) (lf 1279072873855795220) (lf 1279072873855795220)) (node (lf 106115557171361) (lf 134702926594110) (lf 106115557171361) (lf 106115557171361)) (node (lf 1099005867796758692) (lf 7305631313796454940698) (lf 1099005867796758692) (lf 1099005867796758692)) (lf 3424597)) (node (node (lf 6912532515) (lf 8043681241621995257920) (lf 6912532515) (lf 6912532515)) (node (lf 44535120453641) (lf 6051252706886319079432) (lf 44535120453641) (lf 44535120453641)) (node (lf 1900720) (lf 891802891542118436) (lf 1900720) (lf 1900720)) (lf 3383707)))) (node (node (node (node (lf 1204357) (lf 9060532248) (lf 1204357) (lf 1204357)) (node (lf 1333122667527847972) (lf 9371927879724791709760) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 128106595147913) (lf 8560027915313891016712) (lf 128106595147913) (lf 128106595147913)) (node (lf 1859763) (lf 891803991053746214) (lf 1859763) (lf 1859763))) (node (node (lf 9731940485) (lf 1053958870097805396) (lf 9731940485) (lf 9731940485)) (node (lf 3288719405) (lf 139646433280086) (lf 3288719405) (lf 3288719405)) (node (lf 1744981) (lf 6125012663782550487052) (lf 1744981) (lf 1744981)) (lf 3449251)) (node (node (lf 5704425477) (lf 1053958868151468056) (lf 5704425477) (lf 5704425477)) (node (lf 12819194011) (lf 1103478675795738646) (lf 12819194011) (lf 12819194011)) (node (lf 12913148743045081579550) (lf 972878684514615316) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3391797)) (node (node (lf 12819095707) (lf 9150611975841031946284) (lf 12819095707) (lf 12819095707)) (node (lf 15235342531) (lf 5460866824533992112136) (lf 15235342531) (lf 15235342531)) (node (lf 8121032777) (lf 8560181047596826542106) (lf 8121032777) (lf 8121032777)) (lf 3514795))) (node (node (node (lf 4630585349) (lf 1053936877918584843) (lf 4630585349) (lf 4630585349)) (node (lf 1417261) (lf 109958008586312) (lf 1417261) (lf 1417261)) (node (lf 15772278987) (lf 8560081958509419560968) (lf 15772278987) (lf 15772278987)) (node (lf 7986667575) (lf 882809992917844030) (lf 7986667575) (lf 7986667575))) (node (node (lf 1302667) (lf 1117012563684425818) (lf 1302667) (lf 1302667)) (node (lf 1466531) (lf 1144050653250650214) (lf 1466531) (lf 1466531)) (node (lf 48934106488855) (lf 8560027917512914272268) (lf 48934106488855) (lf 48934106488855)) (lf 3244303)) (node (node (lf 100066162565254) (lf 1144039658134208536) (lf 100066162565254) (lf 100066162565254)) (node (lf 11732696719070564040734) (lf 1103509462792863776) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 1769632) (lf 6125012669280108625942) (lf 1769632) (lf 1769632)) (lf 3473729)) (node (node (lf 6644097059) (lf 9150485880549023481910) (lf 6644097059) (lf 6644097059)) (node (lf 15369576645) (lf 7231790284410349322248) (lf 15369576645) (lf 15369576645)) (node (lf 131407411765419) (lf 101165807829024) (lf 131407411765419) (lf 131407411765419)) (lf 3506539))) (node (node (node (lf 7231862348606289805445) (lf 981890281211904064) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 103915460059277) (lf 9150639012831959007304) (lf 103915460059277) (lf 103915460059277)) (node (lf 7449747535) (lf 7969876220142187741192) (lf 7449747535) (lf 7449747535)) (node (lf 1040507) (lf 122058139484240) (lf 1040507) (lf 1040507))) (node (node (lf 3288604689) (lf 1026915279751708696) (lf 3288604689) (lf 3288604689)) (node (lf 105015777091763) (lf 134699301863432) (lf 105015777091763) (lf 105015777091763)) (node (lf 66526426865689) (lf 8559964871516177481748) (lf 66526426865689) (lf 66526426865689)) (lf 3277083)) (node (node (lf 10404368998033136959498) (lf 8043645201829859950636) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 1581121) (lf 91267720151078) (lf 1581121) (lf 1581121)) (node (lf 59930162274341) (lf 855785094336987158) (lf 59930162274341) (lf 59930162274341)) (lf 3162443)) (node (node (lf 827429) (lf 9371927874227233570870) (lf 827429) (lf 827429)) (node (lf 98531217821735768159698950) (lf 7969669054559328321544) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040943823) (lf 792723699739787300) (lf 16040943823) (lf 16040943823)) (lf 3506553))) (node (node (node (lf 900799099506311300) (lf 981894675969933323) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 4228243499) (lf 9371972926716181774420) (lf 4228243499) (lf 4228243499)) (node (lf 1513254010252492816) (lf 6051198665889813790732) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 140204310388927) (lf 972886377069412422) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 10134659219) (lf 981890277923356696) (lf 10134659219) (lf 10134659219)) (node (lf 9076626847213796245654) (lf 1103509461450686476) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 104576584816600607743361050) (lf 7969732111551181389844) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3408169)) (node (node (lf 1302559) (lf 8412670155297269645356) (lf 1302559) (lf 1302559)) (node (lf 869299194305118368) (lf 134704671424600) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 56631493189671) (lf 828753601236353050) (lf 56631493189671) (lf 56631493189671)) (lf 3359063)) (node (node (lf 88859811120685952352403462) (lf 9150485886046581620800) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 48933703852101) (lf 7231844327605877866504) (lf 48933703852101) (lf 48933703852101)) (node (lf 974899) (lf 1044925280483409956) (lf 974899) (lf 974899)) (lf 3539327))))) (node (node (node (node (node (lf 548869) (lf 100064618266648) (lf 548869) (lf 548869)) (node (lf 819750800901554310) (lf 8634031095177303195712) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 57729259970569) (lf 8560009900915381501960) (lf 57729259970569) (lf 57729259970569)) (node (lf 811059) (lf 8560081975002093977638) (lf 811059) (lf 811059))) (node (node (lf 1138699) (lf 109960491745352) (lf 1138699) (lf 1138699)) (node (lf 11879702699) (lf 9371999948313946046548) (lf 11879702699) (lf 11879702699)) (node (lf 5704933395) (lf 7010429357724455305228) (lf 5704933395) (lf 5704933395)) (lf 140204243140798)) (node (node (lf 12013723795) (lf 109956934729752) (lf 12013723795) (lf 12013723795)) (node (lf 136352328261814) (lf 1103473178103300116) (lf 136352328261814) (lf 136352328261814)) (node (lf 120410684874907) (lf 747678907372978196) (lf 120410684874907) (lf 120410684874907)) (lf 3309867)) (node (node (lf 2080595991) (lf 981879282807259180) (lf 2080595991) (lf 2080595991)) (node (lf 5033730115) (lf 1103490773510832196) (lf 5033730115) (lf 5033730115)) (node (lf 108203214755541699262988326) (lf 828755800259641370) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3277145))) (node (node (node (lf 1597575) (lf 864785690750451723) (lf 1597575) (lf 1597575)) (node (lf 10994466657705893576714) (lf 9150639008433912496192) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 1044953874296258756) (lf 747672310303211528) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 2007253) (lf 8560262118987189125158) (lf 2007253) (lf 2007253))) (node (node (lf 139271) (lf 125351037157387) (lf 139271) (lf 139271)) (node (lf 106114751766673) (lf 9150612001129799385178) (lf 106114751766673) (lf 106114751766673)) (node (lf 12544200348022960848916) (lf 8191048000041778364428) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 3211529)) (node (node (lf 14228299908) (lf 6845808664) (lf 14228299908) (lf 14228299908)) (node (lf 103366039781530) (lf 1103503964563554326) (lf 103366039781530) (lf 103366039781530)) (node (lf 17114587355) (lf 882786896194338836) (lf 17114587355) (lf 17114587355)) (lf 3359031)) (node (node (lf 1318945) (lf 9372062976718496792620) (lf 1318945) (lf 1318945)) (node (lf 55531042021443) (lf 828739306377019400) (lf 55531042021443) (lf 55531042021443)) (node (lf 16712016073) (lf 7305649331493499338784) (lf 16712016073) (lf 16712016073)) (lf 3506533))) (node (node (node (lf 4630814725) (lf 954863182198259723) (lf 4630814725) (lf 4630814725)) (node (lf 59926672416805) (lf 981894676775387208) (lf 59926672416805) (lf 59926672416805)) (node (lf 8634058124478159274122) (lf 101164197216264) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1693419988264484952) (lf 891820490707484740) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 1433759) (lf 1117018059967332363) (lf 1433759) (lf 1433759)) (node (lf 169328146415636) (lf 1103466580228128776) (lf 169328146415636) (lf 169328146415636)) (node (lf 103367511432038939215151126) (lf 828759097855049740) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3211543)) (node (node (lf 18143619768329) (lf 7822239236948668891180) (lf 18143619768329) (lf 18143619768329)) (node (lf 140200686117047) (lf 1103486373316771876) (lf 140200686117047) (lf 140200686117047)) (node (lf 7181492323) (lf 6125057705276382412822) (lf 7181492323) (lf 7181492323)) (lf 3195205)) (node (node (lf 11476983971) (lf 8634031089679745056822) (lf 11476983971) (lf 11476983971)) (node (lf 15369543813) (lf 8191020976244990836744) (lf 15369543813) (lf 15369543813)) (node (lf 129207784521898) (lf 6494001601647080685604) (lf 129207784521898) (lf 129207784521898)) (lf 3482023))) (node (node (node (lf 581639) (lf 1053947873035026443) (lf 581639) (lf 581639)) (node (lf 846773498580123812) (lf 116555078352980) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 7449731143) (lf 8560181037701221892104) (lf 7449731143) (lf 7449731143)) (node (lf 893021) (lf 882809985938522174) (lf 893021) (lf 893021))) (node (node (lf 11879456909) (lf 864791188308672536) (lf 11879456909) (lf 11879456909)) (node (lf 101717107859607) (lf 1103463281961631756) (lf 101717107859607) (lf 101717107859607)) (node (lf 16711885013) (lf 6125039689778361270292) (lf 16711885013) (lf 16711885013)) (lf 3440925)) (node (node (lf 2214813709) (lf 9371810775139363586092) (lf 2214813709) (lf 2214813709)) (node (lf 175926222913568) (lf 909820591472197674) (lf 175926222913568) (lf 175926222913568)) (node (lf 13134568226422339960868) (lf 1071957876451164182) (lf 13134568226422339960868) (lf 13134568226422339960868)) (lf 3178833)) (node (node (lf 94569074278532) (lf 1053942375477198902) (lf 94569074278532) (lf 94569074278532)) (node (lf 1646665) (lf 828747002958528520) (lf 1646665) (lf 1646665)) (node (lf 140203773485231) (lf 891813892295540772) (lf 140203773485231) (lf 140203773485231)) (lf 3391869)))) (node (node (node (node (lf 548875) (lf 109955994812427) (lf 548875) (lf 548875)) (node (lf 3288653833) (lf 1026926274868330560) (lf 3288653833) (lf 3288653833)) (node (lf 57730333745161) (lf 828752500516749320) (lf 57730333745161) (lf 57730333745161)) (node (lf 2007267) (lf 909828290939273254) (lf 2007267) (lf 2007267))) (node (node (lf 614411) (lf 1144024265844047944) (lf 614411) (lf 614411)) (node (lf 11745452199) (lf 1117012562409111638) (lf 11745452199) (lf 11745452199)) (node (lf 102157552558725185994768402) (lf 666609716033650700) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 3195139)) (node (node (lf 7748434236364146507923) (lf 1053952271081603096) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16644571321) (lf 1103486372243030036) (lf 16644571321) (lf 16644571321)) (node (lf 120410617757850) (lf 828759098391920660) (lf 120410617757850) (lf 120410617757850)) (lf 3440941)) (node (node (lf 6375596055) (lf 1116987273641639980) (lf 6375596055) (lf 6375596055)) (node (lf 6644359235) (lf 134703462613062) (lf 6644359235) (lf 6644359235)) (node (lf 7047274597) (lf 7453277323980437848090) (lf 7047274597) (lf 7047274597)) (lf 3440987))) (node (node (node (lf 1335443) (lf 900814492802809900) (lf 1335443) (lf 1335443)) (node (lf 129204361732267) (lf 8412670170690432434248) (lf 129204361732267) (lf 129204361732267)) (node (lf 1044953874296242312) (lf 7453250292487068925960) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 8121147479) (lf 891813893100847152) (lf 8121147479) (lf 8121147479))) (node (node (lf 647215) (lf 136347495612427) (lf 647215) (lf 647215)) (node (lf 864788446912544912) (lf 9150639022727563657306) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 119311307415701) (lf 7305631306099873546252) (lf 119311307415701) (lf 119311307415701)) (lf 3178765)) (node (node (lf 84022336846697872777953286) (lf 1026940568519524376) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12953559213) (lf 1103472079396962336) (lf 12953559213) (lf 12953559213)) (node (lf 140202699612319) (lf 7969885233938512265236) (lf 140202699612319) (lf 140202699612319)) (lf 3277119)) (node (node (lf 12953329823) (lf 8633941017687197483062) (lf 12953329823) (lf 12953329823)) (node (lf 11953940559313576148996) (lf 5534689829625983565832) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 109412288176133265261609034) (lf 8560036935707285307424) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3424615))) (node (node (node (lf 13221568645) (lf 1053942377423388726) (lf 13221568645) (lf 13221568645)) (node (lf 11068532859376786292748) (lf 1026930673049174088) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 1654924) (lf 1071957875511640072) (lf 1654924) (lf 1654924)) (node (lf 136905775456441) (lf 108863999836230) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1187857) (lf 139646433280011) (lf 1187857) (lf 1187857)) (node (lf 30239992635415) (lf 1103473177297993736) (lf 30239992635415) (lf 30239992635415)) (node (lf 66526426882133) (lf 5903633724897170210836) (lf 66526426882133) (lf 66526426882133)) (lf 3326231)) (node (node (lf 48930482233365) (lf 819749697026965548) (lf 48930482233365) (lf 48930482233365)) (node (lf 12819292319) (lf 1103500666968145956) (lf 12819292319) (lf 12819292319)) (node (lf 15369789635) (lf 6494001593950499291158) (lf 15369789635) (lf 15369789635)) (lf 3162439)) (node (node (lf 15235113123) (lf 1026920777310191670) (lf 15235113123) (lf 15235113123)) (node (lf 47833655337027) (lf 6051207670890045292552) (lf 47833655337027) (lf 47833655337027)) (node (lf 1957999) (lf 7969741127546529169444) (lf 1957999) (lf 1957999)) (lf 3539315))) (node (node (node (lf 1630343) (lf 1144019866924613643) (lf 1630343) (lf 1630343)) (node (lf 846773498580074636) (lf 8412697198885266473044) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 16040714443) (lf 1044909887320621064) (lf 16040714443) (lf 16040714443)) (node (lf 2089087) (lf 972881979022901310) (lf 2089087) (lf 2089087))) (node (node (lf 792721505079361672) (lf 981884780365135896) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 105015642742935) (lf 1103472078054785036) (lf 105015642742935) (lf 105015642742935)) (node (lf 1794139) (lf 7969714097152671875092) (lf 1794139) (lf 1794139)) (lf 3178785)) (node (node (lf 6241394701) (lf 8412616112101741101100) (lf 6241394701) (lf 6241394701)) (node (lf 106115691389089) (lf 134701986218032) (lf 106115691389089) (lf 106115691389089)) (node (lf 1099005867797004484) (lf 6051252716781923729434) (lf 1099005867797004484) (lf 1099005867797004484)) (lf 3277139)) (node (node (lf 1026915284114751620) (lf 9371999931821271629878) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 40136939708425) (lf 7969687068957837836296) (lf 40136939708425) (lf 40136939708425)) (node (lf 15973810352) (lf 7305793448880598712356) (lf 15973810352) (lf 15973810352)) (lf 3506557)))) (node (node (node (node (lf 77978150488493595035746308) (lf 9060401176) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7046832165) (lf 8412697187890150195264) (lf 7046832165) (lf 7046832165)) (node (lf 110514274869385) (lf 7453223270889304653832) (lf 110514274869385) (lf 110514274869385)) (node (lf 2023635) (lf 1044936279760633894) (lf 2023635) (lf 2023635))) (node (node (lf 1663115) (lf 1026937269984591883) (lf 1663115) (lf 1663115)) (node (lf 16040452263) (lf 1117018059967332438) (lf 16040452263) (lf 16040452263)) (node (lf 14698569923) (lf 8781316788803793485836) (lf 14698569923) (lf 14698569923)) (lf 3318163)) (node (node (lf 5704458261) (lf 981901273039798296) (lf 5704458261) (lf 5704458261)) (node (lf 12685041835) (lf 1103509461987557396) (lf 12685041835) (lf 12685041835)) (node (lf 761941) (lf 882806691967041556) (lf 761941) (lf 761941)) (lf 3309873)) (node (node (lf 12819112095) (lf 9371927868729675431980) (lf 12819112095) (lf 12819112095)) (node (lf 15235326147) (lf 1103512763877933126) (lf 15235326147) (lf 15235326147)) (node (lf 66527500738633) (lf 909828290133966874) (lf 66527500738633) (lf 66527500738633)) (lf 3277151))) (node (node (node (lf 872488965) (lf 1026915282100977708) (lf 872488965) (lf 872488965)) (node (lf 15772016811) (lf 9371900862525073948744) (lf 15772016811) (lf 15772016811)) (node (lf 12175328519692063694858) (lf 7453277314084833198088) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 8523800631) (lf 882802289357127728) (lf 8523800631) (lf 8523800631))) (node (node (lf 1302673) (lf 119853613269003) (lf 1302673) (lf 1302673)) (node (lf 417811) (lf 1144039658134224996) (lf 417811) (lf 417811)) (node (lf 1098997070629994644) (lf 7010501415318493364236) (lf 1098997070629994644) (lf 1098997070629994644)) (lf 3326221)) (node (node (lf 819742003734659206) (lf 125351171489816) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 11732417495893667069982) (lf 1103490771094913056) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 14899937440) (lf 972858889278717972) (lf 14899937440) (lf 14899937440)) (lf 3375425)) (node (node (lf 2885984291) (lf 8412616117599299239990) (lf 2885984291) (lf 2885984291)) (node (lf 15369543875) (lf 6493920521460625080328) (lf 15369543875) (lf 15369543875)) (node (lf 109412288176132714901618730) (lf 8560081971703559094304) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (lf 3391851))) (node (node (node (lf 11074183301) (lf 954868683447631936) (lf 11074183301) (lf 11074183301)) (node (lf 103915728511147) (lf 1053952271081848904) (lf 103915728511147) (lf 103915728511147)) (node (lf 5436465227) (lf 8560145008904202862600) (lf 5436465227) (lf 5436465227)) (node (lf 1121531563521933496) (lf 1071965575314260038) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 2214731785) (lf 954857684640038936) (lf 2214731785) (lf 2214731785)) (node (lf 11437512784544503578662) (lf 1103486371437723656) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 66526426882073) (lf 7305586274501646270484) (lf 66526426882073) (lf 66526426882073)) (lf 3162395)) (node (node (lf 10330573015638421454856) (lf 7379562415175108132908) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 140200551833775) (lf 855775196920397862) (lf 140200551833775) (lf 140200551833775)) (node (lf 1053967672365564066) (lf 8560036930209727168534) (lf 1053967672365564066) (lf 1053967672365564066)) (lf 3293511)) (node (node (lf 6778298403) (lf 8412697182392592056374) (lf 6778298403) (lf 6778298403)) (node (lf 98530627489893313900199942) (lf 7231799291609604079624) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 13503584176538181550126) (lf 828759099465662500) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 3424633))) (node (node (node (lf 4899151881) (lf 109960491614280) (lf 4899151881) (lf 4899151881)) (node (lf 4228259887) (lf 1026937270118940756) (lf 4228259887) (lf 4228259887)) (node (lf 1513254010252492816) (lf 5534689831825006821388) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 14093884496544902398014) (lf 972885277557784644) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1812127763) (lf 900825483422728216) (lf 1812127763) (lf 1812127763)) (node (lf 7010591510958326464662) (lf 1103490769752735756) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 104576584825608357357961290) (lf 828752501322055700) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3260711)) (node (node (lf 1279072873855795212) (lf 9371846803936382615596) (lf 1279072873855795212) (lf 1279072873855795212)) (node (lf 106115557105825) (lf 134703463465030) (lf 106115557105825) (lf 106115557105825)) (node (lf 61029942616135) (lf 828752501724708890) (lf 61029942616135) (lf 61029942616135)) (lf 3473749)) (node (node (lf 3691372583) (lf 8412616123096857378880) (lf 3691372583) (lf 3691372583)) (node (lf 57730333745223) (lf 6125039683181291503624) (lf 57730333745223) (lf 57730333745223)) (node (lf 1007735) (lf 7969885242734605287460) (lf 1007735) (lf 1007735)) (lf 3408255)))) (node (node (node (node (lf 1335429) (lf 6845300747) (lf 1335429) (lf 1335429)) (node (lf 1333122666856742920) (lf 1026926275002662976) (lf 1333122666856742920) (lf 1333122666856742920)) (node (lf 128107668906181) (lf 6272640657369000624136) (lf 128107668906181) (lf 128107668906181)) (node (lf 1728691) (lf 7969885243834116915238) (lf 1728691) (lf 1728691))) (node (node (lf 11611021453) (lf 1053958868151468043) (lf 11611021453) (lf 11611021453)) (node (lf 4362477613) (lf 1117021358502264918) (lf 4362477613) (lf 4362477613)) (node (lf 48933972254741) (lf 6272586616372495335436) (lf 48933972254741) (lf 48933972254741)) (lf 3514795)) (node (node (lf 10000416900) (lf 1117009263874179096) (lf 10000416900) (lf 10000416900)) (node (lf 12013887643) (lf 134702523662358) (lf 12013887643) (lf 12013887643)) (node (lf 12913288357382577569822) (lf 999900282278887444) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 3424565)) (node (node (lf 14966579355) (lf 9371972904725949218860) (lf 14966579355) (lf 14966579355)) (node (lf 14161633475) (lf 5682227753418909384712) (lf 14161633475) (lf 14161633475)) (node (lf 13282196222757368004680) (lf 1044919782925271066) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3375461))) (node (node (node (lf 2483134469) (lf 1116987273641295883) (lf 2483134469) (lf 2483134469)) (node (lf 26941055131685) (lf 1053952271081717832) (lf 26941055131685) (lf 26941055131685)) (node (lf 14698504387) (lf 855785093397463048) (lf 14698504387) (lf 14698504387)) (node (lf 17114800375) (lf 891817192172601406) (lf 17114800375) (lf 17114800375))) (node (node (lf 1433739) (lf 1144034161448697946) (lf 1433739) (lf 1433739)) (node (lf 1466515) (lf 9372063010803357253738) (lf 1466515) (lf 1466515)) (node (lf 47834326425623) (lf 8781388846397831544844) (lf 47834326425623) (lf 47834326425623)) (lf 3260687)) (node (node (lf 819742003734659206) (lf 136347495743512) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12953575607) (lf 1103473179177041956) (lf 12953575607) (lf 12953575607)) (node (lf 1859683) (lf 828750302432985110) (lf 1859683) (lf 1859683)) (lf 3506497)) (node (node (lf 11208532131) (lf 9371846809433940754486) (lf 11208532131) (lf 11208532131)) (node (lf 13490495621) (lf 7305577260705321746440) (lf 13490495621) (lf 13490495621)) (node (lf 129207851638955) (lf 972878685319921696) (lf 129207851638955) (lf 129207851638955)) (lf 3539307))) (node (node (node (lf 1105927) (lf 1026926277217255488) (lf 1105927) (lf 1105927)) (node (lf 103915728511141) (lf 9371999941716876279880) (lf 103915728511141) (lf 103915728511141)) (node (lf 5302214727) (lf 8560172030501967134728) (lf 5302214727) (lf 5302214727)) (node (lf 1007723) (lf 127555697705040) (lf 1007723) (lf 1007723))) (node (node (lf 5436088337) (lf 94564845453336) (lf 5436088337) (lf 5436088337)) (node (lf 101717107957927) (lf 1103500665089097736) (lf 101717107957927) (lf 101717107957927)) (node (lf 66526426767385) (lf 6051225691885624573972) (lf 66526426767385) (lf 66526426767385)) (lf 3293467)) (node (node (lf 14698143899) (lf 8412580083304722071596) (lf 14698143899) (lf 14698143899)) (node (lf 35738356162593) (lf 1103503965637296166) (lf 35738356162593) (lf 35738356162593)) (node (lf 13134568226422340206660) (lf 891813891356016662) (lf 13134568226422340206660) (lf 13134568226422340206660)) (lf 3195211)) (node (node (lf 6778363941) (lf 1026920777444524086) (lf 6778363941) (lf 6778363941)) (node (lf 927851487757353094) (lf 8559964864919107715080) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 16040943791) (lf 7969786163542802956324) (lf 16040943791) (lf 16040943791)) (lf 3539321))) (node (node (node (lf 900799099506311300) (lf 981894679258415176) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 7449468971) (lf 1053958868151615572) (lf 7449468971) (lf 7449468971)) (node (lf 184723389874192) (lf 6124985642184786214924) (lf 184723389874192) (lf 184723389874192)) (node (lf 140204310257855) (lf 1044943972181082182) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 10403094675) (lf 1026926274868150296) (lf 10403094675) (lf 10403094675)) (node (lf 9076653869361651826838) (lf 1103464382010146836) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 104576584825607806998102042) (lf 8560027921910960783380) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3424553)) (node (node (lf 2214846491) (lf 954857685848326188) (lf 2214846491) (lf 2214846491)) (node (lf 869299194305052832) (lf 134705074077790) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 61029808136231) (lf 7231871359099246788634) (lf 61029808136231) (lf 61029808136231)) (lf 3408215)) (node (node (lf 819750800901554310) (lf 9371846814931498893376) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 57729796874309) (lf 7305631303900850290696) (lf 57729796874309) (lf 57729796874309)) (node (lf 1007715) (lf 828755801064947750) (lf 1007715) (lf 1007715)) (lf 9059893259))))))
set_option maxRecDepth 524288 in
private def p31737 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x11ea1f2c06f07c93ffe0cc85308e5b1b2439647658bb61a22398c7990e611be639a87648daf1f8436b4695802e1a5437c4ffd81e605040974ffb833214d27fcc29704013fde0ca80cc9feb06fc0f64705816e02ec298422b8e0a08aa27ac069009a01fa278c4f509e21a8a7b6c0e503651afe0638f6c81631afc0584f41809201a47a04ff3809a3ad27f8c04d1dad3d6e20e807e80f7009400f807a9e573d6c04d4137826e00747954085809e02127f7c08d1ec93fb63a786a48d370184047869b1f893fae3a1874106cd3fa60488097089d3ef61c58fbc9fcf069c29c475f8fc61d7a7f2c095050e03327f1c2ab01993f8622c84769ea302c47a881309fbf0a642f44447812e111a7eec099089d3f6e036828901993f6620084769fa706240458fd29faf0a4c2f44fd588ea14c27e9c0f705a23d927e8c28b0be13f3e07384529f9b00dc04d46c181621b043cc87c30bad3f2e14485f09f930a1c2f84fc588ae01841c58fc49f8f01847e2c3f507b13f0e23785e88d871b0c0584fc18ce20cf27dfc061028e04c2798c0c701823cc27dec5ad08713eee354876a8d731ae405847cb8fd21f2c3054fb98bd217c2397c7c10e5d3ede11e82ae8e0f1e643834fb581fa3ec27d9c28d0bd104ee035813a9f6301ac0d181389f5b01ac07e8fac8e931f443a44faf80d63eb60ca81388eb31cd43ac4f5b9eb602c27d5c05304b63ea60e081e68d771aec0584fa786f20c3a7d2c28d0bd93e8e7c183669f43039c1574f9f86da0c027cec2a904d53d2e0df8f4a9f3706fc7ccc289040301b41004f978c8a0c3a7cac6a90d65089e04682269f27087438087da9f230a7c1b34f8f899614da7c6c06900963caa7c5c653061d3e263b687350d6d3e1e22e847c9f0b039c13082ae8def024407382610ded3e0e3eb873a9f03045408d891c8d2b1e6434a41ff851207fa7bfc6491efb19a43ea87e90fcd1c063e387009ef702dc0608f549ef301ac07e813a9eef121426e85131e451a7e34f87789eeb18ac3244f73853217c23c6c7e90f191f5e3ec87d69ee31b0405847838f061e743fd47738fd21dca7b7c0e51e991fce3fa87f31e3d3db606485e89eb3038c7ac4f35816e02f479a4f6b817617a27a2c29b0be11c160588f450e093b560268ed49ed306e42bf81fc8deb1f4437a4f6783420b8c09e46a98fa21aa209ec06b02793d9603180b11ea204d27b1c39308a53d861618f5f9e36192274fc04b00f91ac63f186b08d47182c3348e9f0f9119de35186769e7b182c79e879e9ebb1f8c3824f5b8d721f843574f5981220124051469b8eb202c434d86c28d7b1af405847538fa21d4a7abc0f71e9d3d56025807a9ea73d440584f4f9e9e02c2364c7d10d913d4636487d10d793d3e35f8ec5025d1c5e05886c105421a5e34b87169e9b024479a46c58fc21b1279bc0b11e6e1a927a5c29500da0b840ff46dd8f821b727a4c187025d1b663f186d89e8f11b4298474f8fc21d3a346c0b10d1a1ae27a2c7e30d753d0e05b82ae9e83038c03d46f780a6028a365c6cb0f821bda79fc6c50fc21a9279ec7f50f913afe04b8ebe9e771a5c37c47b78fd21eda0f8c6f901621a5c36041e983d2007c0f84f398842020279bc7e10d713cd602880a2810301a40404f33895e0492798c1bf04013cbe037839107c13cb6010803303cd1a8e3f986a30fcb1f943344f2b81d201ea794c4710a613a5e3158e969e4f16242f6472b8c4e0eec25846a18d421caa792c1c903961882791c4a30ef2192c34fc69f0fb93c86313866c9e3f18ac7854f1d858a3c6e3ea871d8fd21c7234ec7d70d3a1cec1b14f1985360d8a346c68d1e2f1d9c23c4f158c720f4c2624f138c82188c18186589e2318cc7854f0f8c6e19da39bc7370e4f1fd43934f0d8b4e17b2785c65d0ced1c7e38f83650d3a1cea784c7f30fea1c6a783c2c5038b19a40e2871e9e0b04b416c4f03856607ec16b47cd8f9a182a3bac7d90ee91e2e3c587f50dc53c0631f86849dff1c8c0ac86d38d3e1b4a77ec7f50f153bee07682ae9df3188c2d386549def1a7439482d88efb1fd43be4ef586460c9415e823a9de71f6438f4ef186fe3bbe15682a501993bb601780310aad3bae0e7829304753ba609684c69dcf0a3c11d4ee58786112a246c485091a0eb400b87450fc21a2a771c443089515be312856e9dc318dc19982d69dbf133476ec48309413b6e1918327012a0704148823a9db30d141914ed780d203ac03d4ed580d210940404ed3812e11ac1cc84469da303f408f4ecf9d9e31b41f98c649d9f3b1c63783f718c53b3608f802f03d93b2e19683269d930cbc3364ec788120fc463343df80de0f7a03ec06901d201f2762c7c10d953b0e33487a3038b1f643f541c3838607143104ec180de11ac1ef4ebf88da111a75ec19503653aee2f685f5051a3ae623a80cc9d6f115c23d4eb581d23ace034807a9d6303a4034842100f93abe07e81208cb713ac32d4ead8c46196a755c6230c7e1962754c06901d601fa753c069084601fa752c4770e9e1f843b34ea38cd20d8c3f387e90e713a8627b86690f163a7e3fa87e49d3b19242b08e9b8faa1e863f487a09d3318443364e978c9219d474ac7d31d271fd43f94e918c5e135c325410d821a058a747c6310c953a36249849500693a2e3258e898bfa0b0a743c1c7051e081a742c1fb0439) (ReplayFast.packedGroup 6 0x18fc42688cd0a2a05dc74781a71f1d41f628387910f7641f42e585c910762304851c625198b0cb43364ca78a0e1e443dd86110c2e19b434185db20fa232c2e58865865a20ea283c08b011e21942408507116e326628a84fc8a0f428c43286170d0617842f186871006022c0478089011a125c24c83e51156141c29c819720f2329c65184c102723262283c6170d0617842f186870a0e067418e853920f2331283dc51320f5429e76f88aaa13b178c0664865a146219444d85170116022429c8535034e132c8538177213a1b9c34387d70c8618fc4268e8f1199429e851808b0112183431286831182176c0bb88cb0dd217243dd907ea13b428c432889b0a2e427445b9081a13e142a432d0a30c4e420434383310cda14e429a81a706d6132c27388651156233431790a58c963e0c1b250818c4e428c33690a5210241f434485390be2065c1b59058a103428c31f88cd0c52022c04486670a7214d40d384cb210205da852d0a30c7e233431487b90fae14d4265864aa147022c04785190a4e22dc455848909fd428608d8178a13f0c54336509d8116023c27e84891155426e11985c2a13319a42fb864aa12f15342b8509586562192849c2330641424615485f0a11f176c342508d89d23be2845c1c1047541fe047808d20fd42260ed8250a10f1f5c3dc50859efa192a840d0810dcd420e08d84a2a1031f5c325507d811e02342e785db20f941fe2a185b4a0fb16cc465507b890a13f283cc09101ca033283bc39108260f7a7b1cf63088d41d602b81eca0e709dc1af8336a0e318940f6506f84ee0d7c7b88731066d41b601e83ef07b23fb67f68078a0d7024c2958527019a41a601181628a07140c08650678aee174a832c0eb1d4f013c75350638c42070c01a854f03dd41860c682d1025d417e06a8041013541760d08138a0171554805505b80620f9282cc0ed03650e761ce839b0c4108ae046827d0455415e1bb866ca0ab3ad40ca801d0271414e2f08682a0a30a2c0768371055d413e0768f0e9da30144768504d88b61ae2825c1c5058d41260738f4ca08f00bc08f504586e619b2821c2cb02794106205903f80f240f6356876d08f91cde39b8362a07715342b750398bb6171281bc28d055d3fde0358ff6a06b031c0d950338a82159235ac7070d6a1f1a818c45d0d7140be131866ca05b0d6c15c832686870d0c0664eb9834a3ae2815c38507ad40a62ee80cca04f0e541e5502588e20f9275cc2991d71408e23883e2a04315342e3501f8722407623883de88ff1db423f501b806607b280cc2c30e3a1ce41b15017882a0f7a80acec50d25404e132866ca0233eec23f500f8c4619b27fec4c102693f661c883e49fa700940f34fcd88e63f1e1c883de9f7f03642058f869f7b1a6438d4f7b8af63da61c283d89eb7014c072826501453d56340829906b53d261c883ca872f19a43a08364872b0e5c1ca86209e57062c35c4f0f832e06ca767c04b1d653b3607e8f7b02713b1e07e81389d2f10641f142ff828e3d2217bc2f70c320bfa33bc0891e55123632e86768917122c246469b88be1a6a3fac0db1fb11fc622d847c8fdf023c7de47ed85023f4a3f5c0671ed11fa632e8e968fc7162476747e180ae3b323ecc1811ff91f460378f5a8f9f06047df47cd88b23f1a3e3c0891f991f1632e8f0e8f87102c763465b8c46196a03cc06100f116de32f85b68b67197c2d945b58cbe16d22d8c65f0b6116be32f85ae89ff198427f44fb8cc213ea27bc66109ed026e044809a84530234114415d811605721ecc06707b110d6047843487af019c1eb43dd80ce0f721edc06707b507f603281fc826b018c09a413180c604c2099c063026504be031812e8867023c2194437811e10da21cc08f087119ce32e867289fb198427e44f98cc213e233ac65d0ce919e632e86788f8301ac7aa47af8fb21f323d1c7d90f5d1e063ec87808e531f6439446ff8fb21bfa3cec7d90f451d763f487ce8e1b1fa438646e58fd21b92348c7d10d211ae63f086b88d171f8434547438fc21d723a0c7430e811c963a187248e2b1d0c38a47038e861c0a376c7430dd91b563a186d48f271e743c947798f3a1de2375c79d0dd51eee3e387ba8f631f1c3d8475b8f8e1d6a3d2c7c70f491a663fa86988f6b1fd43da47ab8fea1eaa39ac7350f891e6e39a879a8f131cd43c4476d8e6a1db23a6c7350e991e663cc87c28f671e643d9448f8f82123a3cbc7c10f2d1e1e3e087868de71f04379468f8fc61a3a3a3c7e30e8d19a63f886688fcf1fbc33447cf8fce19a23e4c7ed0cd11dbe3f586688c171f3c30546998f92182a247c76f091d005e34c80168d271a4c00b46918d22005a347c68f002d1a2e3458016a01b062413e83369e9303dc0318f4883ff01b40ff4eeb812a3baa773c0951dcd15c63128570840f01b4103420380da080a102c06d040908ee04a823a8cab188c32a44b38c4e12ca09fc06b027d020e034808281470244051413980d604e22bac6250ae915ce3128572896f189c25b44b18c4e12c225ac627096901fe034807e8caf188c32b46598c461962086c0930219058e049816287c301bc1f043e380de0f8a760c3991d813aa60268ea89d63013c7584e8780da3a1a805c5530069402639087118f8e1c42803c195027904de0358195026d40160cc81b2a0070d7c15050018ece)) (q (ReplayFast.packedGroup 6 0x1e47ca87c6a15342a43b750f78bb617c287accb502ce35da879c28f21e3071c10050ef8bf21814262424b8e3a1d7412582c8a1db07340e78620a1d706fc10050e980ca06d434550178722405a873c0ed06f20aba872c57f07b5438e07b8f50a1c3023c23086b8a1bf086c70b50dd81b2036c6ee50db81da065c06650d981da435e0cc80cca1ab346c2008d16a1a711cc1f147f38fe61f4a74dce9b0c9143462a18564a19f42540668093064d3fb67f683d6a18332440a58c76a1730c1432c50b780ae0492853c28b055d425604a82910199420e07980f718f13d460318f50a0ff15b40f642a7854e0cbc7a9c09f04d52336233857707b123060cd8105027d22de0c08f53026522ae779873a91370cfc15c8320907707ec704481f8a821582401c4b909451bfe3d5879e8a0f1dd43fc41278c82168432b4123824e0074091424f8a0e22dc3758089011605dc0d3853d116e1bac044808b02f2093c46684e70236226a283c5071136093c466881f0dfe200c043853d0b4e425240fc8b701160224265881f1156045c24190b88a0f093c46684e71076141a442c3bb096d20ee37f88851182173441d88cf865a3a643954507916e141c467865d0fcd22de12788cd0a2e145444d88b709ce124439586fe910b1bfc12788cd07821694258861b0add2196248872a8ff71244258478f89ce13ea37fc6ff049e403c46646ffa14e1bfc08888850f1e23044328617096222ac44d8483099a42dc28b84a310761fec83f4865849e23342d086548f1f429c37f8111110a21941d4889b096243043c78ef305920cb40ef883a90cb1bfc088908310c943362af90c38f3a1ee2853d0a7107642de12788cd215b188c66250a78dfe42b444d8517110a1bfc1d190ad113642dc83f90a6a16f199c3fd50ad874604441e188c121071734044808d03be09443878ef30f3a3b7e16386070ac9232e044808d2111213632a86150ae11fee12788cd0b9a172c46088cb0b42153432a856f0ae219041d181d31156213476f877b05661c9416146ff910a1bfc44d824f119a188c045808f0ff641ec45b866d21060cb441d85cd0b96230446585a10a9a110c29e85711eb6113a841c8850dfe226c28b88ab09061334841907f8a0e233c32e8f0b8ef21f9a29bc1a70a6d1fee37f889b0a2e1e54376808b011205dc3c9c1a70a791bfe27d88b70a0e233c2598481218222ac3c787930c6a146c37f87810ff641fc2638f0b0c2e093c46686550b1204a430f8617049e2334198881f025a213418081f300ee087c0ee85a1118141fe26a881e89f71244259424f849e1f5428388cf1eea13ec2cc88c0849f13ec46087b7049e232c589c5c920fd093e86184fb1182173441d832d0f1a093c04790ad116e42dc866889b0cda046c58950cda18613ec46085cd1076431e1968f20a15b022c047907b2159430e28388cf0cba1d748618515116d430e3c684fb1182093c28388cf0c56145c44d8ee30886189c86083bb078a1424227866d0966221428c832d0996165c051864701ce1f4c2f88e93218d430628388cf0116023c2408491218622da385c51b09fd13ee312866d049e1c2c3ea878d219a1f4c74986e50a0e233c315865d0116023c044832d0eba20ec2e581771196069c29c85190ce613ec2e788b708864302866c5150a2e22dc85f889aa197124425a50c98b4615ba863c5cf0ce542fe24883c3096942562fa80ed0a6a066475d507d8f921eec2da470b849e41f4265870b110a136444d83c3096d1c2e83e84cb049e0ef425b90948dc71ed4385424f8dc6093c28b889aa12b226c26788aa849f42fc45b84910a0e233c315824f0c92192c26584b10e560f0c44285971181093e37190bf116e124431386670222022c0478089011a1f543e986e50e1a1edc74981730cda0cb441d8251049e074c84a8443119641fc2da88c10a7e43161e18572a12b42fc45b8507119e18ac28485191e160d7c84a50bf8222141c467808b011e207c85f87d50e3a1e341628609218713fc28d88aaa17f3a4445546e38222022c04486e302f142b6790889a8dc742b445b81110116023c37386e31dfa3bcc27e90b58c120b12856d0b5022242b285ec2331d9542b628388cf0cba1f9c37590aca177132c29a4f23899e3c8a85ac1110116022485a84810922226c45584cf2173128c3bd86ed02f142d608890b50a1242dc4608625217619b285bc5c9217142d628388cf0a3218ac85b87f71e160cc433985cf0a4a14a44018087011602240bc86e71de642d485e8505217e0c84860883b045a033404f844ea18317342e588c1119615342e050bf865a0c6441d85c50b96232a85ec50f064642ee196883b0b9642e622188caa16f022c04486e502f142d615882c4a167110c28450b18aa200d2857c5cf0bd942b6045808902f142ae3c790a98eea128a83ec507119e18ac3254f8f8e8e1da2653c5510a9e00d23c8c4910a11141e3c888cb0a0e22dc2938ca720fa142c34186890c1a427a3c8c507116e149c65387650bb6142c3418615063a170a283d0a91f1e22ac295852d0a0e1e443888803010e022404685ed0be20a6c8558fe3049e20ea7f1c2a31fc542ae40180870a0e1e3c3eb90ab119a168478088c10516173406682ab107542ae2c4862f0c913e3e7c790a98bb641f44654f8f8a0e1e54376878f0fae022c04486830c86) (ReplayFast.packedGroup 6 0xfd41c78bb8a2132eec037838f1a3143be317864a9d033c743244d2f95be19b25ddd1c900de2eec7408d2f081634b2740c3f907ea34da5ddc06f00d22eec5df4ac380de2b0c74083f907ea396a740ce510816393a698c06f00d233ec3f18d3107e231ba5c3cb8f08022e1a67dc3f919f534c603780690fc631ca67dc3f507f63a0a2b3c5cd03be0b2488c8566971722c45c54bc78536083c8d647f38fe63dd2561c06f00d2310c62483f1188d231631f86549163009c00c86270c4a0f2a400c18108b2017c2c0c6b9200115f6321918687bb144c88440f9a39203e21c7c4af233506f60de840b081a3a020dece7d081e39fa07cc0f900de01a45df8d2d081a102c20091b707ce01a40378bbf00d6335c6988d2f0a6633ac0a38d331a32194c0368d05104213b41e18817103618bc32387d50fa61e843be90ef0416158a07cc0f907ea0fec69c80f907de0fd469391df23b233ea07cc069178e01a40368bb500d62ebc5dc805f23e22ec40c091f5178a2f0c8db91c308b20fcc1f480df0ca603e41e984bf098606f416a82cf0112023c5ce844917810b56034806d176a0a0c13a8bcb0bd62eda167c18101623dc43798f3b059d06f60348bc51772194c561806d176a06d40de80fb17661e7c3e9856d0ac6191c46242cf830207f4165812d061a0d740d640fb837a06ec34c40f980d22b0c0368bb500d62ebc02f8801115a0b3c16a828105a21af47b28753002603e407d83dd0b0215f48fb42d580d222c45e542cf8afe0a0c35e875307ba004c1c7838d1eca0b5416791f78c8e1a643e951f5829247ce25e8816a3e314cc5ddcbc507e22f0a458cbbb0fd21a0445851ef8eaa1d4c76286bd001604c28f6c7210e02087a8f5c3ed18b547a62a185c90ac146468c88c2aa3cf19b41b9830ea0eb15b483a51e59bf6082c71151e387f634e28f0c71d0591477e036820b1a0d477672791db87de39228ecc56d22f5475e282844e9aeb475c6ba8169195d475e0b581651945475630485fd0989474e037806b1a82050c67551d18c5619ca8e7c4430b81473613182aea397141483451a7871610ca871c18721c541a606090688d8301b40348c2900be31d48d382830d8147260118019023d471e3ea8be18e3a0b0a5cfcb9f174205a45f04b9f82d605945cf51c5a36a310a8e1c06f00d22f241f98bbea38301bc035806917be0fcc5ec51bf80de01a460383f317fd46f61e98c66a377082c6fc46a38566172c35151b98c7e195a894c5cd225146de03791b707ea100469251b780de01a45df83e91779467e0358069233d46d61fa84011c8d46ce32083030cad40661599018a36312f46a3506d870a41b28d7c1dd10bd46b6037806d00d23094701cdcb042a380a8d5c209041630ea8d4d1190585469e037806918ea15fc63251a586620c02454c06d003200940f6881b03ba373a44cc06d00d601a444c8bd102a2334244cc06d00d2052c0a28bb4903b22640fd8844900f20744034849915207ec42451a3989205245ea519fa33a467c5dc806b00d246860a08bd4a33f01ac8ce806917f546768ce8147029a334a8cecce9028634fa09ac1fd0d9604d28cdc023003204928ccc6410cad465e19987c5232b0d8c8c9c7410ff946461048c3ca31f1c74162481d83f620728c6c06f00da0fec1098e1ca3172fdc1088bf89b53084c10d8da8a3130954157514b822a452a41bc1d903ba20da673c06d00d233c467382131761461e036806b06a2461615c83009abf01bc03580691abe310c0a38db8a307207440683d3102d460603680691846380410a8dc8a2ff083c1058dd6a2fb210c0fd8882a2f700648bcc02503d945de2128082a2eb3acc00f8206a2e71aac3aa83f507ae001c03c5073830641ca8b8c61b0c3e07428b7c23b22db0ae48b5c32d064545a60cd8138a2cf0e141f583d68e1301243844f39809e3ce26dbc47307bd36be6db820f1b5d459605d80b90d0217a28b1c6430d091d8e21a85d30f321d8a8b0c4f302b93f060c882851f81457e07280a2a2bb0e84310515b803e047a8acc27b03f91c26071807e845308a438487350ba5444e88985d2a2af0f2402b8572a2ab06c429c51538f921eec2d751519ec6113a44dc32b1135453e21885aea29b045408d8918a297046c408402b80da080401580cc8f171e2c0bb5149865619b28a3c62d0c8d451602580809dbf13a4395456587523b7c25286050c12159488c82c49dbf1ddc3bd87a50e4a3b7a8a1c3a9220b150c2af45fb8bf617f488251418c860d1c343513f832e425289ec62b0c8d44ee2218450845f153411785c2a19b43342d751398f3e1ed42d751378b9a076c14f8252a26b0ccc1b251339bfe383c2d68e18a26307ec70b5123812e0254891512f8a2e44b608b91068d4718ec2a386a2a2570914661512983b6159a893c1df058d44963bc84a0a24718542e34ce199d233840b38c84a2430b1439287df0c95447e048801b012a00ac0f6826ca23b1394258511b8ac244663d28720a22f0acc08a82c4a22b0acc16251138f323dc2888cce502ce31f2887c3750cd94436312866ca217150c2b05109890a128a87fc097012643fa782c63d1e09441e24184d1094544162519103858a4406392877aa1ff12442874f9d865e3e7287ec26d21f7006c01581ec9f3b024404a8f9ca1f3025c04a90389def3bdc3fc4f95806e))) (q (q (ReplayFast.packedGroup 6 0xb56034865305a91b061f384ec87a3144c24284a080bf017c0fb80f907a20b3c1f388b1028619b40348d2b18050f4607c8141059f0cdc1f3918284bb19cc74a864a80bf0f9c07c825d02821ffc19b83f307ea22c40fb80c300da01a40b5805f175a30ac2248c6b07a230f4167904500863e1460e43d184ea2002167c337071601a41fa83f300da30ac07c814101be05ac5d687ff08b203cc0fb80c3187a41147c28c1d21d2400202fc0f904ba050433b81f70ca620841f387ff01be060419b83f308b20fd445884cb01e6017c40b83d3079e130c25f86470fb61f4c3ef87010e821b041678043159a2e8487483d10dde0a041b181ac974301b40348bc717492b361f388b100da01a41048ba519ae19b2167c06d00d2017c6048ba3159a341407d8c0d04ea0b3a360c7ff00be074c1118bd7043d0976360833707ce19dc0fb80f904ba22c4683425d87ea01a48df825d00862eaa12ec06907ea2e842248c0107160f9c45891bf0ca61164079825d17973b94276425d811e01a46828bf901c211ec336876922f60972360cfdd03ee0f9c4588d0701f20cdc1fa80990a72472c3604bc79a0a3082400c0df10010f4606f818108b20f447a781ad05a20d8a5d5d1d917e92e7e282816284bb01b4034805f0ebe1a3c21a85ab04ba2e7c0dc81b718112e7e0368069183e06d4605425d8186009412e823a8de3079c2b943d18de21bbc36486b907a204c25c5c5d706da34d2561c8b1171119de1f383370cee0fd41fc83ef00da2e2c0fb80c30a7a2b0c71d866d21ce097c8f24ac380da083c711467781f219dc19b814523e51b060348b9e8cef14f456181f7066e03e40348d3118da0fa422c8c5d17961b045e38bab031a19dc62a4bab81e601a402f8f4f0112023c5d5844918d12f1e0348adf01aa03845d58d05187519de034818717de0c5433b46c180d20cdc63681f701f203cc5618459178e01b461480c3018202d416582d118aa0d6c33785351eaa41ac5f7808b195e061c3608c3a995f01a419b8c6d03ee03e40798ac308b22f1c06180b5055e0cb433b46c181c21b025e5c06d00d230a413a8283187617ac63a4bc780da01a4614805f06f20dbc61d8c5504ea0384168818d0ffe3d3a561c0f903ee01a40a08c0515be443c03480f902823494602467780d234ba0fbc1f7022a03e20fbc069178e01ac5ea83370cee07dc5e38069158614cc62541f7978e01a4623833708b203e40358bd501e601b461180c3018202d402f8bfb0ffe060406f8bcb0d9241843ec8131187e0b2c2608c4b03ee02c437981ad06ba05941ad906b17cd07de034806d03ee308a5e5c06900d62f540c0806d1846017c35e828104f6059461f8bcb18592f1e19b83fb07ea01bc03691dd1c22397c10591d91bd12e1e0c786b5898204c219bc06f19b20cdc35a91b51c9d1ad666c806f066e1ad472a840d1c9d1ad6037833719b201b47068019004a082c83f8de6866f336419b86b5170e32bc8ec8bc6995f1ad4037806d195e38841078e38995f10348c64b8799b201bc19b8b871a0d2cde59b8401080e39fa59bce71081a39d2366c25f1a751ad61bc8d24866f336407c806f1fa636e48348db5066e01bc59b8d04866f01bc657806b1a8203cc0368dad0222474c06180b51aea3edc6e0818d05020b4483086cd04161cc46d3833706ba0abc11e82550d6a36c27dbc0c3016a01bc1b6831d1b623edc35ac06d00de36b40dc827b01a21ad4113506999b23f4c037806d041e36b27e9c0f902d63f4c037906915ee19b2834cfd319b241a40378449170e19b2834c3e7089622c43364d8d841e36327e9ccd901f201bc05a80190cd614e40b28fd31aea028c1328d951a0a2f1a7e9d06919ae475a5e3cbc700de46b4799c20b1bb134ee00c8fd29a6b19bc1ad4d2b86ea34960608d11816a06ca683c0c1016a34443364cd980d201bc62180c1016a33646838d1186ea06ca66cc06900de03e45ff8cd91a0f01a40378adb0cd93366037806902d62ea466bc0b500320cb40514cd58ade2ff630d84b48eb701bc0348bfd18060fa45ff42d59776317c1f48c6e81f303e416a875a97af09d42c0475ba3921d6a5e5c31d17cd2f06035806917ae0fa45ed4bbb87e647aa3adc069236e2f0a07cc75b080203e403791c91a5922b6122809a8eb703e416a806f23923492208c7db0c9903e603b80f905aa0fbc20886778982205a28ec51d0f361b3a208c06b239233521c7cbb50afe2f2a16acbbb00460064799838f05aa10448f18bc0882303e41c78bbb22120b5466c84c10746132c2c486530cee10443ad87db0c9a22b233bd10901f20e3c16a83e71162119466c818f0cee335c68946779a0a4114647803701a219da66cc06b19b1341606180b5208a40bc157467780da341c06180b500be0abc2f5823d1a760a0c33b4cd780da083c6834bc180d22f0a16ac38f07ea44241f98069177603e40358baf098211940348bc905aa194c0358baf031e017c66b8bb101be11ec3b390e10d722f0404484491739335e26581a7102e22b40ac86d50fbe19321c7c0f900de0e3c696806f00d22efc2068d331a0a01ac66b818f08b6036c02f8d2b0b013416036806f1a0a09d41418d110bd634d2695c06f0112023c64584491a550e3e1c78bbaa3871c941645187977234641fa8d1aa2132eec884838f1a35442688480691776) (ReplayFast.packedGroup 6 0x17b2916c95f133a48ae195900ea453077c16443a1806600841d046f1819602ec37852278a8e17442d75225853617d2911c32b05720cfc19146f1855e472a1d0c3a107261bc2910c11b1fd53b263128ec8a3e3017c42151478b16451a7f5c5fb23e11c7e199871e8f7f3fac3df521f89320584285521d83ba207a90dc1dd1fb948661a291d6a42f162c32452158e461c943bc86690c02129a85ac3510c861a1a816d0b5094d35a608d90a89a83058c8164d119a821a1a18dc31b1a2235a41968539198a48543098ecb241606ca90ac193032e0c928bcc2b9069e0c826b4c32d0552099c13591cb2026111c30980311d960c840ce81629a23428c18d832d1ad2057c21d809722f234428e3c65f0a8617247b9cec30ac13d4e15991c69a230cb429c8cc50c260c846888fe31ee63d4a8bcc43b065a025c76482a9054e1844309826704d6142c19080a102be0d048bc80cca2a7197c2a185c922a53d4e7f18f530199482e05b920aa427095c2f85211a27e192a2dac6070b69483e28d84f6891b18d428d848c9ad7025c01a811f1ad54836064835aa417058c05d8031088d4826197900ea40f03fc08f52018776480407f84b4a40b017c445488980be2222901c05f10a548061dd811f0969031608882c4804f009c06251ff85360d9a7d1cfa30c9547f61878b44a3f718dc1998674a3f300c40108124818b031422351f79fc617c2834c28720d13cce1438f32a2c345843fc51f585663ef488a51f3833604140b151f18c9647ae3ea871d0ee63f4a8f3c6090945440688084a2a3cb471c326471f8e3e44528f1c65d21d147763dc87d70c993c2e78584a6a3a7194c5fd4fdd9de60b227aac71b05850c6e7ee8f55063544fe8f087d49f1f18fc8294f55819202ec7aa87c3836614e20dec1bd0f850c6e7ee91dd1f1e3f7422383a1073e44fc31285f11e7e0c6c30c867d22d544fe1188fdd088e00840f6913e8637188418d8686a27f3f7422380271f1e0cb4137809f065a14e4336913f23a5477e070868c9f1f3f747c791dd84b23d8a8d6c48323593dde08b8f76a3b300840f64f8f863a0cb47c751d78d0e4736306866c9eab0cb415491cb088e00c48e685f11eaa0d147eb4f55855245ac30c8f54a3a7184c8b551cd863a058c0c9837ea39711bc2f851c189063c8a8dfc5a10ae1460e2a385d10b6d3f767ee9182a36f13ac29a51ad82363c8a8c6c5a109d9460e285861119893c8e3178f22877f0efc2294f1d899e0acc08d8f1d1d1d45d61e3917383ca15ca8b4c5a3077a10aa8b0c7d71ee9456630382c4a2633bcc1624fdda2620cb41188161087e025c29c9159016a027c7ee515982be06ca898c31d065a19b43068687087644c28a1c7af0f7144c61548f3ea213064c06650e98eba1f547ba48b780c622da83ec65f20f9439632e875d0faa44f286dc62b1d39434608d84a9895241fe88082c8a0d7017c4385069852617ba833c63f0d0d3f7601a845300b60aac1374f8f9f1e19b27e9d0b509453f2e32e8fb78c5642127becf7d0c993e3e3068f558d0e3cfe7eb85f09e670a4c2f84eeb860e2df23b1c4630ec508ae0c4822a9dcf036c8b94daf81d2020a6d4cda91b5d3b6e2c99130867b09f419e4ed988ce419a71dc19f20d5335e239905a8d37036c34d48ad8c3a335a01fc03f115938e6144917497770fec5dd4e378316458270dc5c92285380e23390e49bb70a2c86d470b89121c2a634c27d044d1fc606f87f08fdf117c3f747eb84fe1faa0e4c1c918d12fe602d8bf8978f115c5e34dc1833e2e7a3ffc0e70ffd36e62e490d09b6b04148b44db186661f126d6c1a51ea91f6603187d88f8f03443e34d7586563b62281c19f0a0535b62dd8eea9ad70e4c25a4d698a16187c1934c3788ea0a4c0664c17986e305c1078dda986f08241058c369ab715fc1274d5388e241da6a0c619064134ee27285349a6b0ae417c4d3189ce1962697c6350ce534ae2c781db0b9a207a683c289040934162c781db0b9a33ee10f881f0f421bf266cc02f003a07b266bc32306520cb47754caf81ce4732635c205052e3f2a634c2df040530f630f82fc98773cfc03c4c1f837245623f1c6390c5e18d455e41bd837a1f8a605c32704aa3b6a3e1c1bd18de1f0c6394c01823628ba0deccfb03792fe612a856d17df07040f54bd78922142a5e3c38708652f061ad832b064d2eae0e38ee6974b380c1078f32974703a48bb4ba1832a3db2566c04707fe156c1d74ac38aa611042e042f5812e01ac17a82ed1e4a18841d08034916308cc13348018c2a183c30d8f251f311ffe12c875b80aa028a19bc3fd01aa11641c283371d4a459a33bc76b08ed0cde1fe804101aa13441d68f8f08ed0b5676481b2859f03ac8bb41f78106020405d80f980420f7a02fc06b066e017c07c81f707f20fd46b541f780d601a45ee83f117b503e602f82cf00d601a45ed91c1066e03e40fb91d9179d07de035805f00d20b3c5ed83e703ee0cdc07c88b12382194c8f38bd300da08245e842cf866e017c03581f707ea0fec6b6865300be0cdc03583f507ce03e445881f7059e479c6ad42cf80be01ac19b83f500da083c6a940f980d62f041f783f51ad1017e33b81f7066e03e41f783f507f6017c73c865307ce2b0c0368e1b041e479c71b40f980be19dc07c81f7066e0b3c0a082d507ce13b43138d070eb5)) (q (ReplayFast.packedGroup 6 0x3f0a36ac02122bd1a8e0b18d41064910be0758e3883ff007c0ff41c5812e0c6c21f921f0daa42d490c88a50b9e071421790630d46260444e8a0714fe271c5198a69056625fc4188a8492ff164426981d923c91a8e85a843112fe28844ac8a0513e228042e585470c761a8a510d0b512fe025c83589fb1063168483388310bea0cc40e9829b203127ee276853493430764918431187a61644269831092ff10c44a389c5138226c42e585470c721a8e1e985af0f721e8c2ca8582885f1b540e290b5063610bc4c08a7914fe271c0ef923124b21c82217c8a50b9e42d4218865f085e419c80783150a16120435182b312fe172c4fd8a770a8e26824bfc65f12fa25fc2e48543134318ec54446a38862251c4fd89c2885f10c421789a10d45282e0af83550a16185c34349a18b9627ec53b89a114f527ee2e5854303be16bc861924a9343151c2d787b90fae42ec74746a392fa260c4bf85c90a86485c84385ae885f27244a389c3138a162c2e5854303be18b474e41c58daa487c18d8097038a418c21790b50d46046c28b923f13da297454f84cd22010c46188864a92a71eac3e9442f914a173c85a84310d4610bc2e5811b0a2e197c334876f0f921c943ba87bb222a16bc30285470946274426789e88d47046c28b86250cda168483388c5062a132c285861b0ae215bc0e983a3095110be08d8517085e445439187250ef21f7c35184831e46128c26689748d47263c921896a885f046c28b8953128a13647f543118fb61ec42c141c58daa0c6c2189219038a046c28b90b5062210bc3229067201e0c5428584810d4649342e681df059248541d491b713f51a8e83383310236145c35189a103be282c14f901894170b2490a83a9236e26ea4d0c11b0a2e254488a9215075246dc4b946a38cc617344d089510a82180631d91f4885f046c28b86a30b9a077c91f8abb13da445439087230e4a48543d287790cd20e8c1d4881f0c0229742c484a3099610ba351d23d13490c4608d90b5247e28844f08ab9222a419c38e83310e723f9c1b241c58a2e22942e790b5038a419c8078311062a142c2408a0b0d452a268a185ae8d47197c8a9895f143e1a8c4d64a0ba16a046c28b91531d46197c91c8999129a1c6c2a389df856618ec34c41c58a2e454c0e248a58d121a0c30b860d2101071632f811b0a2e48fc4ce81c513c522566ed85f08b6b1c743db85b505891b5690f843b0636025c36a862520c6452492a48318aea15c41e390b08f7f0cc478c46d58daa10ec18d8097086214d429c89df0c4646dc8a487bf114a20c444a8a070b9a077c925879f0f6a489c50247bf834e1efc50581df15123e04923513d8e3a44e639c8f909513077c9258a87a4a61ea2505d14d24911efe091897d130225a446b85c90a8604543df81e91746077403b8bb293bf14d42658539012e10c454488a5106222540ef8a0b113a277c5034a0b812e10c42e5854324961e7c3d287b50fb616bc2e785ed0be2162489e88a1249e282244ac539112a277c50148318a7220c44ef8958914b025c2188a87114a261453e8a0b249e172c0ef85430be244e49254a89834e2a248ff898114f22a142e681df0c56192c3ea87df0e3a1d0416183670c0e0a6c74e925d8b1217d28ffc1a724ba172c92f8a7b03be150c925879f0f521ed43a085af0b9e47fc2f8525f8b9618ac32587d50fbe1edc3a08367053617c42fa85cf0b1216bc2d98607047e479292ec97d130617242a1862b0c961f543df87a10b12496e0ee856095132a1c4c28a7d1512077c92587a90f4a1c943ed8e8aa4b31e946955257a2320b227d2cfa50be93ece7d985f4a4ab14d429c925524ad1b5629c85350daa18948a4843b24aa025c18d921f20c6495e27685a1245e40dc2fa5255817203b47dc52538e823e42880c48322024452831c3bd0b46114c2b78f590c3a45a40379062885f114c7ac842ea0c718941de85a308a615bc2ba861b0c2a014c831525181da40d41574f539ea63a3a927c1af1ddd1efe0d385ed0bea173c14d87bea497150c2e48db90ac20e8c2c484530bda17d404c85cf053616bc37182528dab0c6c36a924aa49b26949158962a49714d429c84cb034e4934925522d83be48b2926c1dd2459492e265899b03b248b2924c1d9248f3e44455c8ab0591479e8f382c693bf0cac8a4915513bd48b608d8517059212a439183a30dd6114c04c817aa207440c89649df8c2606bc77780cd0be20d0492346d58cbe0c6c08d8517086248fc36a89df0b921dbc3e48ef30f7648a408d91150b922554913894e93bf1b5432f811b0a2e10c491685cb0ede1f2477987bb222a279491389dea45b267c4a6922d1fce1c7a36ac6d50cbe145c2e4876f1de6046c0ee82c88dab197c08d85170daa48b42e5876f1de641f60ec82c88dab0ae421886d51d47197c28b85cb0cd21bb43b78ef302360b24162860720fa0894121823f21423a8c0ad833106511b5608d8517133a46dc29a853912de132c0d3898911ba44b403b877b0daa05620e2d1150b960712872c59721c9491e1498320a48b3bbc2f8524389b23a3a920c63f0d0544e62e79138a47f046c28b923da1763faa91dc4eb1df148e688a894ca4330cac90c52178c5a485a3dfc7bf0b5d48de2e785f0a46b162414d85f2a467077c918c2b3058545761cf915ca387470c334522f8b42) (ReplayFast.packedGroup 6 0x4ac695884cf09ba2362958c97909ae235a534ca6909ae2472957d2af09b2133c4b552af92f2134c4b452ad94d6247c26a8a34a5572444266892aa553260c4c784d111c53a760ef8e9ca54f3e342144a9b8c662a6a952c0b9016e0d6a951c1df13454a8622b85808b5f150c2d7529f981e37241078dd69dd3146c774529d86660d8a774c4891dd14a6e1828656a5333e2423d52978232159294ac40d15954a4e320923a8f0718d43c18672a52349d4129528f88da3d8a946c75f0ed14a2e1a985e30d094a262958688a0c7121483151ff86a647fc190479d8f3a1582943c3bb08954a161da84b48f071e0c263528381be1a32208c4110ac13ef60ef82b31f794a062e685c9134949fe0708478a497077c92544118f4a104293ec5cd0b92260293dc3651f063a427e5c2c51f96131a93cc077044549de244851b09f13ef631e8fbd24611ebe159863d0f5d3c2615883228e1f3c2491845b18a8616c2128c1df0e1e0942761c65f1d8549d638a87a8a21746a48854d0583f63412939c71d0da149c60fd8584a2bb11bc8ae8446a4df163440f526d8c7e42e2935c39d07c949a602881249d2b192c74a8674a4cf042409d526588620e8c225526385c20c82930c6331479126e01780330935440e08c9102a4bf1d743fb8672a4b7197432f8abea4b31f6c3d88584a4ab17842f6524f85663c1a53fc4dd14fd1a2e3458745075d493630c8684a497426439282c30c0617f48424a718cc2197c5385249853e0d8a923c05f1019490e9138320a47f04e417b523d86460c9404a9226a473024c04a8324a44f0af415f803486fb0d141be521b8cc2197c557520f8cc2197c4ec50998fbe4262900c287047547fe1498684a3eb0c848f2cd6d0c4147761a286869eaf018c7ab40c5890218240625195a32a19d28e3c1d9058534be28d8d2ea2b3146c8e840c5818a12d20e1c1c303cd3f76244920e8e1f3f74387515385720d4419151318e720d9a894c62d0c62279a872c1150591433612282c89f971c743bf431b863617dc30191209d3b3dd44b3ce9d0faa181c5f0479d8bfa46a20e2d13f0c99009e0e28027038a35ac0e28a89038a189c66284910a16057c1888967238e14e429a84cb036602e407280ed08a617d42f883a3078616242f490b50f3a18a47e586470faa1e8438e90cd2252254488b88e0a19b278488b8938a13f486c373507d8dce1bb477986690c060b127e5cab9134a297455d89ed03be17342c692312232207a7dbc1dd24610c460e283111ad7139c29a46f1891213da013c0270c4e1bc42238033006200841cf8d6a8de3452466286f09f67162438fcfb30bd91b5608a81ab0e3d0c460e2831115121b52745c0cb01760abc2f84291864e0c8c148823a9513189c8a449ff8c5618bc54846d58c4e1b524bfc62d0c5e2a7236accc50da9259e0649158914b18741904311838a189c8a483108dd3044488a431ba10a1dbc2fe9130862307142488311078612d418d86e88f3b427c34346e98a7216d67b784528b6702642294311838a0c6c18884910a16057c37485b30cce10c42da45b38cce1244285815f02b610c4511899d0a72069c49d81b3022a03b42f885cf20fa1c84391871d0f761bac39c85b323ea05ca374c1c50dd210c4248850b02be17242da46e9838a0c6c248850b02be0c440ad8431133a172c29c81a7127606cc08a80ed02ea17c437386e90b9e3bcc3dd8a888b6b150c3ce4311838a1244285815f06360c443338431114a259c248850b02b6257c29c81a711fe283c08a8e910faa1b9438e85b502e6090c16448a586220714248850b02be199c21888a512cf14d42a184cb0a7206cc07685f10bea173c2c491dd0b5d22960e2831b062214d433384910a16057c21884cb0a72069c0d980ed0bea17c42c485cf0c9a1f543ef87b70e8216bc2d983670c0e151c8f2823f13311f9e92b8db88f3b14e40d980ed01ca17c42fa84530b9e16241d190cc86230c6c0e284910a16471c188897f0fce124432f84310ede454c3ce85cf114a259c25883a3220a36e42cb81df12ad259e32f84cb12ce28842cb8fb713fd259e4b390e512ad1f9e32f84910a16056c3f386eb0a72069c0ba811511fd25fe2e4897e86231244285815b0cbe10c4188876f0fce3bcc3eb86eb23fe454c2e788a51d16132c27d81110a6e05d2745cfcb1d1619340ef859712ed47fe32f875d0e721f9c375876f0fae3bcc248850b02b614e429a81a7099605dc0ba83671d16045412288dca3eb09041b343118922142c0ad85c90b9625bc188899f0c5614e429a81a70996192c46e87d5022a1b940ba4311914a26642e785470c5a0c444c451c78776480425a91b780a2114a8acc0bb0f85455688d82c8a2870ae41a68320a24b188c15c86410c41440631291489a8317246a050b18bda0a6c2c4869d8d3a1922843c5cf1e89420615c8328a0330ccc80c4e9b8b923a6c8825063891229aa7e1c5cd0eb93c8e79191049c370ea470d8f23a24a1e9a78cc483151d3b0e76191049deb04642514ea38e4a3a2271cc79d0e7535062a1925a94ff04647f5489d8b4e3ab20e2c1c5063629fc1958097113a452429c80cb0192472c30983711dea0c840b1802f04752a268ac85ae94ff0c6c0e286d58de21b52510c1df238d25fe2e5895e913b111c0108f6322aa028a36ac4471ec61b5429c48319f4a)))) (q (q (q (ReplayFast.packedGroup 6 0x4c4a703c19f25d937466e89191183937466e8820f041637826e8cdd1042a381a5ecc06117b10ad615a82c497b3018c0338bd89d3b18ac2e68e9ca69708cc19283210c3a042c6e085c6995b4d5c9a58caca6b303fc081850aa6af05ac65653559c7e15ec70453538306037c3614e33a6a637ac71982091c2d4d4e9a98217041a38029a9cdd7042237229a8c3490d0d44d68c99134a69f145c3ae534d89ce1952656ccad02ca32829a5c1691ae54d260ee81d91299070e02681c2a34700ec03c4d63a346054c0a38d629a9b4d240a98d4ca693306c0a48bcea68f081410082e91e494d1607b8130a687040408f53419a720fd4699533f897a138299ec03700f14cee0d1813c993f02340458c9ea673050464253378096049299ac46b07320f92999c21917694cc61f88476a65f11a42ec532780c6019416d501585b64c9c0319014a65b110c28749678a4e142a3cec297040917e64b385f90f39259e4b38648a657046c7f5c5171fd51a7e34f90eea653115c23c41ef80b607ba993c2d705b6063409852a9a5624aa2992d1cb0bba1702991c5150eb9336e02d8cdaa64313ac32a531f8afe15e472a4ef78c6e3bdc3e2531da0ae06ca98dcf25040549ae0e483e524d600cc1748202a62f11948b3530d88b212f48b3525381d214f2908c45f07160f5a907c1051b813ff60c78ffca3df0e141f59131893e0eb2894c54d0b8544162ed85c29a9b051c6a650cd8e3a445a6a2c6531a89429606b87d9007230ea849c05f10e910ae2f5842aa0df046c88a505380de01b470684c11c293fb60a18141180d3dde036806b0c3a185417e4f4f984615fc6214cdd883e12d2668ccd100d601a466e8213175d3c2615485f49dcf0cb48494bfd97fa15ca4f3c67b1fad0cf60c4833c8b5f17242d745b18b9216c2458c5c92209034e19688b0807f034c01f44f18cc213c24f0c0631e9d27660c1906e938f018c8f74951880200f403c47cf828e3b9c1fa8ec50f9e004c0028fec89f313e4124c6630492092c89844f98eba1dbc39c8ef3219a0d9a1b0c361261e483c4ec84f913da23cc29e84cb13a618bc28a89c706560cb44d789510356421408a9211048e3e8a4e3c361261e27644e984f913da18bc4798f771e42271a27cc3610a72279c4d789e109ce271c4e988f30a32149c4ec851309060cac1a2912d023213e24f3c8f30356278427389c706c214e429389d90a26274c24184cb11e6045c251877b0dda05ec04c928e93c30d8429e48958c7e1a0c14c906690a3012c03f484f8c5e135c32344f98ee21dec77e872509f20b140ad8f0886d714b429c436186d6214442789e1138e0d84293852d0a6627644e988950d0a42744f381b10c7223cc7bb90b913d9225644a836193c2271c1b581a710a2213c34390530662494c4d788f30a6a132c08b8517214a27b43118cc513a62544883877b0e820a7c1b050a5a25242924f0c36b034e214442789d313c21a1c829833124a626bc479853509ce49ec4f648958a562144427868111292786295836b10a2213c4f088950d09494e0d8834893c3149c295852d109e178c83c928e86d718fc4f689d30c520dac4e3930d0906192c3ea87730a2e128c08b88f286d70dac4d786170c1a18a44f3863f13da33144a889d3034e278492987de93c3192c90b84cb09a6278425883c113750dae98d836b262d4c6e0d781b110a2213c98d852b0cf6033415285f0a63706bc0d88851109e1a2484ec5e121394c662f080cca62f4734427885103620d2498ac52b20a54c4e14690d886930d2c1a480cca62306c41bf530f8a4e14e21bec32b06f94c364e384cf13a54c2e68e8c490286358a984c091260f025c22853058126025c28753039d82112a980c4f3234d1f8e31587e2a5ff15440f18570a5fb0bac31052fb8bbe4be697385f0a343177c2e145378a6e0d928ced19d17f646845dc52f787a62a8a97ac3d112b90ee61dc92f3892612d2978c093012a0c9a895ce292256374a66dc09719b54bbe2418a38a5db069419152eb816602fc15752e9816a030c1574cef819633ba973c287051a170a95ec02f25794b860278080a59f15342b892cf00b615ba7a1c0c71e8540de7b5903699df02ec1574cdb872600d2399d2e119de2f140a38cda8bab175439a8732a5cb04c400586b8a5c703cc09852e1a5be2f740a68d42a5bf05040a18c04a0bb0afc09f4a9b85fa417417c47e38fc62a6a96ec2950401438e26090e2a5b7039c9685063887e112a78cd0631e3229ca619cc33253d4b660ec92d7853e093296ac1d904394b4e17e81090c414b467b585f0a59f15342e38fa90ae13dae05c8f6a98674b3c6194e958c563a5212ec62b04b94b3e10a820918454b366268e33041e385a965c4890a363c52964c51922c130ce700917f18654b1e02c8124820304040818620a58b4744700821318654b0e43492c18b26218a387c70f23f53b860fd8ee0a57f06e411552bd861e48fa4bfcf7512fd4746108821b184545868b091d0868719f4310434186820d0a95dc98712da135446d52b9926a136c52652b7a5724adc26d84cd11f54ae650089f109aa23e2956d2ad099e137449152b791ee13444f9515583be4552534ca69099e137449452ad922e135c53152aba55a4aac26d84d114814a3e947844ea56b136426f8914a5674acc4b584df11b14ace26984d711a9) (ReplayFast.packedGroup 6 0x72628c86730ff21e043fb87a1095621cc5188a2f13623ba451685291fc60722255c77309061e0c096912d0a263b8c4da44a5a076391451b8a5b14862954241891303ba163c08c82c90e421c8c3d28779103e199c25143d18c6a49820e4cd2b12d106ee0dd88530bda17747d285f51b3a43641d184cb023a173c28c8e4509ce07249748531034606941e8890d120a244c48389090c7212aa1e8c4cb1c8a129451b8a4d14b6290c24283d10c721dc43be84c7025a2f6c4df44a589961a542838657233a18a408886730fee1dcc1e892ef0949141e14d84cb0d2a188c32890450a0e19cc3fb87fd0ee61d041e88a3913ea120c1b387830282129234aca2b145a12243c1812d17b626c2283c6330c6e46144dc44ab8ce6141c1e841bb97fe17d208ec5f517762ffc42985ed0bba3e942fa9023166e2ea45dd8d9d21b22b9425583fb07e6300c5d6819f17da04742578bf0823b408c59b8ae509560fcc1fd85f5175204743288c46823b17b48118b371c8a1f645d681a515ca12ac1fd83f318a617d47d28ba91776067c5f681c9184e15ec1688bdf079e130c25f80f70116214c2ee8d9d21b2300c1d184cb00ce173c28c8c2b13d6271414086730fee1c743b981bb094a047434a81fc985717d47d281c906020aec9638bf182ca2f0a5efc9d117b719048c24bad9f4a17b42ee85f520462cdc5d48bbb1b3a214c0668e4518a12b963ec9023166e2b941fd83f317b52b963ec9023166e31841fa8bde8fb317d42f69023166e2ea45dd8d9d0bba3e944298e450346314406644ab90a617b42ee8fa50bea408c59b8ba91776367486c8c6107ea301c72284ab18ae3ae415580e709ce2eb48cb805902d62f22255d023166e31841fa8bbb0bea2ea47d287d905a230ac2558c4c8fb3408c59b8c6107ea31342fa85ed20462cdc5d488530bba3e945dd8d9d21b231841fa8c070302037c572845900ce0a6c72284ab18560a046658bf1033e139c0668fe301ce2eb48cb808900b21af45e486c90fb1332e140806701161fb435e83d3097e130c37a81fd036a03ec37d822298c3214c2f685dd1f4a17d48118b3717522eec6ce90d90c4631bc6e28e5f18c23aec0cf8d9f02ce33348228f851bfa082c2558e2498c317d42f69023166e2ea442985dd1f4a2eec6ce90d91b8a391415580e709ce33348cb805902d634e2628d2e90e092eee8118b3718a22eec6308e7907de31ba630c3f507d2317a5d4c1bd01d601fc0278ba907ee0fb41f98e7697532ea473c83eb1d052ea61f483f11cf52cde5d488530bda17747d285f518a206f46338b371b3a39146308fe309ce367406680e7199643646e1919700b205ac69951979caa4b3c22187049cab0f2c1c9844e9b3b006c016902109ce0f2a630cba918a2319c59b81bd1f4a17d43118199033e367472a84ab18c23882255c623039212ac9a34c619b8631840b38cca98c341147c291ba98a32f642fa4ba98bea2f645d44bff81d602125ecc0eb01052ea642985ed0bba3e942fa8fe921b239140de919718c62ffc1ff80df18b24ba427387050a62072475c817d0346067c6128c5117b22fa4140808b18c22ea40b58123177d318622492a118c14ba62fa88530a523aec0738443089d07be1e5803303dd465e7d285f5081a2cdc27382131c3a07267cd90970392081c43dc01f00660f2a0e4c6230c82195c10081c9003e409a429c05f201e391444585f510f6214c273919690a7391444585f5053621ec0358069101a466c9749199233a210c1bb8852a5d317d43119045065a4ba28cbc29b0c4619547568641208a210c429d19710a521ee43d86570a32030405a86230bea14e482281b290f7146472286172166017c44588750a3621ea9d1c483099e128a9d0c097012a024c194861f0a1d4d7e08d935ea613139429e513587864c226d8d1351b614e7e20684071a4d4bc613e89e0a2230cac9784d6f8286345266fd11119bd32ae6558d6f02d233929cec1ab022a33926e3c213043608646e3539b98fa156c644539986a242029cbc097012a171a9cac4af079547b63a983d8982307746084325812a024c1958324858f47b4163539388a615d437b85f4a27f16640ee913f1ee9484e2ed921322093516760844e97fb0f0c5fe4d439a86351469f5391865a09641458327033a03329c7c667271b1664989523d806a058491e538b887614942845021812a025c8105173879245ca9c4c55103c64312089c2b702260b129c3d0f31002170a9becae326fa2e6a9c2c3f516954e0e3139381823623aa9bfc6230c4e13b29bec3f517294dee1fa8b9097c32f84303856296df036c06c8b6e837706d40dd82c29ebf18c47af9230a037016c80d83caa6f3181c161537583b218943139374a6ef1d3c3c2537583ba25f29adc5cd26b54dce119889aa6e348dc3394f3d9e7a157a9b0c11526c12e26202840b17114dbe3a78744a6db0634971536b81b625428d0c60f23413b0e2e48ec29e9318943138f48a6d3077c49d536782362a029b2d1910bd94d8e26e8924a6c3189c938c11b122947be02291ee83d708cc11c81eaa3eb18ec9384e458bb617b26b2ce171aca0b44722431f863e140c8fa535f8a2e3c1a280c1db23d10e7e1cf8501088d4b4e17c82fd03424b4c09c535d868a0dea9adc1df0bf14d5e60c83f91be94c4e0ee85f8a5db0f0c258519188ea)) (q (ReplayFast.packedGroup 6 0x36761ec857b192934fe1b68c8499c304fc63b4ccf88ba325a666c21719052fb67f9820918f92e8e3d98c97052e080400f8eb48f67173c6668c770f662fb464147b3a0ca322423387b3174632448b387571e7603a47f88eb318fa007c7cc8c7f050615fc0da81fd190a0b441bc904f190d2fb60748ea719121ecc2338ba3010632441f3916717da323a666cc8f032a3334641905906f23212666cc9708ce1ecc0748ea719120e146568bed07ad332e1c28c888f671ecc82a8c768f6712f42608c910a66324a2cfc01d00f90a8610c8217173a320c6428ccb19223ac46448ff118fa0a840348fe92322324c1c28cad08b20de482c819518ee13041eb87510e8e2b32150cccb19223ac46448385195a325c1508577119a320c3ab8ff10f664e6c2cf86451f4e3212665c58901d20f342658ccb084e020a665c04f1d6932b61fa83f107d22e746488eb1191131861738c8483ff07fc03f422984fe08a262bc46d073d314e1708c8498a3105c0424bf599020c7463c4bf1841231f4647857f08ce03841508c95041e2e7476a8ff3192231ec3fe83f10ed61d4c1ec83db07162fc425c8c8d17ea324a615c5051da5308622e8c8e981b16ac2e94c03842232525fbcec119192fd60c0817f18f2483c63b4bf1801e09e4070845900ce1a3238cd0f319010a8613c80e108b2019c1f9821b0422085c5ce8c8518fe31f47f98f4b18f6321c0c182a1119a003c34642a18e322fc410b8c7d04362e746428ff318f6084463f8f4b190e060c0708279054208f422c80670eae1d4c3cc86bd1db202342d58bab19012fc610d8211042e2e746428c7f18fa3fcc7a58c7b06be321a5f6c7530ed649fa38cc3f308b21c643b6927e97b711646474bbb82fa04f25c2c20d1fe231f25bfc4151b6d2dee5bd8c5d07ea39da5bdc3e907de31b25bbccad19c12dd66df8bfb029634fa5b1c14b02a2054c6674783865a1e0a4f5c11b1241235e08a811b11ad0986154826113d621ca579c5a90bd927ae5b18623055227ac1838b3315e62dec5dd4af38552188c4f5830716c62ccc09b8b1f15e62c340349361097a12ec5bb8b7f03322dd24f5c62305520c3c5b18b3313d62df45bdceb11e82114a4f5caf3161a2d8c599806913d64d847d78b63166618343098b1f05f612f425d819716ee2dfc5bac47117b52bce4f58af296c71e4c13082a9165e21ca59dc4731ff200cc1f24b2f9e822cae79c84528267060425e813295e7189c99b47fd88b24cc2130c62305520c3c13046c1811a4bc2130c7fd04b2024413089eb0c4e0a8c15486c124d22eb45b18faf163e2cac0a1803b16f6036c5798b7d0a6a2cdc86c845900de2dda595c143007611545bd80db166e2bcc5be4afba6f62e62579c0610a662dfc22d900116fe063c079808d0d8a1ae49718b8704fa09ec13f905316ee2dd45c284731bb51b0629e862713d61ff493482a90c462ccc5d6826116f61b040a680d72022468a3fec6230c4e0aac154830f0ffa048c5d647fd95e605ac0b48b331656064c0d94261980630343fe8c0305522bec5978c03181a189487d826113d60aac15182a9047a114c06d86230c4e3e543e386b7061e4b1c5d6876d028611e458f84551fed2cbe1548b2e966b03447ca4b2f8c460c3c5bd4afb8c460c3c5794af5870e2bb699485ad15d71da43af843484c30a8c154826101ae03445978f8515d909865fa8aeb07ce2bd41308b49169a214c9c24af587ce1ff45a683f5089e3b045a547fd87ce1ff42294aeb93d60a8c154823d15d62d3459d8f8517e23e5457c4aeb97ea27ac31382a918062fdc5758b3515ea05ac85b8b1095d7188c1548bed0c4a016c0f680250c4e27ac154823d17e242dc7ca8ae7007201e4356876d15f6059457547eb85961faa57dc7f108f22bec22a819f17b530361548bf697eb2fd4601c2a904c22fde31191fc97eb0e8c2294bf18c4e053485b8bac97db0c3c5994bdb8c4a19ac1558fe31fca024487e49eb93d6189c09149eb804600a4017860d0c26188c30882ab05460aa41878bad17da2fc40878b1f13d603340ce82fb16ea081c9c182d116a927ae5f689eb0552188c187862519b22d145bd80db17b62f7c10c8b8297e3188c154830f175a04145fa819517e12fd6595816516652fc615482ab03652fb64f582a90c460c3c5d682ab0286053458f8ebd16652f7e31286230b512f6e4f5803b08aa0f9c81f4bbb8c463baa5d6c623061e2c325d4c53d200a14d259bc0db208127ae00e82ab055227aa572c47307c927ae7598872937f3e2423c49b1a1e63e6c13648738c460c3c56a485380aa3d223fec6250c4e016c72a47d99ea2271c009c01307ad1ebe3d78deb1c2e082c62647af8f5e084c1068c0e8f5f372410c8c228f073b2c0ce83208f034b1496646959b52462c60344c7898e368c1098bf4898f08641068bf68957121485584f6894b17341d492f4839337442528dc7039237442528dc7181912966e882170432083461041c9842230220ddd2e70bbe17ba08ec8530bda17747d285f5023a195489190d90a79047608e85ed0bba173c2fa8fa50a32214c26581bb2076139c80784a50cba0f4433987f7095607248d984c68a0f06ac1b344c78c4633147e782ae8393146433987f90cba07244868905121623a424185410f5d12ae5158a3b09563f0c4b5826308a512ae2898ee31471) (ReplayFast.packedGroup 6 0x324a008c07b18fe01946478797187605f414086bd0dea04cc64582d103fa00445f689e10292324261dcc8f0f2e04cc645807b18fe0324047808b0152323463c8399033606740cf8c77190e324c09a84bb07be106c648451f970a31ec647879700f631fc28f808b0006002c63c819b033a31dc64381471876418228fc07b18fe147c72a4ba38eda1fc228fc51f192e01ec63f820f1745147e64787970266322c03d8c7f00ca05f4064851f05061af43548951202e32225c2cc8f0f2e01ec63f817d170a06540c98197173a31dc63c9083190e022c14082d113c2083c109851f159b320c6e28c948f2f036c06f8cca87b704cc6458797173a3a5c20e8417192a32241ed813319164cd4647807b18fe01940be80c7191a0e1c23b876b0ed21d9c3a4875f0d722b3421a827b04ea31f42d58c811906070412a823a9d2f04cc64580c907c51e5e0998c8b191e01ec63f806502fa3a5c3cb8ec1191a023c3464e9780f607e463f47978266322c03d8c7f01923a5c3cb8c89202e39523cbc797191e01ec63f806502fa254435281fb0d8a1ae4045800b18f204bc0cd8c769d2f04cc645807b18fe106472ac21319290f6e0478e548267323c03d8c7f00ca05f40998c770342066c0d18195190e31e46498c7b0502022c06f83db173a0fd476543db87b6410235ac3e920550f6e647813318ee066c63c808b02fa01ec63f8065032a31ec06f81a1190e0a040d18c9307ce3b2a099cc8f08b201ec63f806502fa04cc64886b518f6037c1ed84c1192606940cf8c8718f2420c14082d101161af44f08753028e2e7482087ed87ce10942108c951ef632221edcc8f0d6a31ec06f845900f631fc032817d016e1f3c5ce8e97190e067463c808b0fda3e5435e875307b60f9c0414f958fda323c35a8c7b08b2037c03d8c7f04ea320c7ca83e71d4a0f6a7cacc8f0d6a31ec22c80df0f9e2f645ce47ed991e1ad463d845901be1f3c5ce8133192201ec63f80b70fd93a5e64786b518f6116406f87cf173a04cc648807b18fe02dc14081350fdb15ec8bb8c948d6b323c22c807b18fe2e140c98199032e2e7463c8c93190e036c26087ec8267323c22c807b18fe12f40998c7b170a064c0cb8b9d18f2321c06d87ec8267323c06f8f95029201ec63f81330d6a3a5a820c0b701053cc683b8c889d2f0b446434e55a66a32326d4c0dd01b2332e63d821717391ad60be81a1033a069463b90830d6a324a5f6c0c9016e106c45bc0f900fd01ee063807b173a22dc28f8c9721d62fb203dc0b7018e01ec10048b782fa031c5ce90eb21e6081463e8bed19020b2c6d48c97011a09fc63b8c8505c222dc6478c7b1dd2036c0c9908313c12fb663e8219042a395228fc51f0f2f32448608153032a31ea28fc51f1e6231ea28fc0c7028e31dc642851f17da31fa28fc0c91842410464a814718ee3214329904f1916035c0be80610342321c142819b18f2022c05887971ee21e6435e87530346324c3388e97265e16ac28f83e7083e332c1ec451f992631e40be80c909da2f5c28f84f3191a111c1c992f2a09f106483b83df09da40461cd84b49d2f15fc74b4f319842410464a8195032606640cb8c7718f2324c6438f3118fe404406487ed09823a5e74b8c8aa0833214063821318fe3cc463b8bed85ce2fb2798c14718f6018c798901181b6323a802c4c107b53cc60cb8c87050a0664649867108d2064c63c808b02fa031c058872f040a43cc165833d190122de06388b70596081245bd005192a2e7406b8c8701922b9c7988c7d042a320c64285eb192e22dc9358c8a916f05f41428467116e1304649819f18f2420c04589e0916f22dc0468718a00b2e74802821b190540165ce821920033e6c63e4ff38596081a1cfc5c3073d3e9e7598b9c9f2b1ff43b686ce9f0b1d443a383ae97db081c017813a8f670a247cd82051b5231f2217c0ed1fed0bbe22b83870869011e023838501be1164033876b0eda1d4c986916718ee12e464990f30346320404681b704fe1a4436180f105de04fa150c01f0401085e10b8c8b0f6632547f98c7d0542323a10bcb850f6632540748c851fe6020c63e841b042e320c217837905d23be41874b8598fe1ecc64a8bed170a320a3d9cf950f66322a5d1c5eb19051ece5d18c7f0f663e1464b4f95883a36ba7c2cf850412083472ace5519053e167f98c7c826b063403182d1001a1af47b286f5002207f2006c00b001a04d27a5c2951e932fc463f42ef8302060c63b82ef190d3bae6478ee901d62e741058c7f01723d246458eeb04013d260768c7b01d62e740a38c8f019e0fd481e91a29dd700cc05d83e49dd3115c22c8c8d266a322a76cc36d1b593b2e22d868c9d7b069434085bd0a1e14c275ac0eb083a17d272fc76b0ece1b249724e558bd63252712c06901d603326e8c18304ee1ae26e3c08d04fa1af26d4c20b190a0b9c63f42cf9b3e0b3c6d48c829b8b17ac64b42cf9b8a324c8328c8901d6037c22b82cf1d66324400e93310ed61d4c9868fb118ed371606f845708ee1dac3a9921109720b3c6484da988ae037c033808f1b4636a464981850d1936a66d4818102fe370e63b8dbf9b6a31e26d4cda300ce023c22b80df0d721d9c6d480df0ffa32426d4c4252046322c22b87671e7232241f484769b4709c41398275190243c463f4d9f87d2322402783e70101))) (q (q (ReplayFast.packedGroup 6 0xcf42f485eb0b7a320c6478c8d041e2e7410b82cf18f50cf60838109006200bc33e8ccb0c4208ec2ab8313055615ac13742d380620414083810903d600a40118011019a2b9c6308c7f1d2e033c0c48c8700ca31e404580a9044a0b4c310833d0d02324c0c586c30df24c0464685b91dd50cf60088bc105c63212169c67d05e62f020f5c2eb03d50b362368c8c83d7062464381eb190a0b8c5dd41eb88aa318463f8065020a31e404580a901623dc436e879903d6325c166846b08da322c2bf8c0d004d0b360828c79011602a422a8c6118fe019405886dd03d6325c35e8753017603c400e8c8d1c6e324c2388c8b191e15fc1c58fc507b22e741f3807e83d703c41664189820a31e407881eb1b861b740c482cd88ea11bc6058c92845700441088213190638945ce41899b861b740f582eb020a31e40c48c6118fe03c40188e971e6208ac6468ee91d7e13bc0ae422b806207ac7988ae519160bac0828c79011602a40c48c6118fe019408381091d2e1b0c37c8f710e0e370c39786dd066203c40178ae7071610e46ce85e9190219bc33d81b9067a31a4310822b02ba0b4c166853f0b9613c221cc06500222b9c2d5843909de3dec31085bb1d793dee33d85309e6307ac175810518f2318463f803102123a5c6e186dd01e2324c6058c791dd23bae28584469dd301942d585bd1d7b4afc6404e9795ca39565ed8c8a9b870bac0828c790312318463f8065011602a40588dbf9dd2323a0f5c1eb05d71e5c64741eb992e041463c808b015206246308c7f00ca308436186f91ee21e6479d803103d6324c175857f0af2322c64a933507c2323420a8c8f09e62f1c64442eb8ce20cc46308c7f020e0414054802f00224cbc2d58d9d1902410c60f41eb984200c48128c8b190a4cec6308c7f0afe01940828c79011602a40c48f711e760cc40848107003a00bc57382cb05d6307c0fe8621190206d48b78c7d0a9a07aa6ced16b047531866308d9c9b3f004409e4d9d805e081a605ce3719191b861fa8d9f173902a613880a9086f00bc10040aba2d62eac19440a984e2008c014802f002231fc13a827b1906320405480ab1fc608ea055cc7f04f632041408c87063a02a41418c97002202ac64980af8d023af424c8530815731fc13d8c810506325c2de8c8d0b560a04643831d18f202bc07884f31c6e1b8437c8436815331fc1418c9708de32342398c8b071611d46498023191e09ec640827519060a0464380af015602a40788031003a00a4913831d062631e42798e370db61b843a986f908722f1c2d58c89181631f40da869100762e748328d9f1b39332e33e85bb0c4130ee0c88bbb05c6321a5f6c18f0316370a5c2c06108b61e5c35c87670fe92bae22e8c8d170a16b41c38aea838f00cc1f2933515ca0f8422a8471191a325c5f68c7f038e32042d68c3b083a10545ce8c89070e2bac3fa4c3b837e31f464a8c3b04322e7261dc217083614ea5f6c08f08e2324c1f384550f2e01941418bed192a084c5ce821718f62fde0c28eca97db107420a8b9d19120e1c3fa876904161d7c63e8435038220062d68c808baf0d6c33785d68f6706340318797028e20045f686a50d521b14097800b0f66325c59d8c8b08b21c666e3871897db1e5c573895119120e5403c83e707ea0f846454801807640023d9c45d050a1af2215cc87031a31dc0c48dbe873f004409c404799160f9c1cf85770afe325463f84251f36324463e80470fe10e7e645838508b20f9c17ac3d90ea61dac3f8405d9912322c1c2845900ce025c1f38797002211b42158c9717da31ec02e806901d638947ed8fe5051631fc6408c870afe060c8f68dc680bb025c236842b192e2fb463d8c8b19120f9c0088ae7173a1ecc2bf8c7f1f360a247ed880118fa01748798d07040200bc775839f05ea31da3d9c38508b2019c3cb906d07b2051c3ac8c8518ee1ecc99d8db518fe0b8c63c8283190e022c9a94bed842e14cc214442b88da00441468e2508552e8e15d810925f92e163cb93291919271e2398011051a3fa471248b7811e2fda3f5c29900d20044075836d1fd24c641ad451f81ae054c03c447f88fe06440c28c8718f634fc008905888ff0fd43cb846700ce09fc04680b10d863b143ac847f0afe31fc68382cb0f6631dc26080131ff911fe046827f08ce019c3cb8f711e761b0c3ac83f50022401463b87b318fe1fac09e43db842e31ec1678c8d08da025c00882ff190603ac7ed85eb18fe15fc64b42ff9daa31f41048c7f0543020c04080b9054105f6196826e8267271c1eb407b87320e44226401180f62e7400883e70266322c06480b7116d01ee0088c8f0266322c064840b08023cc46484011991e1e5c0998c8b00f631fc008845d08b6115c64b8c93191a068c0d2819f03320e6463b8c8718f231ec168817d173a051c17f82131d8a32543558b7f12a232220becc8f0022115c6468133191605f4648841b1d8105f603d8c7f191e004422d8c93034a321c0d18c77033231ec0cf90830f2e0524830847f0d9d0046647817d170a31ec28f8b9d0022321c0d0819d034a31dc8418c9307b62fb464884bb02622e8c3674bed8a3e2e740998bed19150f6e0998c8b00f631fc05b81491922106c27a8bd918fa08246414011991e1e5c1ed851f173a30ec5c28c7b00f631fc032817d0502004463b81a31d96) (ReplayFast.packedGroup 6 0x31fc21c8c8b00ca31dc03180f1003a07d4347807303d62e7200ac06518ee02a407889e100c61af437a8753015e31fc21c8c8b005207f41158015036a32541ec8c7d00ee3b545ce41f1815e31fc21c8c8b00ca31dc03180a90afe062435e87530dea2fc40fe8c83002a06d41ec8c7d191e0fd47f88b9c831310e464580af1ab631fa083c107190602e40578c7f003a0622083c0af18fe10e4645806518ee018c054828d050e325c640857f011a07c460f40af801a324c21b828f19020a5c64b808d01520a246418da900ca31dc0318295190e063436186f9015e1ae43778f710e62032c078802f0022041c63d835f05a60634298866f035a04b419d40af815e31e421c8c8b09de14143f78c8c820f019463b800d192610e46458107097a14cc6484107886e0a246418da900ca31dc14a8c87031a0a3c640808d015203c401782d2801b00bc0068c7f020e0a547f9810700ca31dc0c78439191613040578c79015203c41758f65011a0c746404107990e10e464580f100ca31dc0838ffd0d92003463f818f00c60bac38c4107801a31fc165802f040500360328c77001a0b440838c86801b10e464583db192e15fc0328c77031e130405480f105d600347b24107820e320c21c8c8b07b6325c2bf833d0a3200441658c8506da0d6c920830c867b10e4645806518ee03c4143828b1902321c168833d1ff90f6e0838c8300ca31dc0c784391916130405480f100220bac0778f6507b60b4463d8c8706e24162077c0af18f200c4046808f190203bc64643db820e320c175806518ee063c21c8c8b098202a40788f511eca051c99c82cb05a22e743f58c86820f019463b818f0872322c2608063015203c400e8da9041e2e7410b8c7b020e3d4436181490eb20da664881eb8fda0202083c08d190202bc63c84391916019463b80f1063a321c1688ffd0e5a41ca077c46f0b7a058422340af81de02ba07dcb9d1daa3252077c0fb192e07ac63f806518ee061c0458439191602a407880230052004414682eb01de033471280ed173a31ec647814708b2321487189e119260b2c1688ed9190d03be07d8c9700ca31dc0c3808b0872322c03180a908aa11bc23a86c3191a324c647875901dd02be07d8c9700ca31dc0c3808b0872322c03180a9190636a424086c30eb202bc2378475191a324c64780ef8716130437083d6815f320c6d4806518ee061c054808b00c61204361879b03d631fc0778c8505a2321c165810701f6325c0ad8031003a008c0148011015e324c1b483db0872322c0328c770982061c337852086d310e4645806518ee00440ad80fb192e320c08380ef059607ac63f82d1190e32140578c93098200a401180cd1b52061c054808b00c61204361879b0d761b64078803106d219bc29184ef09e632342de844686d33dac2de8c0a815f00a401180cd006200748b28dad06d2489c05783268903019463b81eb18fe03bc1688c870596320c08380fb192e056c21c8c8b00620074011802900221154232845f019a324c646868122ca16f41edd227178103be21c8c8b17b6320c2408c871b5203ec64b81eb18fe019463b81870116056c21c8c8b00c602a40788023005200447b886c31eca3cec3ac84c1097a324c64884751d72459429980af191e03bc64087ed0bea0f6c60f44819b521b7c36541079b5203ec64b81eb18fe019463b81870872322c07880310022032c14c8293190e320416881070d960574232845f09de324c64684470bce14c207dc1eb18fe10e464584c301f607ac63f806518ee0a2c64382d105d6120207dc2eb0872322c0f58c7f01f6130e5f88c8281f7019463b81eb18fe120464282d1190e10e46458467030e02a404580631ee21e6407d857f00222e2a240c4391916119c0328c77030e02a404580630d861d647b88f3b03d631fc2bf80f113c207f45f88015036a320c1ec8c7d07ce01dc7548b9c81f710e4645846703d631fc2bf806502b631dc0c3808b00c602a40788ae905960aec087848105d63dc436189e11eca3cec3ac84c317e207f400a81b501f60f6437d8c8f00ee0fcc11141eb805e07ac6d48f99190507ae36f802f086e0a541448c87190607ac36546df8872395236ec6810e091b2e21c8c8b00ca31dc045818701e202a47b284bd19221304649806313b21a6e2998c7a8bb3083c5ce45bb841e320a2b5c21118fd13c605d83de8873019463b8063015200c482d845508e211ac6498c8d191e063c04787970d861db41f083e726510cf63658c1e85a73d940f5c2cb0405041e36f87310e0e06e41688c69053e4032032c065020e325c14b8c7f003a02e41468c830313083c7d3410780ca0624641810505160a1c08383288313062463f8c8505ce367a0c4c065017200741078bf104222e7464587d1192901960148023002207ac06680cf0312321c6308c7f00ca041463c808b015200c41158c9505a6322c1ef83e7082a107420c8c89191e2e74648803d041e321464182e306da376c9528c7b02fe147c5c286a519261ae43408cce85a700a4011801103d603340678189190e318463f8065020a31e404580a901e200c41698c970afe2fc42338c831c4a376c5ce8c7b191e05fc64280b11ee21a6c171836d0dba1e6464692a502ba19bc27785d90b56111a169c02918c231fc0f5822b192a008c00880cd0312321c57382d31902)) (q (ReplayFast.packedGroup 6 0x60405686b90d7a1a943a98951005a3224003800513c207ec3e6805c815b02340458bf4805b003406780bb008e2e744a880791912102c1fa8c9120ee322a008c06518ee003406780bb008e2e740308c87031a004464180ed191e31ec0a380ad18fe0b44109820b192a00b463e40ad802200ae6418047173a03bc00640118022011c5ce8215041e00ac63e81bf18fd00ae00680b9008e2e74107820718fd00460158c7f001a02e40238b9d191e02b40088c82815b00340238b9d01da02ba015c2cb00ca31dc643818d001a033c05d8047173a0184015820b0426083c63e8c951906323c016c02d0d722784352800512a201e464483f500bb405c645402d801a323c0328c77019e011c5ce808d001632040978bf91d8a322435589508057019463b800d008e2e740a38c7b01da16ea006c00d005631fc02385d88057003401582971e8900ae0068047173a0046875821518f90036641802d191e003463f828901f500366478c83005a01bc00881c7001a117422b8c97191a0a3404b80cc801b320c02e8c951b8a320c01580b1190209ec6478797008e2e7403080ad011a1af437a8c1f0596071c016806f001a00440838c8d012e033414581b5190d041e641802b0162320413d8c8f0f2e011c5ce8061020e02b60e380b1190206e46428c83005a01bc015805d192a0044056842b05160db406685eb055e025c64b823d191a16b411441c78162320413d8047173a32146478797190600b4015806108aa11c423584731926323464b81071876063c63b41078b5a023488940b1808e2e74642820b18fa323c3cb8c83005a01bc02e8c9500c200447f2810717f211c4235847306f20db46448c93191a325c63d8c870802023c14181831d9500b6645802b008e2e74647879707ea116401680b1191906d61688ce0805b00b400880971fb631fc0238b9d00ba32541058c7d15ce19b412f81e90ada114a083c287231102c67528fc4815f02bc63d402d99162b9c058802d19dd02c611e805d0056115464a8047173a2b9c2f58c97191e19b412b825f190231f40db847f0452324c2d682cc805b4114642402b991e00b40158c7f008e2e740588287055e09541058c7c81631e5c02e8c950bd6325c0158c7f0afe322c0588ec1191a011c5ce8c81020e3cbc644410788c6100457a40b187ce00ac63f805d192a17ac64b8283082a323c64480b1002201bc7f28c81266a2bac647402d805631fc02e8c95002217ac1528c97191e0a0c2bf8c8b00de00b41f38415191202c47f280cd1902025c57540b188e211ac6498c8d011e041a016c797002230841ae8047173a01840168ec108e23234649808f1a7e321c338819101621cbc19c4107882a32240238b9d17da2e12016c06f019a00b41ef402b80220a24015810719de0cb44d841079a0e43cc44d407b9e4a080202ec047173a084c10c900118fd011e0238c951fd2041c63f805d017202ec115405d80f6322c0238c95020e31fc2bd805d192e3fa410b8c7b00d200440e38c83051a06d464780cd191a11641f9847507160bd464941c798fe011c6014189809e3aca083c05d192e0a5c7fc90eb003e31f47598047192a03ac666407b80ba325c03d84731d6a0f8a03dc05d192e271c6418473008e32547f480690022033414b856a80bb173c2f6804780ba325c0238c8b083a01ec6db4047808e320c6d18c8f0f2e085c63d806518ee041c648842505fd041e22c818102920fc425e8189001e1f6202ec0471906368c6478797042e31ec0328c770302018c22e805d1916041c64881490ffa12f472f41079916041c7a4418982920fc40c4405d883a22dc647879708ba019463b8063008e320c6d1821718f606042c040479fd201740238c9680bb323c10b8c7b0022271c0da8c8b059e3232023cbd920ca3224647821718f610746458047059e324c02e8c8c836b11bc1468e248313060425e8132826b11641f48f68820f109415040fb838e0802077cd0701da31ec64780af990a0b2c17382e105d20b7c63b87b3190d02a62a6857280e70e445bf4065801a0e7a00ac18521c1003621c8c8b17b6323c0398c97015e31fc0068c93004600a400a8c7b042e46442dd8b9c802b01cc64b80ef05d600540578c7f0872322c0328c7700c602a4078801d03021f3c7a886bd173a05243a9836880e70bac00a84391916019463b801d01f6320c647807318f61f3c76b8b9c80e701cc0068c93004603ec6418c8f002a019463b80af18fe0bac0548439191615fc09a8c870052085c86c8371195a2e742368cef1c06082c646875718fa1e6412a88010ba503ee21c8c8b015e3d22039c015015e31fc21c8c8b00ca31dc05482eb00e6325c2bf8135190e0a2c7a58c8280e700540578c7f00ca31dc05480f105320a4c6438c81031a0b447f7401585d610e4645806518ee12f4648800d192600540c0869a802b02bc63f8439191601cc643801505160a646418bf1192d005600a80ef0312325a00ac06518ee02bc63f8015190a0b2c0398c870872322c25e8c91001a324c03180a900221b0c39a81fb01f6320c76c836d0bae325a07dc209041e084407d8c7c802b10e4645806518ee12f4648800d1926018c05480f1002901ce21c8c8b00ca31dc25e8c91015e31fc0068c9300c602a407882d1002b041c0f88c9701de11d435e86bb13c21d4c00a83d5015e) (q (ReplayFast.packedGroup 6 0x168c0f64c8f88ae11dc646cf890135322e27284b699133a3425a4c81990206fc6424c818b463202643c6210933126424b8034990b3e647fc85f299071a1429846c1831a1b02640c04d1fe931fe7fd853c98fb4a9c29e4c7b815a11bc84d4c7980a607b263bcd6f187d31d628b811b238530de04a8c3698d3022c7954c61897622da00ac45701be005478b4bf58a8207745fa4c558b4e3912629c345189b0cac1904c3d804e1e4216cc96b11aa0b644a249c19cc64c7c70b48eb91d6270447a84cf11d9270626884dd13a923ae47589c109ae272261dc68523221a1a1d9c3b320c5308604682730d79307e2fa844f01ce1d6a606c23322510a3e2e6829f03b60a3a3adc44f0eb6112a605d281133a172c55c4c038ada17d25fcc495023d2fd62c7856297e34bb430d90c497db18c47404be589b219325edc3671f461ce42fe918e978318b42c98648975f05245d74bbb86ca3e0c7ba49eb822a27aa5cec029023d2e2e037842d24052e1608a811b123d07f608a851703fa182478346e18c3a1b825bfcd851af6083c5f24b7b9216172448742818e124b84229427d850209f46ff44c58912146c2624255857609523fec0df0ff912ae28984aa96eb0cb49a54af588ba49fa575c51721412ba610790de95cf117c8d3481f8c1e207a35ac4590d6907fe07581fe959b034499e4a8d89724c5a3f1c66f0fc52a1e0448c9e9417172488549e18b923c8a4ecc5cd211109462e68250938f051496f437b86f64aaa4d8c52f14150c462d58310877f02741df49518722404228ec51d25c522de0c39344905f141475f482d852616f4845482b8c2e30f20c0c18116f60fe41f883eb18b506060c0882b080a0ff4631482b9ce2102c62c4181830239ca414d1c51c9d207e30a861d05a50a5614a820490033b7c30b908c8fdf1ca416b468b86623c122a5c5410a961a2a3f6c5a30be91fae20c8db68fa32a1c69547cf89ce12ca3e6c4e7027203f408484b28f8b0be417d91f301551ece02a915e8f47140c9a3479b813e4a3a3ccc4750e3d1e5e296852b1dde1a0484e81b1070106060c08e7c836b0cbc0da47578f421dcc2b08667220d1cd602d81ee8e63047438f472f879601542274719887e0edc22847178b9217344b146c9877a43221bdc37b09a64ad21bdc37b09ae1374515437b920a133c48342c7a6ca17d210ec4af08c5049e02c939481b3049c4a282b3022220a441686c90e421c6c38087b10e4e0dec2c485a112de25c40ee854103f618ec163821d23ea161c16d82d704ee03642e78467031a0cc438b8f011dc225da1bdc6c90e361c9c0938945056623541bd86550c5225c44b586ef83f604b416d42d9825a0b620e8c23903a11b2609386e91289049e09186c912ee1bbc2c481270c82044427386590e3216844b7897103ba1cb692b881e8e33139c862896f03ba172416489730a6a1c6c1e892fb0a7a146474990e726e11bbe091864126991b2609381110c8225c436485890b4225bc0ee82c90e421e948f4897306a2423a364ce450ae225cc4b781dd0b1e0b2488c91e8824f14fc3208111105e20ac09386551e2616242d0895711aa45144b781dd04220b241d187210e3a1e948f489730aa6155436480fd0ddd1c1e22e91de8d93155439c861d1a9a1b241b2829b06620c0437ccff90be1049e093865306f70dec4b785750deb12bc091437b8222077416487210f4a25c42c791e906f625ca32bc4e70245049e30e861b0c82188c32b812712de1b8407e81dd0b1214fc088882f1056084416483a30e421e948f489730aa61554377d1b700691b8617d82fd052a01ea36fcdab1aa2051c61146d989ce3ab2365c6311efd1b2637e8739043a0d8c0f991a48d8707742ec46bb86564d7234dc7a323e917663e486690f4a1c942ec460b8b9a077c3d0871d0bb34de42b045d780ba186c996415780c601840ab45d3a016171a168cdc91bc60b446a545bb89ae21d22b5c4590f9d148e0f885571dda456a290c5410c72182a261c0ed263912061de857488ff162c3168f6088c701648fc83ca88730264120912a88570e741ef43db817240d21eac11b022a246a1cfc51721a10dee311866d1f4a17d408e853906ee3bea1b4c5a10a9a15c42b7805b1f510cf62d190968677119425c83d726ee138219cc76f0bfe157a17fcfd71fbe0c8217ac32f1e410bae07f819302c50b6608a815524e64452169c39d07c109b62e3844904d908460ee821105910b3e31f85a8859b155402e42a1809a0202147d2910ac109d6119832d04d90956911889b067e041487983008457177c8144229878a12d210bc62f0c5a2a32108d1190ac5081e03b8c4c83fb145c08b90a883e300c4010811e83d7025c23690d6838f358468d8143188d06e698581b919a605445ea41b9829605145dc41b585520dea0c8cc7118ea19c462a418196f61004632412f8c82041e6da82fa81f7358c5ba40ef849a402416140b18c364322057c2d909761f12056c2330b8d019601a85550472017622185c6808f187430a82f8805b116c0c886b88057048c8ce401181fe058a006c0df20990016002800d017602e4059801118fe09d4141822b15990046002802d190e09dc01540059b7e00440028c7f005b314c00680b904090016008806518ee003406780bb017202cc0238b9d00c2083c1158c83192a03b46478c7b028e) (ReplayFast.packedGroup 6 0x2d6293868280df198432f8a490bb602d430a86610cbe292497c8019024a198443f806f0d1214b406680cf016a0f8c32f8a490c2a291c32189b500da27d443e8879220a17c474390d903f62d845ad8b3116ae2d7423381a9050a1602037c661016a01b44fa863f149617dc03741258cc2197c52480b50c2a426c03680bb055e4c9205ac66100da27d432f8a490c0617dc2ed908f06620d4452389b503f617c416b829b0e6d01be19890b10be101b632f8661068a48642938a49211e006490c85270cc2197c524852b0a5a0d14192832b0c32314c11b80cd03623bc2035c5891c8901a615685f080bf198475040258032024493480351d1a008e1da84b0803300940f380b500da01ac03483650606006440b9247100e008c02f84bd1a8e2f440ee8219103616946ab405f816a079c1b283030032491c403857d004a01b40348c291152373c10c85a51c4d008e01281e700de01b40348dcb184a077410c881b0b4a388200cc0190046047c02f81e70c4602d41b2806b0afa01a4887873280bf079c1b281250c9e226491d805f016a079c181917c824b15f405a81e706ca0c0c0118019055204940f681c91092046426342a983ce15f432a86170046006408f84b2839315f4012806d00d2008c00c849d09a2049415481c88afb0d9402f80b503ce0c0c036806b0046006427584e70ca6203443890931086049408c812d19a10d961b281e71d5a2044436436580be079c27384eb06ca203226ec385075910b624e8124855302d4035806903720de439941e7855222240f382a9085a02d431384dd05520c2c012884120ae218a26ec57d03ce0aa402f888b00da01ac26e82f7004a017c05a80230032047c08a913f106e22041b9910c89bb0cfc05a442da0d6137402f887521de1f543b98cac83cf0aa492340258032009444181e6855302d4216832f05523c8444191c9229620de0368069107620dc5da8209176d20de10582151a0110b605a806d00d2008c00c802503ce047c44888a1085a1ebc27283732296443441b8b030cd9228600c8023023e00940f380b50b4620dc450914b1606411467b48a1816a189c82b930891230064011811f004a079c05a85f51082168c41b883b2296189c8879308910702d41978019004a41c43364845822a3a0241dc06d00d220866798bb3041e33d240ecd01176e082c67a4811803201ac03481b90046047a366c12d05663f2a34ac44b0a7210c428c86f086cb41ac02f887500de01ac03480230032049441d81b9023214cc1b241ed903a22440f68844898f01b444c8d0883db01b40358023003204b46aa811f11310306218844e816b02d40608f8b1a4a14f2090c20b1a9d030634a84c71e4207b4060905900460064090914b19cd131e0f686950182416441080b500da01ac03491c90d9a0c3c6738811098e3fb46a141ed83da06ac4104695904207b403680691a4a06ac34a486d8b4e491a410d247104248ec05a9247104213ac327842c90d311641eb4821861e02d2408c06b00d22d8c5e6814517611a7e1599102885b01bc034842c8b770acc5f640fb8a820842061c4cf0d3e145c69f40b58b7601bc05a80c31022139407d8c7d191503ee05a85bb01860eec40840c38236127405a80c30046006407d8821102e04942678d1c9043030c05a882081f7132c7f58820816b030405a806b00d2008c00c80fb093a04940d9919c86cb334c68c84c11a3d03ee0f6806d00d601a4011801910d203ec09281b9233a132c0d388911d221f7c3a0836506620bdc4228f53025a2f541058d5081f703ec2dd48698b76030c45080fb89ca030405a806b00d206cc07d45bb8b76030c4448863a48e20ec088805f00da01ac03480fb0dbe357c26588750c5e4484159884305ee15f41988883111615fc74a45bb8186222402f81ed034e491c43188430b763a3c3ef87411ea60d9c0e9829b1081218e035806d05ee0cc402f927b10e9217e25792c6907701ac034919d248d20ae4348de68187030c035806d10563ddc89240c383da030c060885f10c60d6c436883b0666481241dc05f00da20ec441486d90be47c2431c85f248e3aac06080b509ce466c0d9919e90bf169c32d80c3018246e41ad81ed237201bc036805f1086222c1998b8b26aa220a420c06d00d230ca0f6c86319c201bc036884103da217c6f38dc910d315fc6f6485fa406217c2d191ae83db0064012920303da217e434864525863384420806f00da2702420c86900d63384036886d06620bdc42085cf0c5a480c6ad8d4d0b46217c0fd8bc10a8249626a6c06b19c201b4436833105ee210476d886890db173c6a688411ab615f443487e910d9356e96088689a9b480c4348ce100da3b6c0fd85a30bd645ec8c04b8b80da01ac6b24869a4062e2c434454b8b4e196a2a4c5490a9534fe2678edc9a0f08546144ce1861e480c5c5c0690b4e13ac5c54cdf99be2ad42cd8a5899bf16542c78a5299ab375c3298dde999f0f0c66a4ccda42a0b1430186091e15332e33384a8996b163c7424cad8a2e045c9d141bf8aa206fc2b84caba18616ba652c709089932366468cde993f16b47184c9781264422646ccab02d6059464d423f847e32d2278c391082e13c2640cc8105411f66646847a826701041f483851f0a04d2007c7d9001e04ca64ac089011e3292649c08b1ead3246196832083db)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x162434485f4936b0d341a780cc92e73bec4b6c26322a1041e6b08147188d02ae15c8d35020e02aa484c26718f209aa454c2611e8522962fa80e7251d22867f485891121226677d853c912314d4163853c911f137c521488b8a2e29fa444c4d7099e2462441c517235922066da830090ff47ec843929c90fb0d043cd48798a2a25b2438c5190a6901be0378a3684ab145c28a8a2c8183030412a887109ce3aac43ad00f06ea14f2438c2550c7e0304945887106a242d484787a28f9b0ae40d1819f01560c023d1c2b906a218fc31384e70a5a3aac3e683010f4602aa438c2550c7e030427390b88f6b176c2be924084ab095454480c08bef0acc23f42558bee0954488457d8a5615f22fbc25512164e341b28b7a8acf164c52742558182095428a85f70ace292a2fbc0c10c4e331412a85150ace29144b682170c7a21d22b3c0b50a4e30f212ac0c10c4e1ed4662887113fa25d412a8a41022a0b24390871b0e461e9477e86eb0bee0e8c2b38db90b12391452e487190e227cc4ab84d70c5e21d60ef811505921c943ef85990c8d21c60d588710b9a119c4b585db022a135c2f8829b17b51e2e3c584fc90e301b43ae87d51d22485c51e47b58182189c03689f714a61b3451d81ab0c5e3a448428fa30faa1c7408a82c9198a091c4b745b18f3e1ed42d8486d821e08a401a4863817603240d943499fd20d22424c52d0d0d1b36529890b09ae28ea31eca4b1212135c51c43258c7a1b3212ac1df12e90306060832b068a0c9412a8f0120ce1aee296837d26221dea2f7c77b0bdd0df6156884884ab030412a81ed061509561a283250d760df415682a5035e1dec94480cc83db07b432192232282095429681629093180c3bd928883db149c90c40c181820dec42480c18c4607b44f88a2f0672331451585190a4e28c44b48a2d0a8234ac2c785150f3e0a3c77e809901821bc2424c1ed145e28d442487d500da049451685150eba17241b28a329093451c518484383b634ac14f87a90e0632d200cc0191911210600c8c369077006464b4837803230ea3cbc0190f2d0b1e00c82c68ba700642e941eb803207aa115c0190455206e00c8cda902f00649c84811803248f2406c019194d201e00c93508f370064921434980320d223c8c01924891dee00c909c8ee300648c8434180320d023b2c019244d1cde00c8fe48e6b006486c46ef80324252350c019219d1a5600c8dda8d1300647f14665803241e232ac0191d71180e00c8eee872b006475d40cd8032033201ac019006907f600c8e8c83db07b44f9848313ee07f431188f7256e145c08b84a30eee1e9466289571a5627e20f6c1fd0c7e188c19c852703da0ae41a88f01211e45741c9c44b072a1cba0f6c1fd0672188c6628123072618fc85c84cb03da14cc3018907035648b2301c11b0a2e120c25187710ef63bf437687250bee1cd4301906f11d1180e0d581df19c90ce600c863f262a4a2c920833920cd17de229809902f6069c0d5930f0d2a24221c9c1fd1802145c31f890b035628ec88391030ef60acc37689b702f60d4485a8099211e149c94743398a720d542ed9079004e113a0fec51703fa244408d91c1120d07f628b833900da0dec1b281fd0b920e4a0f3c5cd03cd0ce652983390a26049452245b9a0fe44b20f3c1df18e902d62ed8527016a079c3b28617220a0c744b345a583ba150415989df1ea915f600c8fe90a5a3f8c2f885db0f36427227dc5cd2719126624c80a2898f14d429e928f01ca457c3ad849980423afa233c5cd0b9225ca1c9d22114b90d962ed8af2867329fc48541c980324c548fb406d8cba198432f806d111e293452f81c900bb189419c861700b90ce600c84430a9a171c11c932d05b23b8c18c83c7076e48f20e4c65f0cba01b452f8661149a223c0e4831b89223b8c1da83c500c9072600c806d0cba295432f8a5f0cc229344478a3708860c6c308861b0c3e171c8e780ad047225dc24c81c902be0b5c11541c98cba19840368a4d0cbe297c19c81c9074644ec08d81df00a2014c5824339862619b218dc65d00da197c52f8661149a28dc52a888f21664cb40b082d916ea3b8c0f492c703ba046c58242d980324cb40b090b308860c742e985c51d720b5e04e844e839301b433286030cc619748b581c8855308cc45280ac8393046c4bb9215224d01be2678a4280db01b432f806f146619943018a3f2206243a02ec019204215343368ee300ba0f1c11c8317190d01be03781c903cf149c30d86150a1216e405a41c980de149c2ed8689220a02d418991cc824b149c4fd406d80de124403684b5078a0064037849100da12d487f86270cbe07240f383b9244e049452e863f199e15a4310412583ce197c487806f00da13ec26586650c0617dc33190990c961a840928643137628fc3778a5683cf01bc03684fb09ce079a0e4c06f092243fc03684b500ca0e4c0e441ed92ae23540d582d880cb0064996816100c9049687f8491024a333a0f3c65f14a22974037806d09f6132c31386650cc633149258972824b00643ea87a10fae12d41d186270cca197c3318589067229441dc83c90ad2489c310406d80de01b4273812480db0444037849100da199433181e71d82149c4b390b51b6a14d4265830916f22e0459084c1063629020f3c06f0393149c3c841a98032402a092c5270a69) (ReplayFast.packedGroup 6 0x49942d746058a2e145453744118cce3e4414f84108b6b145c53245ada51e14d2253c11b1301123e30284a683cb2ff41e1938903ca00621c4c70918450dee2a385d123e90dce2da853c85b7311462785ad1859075e452839481eb007409f401781ea005c0eb88f309ae274a0ebc01705b603d453486a1121e02c61dd8a2c802f03d4322801711d60dcc00b81d701ea132c47684d3016223a21b9c01703ae23c407a84cb05fa23b431785c90cbe3a6c7bf83a30a2a293a0ebc01701ea191447580f5002e075c26f84d7099602c44d941d781ea005c17e84df09ae132c4d981d70a2a21944e641d786e6172432f87c31efd005e0eb80f505fa005c32292a90c62292432441d781ea075c17e84cb1ebe074c5f841d781ea0b6c17e86310c921f5438e84cb0c8a2064269837b03ae1b321bdc6e9110902c61e080b10961075e32f84cb0c8a172474d8f7f074614543fd863d09a6248a00bc0f505fa211431886490faa1c743228f5f222a074c00b914d09020dea00bc6310c921f5438e91151ebe010c3e9872705664c9c3db865f0b92150c5898e9b03ae4d3c36587cb022614541c48693002e123c3a684d30759211631882fd0c921f543d084cb05663a0408884b7074622c41e1871d099619144e784d3119e1b3240cc6310c921f5438e89cf1d360e8c37484b685b718c417e82b31089078e0f1857281eb0bf407a82db11e620644d742db81ea0bf431886470faa1c7416d88e713422382473c0f505b60bf431886470faa1c74863906f12390b6e17e86310c8e43343ea41c5876e418a07ac2fd0cbe03d40e288e70c9a1f543ef870d0e820b6c46985cb053e3e447be841182de076412942db85fa03d40e282db214623c20e2c2fd103207121c6c11508220b220e2c38d01ea0bf44a1811503b207121c6c2fd071a206632687df0e821f7436981ab0a0e04540e28411842a05621c6c0f505fa0b6c85189ac85b7150c2e481dd082103d652a82fd01e9075675f802681eb18c432387d30e4e1f6c3d887d50e3a197c1599231222a010c0ea89bb07aa151c0fd89df05b6161c07a838d097e445c40c4aed8236045447c49bb8e3a48c44dd91149033206480a44818b46120252ac63105fa191c3ea871d14aa2bb48a6911495db18c432387d50e3a431c88b89a111b9298e88b88fe94ab0bf431886470faa1e846a04a37818228da527c7fb11dd28b688e844b18ae34ea4e7d117124926ee0e9811117f91f361f0839b09610d3e1a787cc8afb149c2be45678ace337a262c635098915ae06b856a85530cb415449298182295240bc08b192920462499284815f18d4057431f863a0c7a097c303025d203622b8aec8e0f09e4383479b8122205a21cc29b0871037606e8dd0801b0614006455fa74220422a2d2390f350e961d285450abd1a8626f84d3125101be03784d309b229b230ec51514c517be265853c86a70d541a986a08933145c48c44678a2a493a1b9c9cf09ae23c217ec2fd149e119a17ec49905fa02dc05d89ba85fb0bf406484990b123c2492a8a2d24ba17b4237861c868f057c1a3850d0c3e381a1a3c15f0a1d0bf62338589068e12647d985ef05fa14b4406858906e617d414d81a10f863f9c7d14ab784c219b2418c0270a1917be7f485890d1217ba1a3c481077a0d1a24cc499106120362cc88888d771a0435d44999fd2162440685f524aa0ab430183c909311f0e31687c29063162441843738b320dca1e4c1af0791297e02b80348933307c0d78f63093214e243ec32b10f9294693e897d0b9629e2527c4e5114129263ea871d134106fe1dd928710ca06fa406c5ed0bc617d477d82af0a724c3c45247c38c5e18c44e84467901a159c2c483c32725109e233896f0b9629421abc5171ad106860d08fe90b120aac035864306b24c5406685f501da039c9879150868f17d437b845285570d5c2f1916283870f0c2b741bf9da6109a0d0c3470b1228cc1a38589034217b47d285f5037e0abc7b5854d0d9106fe2c48347038606861a386450b1220340df92ff1e1217d42f682ab061e1f0c7908ff91fd21624344825f034215c23e1c0c908ea1f0a0dfc347037e2032294d0570a710f262948538837f16241e183c9037e15ba2bac3fb07e62f0a0d0c047034215d2519c6250bda17d430e846f0e3e425c12f866c8c3b40bc22741bf8aa232142a686150c3a06fc18085f506da33bc38f480d8c8a13b44504473a0d208ea1e4c5890792333a0e1c6c90c2a186c1de903b0902189478485ed0e3e070c2399168879303f408f8057079115d630e8a3287933fa42c485750ae20f244064a3985424b842ba4a338c2a06fa17ec5891e1106fe17e82fb037e4b72424ca650a262a2a1acc64306b2212250fc5ed143e307a444c88926c62992418c5ed1062307a50fc5cf229d24de2e79162868f3fa42c4834706a2190c85a908f25164c542968527114a03323cbc4cb11410d1e1a38599126e0dcc4fd85890356287c3158796945b3fa42c485ed0bea08ac1309036943f135c5164797a44a3e8a1b9c593143d0d1e1b9834714663c9a1b9cfe90b123c9c51991410f2e1aec1b985f493f716644fd4a339142132c2c485f50b9e3c247f48c1f08de180c0d785390a32166412e89fa926f164c49b4a2d8b262a4a4fdc593156d270629193428acf16642ce85668933126460f49bb9fd2)) (q (ReplayFast.packedGroup 6 0x2843b2854501961e6a05ac2a5002e02d418d90f9065a08cc5b8903906aa10f460c435b84ea325c050876486130c2400b431b854a005c05a8309865a08cc66291a10c260d6a12ac23306b502d612a82a5002e19142ac80b506ca0eec2728373191502d612a82a5002e176c2f89387016a2b0c87c864526b60c1c6778f4307ca0c24595812311ae329c261813d1a32348c681802b0afe237a184cf4319de14f429a88990d2a1854641425584aa18ac31883c884ab095416c8255061219249ad87d512aa1c7488b88e486130a9400b8fe906363dd43e987df1d261df43a08e9d0612154c4a24309892e134c184449792b621fc4a44309861221fc4ae89612596256a184c94b129e4b2c4a4425584aa0c2432487d50e3a4d6c4c2906f12a90c262ac8645054a005c656865d1eea324c3ea8fc3092e0c240918c76892f3dd43ef87410faa1c74152865d0ab2191400b8cad19263f0c8f1830703d2125c29e8535034e14648b085cf0be20a6c1b38fb71285125e20f812311ae345c2ae8cf684ab129415280170ab201b432487d50fa61f7c7498741092e09547e1894512ee154e43f8956892f110c771875b0e5e02e405b80bb0aa6125c6098cab09964cac51b44a5854a005c667864919261d343ea91e30cba33443b98fc30bda17d42e7829b22c2146429a85390996069c7d184a48e9b1d3432487d519a62c1426c8fc31309334e9ad932b130933462ac86450b51333e322855919590a962cc82a4996b0eec69d84e5223a322c29e8c571ede1132629c32b068a48e4336860d23ba1aec3424c378b9e16ba152c2a516eb17249c642a5854a0a9c61b8b7506f9234e7ce87c3139a4242153cf9d065e19b4309860f054d0a9654482a48bbf0cac336860d0c260d146ba8c5323fe47743428e3b0b7a06c4227844b0ffe0dfa1e4d35b12a90a9661b82a51f020df431891150e4a1f7c534864686fb0d844f742a59fd219141e482a480d301a487b81af06e20df2152cc9326b6235c2dd88d314fe251a034c5390bb643dc1b5852b00d20a9406643c987920aa42218ee30d2617742ef8c1f182631cc2764c7b865e3a6488e4c37986e191484885cf0fd20cc40dac30b03690d063a18f1685b30eec15e42a987923fa403485f10eb610ec30140ad888602b4154861b05b10a9e1198ee718f60a9c1a04c37986e4c4a656c443089e3b8c60f875b01ca31cc2d44caba39e42cc2e792c8986f17345ba8c36994f235c1858123161930de89f811b1512251a349c1af186d0af6272869283a30af40e840af9d261c9c0574c9f8572325a0e4c64306b2176c87c81c8992f3b9c3df80d2992b046c164855d205931f61a88c7c99274d6c5c045b9823216e202ed02100b907462aa81d093bf154c4ef40238926008a436c81110d90c7e18c831e8f1714543c5402580a200925fbc0df17ed20361c3880c8493199c1244c8f830e324a3cdc0e70f352dd60ee8f5e96e308cc5ba8d10969f2b7c5b88215169d1a4e3fd86928bef07742fb4c898126025c2864881857222041914c8781aa323a447c88f09ae134c489488f911e24b2642cc35060131f62ed916298f32e942f38c148dc3186c3704c7791ae3482639c41f0a7931b620f853498bb046c2fd91eb0c8d30f6075826e9877268478d8bc0939b06bc4e64c37836208aa3ecc0d50fb109b6196823304d922669738898960b2c1426c806c986b43cc9314c31a0ca4b440424c2d9df64b42612c589212e0bf228ec18f0a39306634490f69827113c332853c980f1ce42834c059d8236dc2e245e7974a30941048c348b6316c48f445e58bce17940664c0183b63dca1dcd0bf0771072e1018e87039644125f8c58920760bf25f6d2f714c12f6e00f80a2976f065c3434b7ba5b6028a366c09701661d6a2e9cb7b272d111601a84450ba518f6322863d0d992ed621184b0971715042c2474d8a2e1d325c0c5170a2a25ea5bdc61b26091b5e36b815c96f306ac0ba4b61a6822f22252c4a512b12d761dd845296b701648db4b2b9eb22caa1adc32106b60676190819d064d2d5e86985ec96633aa42fa40cb8196483237fc5410b061bfc2b047ef8c6e19d43f787f89643197492f4b058cba198453a4a558a2e145453949df8882171a207cc771ab90b6e16d913288130fbc6fa440394aa277c20784030812316a579cbb304122ed252ac9df14aa10141fe8c6e94ab317c2058e78949f00c41e549df93be293c1ff840118e5293e63684071d0529262a88572945b28b4611457b9c26052c6a845778aee15e42bd8e568aef38342bb8e18945b38341fa8e1093bf39ec73b840d18b9274e4e991ab1836083c6ef49d39c0a341c6e749cf983637ec1fa8df6939b06c43bd42839bce0fd46f441ef8ada07ba13dc27b050630c216dc9cd041e0b6a4e6ce29193e38d24ddc9bb184e0fc461249bb87f2102c70e49af9852387c1fa8e22935b305460c83e91825254e65591e891cf00e401b8004905320a447391db188d23b62608e5691d7408c869924091cf46d41f48c40919f395c70c857b1cc5211637e82229033301c8e98c048f97254c32443b987722ff23e1c57d0a710ee689a83c30772114c02980192712028c05d84471dc91d3628a8a748dd314d42258c7f1e8d16b629e85ad0d9731fc7b64693896e34ec63e8c7f1e5118f626f84d3124916be3d087b71162) (ReplayFast.packedGroup 6 0x8f41208dc9110320b46ff48778ab203023f9c6df029a3ed468147e3984636ac3d1cacd0dbe053439f479f82ce35f239fcec71a051ca66be86ff9b6a354233ac16b1a0518de58b866c8bbf38e4695446f83421fca1b3c11b022a2412087c86307b620ec7fb810e868b33fc5e4820b1a150cfe21e844e85ff111c22540dd81ba3c5a0dac2ff0369091e779873f0592091c1b341b5836a28944d1829f067e141c49f433f9346076439c871d0e520b2217fc1b5144a0d14198833f065a177c55e833313d2157415c916d1ed61afc19082ff108211bc29a8f21221a19b474c938b089609842fa8163083e293a2efc32d068a0cc42be91d6868b431c54090a3156a0cfc2e783450b12077408d91e105921fdc39087a523d22aec2ed8abd0fc619d21a2c5f504c2331219fc32d156e17c20dac5df212206d419f89e9068a2af431b83310b9e19d43fb871d15121bfa0dac5df067e06d237fd06f150111160b084448bbf268c19f89e90566440455a85cd2546177c55d865f15121bfa39dc589143d1ca608a893e8dff2a049b386fe8bbf440455a92a31346173419f89e905660cac2ef8f21157a2a049b3865d0dff145c825448f8ef2123a1aac27317ed0cfe19f860d22910cfe44d833f21e60d52332ce6111da359a2b2c119199615922eed14d016a2e122eac29721d5048609089d28aa300e459b4537803e411a0fcc9bb135d011e911889b046e0ae402385bd03f214dc2f882ad107614e229bd1110656381c3c84469850a11a47e086710ba907e621e80478656226c11c82b90aa20cfc29b861503f2011a29bc32b11360ae411b911124460cfc2e085dd0a6e057c301837f0ac319942274537867e0cac44d9223057208e42a891f3239a0c021aac1f906a90f460ee81d913390dee3348ea31efd04b60968f051dee1ca428c873b0a6d09b62a6826d01510da638e877306f5089e3b9871d269e145c64a41f986560d92055c0ab13e607e48808a3a815702ac4b58227218e28aa113c0ab12d6089c521836906ba07e451d887707a2190c1ac93150d1217d42d08a411116241a1e8c1f91476005c520863f0b424a6a1bdc2c50c123bd2055c37b06d228fc2e5806d015628ac0ec8c7481570da41138a430c860d441ae80ab216a0aac3d1830e86f70da451f85cb03f228ec1138a4306ba01b44d980170566290431f85a126be4d345154369844e290c2ed8227148607e451d922f148228f4606896b18fa30ec4d9422783f228ec51e82270b9e174451f9129181a08944b58369148207645e0829f0faa1f7c386871d0e820934164816b1f210da660683692251089e113870f13660f441bd8a41034219243ea871d05920454483437b83f228ec11385a1120e48944554365857230d4440422783f228ec31281d9199d07e62ac80c114860f4451e854106ca28fc2e885c903ba163c2b085b112a61bfc3cf87a9044a48443d587410e061c943a8875906f616147ae86ad136607e40fa889b044e27cc14f828f0592088c1b3814d15990d962ac80c1148628f46558a410b163a744b58233065a0f4465a89f30c921f7c3a087d50e3a21dc0ee8fb71ec226cc158914322f2325c66c83649957188c65a89f31956333e662896a996b15640608a43147a163c9158a41016a3a749b9896a995b068474e4cab83be0a7c48388ab822a22ac2834ca785fa436a4e7c9cf26ae102c1f88c14992703a4753406f93d601bc68e46a3865a08cc3514c8b860a190418748e791ce01e2641c765065131de2d18c770ae641942f84c779d5217c252cca5914c2174452e47318b421cc2625c6530be931160ee81d912bd30f621192e0986f07644be4bf9988a312c2798be697a70bf48744bd19b6e17b22a2ce070a610d0e7608f2f08950a661968625015a1534606823322ea277c2a28765053242f43c18255021a0d0a5e7c5f50be2162461b4bcd83be40ca442c4e511092ebe2c785410b0d2e96321853096c7115c3fa45e787d23f82009c6c50e9e13042328013170d04ee09d813d003a02dc759412182422d8c5d282090bce12f45e84ba5982a12f45e74b63974a085410791b0938f065c0cc90668e671ccc5b18baf138e053c5e64baf96c62ebc5d8412197f212f46a4812117a5293e00e8a4e98733d0461e80829833494c0414c0187e230e25fcc5e71bb12fb63208658976b07c41f04b71a046434c3414b5b884a2ed2595d36911c51cbe30b872e960b33742594ac38862254a51bcd1b1a2e0fa468c497787c6434c74541e383c6254488e49618a6a43142764551a1e64b7419041e38aa2078a4a8c61b22e607f24a7c4e51a7632d463f874d0a610e6e811933507c20e6c284494b8c8234c22b7c81f1e5e15ba24dc201093601ea4a4c32d22a5251611585ec9287163c55e48998236260a395c72b261121fe1078cf283e307c44a8479b822a238a097c2b9067e04bc911474d817610f43ad435389ca22145ad83528e5f186c30f92d28e570b1c69d45e58a26120c2668e1a8abb0ae477345539bde37c41fa89ac894b45c4258449797da2af21e4c64306a202aa1b9c70908a50d961968233015a1a8a1aac33f1a690d4e3958bf911090c6e56185c3047200d2152c03323b109d62e68c00816b166405a40a1865a08cc13a80a1013e277c04887650a8a06741a985e5087a1712069c32d0466034c13a89df0122))) (q (q (ReplayFast.packedGroup 6 0x3eba025ccc103de006c00e804d0096372468183371c2e156c06e8e33008200546d5805b02660d04706874908360ec424f8e128683035433b4133808200546d583cd070a04cc1d785770e8a1dc43a78e150d6a13047d78d50866f00040418425083a384c19b8e0c848b1b440ac405b88ba116c70c87711c29005600080151846016c6a881411d9e340a0f7c0011d65016e6da805b034f35f40b28d02826b3d0466040dd8002020a02dc015184600043e04055823e01440b38cc0806f43b46ce401580e2069c36f8015198236d43cf401580e2069c0a68d031da21b7a008c16b1b5500360b48d7c801305946be4003a66a383a000c0011982000c072853c8003002461180031c2602dc00a80111c1602cc05d8001017200346d587351c02002461180031c2611ec7088acd166a1a94356823d048a09043a1876d1b9237fc7df908b1c3216ac2de82ef1c1d004605980bb000202e40068dab0e6a38040048c2308f6004459a823d048a09046e48dff00b62fbc2b68ae8802b15ec0a8873e8023002461180031c2615ec0a88d03016e3b1a006c009184600dc0018e13000211ec28f86ad0eda11ec70880cf016e05ac23b8d0308ae25aa004c00108f6384406780b701c603a46608dab0012382c0b581671a0635f449f80111c1e13bc22b8341178d002600484f11c19002670880e91b56000c70980010ffa1da43af80e3198203a46d5816b1a0602dc006816709de00446be40038002384406780031c1a019c22c8009198200540748dab03de382c06e8e0900aa109470b85e70ed61da43a9875f026a00342bb84ef0db9015670880eb1c0211ec02a8e1915ea1da42f986b112a501560338e1108b2037470480550db903760748dab01d63804044847b1c22033c06e4055808238441c2847b09de0d546be85051c1e2f1c3b0874900aa21dc1d7435581d2059c6d541ef802a03ac7008009198238440018e0d08b211ec06781ef1b9226fc01f41ef802a108407580091982000c706800108f6015460180c080ab03a46d58e1108b211ec067870509de11dc3b4875f0019005600480031c1a000400a85331b5500566608c231c2211641aa400d816e05ac57389a28013000c000847b019e038c07380e518463804004800d1c16015400a8c3300f2086c01c8e171a06107c257809f03dd005670880031c1a116423d80cf207900360718c231c1a11ec067803d00f21ab43b68e1108b211ec00640099b561fcc61140038002000c0048cc101c6039c3c0400988f6384406780091c0203b40758c23002a4cd414ed3291c1d00566d5876b0d5226cc33a40098002000c14d902308361e02001c419204500067088e1508f60004706800319821adc6d580e901da308c7008037002a383c004829d190d00560748c2301da380400a8e1108b611ec06784770ed230cc35887c7047a090444046b78112019c708847b17ee1adc61180eb1c0209dc1398e091bfe0c743cf46b79c22116c1aac47b019e19dc03881a708f602dc1aa40159c32005470080eb184603b46d5847b1c2202dc3f8876b06ab1aa43d140158112019c708845b08f6033c13c8af50ece1ae4634818f0e51000e0008e0d00ce385423d8e1101ce03947008dab0006383c04780151c3209e45fb40159c1e0e2c0728dab01ce38040718c2300ce384470a847b0b9e00541aa8e0a802b00f45b1876b0ed200548e882150e921d7c13983af0b620bba1aace0f011e03946d580e71c02019c708847b0d6e0d546ff46b780aa039c07180b91866096c8458bef0ada4b3a001ce1108b611ec067847d01ca36ac0718c2300ce384422d847b019e1d9c4d780028003385400087e31c1e1adc66089af81c6039c700827904e638646ff809f105a30ca35bce151c22116c23d89bb0d661adc354876d135e380407680eb1b56308c56689b3029a340a4ddce1500021f8c7078399016626ec61180eb01d238046d5827904e638646ff85bd1da600fc0b58dc91a064d640e08a5e937727a470080ed1b5626ec33a49e9853a1f1a4ddce1108b611ec067903d136701c423d80b713d22b323f1ce1108b611ec05b89b30ed61da4354875f1376380407380ed01d61f8c66049e99d8e1b7a4ddce1104ee09e41398e091c3237fc4dd8e0b00e62ba42788c2293772f1c279831d1af926ce23d8e11001b033c23b40019c22385422d80011982038c07380e51c0226bc61180611b56384422d847b019e1d9c001c00318d226cc36f400380c21dac3b386a9001a000c03c49af88f649fc70840019c22385422d847b019e02240008d5100c6063c34640019c22385422d80cf000236ac0748c2300c226bc63489b39b6a35f2004cc23006e018470080891c22116c23d80cf190e11dc12087671bfe31a40168d7d063a3822000c0891c22385422d847b017226bc3a1800d00c200040048c2301d6380499a8e0f190e10d411e8245048216ac6e4908b1bfd26be23d8e11019e3c5a23dce1101760f9c23d8e1307fa0fc47058fc71c19268e681896b927e383a23dce11017611ec4b58e1707fe268a4b5c47b07ce434c23d80bb1c3225ac4d1d0771c1525ae708845d019e100461180eb01c63804660929912a511ee7088a2d1c1a0fcc70b80eb1c02038c6608e1112a61adc3b68459019e11ea4a9c03f1daa372249fc1671afa03fc5cf49079b8235f2476cb35007e) (ReplayFast.packedGroup 6 0x33042248e0b0002384405180071a06384c24f804507fa00540248053184637249b586a70e8e07741d84011801e330404b80010022385423680d1833e03346e0802f003a00c408580a3105e3b9c116832d0caa0a2c1178908814f1d24052c76b0ff900460078cc11c22384c22d80071a0611247058045093e0ff400884770ed61d4c3a48a8d075a38341c1846b07c900467088e13001e330421881310892382c1fe80071a0601147ac845b02b6005405380a501be038470081af04b21bdc6a88dff1b9212ec0db851d09161e2a007c0071a0600440038d03001a03740988e151846384c0868e0d07f20344708920f001d043606e81311c2a066400081eb08da025c003839903de35f42828c2b021a058c00e810b046e21f408741ef800e05a468140dd81ba16cc0e0c00118a1037606e83e71c1a384c0038d031c2203540b48d7d035e003e6a884bd08b200540008b55038238540f58271001e063433683151c11070622c80131e2d06be90785348263384c0038d03184600e400a81c11c21040e2098ec081e3001c33a405b82d6330202ac4c10dfd000e000800318a2000c7978e111846036c0038d03007200541f380790d5a1db423e84551fb101360038d030332067c0048daa8053106c04140038052382c70880150006106c981404ba6d63eec5b140299c16384400a8003260610744508e168007308c9b586ad0eda000a003c42d000e3544012cfad0a79001e708804b184600940148e0d000e382c149845d19ae3862012c0071c1610b47098001004a0f9c202821a804b03c46be802500aa36aa012c0071c1610b40008b55009a38540cc8e111f1a308c02d8293198211747a68e192026210493484a5004901360788d7d085a384c00a8001097631843678ec50f121aac270849d009a00545669269198103c6003842d01e20bac3fd812281e303c4216853a81e3001c21685030962048a03fc03d0a3d00a60038e0b085a384c00a83eb00521274258810300fe354425e933f0f0a1d3c3628013242222dc70a89071c1d01fe0148007085a12c4081849d1c160e1470983eb002a0cec7d88e14805300a4660807f066e354203fc001085a384c0038e0b07d60f3425e80ab1d9e10a2014c5b3000f38440038e0d085a384c00a800107e201fc3b586a90052383c2248cc1159a013203fc0071c1a10b470983f108b2012c61180db08ed00a62168e1307e21d4c0d79210800f0164000800700fe308a003ce11000e3304014805b802a10b4709840b159a1ab43b686a70d62034423b845b08ba115c70a8e191c1e370404b88ed1afa38040b3805b1b55001e2168e13002a00047a684491c22383c22b80f11846036c205847b0ed61da4354875f234601e46e480070dee096c21a878100e60b6a078c059000201fe20b807e80530e442168e13002a000407880fd01fe35446be81870052330409581ef02621b3c3b6847b010a308a23dce11085a384c06d840b075d04ae20b84151c2e04ac962402981fa354407f8d7d030e022c0318029072210b47098015000211ec1f38417184638440688acd0d4a059c3628dab18c238540cc847119ae033470c8271206111ee07e8d5101fe35f40c380f1085a384c00a81ef02623b1435581671b563a7c6118acd08163842216c42d024613942579302885b00047678c23002a38342168e11145a116406d82931c1611dc3b586a904822b348d18cc11b923d342b68265201e16a2216c4e502450a4e00a8292875f112414e4355882e407a1a0ca110b1e283a19bc0fd24d104ce611801502650a4e9b586ad0eda1fd2120cc23002a1aa4099cacd0266330210dc851184504762d0922f023a46e43cc41ef8976407470a400396c6000a0e0c45b166d06be25c84bd1c2a3ed46a8404d9d9e308a025c0011d9d005600a8e10807f048c08f81030961005600080151b5600fc02681b2807f00fc7a0804b1c1a00546d581951aa2066470a84c1184628b42bd81431a06048c27280aa809b00fc00a8dab00022d540d7804d184607047b7915f1a0600740a181391aa107065aa8001002a36ac0d782d4809b0b547ac404b807e3d04611804b260600fc00a8dab009a340c7b780511846012c0e08ba118f63aba0e0c03f184615ec20c81338f0204ae37b87ae809b308c0258e0b0802036c00a8dab028635447d78db5006235f4812933515ca38547078e1909e62f1c9468f86809700fc00a8dab00022d540258d0302a2384c2098f2e80973dbc16a81950dea15ea01fc04d0096354401f8e0b184615ec0a186f51a05013601f8e0b00020622025c0151b563eb46818cc11b6a0032020c0fd10bd00fe000803f07ce10040418c22807f33041d1803f260e00546d5805b01aa010411e89bf20bd010600a8dab24a20ddc5aa866c807f012c6118cc11c0200fc3a4804b184638046608041007f1acc3b0876b0f8e00fc57a823d0482372470c8dff038220b4149823b1c1e16ac17740419c02308c0208089002a36ac3a98ae9043630cc10a804d1a06015c09981ef1c1a3eb40308d510af61064095870721a63862095c12b015507be681842d09b904ce6818061006203c407e80ff1aa215ec6be81870e0e38643f58e0d070a11641ec84dd0d6a0ebc31c854917161d5c3d6404d802a36ac0a881431c2635440268e0d08323ebc01883e0809b0e141d7855919b2)) (q (ReplayFast.packedGroup 6 0x27c32a85f0812f0ecc2d4409185e201ea03fc085065a141421d80910cda0cb430982611c0e45ac19386ef013e01fa048c085087e10ec2828097065a00bc00e82bf0abe381c19386ef0d12027c137910d19b1021664480ad004e0cb474c850880ff0cb4135826f08a608c440d405b89ca21944a7405587fe2ef2026c4eb1141012e0fd8000809301241e98911035627f2024c92b03562852022ccef1e861cda01cc62d0f961612014cf4f189d0056912919480270a8461c4011882a3cba007c40b1bb900360ec88dc801333dc68782151771001e98f88ce800300540008c2300060f9c0038d030072384406d80790d5a1db4006829c800738440068e0f0006382c0008c23002a012a001cf2f0005000600181c10002384c7088003001a383c0038d03002a382c022838707fa127c1d687450e961d0c3c382ef0b56002420e8e1705fa138a004c00d1949000600180010051000e00480031b56065400081b3027a36d491140099c1a000c6d58d510012130425e8e150a66384a004c0091aa200347078e0d0022484400786c70ebe2b9c27780131c2a13cc6be80031b56064c1f3859f02c5010e23a86811fbd004e706800d1c1e35440089211000636ac2998e1107e2384a007c00d1c1e38346a8801124220f9c1c5845f0012001c68180f300ce023c00a8001170e22dc9b68e151afa382427a8dc90086003c21a87610d2206dc18e8dfe801f00040498655001a003a008c0071a0603cc0068e0f0716117c00a80010ea21d543af8ec5086a2e1c45b936d1c2a35f470480930caa003e18e91328013308c51680071a0600e40068e0f1c1a117c00a8e1101b640fa001c0f11982002400180610711000e0018e1101be00347078461030a023c2c080f11982004470580090026003c7e68e1904f209fc70087ff1bfd003e00480f11982383400787091459003e006800f1c1d004e70880df001a383c3b58eb6802300240788cc11c220034707801500960e22004c0031c22037c0068e0f08c2001c681801507ce002470680111c1601141c3804b08ee308c3b5841b0e9244c4709401180123834078812b198100261f3800d1c1e0e2c0018e1101be118423b876b00121d4c434400f8ea64844004c003000e0042001c00d1c1e000c22b8e108007000c70a800f00aa38640098e090306000c7098e15001a383c04780071a0600040048c230072035c02d827d009a2102004c0551c32004c7048e15000e340c00080a500fe0124004827c80ff000c7098e15000e340c03180671aa238341aa8e0b093e0212024ce1500aa386423a80131c12060c0068e0f011e001c68180011ee21a5c0788cc1012201240b280a31afa08f40cf80cd051a400c700405b80c201fa02ac0550006385402d800f801e384202dc0131c120a140c180031c260034707808f000e340c02d8c2300c200e406b807f9e6e147a02dc05b1c16004c70482851c2a0d5470680671c220034707808f01be4d4c3b683ae80b7004c70482850306000c709800d1c1e023c0038d03093e01fc611805b00c635440b58cc1014e02160068e0f070e001c6818045075a1d143a1843309de05948f98d7c80b70034707808f0006384c0098e0903060a1403f8c23000e340c042805b014f0f9c38440858006384c0098e09010a029606f8e10810b0034707808f03060a141c380071a06127c02286bd0e920eb203fc061080a035c79b807e8027000c70980071a06005470880130aa2308a009c0f11982000c7098e1101be38540038d03001e004c70680851c16029c8f740858006384c70880011c2a03c466080910caa386400780df002638340068e0f0716029470b84230109029605288cc810b03c404240a58ea60292009c0010122195470c81a5001a383c23886ef1bfe20347058391082e0f7a007ce1307ce0ff41f88e0b203e3832001ce150006003c00980f1145a02163848cc08027385470880031c1a00540038d030026308c01c80d700f21ab43b6800d1c1e117c23c40138026003c000808480ab001c02d8d02801f003c009c00d0895003e1f3800d1c1e000c706838b08be019c0038d03002a0004210841f1c22308c70b80df007201e47f482410d4a1d3c1ec85770caa38240c18dc71bfe0026420819f001100360038d03001a36ac02d800f001a36ac70880dd1c1603446be808b02fe035402a8013012e000413880cd034a3824142827d04ee386470085bd04b22f6c11d40d587d21164033928281a3004c000809701a2015670880dd1c160fa422c800d1b56037c0038d031c2a11dc0b2876b1afa1d4c02a86b48027384406e8e0b07d211640068dab01be001c681801508da10ec70a847702ca1d9c6be801323e63542008c055034d0036708800d001f4cd4706400d802a0374705800d18464dac356876d01b603742f38e0a801b04d40038d03001a003c0088d510a6638540c780071a0603cc031808901ba382c00a80011c220354081845b1c1a11ac760883b07ce106c20c82711e6e04ca081c3e908b22e1c26086cf0eb240aa06ec00f000e340c00a84491982040c7068e1101aa05ac0b48dab1afa3ac46118a2d11ce1a940088d51002614cc70a4011820a3eba007c003001e33040088e151c26001c6818e0d097211247088e0b0d6a4dbc8f7401181ba00446be80071a0600045aa81651b56066416a40dd801e) (q (ReplayFast.packedGroup 6 0x1c31290570a9a4bec77d4007800e1534312866d00a6098c37b80e70ae60f1c0514053800e153497d862520420cfc02980cd06d601ec157904500b901ee312866d0a9a28cc12b85eb0b85017629c854d08a60f0c364853d023a13b2029c44f088614e429e84530786153436487050bb648bc27640078a9a001c86286c90bea1684027c4ed0a79001e2fa90f70a721894336856d1dc6114c13280530e0a028a001c07f000607a402e8f2d000e013c4178026809f01fc00181e900ba20c429385250e3e00de2b6845300a62dea003cc1f0ada112a001c04f00ba013c886807f00060c5400380270a12185c3438096800f141429380968007013c312914900f6005c2408831006e0c1c0da80070006186c30a854f010a4c6c80e804981220002001c6252292005c4188037036a0c1c24085710ae60edc1e3901d009202440018e87040a0a5405f8c828123082c41540498f3a17ac8bf8000800f013c03d86252292005c4188037036a0c1c240807f000e3fa40e282c7203a31ac0248573078e324c3d98765005236b4641844f0876315c4f38620809318948a480850ad20dcc01440378c4a45248df8085245d001e418804f0c4a452403d83070092024402787190c4a452403d83070902001c2b88573078e31dc6188dad0bc619ec7f4844f19061d9462b803681232fec5f38167174d001e2408d450c4a452400b81b50c361854042931b0002001c2b484528093013c3129149002e01240da40859b5a22b2024c07f009e3d645fd8625229212041cd8049188501ee027910d00fe01ec0e28091078e027404b8527010902760278091078e0f0c0e28fe900f60ae4165910d0c4a4524240807f0876009c760882f0892315c04e871f0e6215a4618862101ba0c4c02182e505e626d42f88001019e414401580f30416036a079cc4317aa2f9c623827b08b2323a06ecc831fae17c49008f432579027615c83510c861a148f28c828123013c0e28fe900fe112c2b98a4908a610ec013882f0c2a0d3c04880b925b608ec9cc4091936a03344568fc921010216644921f0a1a142401a831922e101ee027807f21e60214048807b216a025a03dc6250a0601ec05c875a80f701ec3218096812301fc8408351012d021687986250742009c4178c570121013e042809d01ba10fc013882f18ae02540278c6b012342041a68090809f021404e80dd004e149c03f8085013a013c06e8027087e20bc04a914901e6311428c80a701ea36c49a440f583560032079c085013a0374013843f105e02548a4807f188a315c28c9081021a0cc41a88453014e11bc1e880f30bea17b414d85cf06c6464c33c40a783ba07644cf404f810a027406e8027087e20bc03f86cd01ea114c02782c70a7a1bd4646404f81ea01fc042809d0d9a013c06e8027087e20bc840834d08a610ec4da8351012a452407b8b5d077e029a07bc085013a037421f8027105e315c04a804f01ea114c2d480f38572169c32091250aae007c81385230f9d036e87a8da4809f03d4042809d01ba009c21f882f012a452403f86cd08a6036c6d68c8300b2013c07982c7191903ce2f580f281b7021404e80dd004e149c06d40f1a49a0ca206dc5f1010a027406e8027087e20bc04a914900fe036c95290a681b703d422980f1010a027406e8027087e20bc04a914900fe1b341948c83057e01642f684530be2419409f830505a235dc6f48de31ba637b46a58c0f19ee03dc06d845d02861b0207ac0f1010a027406e8027087e20bc03f810d0216043c2f880e701ea028a087c095229236b482e8328821b0374042809d004e10fc417843b00fe1b34840835125b626d2085c07f010a02747ac80dd01e2009c21f882f012a4524366810b01ce429c82483950652162415881b3060a0b448ce88f3141623c2085c07f010a02747ac80dd004e10fc4178095229203ce1828c3281e3021404e80dd004e10fc4178095229210ec03f80c713623d0c7dc40df87a22d12006c1dd0019037603f844f0eb60394987807f010a027404b40d18412085456740a5841e2cfa04ec4430ba6175c16685c5088a057c16b822a812f113c96d875a812b19ac3098326810b03441958313062e19ac04b8443014a009c62b809d00fe2eac21f843b012a021406e80df050e1cd47d084530a7a049c273830f16ed037e221843b18ae2eac06e85f11ada18841678fd681bb2d742d38b0516b63ed4187904905ee4a7c00b83d0810b034419580970886009c03f843b010a14bc7a18f3e810b03443358097088602940138c57013a01fc21f843b1e66025411d801f21da279c06685f10e6a039c042845281a3025c22180a5004e315c4b38f21012e110c03f80a50cda184c1488235004e381c21d83230dde027421f80d11fae0aa206ac51718b903463098291003e029c5bd8452814f0f2c6168c72814b1414013409d80fe025c2218473039e07340138c57013a17b4340867b064619ac310409d812e110c21d871e812f113c03f875b012e19b418c850f0922185c18b80e701ca17d42258c730725025e22786110a1e058403f8623012a1d6c22580b901ce039404e85f5014a08e404b8034814b17d4313823b0066021663983ca80ff0cb4042807f068e19b413080a504de099c04f88410be1029603f832d0cda443404280a504b6113a052c2610c260cb488f826b1922) (ReplayFast.packedGroup 6 0x20da115cc8b2699086e00381e883df000c538413d83b22622042c085043604f2042c0850d4207bc10dc0b1043502162e4865f0436000c04284cb05fa478c7618f7f074618a4258849304560af4447422ba62a0bfa10dc003010a0bf49568a690cc2001c44485c90d8507be09584d7015502169c78003099607bc10d8515010a2a2a10dc5170c3907be00184cb09a607bc04280b1024d07be0038604827b001c31e40e581ca07bc29c867b0bda07bc29c852b01ca19ec321836b027a14f431f830b0c2a31cc20c84251fd231ac3e185f108a646743c8800103d23e84973800d002e20ac0da41ef81ca18fc321830b0c1a22140f7866d18d603a4000821b18da114c7ad85dd1772082c67b421b9fd219ec296852b0be2180c82c41ef81ca1834001866d24aa17d47228fa506ee25ca072c22d0436184c4428003262a3fa410280b9093603942be81e9045608c429e8b2f045e454407381ee81cb08b498a8fe9040a000c072421b845a000c10d8fe9262a081411a80e58a6a14e411780e4846b08b498a8fe9040a19ac001822b0a7a08bc8a888a501ce107c2f8915d089508c611693151fd2081491d8003170a17741ea914d034218b411585ef0a7a191c11787d522a23e040738bce845715f4001853301da43dc263421b8cda4c547f4821b045a000c102822f045614e4072c0e522a108be72290f7083e3f3a115c22d24763fa410d8205110a000c452928f083e08ac225422d8a5a2edc1b5422ba62a3fa400180b9016e039407390f70a7217c422386810d7600cc0188bad061e080491f85dc8437000c29e853518fe14ac7f48205036203b487b85ac840b1dec0668fd10d0903a67a080e90313062422941ef903a2bcc10a887e83d70ea42b241e58a8209d2042c3c3010a0ee20d3c4e7034e35aa0f1c5fd03af068432441d58a823edc0ee858f2235073e2ef9248807f00fc25b41cd825642b40e688df03ba23642ac81e90c46073c4bb90d3204614a42f841cf87a6073c3298de6839f30644e741cd825642b446c88df16ae16341e981c58ab207740f48df8838307741648211091e1c8a095c1330382188c095914911ed07060e088d50ab2030448989110b323a720e0c12b11ee070448781c500ba24420e2c12b241223da095c1dd00da04ac46a85cd121a15042c787d10bb205be0b7828e825704ac8568910825716640ee85590182244c0e0890f1d3a3d7c46a88e9025615720e0c1c5215a07020e2c1c12456001c46a8127038216ac03680030b5a139c0f38904838324440e089130387001c06041c18b56001c09385c90a86077465341b78f4207745f041af8b4215340e14193a4ae064a0d3c53d07b6218c29981990a621cd45d48c1308864b420cbc1432149064e2e68bcc830b0f040f1415f8c2a057a0bfc0030f69058e89a81e482bf183c37041359d2202aa099c007024f049c0af922b13ed049e4948a530c56049c39287df1eea1e5c3254127824e04cc4db412782be27dc0b18127008e109c09a416783423dd20b1c1630a2e28ba0b1ca8913ee057e093896f053e242c0ec88aa826b24a40368047025e2f4c5294127824e42b45294127824e27dc32285a91e11049e09390ad14a603041ae8308824f42b4093413199b2058a093ca53024e0cc48b6815b026a199c09841359252068419691e300063c843024133a22e242a098c929034218ac32487d50f1a24a40018a4524ee02aa095c1a10c5619243ef874106621fa48438362824f068449487e908de173c28c909113ee24a47f38bba824b0a54000411d936a1572087c32d04a9043684787bf21ed042e1418c0e81ef34e42008d2881eb346c3298d3681e707748f040dd822a478206dc1dd053e182c42240cf87e633aa05fc1dd1275027600181d4812f0f045f84085896200fc30d915680ff48ec2d3807b9916196a037c30f0791017602380b480a7046c666404f9f3e0c2a01bc36707aa0f4c93840099faa17c2003c009000e14e429e80370f864c3c02785a10b462f2c1d08ebe809f002401b930f06d614e47f4800703ad00de0048539000e00dc2d08799245d00de0038009006e428c02992db09023d345fe804e80a700dc2408453078600240274037801214e4003803700064a3a01bd10d000e099437b80370be90026312800900a615b42298f5b0cd9014e0298fa50bea14cc004862500ba14a477d405d84be4432029c0090c4a14d416385f520ae19b412f92ea801300248df85a1109a185429985f50c4a14a494d80090b4221342fa80ed0a6618942948fa5245e001c0294049809200a2029c86303660d642f4400980a60024076805d0bda168c43183db0366494441d8199221a01bc5d48bd709d901be003896c80bb0024029828d0c4a331477d405380120ddc88640098012014c1ba910c80a717c400487ed0362020c02982971865014e004800700a617a48e58ec9012d014e2f88fe9139900262f8805301ca114c00480530bea03942f087ed000e15a48a890c50249014e00487ed036614b40cb86870c2a2582004c00725a21afc0d94007a0421534364800700a617d42f890f70b1216846d785cf0d2601741e1856d00f614d428c806f061e048c5c2800880df4584187812300dd01ee029805d0bea153436483c32319017600386250cda15342b98f5b08a5014e312866d0a9a014c909807a80a7))))) (q (q (q (ReplayFast.packedGroup 6 0x51c081419d8afe36345f440e3810e024411c803501fe189c022835d004e19140458089102e32842de85bf061a32a4080824f05d209ea01cc2b30c0e0244043819d04a2038c54380ff035200d4862803903a1094604880870116023c0468d890b8e03fc0d440e38122021c21e84490152074401c803501fe028c79a83290172038a0e8c251004d06761598607004e021c5fe819d03a2112400c803904a302d442541d1811e02346ea82c11a190676044808d19660b040024039804e06840488087005e07442aa831b03e6093c2e78038820b009c07787d31d261f6c3d8878d0e3a024404382c502222ff4082861b092a07f418d823903a2173c0f9819d0342093c3168b8b220a09420cec091008a009c05a884b23f64414464410581de1c740228027058a04445fe80ad06ba191425a819d020a112418780450116023c6cb915f063a1ffc1414105811602240828ca104530c647904105810e024411c80350e3a011401382c50222058c313835d0c8a041443688170b7e2e8c1864105810e024411c80350e3a058c18c831d020a09b41148c8484db01141ae80270c8a0c32114c71d05861e3432181dd04a10676077871d058a044425a83bb015a1f4c0ce808d0112330c022835d1f2e009a0cec091004e021c045808f011a11245b38d890b8e38b48af853f035236cc1278c05020a18b47158f591ab21a6461784bf0ad5058e30f82b1058a044440882290ec902b602280ef0fbe1d0438e8091010e08cc4ef835b01220cb404380ad02c608cc0e982c3056242f40ce813082c709b40e982c90222058a077c091010e03bc0bc80ad04ea001c44b4275804e05e405a81a101de1f7c3a088930f1a1c74013808b011e09d40e982c30bf2182433384fc84eb02440138045193e02d2126c1d30e1a0114044808d25ad06be38680450112023496b8832812b1c340228089012a05e489b883281df1b94045808901de1c340228089011a4b6208bc71d0dca02444d08c7d022d02563c6808b011e225c83d8003116902460d7802705fa02540488b12812b09343ea8094849b1e340d7802705fa022c047935b000620f445c8cc520f6189c44f41af835e001c46141af804e0bf40d780918f721f5c04841af835e093412742518116023c4648003116a1c2c453424d811e02348c18007119106be003824f012a1f543db8027008a0d7400b808f011a230c2a38351126e16da022c04502c3009c5e0824e808b0114003800302c105e6372827482c305843ea4177a462212a0b0c7b70f1a009c045808f06560584589805d117241ec790889e82c30cac045808f116a41ec7908896822f022c0448aeb108d03be5758832812b009c17e8091810a1932022c027012206840778827012a219c63e886f1d3a011204ac0ef104e0254001885b0a2a198401380910342172c1bd40ef8006216c13f90c710a9025600381dd10c1024601380b5008b001c4304027804e02540bb8827000e0114430824f119649d46954045804e0254022885502ee209c0b085cb0b9a219c0d78860808b0254013880b0116022428b811702f21b9c3ba912f10b1009e0138177100a009c0bb80071072022c04481ab022a427c0b9402783b20a7c0138089011a093402281ab01de2022022c7110e7a3e42013c1d9000e05dc0f481610c82188c045808f011202341278045196632ec64d90f31962009c65f857f0af232e465e85a71d81009e2de831f004d01160bb81e902c2190404a808f011a3d6412880911baa43cc6e68045182d02460bb8f590121094691d81608123022404684491d8202444078127022a0942077c2b30112023414f81d901dd09fe045808f011209fa0bbc32d201e05860b080031175058604a886b0116022428a81610f2a1bb40bb81ab1045058628a808b011e0582141ce411b760d7c718404581ce011213ecda11b0615fc6cd40e3810e0334045808d150e361c07180e705c22dfa13dcc9d0afe4cd4651427989d6169c4484095812a09e404a811f09ce09ec904883284f7047c2738089011a09e4409811504a2440444b4279823e132c28b82750dce3bcc3ba811b1fa509d6045808915d5025604a827a82c309d427e4095812a234458987bd04f220fc13e82f5114502561958095107e19b4044808d0c4e189445188c704fa1c4c4ec40958112023419782f5114608cc141866d012a2bc40b0926902362c22141c08b011e022445d827fa0f61e543768aea84fb022c04486eb15d509ee00388c684f302240468b130dc6276213ac489115d09c61e787628037006c5ce426f80b201920fcc9cf03f2082410589d3180231e2048c553135a10042044029812200a2135c5410b1e09d2132d14d03b6235a131cb0d0cd9097e03b84d5178908361069332823f21d408f425b9d82113212cc77b1e01095e33084668483163c39642038b1e33ea0ded2e1228a12da09ec1dd027906e60de8f2f0805047e32c861703721f3c25880591d5a3c4c31185a104ae48240f4811f005e14f41019057186506e690482411d5a3c4c31185a103d2048c12b85350a7a415c99d8c6b104206e400642579d5a09562d38c188483095412083d484ab196408882548483090432c86191e26012c74382951899090608886590c2e12cc12042558c2e12ca120cf13046f04549c0423597ba31c42608c6483e307c41ef42318d2a) (ReplayFast.packedGroup 6 0x248c14f83d31bb102ce337802707ce034c05981dd001e02f4475855903d2025c66a80f101de37da078c0d30ab219bc05981e903ba335401383e7001e02f447580970ca6379c077c3d3053e283205ec0d3017a03bc46d866f01a6077401381eb09ce25ea077c66f01a602f40ee855903d2009c1f388db00ee07ac60d81bd12f502f6337802707ce4aea059c66f1c8a009c007858d012e034c0ee80b30f521c9405e82c9022a23f205ec0d303ba19bc013800f0b1a15640f48de107ce23ac6fc83d3053e261a007c0bd012e034c33780270ab228644c881df03d2036c14f8de1001e335205ec66f0b36009a04bc0d30cde009c1f3863f0ab207a40ee859b012e02f405b80c9138e0d2c4038f01204603bc1f385eb1bf2038e6fe8bd907ea3072059d1e9155634ac4c94097812e18fc98a80e301660ab407787910d0214e2077c11f18960e02071c3491fd2096204bc11f036214cc04b40d38c7e4c543e1857d02fe01447f489c7112a0332062c6531831030e08f90b8817f31943298c668163310c1508bd91bce082471740ad89b607aa054c4e7023d025608f926c811f0b2433380a90e41009e046808f000e030401390f918aa01a463e81cb0129009e046808f000e030401385a7155e2a9c0da85c900721ea439280b10c4e33144ca9233015902c60da921b1e321694056c9db03da01ba04bcf8f0692419a013c08d011e001c0608097154e009c27281be804f2abc90d925514e617d478c8a55036a2a3c2e488bd0b4a00e44ed87a706b21de4301912d004e286a054c7a50071025e31f9320812b06d4183804b13b5023e04780070182001c7f4806901ca02c4091408f8c8a001c047806f002d023e3228c7d039602d418389d700962a92046c0951566023c526880114ea02340038aa8812b02544cb809709f62aa204bc097022a24d204bc097015a0b2439287df015102b60478a4d077a2fc204bc09503b2265a04ac0950342023c52680b515522fc404b83a314ea030c5484095812a29d406a84cf1521025604a8aa9011e293445f8184815327fc3244095811e293404682d914e9023e04780951566167432687d50fbe1e843a08007155202a44ee81dd0c1647a44cb8ab10572017411990bd143a1e0c0988c9681530254559859d011e19343ea871d222e24d204ac09500ee24d204ac0951552077449a80a9132e02545548aad117e439439087a517ea0ea453a9209034d02a604a8aa9155a16540ed8d2b0f521c0c68289dd04460a7c0978a1c812b24d403b83e70b4228e4556859507ce2a442b791bc812304641b4408f926a1354548408d83ba22fc047808d0cce09e449a92b9252e2932047cab3271e29fc49a408d83ba2a442dc8934811744ac21c82431bad022660e8dfd07ea37e201ac089004e240c01a832b221a24ec0468cc51e42048c045408d80ca250401389030656443449d85430b9200d44718b2b05921c843d287bb0e761402045c1dd160502260448035806a2e12044c0271206086c19780651282001c49d85c903a6197c790891f0a2e470a032c0271206011c03240879a5606d2032c065004e240c00382a7061607a45a2914880cb001c05f4051813e4542022c7bb143d009e00189330cc2009c4a080071276172428a876f0eea01141ae85ad099601441ee832d1e42247a028d0c717090116022800712750116013894111c6172c00189330cc2150c28a87c914421eec39d40398b1e4872013c027123e00d63138003126614543308cc511c6001c49d8b2b0b9a00ce2ec91c3022222142b34027800624cc330835d090a046c003893b03ce089c4718739065a08cc0da85410c0223d415c8c7d003345e48a18c9719b21a8a005c67f0cf6000c75f80330042028c05c823b01e1001600287d502c1001600c80050122009c01a81c902ce002c0eb4035806a074c00c8091008a0d7405080d2806b00d400c871d012201141ae8027010e0a6405a8176806b001438e80271d12075a00cc0050032014401a8095035e093408b803880a300640bc81d9106500e60488027184a0cf401c8be5111900e67ba8026806b001438e802724620b0c0f188248033001400c824f000e009c043862d0c9216242c8872b024d00660488027016a059c0eb8c7d001718bc4594005815a03bc002800b078607a2005c0ef0e3a011400281d3059204441618609015a1c34044808d2196002c96b883480171e34045808f193100160778091015a1c7400283c50152031400c84430f1a1c34045808f0112023400540198e3a0f14062878d0e1a022c0478089011a114402890cb0017002c4ec8c991069002e045808f193222d2002c0ef0122001422083b508950016043871d01de009c0b180ad0fb61ec43c687a1012216ac045808f011204143038609056600e411c81fd00162ff400c81d1074606840328035000a0b042b18cbb193622d42de831d09fe32fc2348cb6806b021c048803904720064045808f0452112467182c11af1002e043809102c600e411c803503fa0acc045808f022203fc164932d01c63dbc0518f5920923cd405d800b17d608546c7400b81fa03fc3138091004e022c2de85bf0892431408081d1174a068499a824f0206002c0ce8bf3042a3642005c5fd0c0e002c2c34103808a022c17482f11ae6364c1af8d8a8017002c045827d1a7a35fc5f18d811ae2)) (q (ReplayFast.packedGroup 6 0xb40d08599043223c449e901911fd02ce311830f166621cc0a680ab1d8e2eb2055c0ab163d02c601a8f93010902be312862303d2037a036c6250cd6188c313812300d902ae56a8147166501b62ee826280bf10045c6402385ce2c6200cc0192456006402f862313f202c402f8023146201b40f38132813b0ccc1598483058a1c6c39180af0ef2145c2514023813a006402f84e70046190405589b905660ccc096812a80470064273805f110e02cc28a8a470f1e12443fd802302224bb41d1812704de295c0ee87e6816700649a6858900be188c0368007024e025c058ccc512e1027602f81c314b5017e00c90ad000e017c093809d00da09ac2c7854106ba00640ee81e901b204ac08a939d19fe33dc108865307461b2c229409d813a006408f84e7000e006408f805f00da049c0f481dd0b1e07944b480d90162194c08d8cf68163046c67f409d80be01b44ab800704d6049a01cc667007207748d4405f80be00643118cc5000621e2043c16f0fa1017e00381271a561ea438a8741003248ac2088515000627d2029c22b0db1011e08a91c280330064003812701ba04aa00cc0870032226c112804714ba001c0f6812703ba29642b385b08033000c525806d000e049c00c89750b9a077c28a80b3238500660018a4b065a3c8451a8485000e0304093808713fa01b4113873900a6146400c8a5d0b9242ec1ab4019865a001c15c801880a7001c0608a6100da021c1968f21146a049c11387f700a629742ae81b506623c42029c0031496144c2428007024e1724029926500bd021e043832d013a3c8451a409d800e000c52589bd024e01b424285a50369021e4ba8007024e26f415991c70e421e94043406996c215d40584065801600b453d800314de019403d811f09962464091914d14ca12249048c3703d2041467b8303138501960018605001600b453d923b018201942658919229a01dc0d581590da21b9438e8b79222e0b240ad89c3129230da032c00b005a29ec91d80c1000629dc5328b7101a60f4c61b81e91bee135448c4045800e2992016c00318a6002c0228065034202143ea87df0e82001c016807b021a01a452881ef0eb901a65c0935b0c0900b6032802d03420352032c00b0c8a04d47f480450e9a01462ed85ed0be208b410282310a7a08bc05e40459fd20114155800b262a07241ac800300a20332022c00b026a176c2be86828017001c005812f0006190c05a8045109229fc4924045825e220c005c0070c7e06d4005812f0c86185430680450bb644142e08e8708624cd433685ed242602f487c80690bb6000c33783e7004e0c1c1e881e91bce0194185811909a20004255857f0a32348c7bc8664808b18fc0018f19036a190c4ea8117152d002e3068cc50c7e190c0978003026a3c6400381b50262486c314866f1816002c06080450752163479e82b306fa27542f289da808b278c54b8aa70566144c8818034801718fc32181350006001c097866f07ce009c289800b13c62a5c34f8034801718fc3218003026a3c6400381b50262486c0058361153e3ef44d2400b825e000c33783e7004e144c31f8643026a3c6400381b50262002c1d180448017112c229809d062200c46e0800a808b172426384cb13c212842c480450eed04d66298016825f001c001863f0c8604bc0da8f191392045c53d412f8c8602d4444864318a602d400b89c31ea630dc30a8619025d04c62a08547157104be773867d2135045e2d2866303a9022e895808b047e331a072c661264503160728353024502c66968bbf081a34ca04fc09f022e04bc0da80850fbe1d043ea871d016228442ac80c5271a07742e482c315320ac419681c9000600661198018825f42b4062411d8006034a08bc117153a031400180b501a606d208bc9d10162284436a8926818b001c549898b03be02c450880c503d2045c06d811d015601dc493411d8162169c6f592930609045e0038a93131602c4508829f0b3602ac4938c07018a001c549871d1f6e4a4c4e840c5800e2a4c4c584fb036902c60588007152606d405a80850faa1e840d081dd23d2011c54c40b1816202ac0038a93023e132c273892714ce02fe0ee81ea816313ac08f409f800e2a4a04bc1df012d01ee0038a0303ba01ec50480b1135202143ea87a1000e280c502858b022e150442b856323d20e8c50384530896027c21e811c816301ec5048007140617dc502407b91f201ec2d389f100ee001c5018a050b1e280495b863907a6077409783430162031405f412f8b1e087c5d787ab0df501ee0038a0303ba04bc03d923a825f280447c8007140628142c789f116ae01dc1e98df91662319a08bc007140625640ef8a051a561ea43928aed059104161599115064a1c6c28c87270d161a1a042c085034225fc0eb408583421934016c643262a132c04285db21f2423c2f886950a790016002802c820700143464101800a1a3a07fc0050d7103c6002869081bb077406e87d5026903be84b856681c70a2417b40bd800e16a2059c1150069025e2e685d8801f156406981e903ba003c337809701a64bac7a18cef004e166c31f80b3017a0814075810a817b18fc05e8653040a03ac4e740bd87ce038c0e240b38cde009c1f388ea801f034c33781dd001e009c05e855903d2025c1f388eb0166163407784d500ee036c50640ef91fa) (ReplayFast.packedGroup 6 0x194c26583e702b21b4438e82c50562018c5d88863085601a2031c3e71b5e07dc67880cf19d901861f38ce910c601845dc8eb100fa03e451b406187ce01c486a8fc7230d017e39081b50f4a49ba027c2b90f89010e0028cc4807b045489f403b800a4522016c1d50369008e003892e802f001c54540158c8a005463e806e802b19bc00a8645016a005c01680a100460c1c9a48deb018a16a2016c005198a07a200ac2cb002a02d453182cb002a02d45078f1d00f6005c31887250fbe00b47228589109e23fa016c2d90c96134c00c40158596005c00a8e45002a00b416580170c8a01ac2dd81110b5200143368e4516ba2c1487b861b25ce32ba00ac2cb016a005401e87d50e3a00ea01ec63113f6192201dd117127900be14d925c802b0ccc017829b002a48dc3f4402f866618c434e80158b1217b42e78589066618c400a40238b1239144f24005800a03a401182810009008e29e8005084a018a004c3fd003100160048005004618442f8803b0a1e00bc34081a51fa900be01e80230c4619ac1bf802f10e60c3c5b5820f000100f630880090076143c00280230be211d40cc8fff0bc6158201dc003000a008c2f884750c2619ac2a28005004617c423a802f0c4a43dc01e844680130014011860d0126067c01d846d0a0a002487b920b040900ee021803b1f56113a021c60f000a171c027804300bd00ee017803a80bf19ac3098320809f008c2f8402f809e00bc1f380050a32008c33585f50be216242ea85cf18d643cc133805f15962d345a18b4b21ba2d045a2806108b209cc17382e116362d1c0c6810280bf1894311862707a200b402f4063804617d202fd161014d013e01185f10c4a2b9459d803d854a00ea017c03d00be006401783f908162e3a01ec05f003200bc01185f50be201cc5c4402f80be006401185f50be22b741f883fd15b601cc56c4005804600f45b7806100c60f9c02786230a7200bc58f8b1d164a2c9c187845b06de11f4591876704ee0012017c0230be218947d7802f19b23fe401d403d804617d403183e7009e42ec5698add15c22b1456f803d08b6106456d80671b6a2b545638f6708fa062c56b876704ee03fa031d0bb00bf008c2f886230c4e434c02f80190c46189c2768afa809f42ec01185f10bea1624312804f19b21754031806d0c46189c5358023216e046c5608b0b041e2c1a036c6250c4e01b406a8a6480db04a42e78627005a01b474a80d514d901b6306861306620c0405a4063804617c4312804f054a2b942ea806315c22dcc1078b5e80c713040118b6d15b6083c5ac404fa176008c2f885cf0c4a19ac3118627009e00ec8798b3b04ce018c1e8802d014e09742608b6d042a2b6a031cb5109822d2a027c0230bea188c31285a900c642ec2f8866b007643cc59d8267009e107c0368acb169a2d445a18b4116962d245b7818f08b630843a986b480db189409e404f80462d3a01ec02316de0384569403b807603440528aca8077008c5698b4304162d4a011c03b007a008c31286230c4e09840f4804f15960f44957805f89da2b7a01dc02300763b040368d44807700f401180190c4a017c5c7840d172a09842f581e9172e2d2c03c845d00761f6202fc0230032188c31383f5015500f6312823d03d208f401e805f00462f7a03cc023003201e457c83f51a8a2bda03cc023014601e401180190c46189c5c780ab87f213b45cc40a380460064311862707ea102c05184ed1721028e01180799d8201b6429844a80bf008c00c806d17362bf4384937d15c6214c02f406d80460064312862301de0bf41e88aef169a1c2494a403d80da08f401e828700f2439c29e4079815e008c00c8b4516fa13649ba406d80464dfa01ec023013216cc6a2803d00322ffc03683f516d2090c5a6406d95a2090c565403d9696090c5b240239fd218343098023007a03041bc837100da0be417d8289086e04e201ec0ed115206ca011c0b30046028c31381230c1a184c311803d00f20c3c1b683011b6a02ac0278ac902ca2b1a055cac101d645dc2f78b148147189c0918623007a01e417380a3006a2e145808ac115fe03ac8bb81491629028e01e81f30b120a6c04287db0e02088203ccad5009f03ac7a08188807b188c185806c8047189c09180b30b120a6c3128623007a07cc011804f0bba45340ee80b0809f188c01a81f305361894335862704c60c2c05881dd1112035448c40238c4e048c335862300462c04131814706160b9c57f40238c4a188c31385dd028605340118b32807b189c09180b307ce19ac311804f006a31cc0518b0104c62c4406b803d00f20c3c355835d06da1bcc0d68183161d028e313802d0c4a188c2ee914d13d632b413088d6809f01c43138123014618343098623233a013c18740a3816614e4639862303463ec4055801d061e098415680a308a502ae599866b15aa02ac0a68ec704c502ce06380bd0166034c5c1894505f9034e311860d0cd60c3c185836d06c9031e31380bd0c460f9c33588a90182031c185836d0342021459e87db0e02048c31b80d30336059459640d38c460c2c165829b0c1a184c5948301032e07cc11040c79706068403640c18192031c306861306f20dc421782fb00d902f631186250c4e09840f483d102462e1458140b3855a03b407580b70c460a6c3128627061e21cc5c180b3006a))) (q (q (ReplayFast.packedGroup 6 0x2f493c408980e63fa4003845301ce0b3c98a822d040901ce00380c4809f000c028804f008601540038015005a150c5e785f10f5a173c05f86390b060f4c00c841f089602f4561406980aa001c00a8051005a01a4017c1df0b921f9c91483a30e42114c3d28711013247a4017825280d3015408a803480a301a42ed800706a617b416790f900aa0142034d0f900aa002c028d31500a1013e29a857d098d00b601690c7009d00b60508069099600b405680071142005404b805b8a2a016a034c04f06a6029c0038019016200ec055802d011a02b402d86350a2a039428d87e5091a1dfc5908efd066a01ca027c0430112010c02780070029013e05081df009d005600a8068818f00543cd4035802a00d2060c015113102fe00a81b4817b00541e840b5802a125a059c015128502c600a8c0a815f00545c240ad802a496a055c015144d029e00a8a9e814b00544c140a3802a2592050c0151349027e00a89a6813700545144095802a2a8a049c015131d023600a8abe809f0054542802d24b631d2016c007002a01a40278a27005a234c605402d802a013c51381ed005a27b2027c08d06a2190c001804f06ba0c3a046c015000e02340218c0a811b00544f6800700d2000c0078515243619a43928fb6811300540038c0a810f124400740858572006a00ac043000e07a4043808903b200543228123229a0b2467b872506161f7c0424089810e001c00a899912fa164c06a84cf1311021e003808706a619142d48567003200545448281061e081c46e4087800e07a41a986450b52159c0ec8deb15120c3a03fc1d9059205c4129405d807601ea00ac04309f62dd400a80b5010a1f5402e81dd23c22a24253405d80ba005203ec509001d01e65eb800e80eb31b460f40158ab2005400184fb00ea003c05a80850faa03941a992b3003202d404286670b9201f4472807911b101f604287d5022a03ca03cc7d30efa3a4c3ea878d22b2146c03982851e3d01d605a80850faa0684001860b001e02d404287d50ee64ac446b83dd227e2612039c489098a3c5413886f080e31b9453e817b0cba092a037c4cd003101a60388035022a00ec51181ab000601a400786610a2a01ba038c035022a278c001806904ae003a037c39720fa0cc40ba817b02b613e48b6899c80d324ec08a86670076288c0d58043133a09240bd86e70dd6091a02ac00700aa01bc329833909d60064273811d165e408c0f48123021609948c34055800e01bc2738123067213ac00c811d03d22cbc02a8d5300d24534132859b011101560f4812300aa4534132859b1bfa30742008df280df025403888c5002201bc780811d0006176c263406f918a169c75582e1118a01c461e806f023a006429e905103f101c646285a700e223ac035407184aa2312037c11d043501b61c78bbe80d70604214801880ab01ac9cf8055178501ae07b8bc880c704043a8406183be064a02fc007141e077404f834100be285423f82b3135602143ea860b0086256a02fc05b00be045447d405f941e0d0402f807b09ce13bc04f81dd06a601842e485cd01f6284c4ad83a302fe1ba2030c019141e027c92b926e80bf027c0ee805f090a16944d5864111f602b491d801880bf198402dc003001d001600289c080af0014397403f800a0b4a013c0050985008e002839c80370014310401790520062007c0170046006c00b8035007623f4007808d004e23bc01f81df2032421c387403f802e00ec00d803500fe0732013c017003600d40138641269a162401d88fd001e023432e923b039a24c401ec0970a82021a013c01b002e00d4320800f011a197448b81e724760732012c3a90031006e002801b016a068404287d50c16005c66288da8037001c4978017802e0064013866f05b200f400d8024807b009400b803d004d009600b8019004a00ec03f4025800a33140038aa7002e009c337865d0032265402d81e714e5005e0028cc5002e00940038aa7022a26542e681df00be0b22012c21709be009401f81ab1f46192c3ea87dd0e3a1b4c1c6403f8076018a012c00509be045401d80b50b2e02143ea87dd0f421b9438e860b23c21b4c08982b503c200940d58cc512b900960ab815902aa01d401280f1074a199c0bd81750136061c36b86ae804b1acc36d87c702e6061c0ae401b800e222c537401780c201ac00b87cf092a001c00d8fb10a69006e01d801707ce01ac03081bd0e66218c08a85351ffe003c12f8a8a802f005c01f864107ce01ac03081bd003614dc0128057011a0d6400782ab262a001c0668a8b03e21f84100853d01da048202bc06100d6009400b803b00a616241f381bd00da06ac33780070fc201dc40c8c1b10c607740f88fff046a2a2a01fc3e700d601840de803b060a01dc624401789aa00ec03580530b120f9c03081bd022a01dc04f8bb5002e00fc02b80071516077407d83eb1829005e2c48115074603ec00b406d80d600ec036806f09aa2832037c5370076217403083e700a606f403b806f096200fc02b8c1b03ba076450b895112b901be29b803b20ea0f0c60d81dd142d01b6035811500c20f9c01d8a0d037a097a035c123022a01841f3803b000e01dc03584db00f629bc2cd80db008625ea035cc191789018601d84cb09ce01840d5807b017e018e0038a1680c301dc002803b09ce048c08a80610ca2) (ReplayFast.packedGroup 6 0x25601d88fe812300ec48040898ca6002a03fc03b12bd01ee01d8962809b002c03d85a7001634e4026807b801601ec69c80f500fe022469680ed187a2f0a044cf2f00ff002c03d8d3901ea349c07280d1178634b4384825a80f701fc03d8d130112349c06a8bd9178502262c4807f07222f4203fc5891a5a047407080d71a6e3ce4693407b80f6349c06a81f7178501ee7e6923480f3002c2c4932101b901ce01d830480bf00ec02f400f8016152c0078e5b00f201cc727407980f207dc6234079801e396c0728f2f1c9101ce07680d1188e4b84724400f8076003c0398d1b003601e443183e3006e393a03cc01b00e6346c00780370a72408c72740738246006e273800a801f002c039800f00f6071c32b8112801f002c03c8dbd032a01ec6238db51f5a04e48038d1b0212054472d84e70016190415d801b00f236f4039807b233214cc00781011d82042c2b48a4e80f301cc03d8c4702a605340838e5b1a36010407e80171f623b046da8ec70202032403c91f907bd01ce039800a80f701ec6de807f1cb605240a78d611d9a346a03fc00b00fe01ec27480890206048c68d40899e823b346da811680ff01ec8a280810106346c00e80b70272040a03dc00b1b5e01ce275800b1cb62fb40398d1b1ef235840a4814b188e3e346de4073829e05440a28dbd188e04dc6b04071913a002a032cf2f0f99009e01d8c7f0a6a14f45d48073004e01fa02ac03b10c60664055404f801600ec0228055009e272c03d800700ca2a0c42180431309013e0278071000e00ec03d86d5123101c6027803b00f61b5401d807b06663edc38d87270112246a027c03b00f6011400389c3138a00f40218946807b163c32e803c808b00ec0058055009e011403d8007252602540d580cd00ee02448a6815900861b44038897c812300ec0059293009e025403b807b0356011406e80db022a024204ac00b000e015448c8921039a037407f40918016077404881cc80e70664005803b10c60f6c02a80ab011a304a027c03b0016001c091864100f601cc24c881504f20a0406e81cd0c1608f414f86fd0e7207a496a92491f2207cc198816d0f2634d4329804e80e7001c09180730089024606680771dfe0b22039c03b022a01ec04885070e721c3438e807305920774021897c8123002c14d9293001603341408077178a312c5dc4045800e01142da803b00f624540d58115008625e489e9228808b024402240938186002a048c03b001601ec02a8a6d0cba24540d58091008625e2048cfc32271021e0088d1701d6346a010d2e10106020468b8d1b0176008400c83df1a3101f66f28c0f01d637a203ac025038101be5dc80ef1a31013e1a2820d009d016e06a80d718c500d601a80e901b203dc62c4035806a317c00c8c66808f39fc0788c6e806b03ac0778e74806704640488244805f3cbc71e80eb1c8500b643d8016802b169c005c007008601d402d806f06a6002c0018035006602b4058802d002a028c04980c70eba41f40668f070efe2de48ea84c50259005601980b1000602b401a805b002a077c023402d800600cc0168035002a027c08a802e806700d403783530016000c03a874d03e2021c04d8095013e03340d580330cc22e4c59c853300f9021e32e8033012619740198075014600d406381ab00b601bc1a980cd010e1b4403b8158810f1b943c6817b0132113c2188fdd011900ce00a81df0b9a016c019806e8017000c005806f06a6197405a400b8016010c037835300b6005404b8093018a02fa03ec08d010e01f203aca8900df010c00380bd002a016c057800300de470c32e85ff0166455404f406f808601d400380150b9a0294012809300de07741cf40758006001c00a85cd0086024c04f8635014a172401686630182089c3fb81210b9e34bc339808d023e146403a41218086001c00a85c9005a17b42c48120825b056c28c8078825704045fc80ef1ca636542798e4c824f049c62080ef1c8d049e00c80eb1885048605e82c90e461de438d8efd002a016c2e680a503820e8c08f848507ba132c225843110e213da08fc08d089502ce001865d016504765e18d3901ce34b208bccc91b3205a468d41139ac2396c0a58149188e3a7c6de410d819e310a085ce49188e03c4727406182320182080c1011cb1041669081051a2e3cbc68c80f71a35041606c8d1a820735840a08dbc820339742798d988153021c25940538152014a07fc65d012d03e61f383d680330fa400c40f787e60062079c3f1003103c61f7801881df0fd400c40ed87f20062075c401003103a6206801881cf0fec00c40e5880a0062070c3f7003101de03b801881bf165400c40dd8b36006206cc3ff0031035e1f6801881ab101c00c40d389b60062068c3eb0031033e2058018819b135400c40c587a60062055c4ef0a61003e285800e814f143c00740a18a22003a046c443001d022631d8f0280cb019453e407f80064b42039c66700fd002e005801480d306e400c405183d2006410e8c3d233a0034085404f9766084c679400380aa001c00a80030017163c05f40038086015403480931fd2001c00a8051005a150c001804f0bea17b42e785e1017e16bc8a886390f5a039c2c1877b07a614b411680191a76002a027c04300aa01a40498051005a001c00a804f053601cc00c8089074622c43d48703006a)) (q (ReplayFast.packedGroup 6 0x120c4014021856e121c34c401b803e008400180190035007e0ee808e8037006c2c781dd23c2150400f8bf523d20e8c1d383ab0bf60b243918779225a0f7425184870046047c55040238fee1eb400086730b061614232806703ea018c07c401f8f4e1ea43bc872523cd006e2c78541004a084200cc4cb0146034a009c00103f60ccc8fd87ef0ff2181c34d400d8a2e06ac019400b800a013a004c0dd00e900160018353001a0024005802d000a02a2004c01f001900160329145000a0022006c01b0a79000600090af006200b40494001a15e16242e78043002600dc003801903d2008c000800d005200bc60a81f3018a034410f86fd036e2492014c1e9005a033c02d40018b9e42bc02180370026008c00381e9005a033409e800102a2054c07280ed19f237bc6d3800508c5000685780430002004c01b8007019a04f42e7802303d2006401793870be1004e8578015008642bc01685cf0026001c00c800d03d2306c0148df700470ae401140298b1203bc0294013808642bc2e78019000e07a4016807718360ae401180130279008e01880230be202bc1ef4019802a2f642f84013818a03346324001a15e005400085d1215e0064014802b0026001c0f48077182200d2015c0070ce200a42e88019000242bc01885890c66197403b803503ba00ac05a807b04061b0c15c860b03e615fc01c877f06021824094803a806b01dc0f4802d1336011c0ec81bd152a033460d402b80ee077406d81ab022a47843688159019a2632014c5d1003202444708007007a24e200cc5d1047a0064003803e803300040148077003200d48798c9080533d041508bd902f90066857802d003215fc61480f3184d006600090af005a173c00c81912046319200cd0c701a6013a009c02d25c207dc00c4001808642bc01685cf0ba20cc400080290056004c00a81bd00ca001c0f4804100ee00bc0ee81d9133500be604857f1829004e00a8007006200b42c4801303d20104023804500f600bc02e404780ee00b453c899b01a604640ec8cfd228a306a022c541039e01144c040418122010449c4013800e004c49c891d004a3e0407d4045804a0464108401380ee0cb400981231f0201b43998023017a0f7a020c1cf11c100fe07889388077132402f40378b9e0292008c2cb002100061708000806b0b7c000403181320002016c089000100ae171800080530b740004021812e0042002c059240e001c0008e9f00d2026425680590042029c04680048043000c00fc055016d005e026801701ee03a45df4017979203bc699401180e60002007c00100e602ec0008073008a004414f81d9001e08f4091800703d233d4065800103b2145c29e84cb0112013425480d919fd0046000800f01c201740088517003a005c03c8074803b02cc0004017800e0252008c00f03b20b24391877900ba44bc02f400f817e0f54003914d0b1e1f442a0816b051d0026000806b011200d402340018012026c00e8041002e0004020800901360074003821d00dd000601080090136007404b80310002003c00882ed007e005a008c001001e002404d801d000e30cc152802a801f0084004809b003a001c06a901b00a1000601880210012026c00e800701aa000405680d7007604e2000c0210062002404d801d000e035404b82a307aa00041768201007e00b2000c021018e003c2f58009013600740008127103e007a000c0210002002404d801d000e03540638011203600a2018c1110042002404d801d000e0354063804100620f5401b85eb0546005c43d901b0402012201bc0210082057c00f802101aa002404d801d006e005a018c0410042002404d801d000e03540f48031002e012c028c0371865012e010905101c602c2020c0210012026c04b82b9007d00de003887b0df100c6003802103d2002404d801d018e4674006807d0022014200fc021012e021402b8020803b008404b8083010202e400f801d04020ae454d40218012026c01080310042002409d800f11824cec93381270082401c01b844916ed00ee5278016806f04ac050403187c20f8c01880c9027d00be01280608057005c6db85f0804301c4004809b000600840fb83e3018200bc61f40218012006c010823707aa01c404d804b005600dc71f81fb024900ae004801b0246000c015840f015600ea025c0090036008411b83d50136012c3848e87190207fc045826911ad0086004801b0246026c01080090036048c0388d150006026c06083e300dd01c6004801b0246026c0018071020a00845dc80870006002400d80710246026c010806f80de003a038c9eb046e0ccc05f400980e2306404f800f0012039c008810d1ca100260758009019e3102075ce4b01d63122073c0f301de312200cc0e71cda39bc00c8e6881cf039c73580d11ccd039e00480f31cc9016e6fd80ed1be9011e073805b008d039e62d8e7901ce39c2059c01501c202ca029c00f1bfa02246fd400b80a6002a01dc03b1e1d03c60e6800a81c300ec64540d7807625da06ac94b0015032e01d9250818f466400540c38076043a060c03b019502fe01d8aec817b00ec43140bba526002a05bcd6b001502d601d871681674c8400540b180763bea057c03b19dd02b601d8f42815700ec95240a59e1a002a051cef90015027e756800a813713ac00540998c9e002a04bc6410015) (q (ReplayFast.packedGroup 2 0x1dc006400b8236001c03f8003133e262404e80bb12990026002800e8003002c08d80110036000c0ee8241003e163c0ee91e10a82198c2e685c901f6002416483a707561c6c39187250ef2000449680150906148425182b10996028c04b861513de25540dd80c280031fdc3d68633000219cc2c180210046) (ReplayFast.packedGroup 1 0x1d000200b40134001800a00042fa8b5717b20f5409180168003010c0028001000e000c0278009133e01fc00580df0026253404b88dd0032)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31737 : (runProg 6 (evenMask 217) (s31737,get4 s31737 0) p31737).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1.H4 := by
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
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
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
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
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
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
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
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
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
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
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4481 := (m.poolC true [35, 44] [2] 0 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [60] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 51] [60] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6299 := (m.poolC false [15, 18] [60] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6415 := (m.poolC false [18, 30] [60] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6423 := (m.poolC false [18, 34] [60] 0 0 (by decide))
  have Z6431 := (m.poolC false [18, 39] [60] 0 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6447 := (m.poolC false [18, 54] [60] 0 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6559 := (m.poolC false [27, 46] [60] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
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
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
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
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h14 h20 h26 h28 h30 h64 h76 h78 h84 h90 h93 h102 h104 h107 h112 h115 h120 h128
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
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u29 := (R u93 Z1447 93)
  have u38 := (R u102 Z1924 102)
  have u48 := (R u112 Z2454 112)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u110 := (R u126 (R u112 (R u102 Z2388 102) 112) 126)
  have u118 := (R u126 (R u120 (R u102 Z2812 102) 120) 126)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s31737 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3939 u107 107),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z966 u84 84) u115 115),(R Z5608 u107 107),(R (R Z966 u84 84) u115 115),(R (R Z966 u84 84) u115 115)⟩,⟨Z1831,Z6787,Z1831,Z1831⟩,⟨(R u57 Z2943 57),(R Z7578 u28 28),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z4490,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u7 Z1146 7),(R Z5781 u115 115),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2083,Z6889,Z2083,Z2083⟩,⟨Z3257,Z7828,Z3257,Z3257⟩⟩,⟨⟨(R u65 Z421 65),(R Z4834 u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1393,Z6110,Z1393,Z1393⟩,⟨Z2332,Z7096,Z2332,Z2332⟩,Z3512⟩,⟨⟨(R u7 Z710 7),Z5273,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1657 u128 128),(R Z6559 u28 28),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2633,(R Z7327 u104 104),Z2633,Z2633⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4042 u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R u20 Z995 20) u28 28),Z5639,(R (R u20 Z995 20) u28 28),(R (R u20 Z995 20) u28 28)⟩,⟨Z1859,Z6807,Z1859,Z1859⟩,⟨(R (R u121 Z2964 121) u125 125),Z7616,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u102 Z292 102),Z4582,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R Z1206 u56 56),(R Z5813 u107 107),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R Z2157 u58 58),(R Z6922 u28 28),(R Z2157 u58 58),(R Z2157 u58 58)⟩,Z3339⟩,⟨⟨(R (R Z488 u76 76) u78 78),(R Z4867 u76 76),(R (R Z488 u76 76) u78 78),(R (R Z488 u76 76) u78 78)⟩,⟨(R (R u93 Z1495 93) u125 125),(R Z6195 u28 28),(R (R u93 Z1495 93) u125 125),(R (R u93 Z1495 93) u125 125)⟩,⟨(R Z2426 u48 48),(R Z7135 u28 28),(R Z2426 u48 48),(R Z2426 u48 48)⟩,Z3568⟩,⟨⟨(R u71 Z748 71),(R Z5303 u115 115),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1704 65),Z6716,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u120 Z2703 120),Z7396,(R u120 Z2703 120),(R u120 Z2703 120)⟩,Z3776⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4318,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1079,(R Z5678 u107 107),Z1079,Z1079⟩,⟨(R u102 Z1903 102),(R Z6840 u28 28),(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨(R u121 Z3048 121),(R Z7735 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4675 u115 115),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u26 Z1296 26),Z5958,(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2207,(R Z6961 u28 28),Z2207,Z2207⟩,Z3388⟩,⟨⟨Z547,(R Z4899 u76 76),Z547,Z547⟩,⟨(R u93 Z1581 93),Z6354,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u57 Z2509 57),Z7195,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3619⟩,⟨⟨(R u65 Z843 65),(R Z5464 u107 107),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1752,Z6742,Z1752,Z1752⟩,⟨(R (R Z2766 u118 118) u125 125),Z7454,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,Z3823⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4447,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1114,Z5707,Z1114,Z1114⟩,⟨(R u7 Z1992 7),Z6863,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7767 u28 28),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4780 u76 76),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1372,Z6018,Z1372,Z1372⟩,⟨(R Z2264 u48 48),(R Z7058 u28 28),(R Z2264 u48 48),(R Z2264 u48 48)⟩,Z3449⟩,⟨⟨(R u93 Z644 93),(R Z5242 u115 115),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R (R Z1627 u28 28) u30 30),Z6447,(R (R Z1627 u28 28) u30 30),(R (R Z1627 u28 28) u30 30)⟩,⟨(R Z2582 u58 58),(R (R Z7252 u28 28) u104 104),(R Z2582 u58 58),(R Z2582 u58 58)⟩,Z3665⟩,⟨⟨(R u26 Z884 26),Z5495,(R u26 Z884 26),(R u26 Z884 26)⟩,⟨(R (R Z1815 u107 107) u115 115),Z6764,(R (R Z1815 u107 107) u115 115),(R (R Z1815 u107 107) u115 115)⟩,⟨(R u120 Z2859 120),Z7520,(R u120 Z2859 120),(R u120 Z2859 120)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z3991 u76 76),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u20 Z971 20),Z5615,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1835,Z6793,Z1835,Z1835⟩,⟨(R u57 Z2947 57),(R Z7588 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4506,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1161 71),Z5788,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2095 57),Z6893,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨(R u65 Z428 65),(R Z4841 u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1443 u76 76) u90 90),Z6122,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R (R Z2342 u110 110) u125 125),Z7103,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3525⟩,⟨⟨(R u7 Z719 7),(R Z5279 u107 107),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u1 Z1668 1),(R Z6610 u104 104),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2666,Z7337,Z2666,Z2666⟩,Z3732⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4205,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1046,Z5652,Z1046,Z1046⟩,⟨(R Z1866 u104 104),Z6814,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z3018,(R Z7633 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4602 u107 107) u115 115),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u120 Z1223 120),Z5827,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R Z2162 u58 58),Z6931,(R Z2162 u58 58),(R Z2162 u58 58)⟩,Z3353⟩,⟨⟨Z493,(R (R Z4872 u76 76) u107 107),Z493,Z493⟩,⟨(R (R u93 Z1499 93) u125 125),Z6226,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u112 Z2431 112),Z7150,(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3575⟩,⟨⟨(R u14 Z761 14),Z5433,(R u14 Z761 14),(R u14 Z761 14)⟩,⟨Z1726,Z6724,Z1726,Z1726⟩,⟨(R (R Z2716 u84 84) u115 115),Z7412,(R (R Z2716 u84 84) u115 115),(R (R Z2716 u84 84) u115 115)⟩,Z3783⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4334 u107 107),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1092,Z5683,Z1092,Z1092⟩,⟨(R u102 Z1957 102),(R Z6844 u28 28),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R Z7743 u28 28) u104 104),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z331 71),Z4691,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),Z5970,(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨Z2215,(R (R Z6996 u28 28) u104 104),Z2215,Z2215⟩,Z3425⟩,⟨⟨Z553,(R Z5213 u107 107),Z553,Z553⟩,⟨Z1588,Z6370,Z1588,Z1588⟩,⟨(R u57 Z2521 57),Z7204,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3635⟩,⟨⟨(R u65 Z851 65),Z5471,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1758,Z6746,Z1758,Z1758⟩,⟨(R u62 Z2777 62),(R Z7491 u28 28),(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3833⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4462,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1125 u118 118),(R Z5757 u107 107),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u7 Z1997 7),Z6870,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),Z7772,(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4801 u76 76),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1376,Z6031,Z1376,Z1376⟩,⟨Z2282,(R Z7072 u28 28),Z2282,Z2282⟩,Z3455⟩,⟨⟨(R u14 Z657 14),Z5248,(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1633,(R Z6474 u104 104),Z1633,Z1633⟩,⟨Z2589,(R Z7267 u104 104),Z2589,Z2589⟩,Z3690⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5501 u115 115),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1819,Z6772,Z1819,Z1819⟩,⟨(R Z2877 u115 115),(R (R Z7526 u28 28) u104 104),(R Z2877 u115 115),(R Z2877 u115 115)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4010 u76 76),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u20 Z977 20),(R (R Z5620 u107 107) u115 115),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z1844,Z6797,Z1844,Z1844⟩,⟨(R u121 Z2952 121),(R (R Z7592 u28 28) u104 104),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4554 u107 107),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1169 71),(R Z5795 u107 107),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2115 121),Z6897,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3321⟩,⟨⟨Z440,(R Z4847 u76 76),Z440,Z440⟩,⟨(R u93 Z1474 93),Z6138,(R u93 Z1474 93),(R u93 Z1474 93)⟩,⟨(R Z2347 u125 125),Z7121,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3531⟩,⟨⟨(R u7 Z725 7),(R Z5287 u115 115),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1689 65),Z6638,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2674,Z7352,Z2674,Z2674⟩,Z3738⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4214,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u93 Z1054 93),(R Z5667 u115 115),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨Z1871,Z6828,Z1871,Z1871⟩,⟨(R u57 Z3022 57),(R Z7691 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4618 u107 107),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1235,Z5834,Z1235,Z1235⟩,⟨(R Z2183 u110 110),Z6946,(R Z2183 u110 110),(R Z2183 u110 110)⟩,Z3373⟩,⟨⟨Z515,(R (R Z4878 u76 76) u115 115),Z515,Z515⟩,⟨Z1553,Z6299,Z1553,Z1553⟩,⟨(R Z2453 u107 107),Z7155,(R Z2453 u107 107),(R Z2453 u107 107)⟩,Z3611⟩,⟨⟨(R u112 Z804 112),Z5444,(R u112 Z804 112),(R u112 Z804 112)⟩,⟨(R Z1738 u38 38),Z6733,(R Z1738 u38 38),(R Z1738 u38 38)⟩,⟨Z2741,Z7427,Z2741,Z2741⟩,Z3789⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4356,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1101 u30 30),Z5694,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R (R (R u102 Z1975 102) u110 110) u118 118),Z6849,(R (R (R u102 Z1975 102) u110 110) u118 118),(R (R (R u102 Z1975 102) u110 110) u118 118)⟩,⟨Z3107,(R Z7750 u28 28),Z3107,Z3107⟩⟩,⟨⟨(R u7 Z335 7),Z4715,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1358,Z5982,Z1358,Z1358⟩,⟨Z2246,Z7040,Z2246,Z2246⟩,Z3433⟩,⟨⟨Z561,Z5218,Z561,Z561⟩,⟨(R u93 Z1592 93),Z6390,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u121 Z2542 121),(R Z7217 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3644⟩,⟨⟨Z859,(R (R Z5476 u107 107) u115 115),Z859,Z859⟩,⟨Z1770,Z6751,Z1770,Z1770⟩,⟨Z2836,Z7499,Z2836,Z2836⟩,Z3854⟩⟩,⟨⟨⟨Z141,Z4474,Z141,Z141⟩,⟨Z1129,Z5764,Z1129,Z1129⟩,⟨(R u71 Z2021 71),Z6878,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3231,(R Z7798 u104 104),Z3231,Z3231⟩⟩,⟨⟨Z387,(R Z4807 u76 76),Z387,Z387⟩,⟨Z1385,Z6054,Z1385,Z1385⟩,⟨Z2304,Z7080,Z2304,Z2304⟩,Z3471⟩,⟨⟨(R u14 Z670 14),(R Z5253 u115 115),(R u14 Z670 14),(R u14 Z670 14)⟩,⟨Z1640,Z6518,Z1640,Z1640⟩,⟨(R Z2608 u118 118),Z7294,(R Z2608 u118 118),(R Z2608 u118 118)⟩,Z3707⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z5588,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1823,Z6777,Z1823,Z1823⟩,⟨(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128),(R Z7541 u104 104),(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128),(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128)⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4015 u76 76) u107 107),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u20 Z986 20),(R Z5627 u115 115),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z1852,(R Z6801 u104 104),Z1852,Z1852⟩,⟨(R u121 Z2957 121),(R Z7596 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z247,(R Z4570 u115 115),Z247,Z247⟩,⟨(R u71 Z1175 71),(R (R Z5807 u107 107) u115 115),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2128 121),Z6901,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3327⟩,⟨⟨(R u26 Z456 26),(R Z4862 u76 76),(R u26 Z456 26),(R u26 Z456 26)⟩,⟨(R u93 Z1481 93),Z6174,(R u93 Z1481 93),(R u93 Z1481 93)⟩,⟨Z2401,(R Z7130 u28 28),Z2401,Z2401⟩,Z3551⟩,⟨⟨(R u71 Z740 71),(R Z5298 u115 115),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1698 65),(R Z6674 u104 104),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u20 Z2681 20),(R (R Z7357 u28 28) u104 104),(R u20 Z2681 20),(R u20 Z2681 20)⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4231,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u93 Z1067 93),(R Z5672 u107 107),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨Z1897,(R Z6834 u104 104),Z1897,Z1897⟩,⟨(R u57 Z3032 57),Z7716,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z321 71),Z4635,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u121 (R u93 Z1274 93) 121),Z5858,(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨Z2194,Z6952,Z2194,Z2194⟩,Z3382⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z4890 u76 76),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R Z1577 u29 29),Z6323,(R Z1577 u29 29),(R Z1577 u29 29)⟩,⟨(R (R u112 (R (R Z2504 u104 104) u110 110) 112) u128 128),(R Z7165 u104 104),(R (R u112 (R (R Z2504 u104 104) u110 110) 112) u128 128),(R (R u112 (R (R Z2504 u104 104) u110 110) 112) u128 128)⟩,Z3615⟩,⟨⟨(R u1 Z823 1),(R Z5449 u115 115),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1746,(R Z6738 u28 28),Z1746,Z1746⟩,⟨Z2757,(R Z7446 u28 28),Z2757,Z2757⟩,Z3805⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4435 u107 107),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1105,(R Z5700 u115 115),Z1105,Z1105⟩,⟨(R u7 Z1984 7),Z6856,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R Z3120 u128 128),(R (R Z7754 u28 28) u104 104),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4775 u76 76) u107 107),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1364 u28 28),Z5998,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2256,(R Z7048 u104 104),Z2256,Z2256⟩,Z3443⟩,⟨⟨(R Z572 u28 28),Z5237,(R Z572 u28 28),(R Z572 u28 28)⟩,⟨Z1598,Z6422,Z1598,Z1598⟩,⟨Z2560,Z7232,Z2560,Z2560⟩,Z3651⟩,⟨⟨(R u26 (R u20 Z875 20) 26),Z5484,(R u26 (R u20 Z875 20) 26),(R u26 (R u20 Z875 20) 26)⟩,⟨Z1788,Z6757,Z1788,Z1788⟩,⟨Z2851,Z7515,Z2851,Z2851⟩,Z3861⟩⟩,⟨⟨⟨Z163,Z4481,Z163,Z163⟩,⟨(R u7 Z1139 7),Z5775,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z2053 u38 38) u56 56),Z6885,(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,⟨(R Z3235 u64 64),(R Z7810 u104 104),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u1 Z401 1),(R Z4828 u76 76),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1389,(R Z6082 u104 104),Z1389,Z1389⟩,⟨Z2318,Z7088,Z2318,Z2318⟩,Z3505⟩,⟨⟨(R (R u14 Z677 14) u30 30),(R Z5268 u107 107),(R (R u14 Z677 14) u30 30),(R (R u14 Z677 14) u30 30)⟩,⟨Z1649,(R Z6543 u28 28),Z1649,Z1649⟩,⟨Z2620,Z7314,Z2620,Z2620⟩,Z3713⟩,⟨⟨(R u20 Z924 20),(R Z5593 u115 115),(R u20 Z924 20),(R u20 Z924 20)⟩,⟨Z1827,Z6782,Z1827,Z1827⟩,⟨(R u57 Z2939 57),Z7550,(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z3955 u115 115),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z967 u84 84) u115 115),Z5611,(R (R Z967 u84 84) u115 115),(R (R Z967 u84 84) u115 115)⟩,⟨Z1832,(R Z6788 u104 104),Z1832,Z1832⟩,⟨(R u57 Z2944 57),Z7581,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R Z4494 u115 115),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R u7 Z1148 7),(R Z5782 u115 115),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u57 Z2086 57),Z6890,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R Z3258 u125 125) u128 128),(R Z7844 u104 104),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4836 u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1427,Z6114,Z1427,Z1427⟩,⟨Z2334,(R Z7097 u28 28),Z2334,Z2334⟩,Z3515⟩,⟨⟨(R u7 Z713 7),Z5275,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1659,(R Z6562 u28 28),Z1659,Z1659⟩,⟨Z2634,Z7329,Z2634,Z2634⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4043 u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R u20 Z996 20) u28 28),Z5641,(R (R u20 Z996 20) u28 28),(R (R u20 Z996 20) u28 28)⟩,⟨Z1860,(R Z6808 u28 28),Z1860,Z1860⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7623 u104 104),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R Z294 u78 78),Z4583,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u120 Z1212 120),(R Z5816 u107 107),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R Z2159 u58 58),Z6925,(R Z2159 u58 58),(R Z2159 u58 58)⟩,Z3341⟩,⟨⟨(R (R (R Z489 u76 76) u78 78) u90 90),(R (R Z4868 u76 76) u107 107),(R (R (R Z489 u76 76) u78 78) u90 90),(R (R (R Z489 u76 76) u78 78) u90 90)⟩,⟨(R (R u93 Z1496 93) u125 125),Z6198,(R (R u93 Z1496 93) u125 125),(R (R u93 Z1496 93) u125 125)⟩,⟨Z2427,(R Z7136 u28 28),Z2427,Z2427⟩,Z3569⟩,⟨⟨(R u71 Z749 71),(R Z5305 u115 115),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1712,Z6717,Z1712,Z1712⟩,⟨(R u120 Z2704 120),Z7398,(R u120 Z2704 120),(R u120 Z2704 120)⟩,Z3778⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4322,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1082,(R Z5679 u107 107),Z1082,Z1082⟩,⟨(R u102 Z1905 102),(R Z6841 u28 28),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u121 Z3057 121),(R (R Z7736 u28 28) u104 104),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u71 Z328 71),Z4679,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),Z5959,(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨Z2209,(R Z6972 u28 28),Z2209,Z2209⟩,Z3390⟩,⟨⟨Z548,Z5209,Z548,Z548⟩,⟨(R u93 Z1582 93),Z6358,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u57 Z2512 57),Z7198,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3620⟩,⟨⟨(R u65 Z845 65),Z5467,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u102 Z1755 102),(R Z6743 u104 104),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R (R Z2767 u118 118) u125 125),Z7472,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,Z3824⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4450 u115 115),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1116,(R Z5753 u107 107),Z1116,Z1116⟩,⟨(R u7 Z1993 7),(R Z6864 u104 104),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u62 Z3181 62),(R Z7768 u28 28),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4782 u76 76),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1373,Z6022,Z1373,Z1373⟩,⟨(R Z2268 u48 48),Z7062,(R Z2268 u48 48),(R Z2268 u48 48)⟩,Z3451⟩,⟨⟨(R Z647 u78 78),Z5243,(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z6454 u28 28),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2584 u58 58),(R Z7253 u28 28),(R Z2584 u58 58),(R Z2584 u58 58)⟩,Z3668⟩,⟨⟨Z897,Z5497,Z897,Z897⟩,⟨(R (R Z1816 u107 107) u115 115),Z6766,(R (R Z1816 u107 107) u115 115),(R (R Z1816 u107 107) u115 115)⟩,⟨(R u120 Z2860 120),(R Z7522 u28 28),(R u120 Z2860 120),(R u120 Z2860 120)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z3999 u76 76),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u20 Z973 20),Z5616,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1836,Z6794,Z1836,Z1836⟩,⟨(R (R u57 Z2948 57) u58 58),(R Z7589 u28 28),(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4510,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1163 71),(R Z5790 u107 107),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2100 57),Z6894,(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3317⟩,⟨⟨(R u65 Z430 65),(R Z4843 u76 76),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z6126,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R (R Z2344 u110 110) u125 125),Z7105,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3527⟩,⟨⟨(R u7 Z720 7),(R (R Z5280 u107 107) u115 115),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u1 Z1672 1),Z6614,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2668,(R Z7343 u28 28),Z2668,Z2668⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4206,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1049 u29 29),(R Z5663 u107 107),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R Z1867 u104 104),Z6816,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u57 Z3019 57),Z7667,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z312 7),(R (R Z4603 u107 107) u115 115),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u120 Z1224 120),(R Z5828 u115 115),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2164,Z6932,Z2164,Z2164⟩,Z3355⟩,⟨⟨Z500,(R (R Z4874 u76 76) u107 107),Z500,Z500⟩,⟨(R u126 (R u93 Z1530 93) 126),(R Z6254 u28 28),(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R u112 Z2435 112),Z7152,(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3579⟩,⟨⟨(R u14 Z770 14),(R Z5434 u107 107),(R u14 Z770 14),(R u14 Z770 14)⟩,⟨Z1732,Z6727,Z1732,Z1732⟩,⟨Z2719,(R Z7413 u28 28),Z2719,Z2719⟩,Z3784⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4347,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1095,Z5685,Z1095,Z1095⟩,⟨(R (R (R (R u102 Z1971 102) u104 104) u110 110) u118 118),(R Z6845 u28 28),(R (R (R (R u102 Z1971 102) u104 104) u110 110) u118 118),(R (R (R (R u102 Z1971 102) u104 104) u110 110) u118 118)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z7744 u28 28),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4695 u115 115),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1341,Z5974,Z1341,Z1341⟩,⟨Z2242,Z7020,Z2242,Z2242⟩,Z3427⟩,⟨⟨Z555,Z5214,Z555,Z555⟩,⟨Z1589,Z6374,Z1589,Z1589⟩,⟨(R u57 Z2522 57),(R Z7205 u28 28),(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3637⟩,⟨⟨(R u65 Z853 65),Z5472,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1762,Z6747,Z1762,Z1762⟩,⟨(R u62 Z2781 62),Z7494,(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3835⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4463,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1126 u118 118),(R Z5759 u107 107),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u71 Z2016 71),Z6872,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 Z3206 126),(R Z7777 u104 104),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4803 u76 76),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1377,Z6038,Z1377,Z1377⟩,⟨(R u112 Z2285 112),Z7075,(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3456⟩,⟨⟨(R u14 Z663 14),(R Z5249 u107 107),(R u14 Z663 14),(R u14 Z663 14)⟩,⟨Z1635,(R Z6494 u28 28),Z1635,Z1635⟩,⟨Z2590,(R Z7283 u104 104),Z2590,Z2590⟩,Z3691⟩,⟨⟨(R Z913 u84 84),(R Z5502 u115 115),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1820,Z6773,Z1820,Z1820⟩,⟨(R u120 Z2911 120),(R Z7529 u28 28),(R u120 Z2911 120),(R u120 Z2911 120)⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4011 u76 76),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u20 Z980 20),(R Z5621 u107 107),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1846,Z6798,Z1846,Z1846⟩,⟨(R u121 Z2953 121),(R Z7593 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4559,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1171 71),(R (R Z5802 u107 107) u115 115),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2117 121),Z6898,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3323⟩,⟨⟨(R u26 (R u14 Z446 14) 26),(R Z4848 u76 76),(R u26 (R u14 Z446 14) 26),(R u26 (R u14 Z446 14) 26)⟩,⟨(R u93 Z1475 93),Z6146,(R u93 Z1475 93),(R u93 Z1475 93)⟩,⟨(R u62 Z2354 62),(R Z7123 u104 104),(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3533⟩,⟨⟨(R u71 Z733 71),Z5288,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1692 65),Z6639,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u20 Z2675 20),(R Z7353 u28 28),(R u20 Z2675 20),(R u20 Z2675 20)⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4215,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u93 Z1058 93),Z5668,(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R Z1893 u38 38),(R Z6829 u28 28),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u57 Z3029 57),(R Z7695 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4619 u107 107),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u57 (R u26 Z1239 26) 57),Z5837,(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R Z2185 u110 110),Z6947,(R Z2185 u110 110),(R Z2185 u110 110)⟩,Z3375⟩,⟨⟨Z518,(R Z4881 u76 76),Z518,Z518⟩,⟨Z1560,(R Z6310 u28 28),Z1560,Z1560⟩,⟨(R u112 Z2487 112),Z7156,(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3612⟩,⟨⟨(R (R Z805 u76 76) u78 78),(R Z5445 u107 107),(R (R Z805 u76 76) u78 78),(R (R Z805 u76 76) u78 78)⟩,⟨(R u102 Z1739 102),Z6734,(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨Z2743,Z7428,Z2743,Z2743⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4422,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1102 u30 30),Z5696,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R (R (R (R u102 Z1976 102) u104 104) u110 110) u118 118),(R Z6851 u104 104),(R (R (R (R u102 Z1976 102) u104 104) u110 110) u118 118),(R (R (R (R u102 Z1976 102) u104 104) u110 110) u118 118)⟩,⟨Z3117,(R Z7751 u28 28),Z3117,Z3117⟩⟩,⟨⟨(R u7 Z337 7),(R Z4769 u76 76),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1359,Z5986,Z1359,Z1359⟩,⟨Z2250,(R Z7043 u28 28),Z2250,Z2250⟩,Z3437⟩,⟨⟨Z564,Z5220,Z564,Z564⟩,⟨(R u93 Z1594 93),Z6406,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u121 Z2550 121),(R Z7222 u104 104),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3645⟩,⟨⟨Z864,(R Z5477 u107 107),Z864,Z864⟩,⟨Z1773,Z6753,Z1773,Z1773⟩,⟨(R Z2848 u56 56),(R Z7502 u28 28),(R Z2848 u56 56),(R Z2848 u56 56)⟩,Z3858⟩⟩,⟨⟨⟨(R u20 Z155 20),Z4476,(R u20 Z155 20),(R u20 Z155 20)⟩,⟨(R u7 Z1132 7),Z5766,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2022 71),Z6879,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R Z3232 u64 64),Z7799,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4809 u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1386,(R Z6062 u28 28),Z1386,Z1386⟩,⟨Z2310,Z7082,Z2310,Z2310⟩,Z3472⟩,⟨⟨(R (R u14 Z673 14) u30 30),Z5254,(R (R u14 Z673 14) u30 30),(R (R u14 Z673 14) u30 30)⟩,⟨Z1643,Z6522,Z1643,Z1643⟩,⟨(R Z2611 u118 118),(R Z7297 u28 28),(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z3708⟩,⟨⟨Z917,(R Z5589 u107 107),Z917,Z917⟩,⟨Z1824,Z6778,Z1824,Z1824⟩,⟨(R (R u120 (R Z2929 u104 104) 120) u128 128),Z7544,(R (R u120 (R Z2929 u104 104) 120) u128 128),(R (R u120 (R Z2929 u104 104) 120) u128 128)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4026 u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u20 Z989 20),Z5630,(R u20 Z989 20),(R u20 Z989 20)⟩,⟨Z1853,Z6802,Z1853,Z1853⟩,⟨(R u121 Z2961 121),(R Z7607 u104 104),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z270 u38 38),(R Z4571 u115 115),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1182,(R (R Z5809 u107 107) u115 115),Z1182,Z1182⟩,⟨(R Z2131 u107 107),Z6918,(R Z2131 u107 107),(R Z2131 u107 107)⟩,Z3328⟩,⟨⟨(R u26 (R u14 Z459 14) 26),(R (R Z4863 u76 76) u115 115),(R u26 (R u14 Z459 14) 26),(R u26 (R u14 Z459 14) 26)⟩,⟨(R u93 Z1484 93),Z6178,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2413,(R (R Z7132 u28 28) u104 104),Z2413,Z2413⟩,Z3563⟩,⟨⟨(R u71 Z742 71),Z5299,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1700 65),(R Z6682 u104 104),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u20 Z2682 20),Z7380,(R u20 Z2682 20),(R u20 Z2682 20)⟩,Z3757⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4235 u115 115),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1072,(R Z5674 u107 107),Z1072,Z1072⟩,⟨(R u102 Z1899 102),Z6835,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u57 Z3033 57),(R Z7723 u104 104),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z322 71),Z4643,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u121 Z1277 121),(R Z5864 u115 115),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2196,Z6953,Z2196,Z2196⟩,Z3384⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R Z4892 u76 76),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨Z1578,(R Z6330 u104 104),Z1578,Z1578⟩,⟨(R (R u112 (R Z2505 u104 104) 112) u128 128),(R Z7166 u104 104),(R (R u112 (R Z2505 u104 104) 112) u128 128),(R (R u112 (R Z2505 u104 104) 112) u128 128)⟩,Z3616⟩,⟨⟨(R u1 Z825 1),Z5450,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u102 Z1749 102),Z6739,(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨Z2758,(R Z7447 u28 28),Z2758,Z2758⟩,Z3806⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4439,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1108,(R Z5701 u115 115),Z1108,Z1108⟩,⟨(R u7 Z1986 7),(R Z6858 u104 104),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R Z3123 u128 128),(R (R Z7759 u28 28) u104 104),(R Z3123 u128 128),(R Z3123 u128 128)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4776 u76 76),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1365 u28 28),Z6002,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2257,Z7049,Z2257,Z2257⟩,Z3445⟩,⟨⟨Z599,(R Z5238 u107 107),Z599,Z599⟩,⟨Z1604,Z6423,Z1604,Z1604⟩,⟨Z2576,(R Z7243 u104 104),Z2576,Z2576⟩,Z3656⟩,⟨⟨(R u20 Z877 20),Z5486,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1790,(R Z6759 u104 104),Z1790,Z1790⟩,⟨(R u120 Z2853 120),Z7516,(R u120 Z2853 120),(R u120 Z2853 120)⟩,Z3862⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4482,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u7 Z1141 7),Z5777,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R (R Z2054 u38 38) u48 48) u56 56),Z6886,(R (R (R Z2054 u38 38) u48 48) u56 56),(R (R (R Z2054 u38 38) u48 48) u56 56)⟩,⟨Z3254,Z7813,Z3254,Z3254⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4829 u76 76) u107 107),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1390,Z6090,Z1390,Z1390⟩,⟨Z2319,(R Z7090 u104 104),Z2319,Z2319⟩,Z3508⟩,⟨⟨(R (R u14 Z678 14) u30 30),Z5269,(R (R u14 Z678 14) u30 30),(R (R u14 Z678 14) u30 30)⟩,⟨(R Z1654 u128 128),(R (R Z6550 u28 28) u104 104),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2623,Z7320,Z2623,Z2623⟩,Z3715⟩,⟨⟨(R u20 Z926 20),Z5594,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1828,(R Z6783 u28 28),Z1828,Z1828⟩,⟨(R u57 Z2940 57),(R Z7557 u104 104),(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3983 u76 76),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z968 u84 84) u115 115),(R Z5612 u115 115),(R (R Z968 u84 84) u115 115),(R (R Z968 u84 84) u115 115)⟩,⟨Z1833,Z6789,Z1833,Z1833⟩,⟨(R u57 Z2945 57),Z7584,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),(R Z4495 u115 115),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R u7 Z1149 7),Z5784,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u57 Z2089 57),(R Z6891 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R (R Z3259 u125 125) u128 128)⟩,⟨⟨(R u65 Z424 65),(R Z4839 u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z6115,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2336,Z7100,Z2336,Z2336⟩,Z3519⟩,⟨⟨(R u7 Z714 7),Z5276,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u1 Z1663 1),(R Z6566 u28 28),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2635,Z7332,Z2635,Z2635⟩,Z3725⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4195,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1023,(R Z5645 u115 115),Z1023,Z1023⟩,⟨Z1864,Z6811,Z1864,Z1864⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7625 u104 104),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 Z302 7),Z4586,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u120 Z1217 120),(R Z5823 u115 115),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R Z2160 u58 58),Z6926,(R Z2160 u58 58),(R Z2160 u58 58)⟩,Z3351⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R Z4870 u76 76) u107 107),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R (R u93 Z1497 93) u125 125),(R Z6214 u104 104),(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,⟨(R u112 Z2429 112),Z7145,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3570⟩,⟨⟨(R u71 Z751 71),Z5308,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1715,Z6718,Z1715,Z1715⟩,⟨Z2706,(R Z7401 u28 28),Z2706,Z2706⟩,Z3780⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4330,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1088,Z5681,Z1088,Z1088⟩,⟨Z1914,(R Z6842 u28 28),Z1914,Z1914⟩,⟨Z3071,(R Z7739 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u71 Z329 71),Z4686,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),Z5962,(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨Z2210,Z6976,Z2210,Z2210⟩,Z3422⟩,⟨⟨Z550,Z5210,Z550,Z550⟩,⟨(R u93 Z1583 93),(R Z6362 u28 28),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u57 Z2515 57),Z7200,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3632⟩,⟨⟨(R u65 Z847 65),(R Z5468 u115 115),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u102 Z1756 102),Z6744,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R (R Z2769 u118 118) u125 125),(R Z7481 u104 104),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,Z3825⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4451 u115 115),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1119,(R Z5755 u107 107),Z1119,Z1119⟩,⟨(R u7 Z1995 7),Z6865,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u62 Z3182 62),Z7769,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4783 u76 76),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1374,Z6023,Z1374,Z1374⟩,⟨(R u112 Z2279 112),Z7068,(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3452⟩,⟨⟨(R u14 Z653 14),Z5245,(R u14 Z653 14),(R u14 Z653 14)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6466,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2585 u58 58),(R Z7255 u28 28),(R Z2585 u58 58),(R Z2585 u58 58)⟩,Z3670⟩,⟨⟨Z909,Z5498,Z909,Z909⟩,⟨(R (R Z1817 u107 107) u115 115),Z6767,(R (R Z1817 u107 107) u115 115),(R (R Z1817 u107 107) u115 115)⟩,⟨Z2865,(R Z7523 u28 28),Z2865,Z2865⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4002 u76 76),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u20 Z974 20),(R Z5617 u107 107),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1837,Z6795,Z1837,Z1837⟩,⟨(R u121 Z2949 121),(R Z7590 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4511,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1165 71),(R (R Z5791 u107 107) u115 115),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u57 Z2102 57),Z6895,(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3318⟩,⟨⟨(R u65 Z431 65),(R (R Z4844 u76 76) u115 115),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z6130 u28 28),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R (R Z2345 u110 110) u125 125),Z7112,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3528⟩,⟨⟨(R u7 Z722 7),(R Z5281 u107 107),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u1 Z1674 1),Z6622,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2669,Z7346,Z2669,Z2669⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4207,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u93 Z1051 93),Z5664,(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R Z1869 u104 104),(R Z6819 u28 28),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u57 Z3020 57),(R Z7673 u104 104),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4614 u107 107),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u120 Z1228 120),(R Z5831 u115 115),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2171,(R Z6936 u28 28),Z2171,Z2171⟩,Z3359⟩,⟨⟨Z503,(R (R Z4875 u76 76) u107 107),Z503,Z503⟩,⟨(R u126 (R u93 Z1535 93) 126),Z6286,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R u112 Z2437 112),(R Z7153 u104 104),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3609⟩,⟨⟨(R Z783 u48 48),Z5437,(R Z783 u48 48),(R Z783 u48 48)⟩,⟨(R Z1734 u38 38),Z6729,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2735,Z7416,Z2735,Z2735⟩,Z3786⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4351 u115 115),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1097 u30 30),Z5686,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R (R (R u102 Z1973 102) u104 104) u118 118),(R Z6846 u28 28),(R (R (R u102 Z1973 102) u104 104) u118 118),(R (R (R u102 Z1973 102) u104 104) u118 118)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),(R Z7748 u28 28),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4703 u115 115),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1352,Z5975,Z1352,Z1352⟩,⟨Z2244,(R Z7029 u104 104),Z2244,Z2244⟩,Z3428⟩,⟨⟨Z557,Z5216,Z557,Z557⟩,⟨(R u93 Z1590 93),(R Z6382 u104 104),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u121 Z2538 121),Z7211,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3641⟩,⟨⟨(R u65 Z854 65),(R Z5473 u107 107),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1765,Z6749,Z1765,Z1765⟩,⟨(R u62 Z2790 62),Z7495,(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3837⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4466,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1127 u118 118),(R Z5760 u107 107),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u71 Z2018 71),(R Z6874 u104 104),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R u126 (R (R (R Z3210 u110 110) u118 118) u125 125) 126) u128 128),Z7778,(R (R u126 (R (R (R Z3210 u110 110) u118 118) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u110 110) u118 118) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4804 u76 76) u107 107),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1381,Z6042,Z1381,Z1381⟩,⟨(R (R Z2292 u76 76) u107 107),(R Z7077 u104 104),(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,Z3458⟩,⟨⟨(R u14 Z665 14),Z5250,(R u14 Z665 14),(R u14 Z665 14)⟩,⟨Z1637,Z6506,Z1637,Z1637⟩,⟨Z2602,(R Z7285 u104 104),Z2602,Z2602⟩,Z3696⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z5504,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1821,(R Z6774 u104 104),Z1821,Z1821⟩,⟨(R (R u120 (R (R Z2925 u104 104) u118 118) 120) u128 128),(R Z7530 u28 28),(R (R u120 (R (R Z2925 u104 104) u118 118) 120) u128 128),(R (R u120 (R (R Z2925 u104 104) u118 118) 120) u128 128)⟩,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4012 u76 76),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u20 Z982 20),(R Z5623 u107 107),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1847,Z6799,Z1847,Z1847⟩,⟨(R u121 Z2955 121),(R Z7594 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4566,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1172 71),(R Z5803 u107 107),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2119 121),Z6899,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3325⟩,⟨⟨(R u26 (R u14 Z452 14) 26),(R (R Z4859 u76 76) u107 107),(R u26 (R u14 Z452 14) 26),(R u26 (R u14 Z452 14) 26)⟩,⟨(R u93 Z1476 93),Z6154,(R u93 Z1476 93),(R u93 Z1476 93)⟩,⟨(R u62 (R u14 Z2358 14) 62),(R Z7128 u28 28),(R u62 (R u14 Z2358 14) 62),(R u62 (R u14 Z2358 14) 62)⟩,Z3534⟩,⟨⟨(R u71 Z736 71),Z5290,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1694 65),Z6646,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u20 Z2676 20),(R Z7355 u28 28),(R u20 Z2676 20),(R u20 Z2676 20)⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4223,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u93 Z1060 93),Z5670,(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R Z1894 u38 38),Z6832,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u57 Z3030 57),(R Z7696 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u71 Z319 71),Z4627,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u57 (R u26 Z1244 26) 57),(R Z5855 u115 115),(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨(R Z2187 u110 110),(R Z6949 u28 28),(R Z2187 u110 110),(R Z2187 u110 110)⟩,Z3378⟩,⟨⟨Z519,(R Z4882 u76 76),Z519,Z519⟩,⟨Z1562,Z6318,Z1562,Z1562⟩,⟨(R (R u112 (R (R Z2501 u104 104) u110 110) 112) u128 128),Z7157,(R (R u112 (R (R Z2501 u104 104) u110 110) 112) u128 128),(R (R u112 (R (R Z2501 u104 104) u110 110) 112) u128 128)⟩,Z3613⟩,⟨⟨(R u1 Z814 1),Z5446,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u102 Z1743 102),Z6735,(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨Z2744,Z7437,Z2744,Z2744⟩,Z3801⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4431,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1103,Z5697,Z1103,Z1103⟩,⟨Z1977,Z6852,Z1977,Z1977⟩,⟨(R Z3118 u128 128),(R Z7752 u28 28),(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4772 u76 76),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1361,(R Z5990 u28 28),Z1361,Z1361⟩,⟨Z2251,Z7045,Z2251,Z2251⟩,Z3439⟩,⟨⟨(R Z569 u28 28),Z5221,(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R u93 Z1595 93),(R Z6410 u28 28),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u121 Z2551 121),Z7223,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3647⟩,⟨⟨(R u26 (R u20 Z866 20) 26),(R Z5479 u107 107),(R u26 (R u20 Z866 20) 26),(R u26 (R u20 Z866 20) 26)⟩,⟨Z1779,(R Z6754 u28 28),Z1779,Z1779⟩,⟨(R Z2849 u56 56),Z7506,(R Z2849 u56 56),(R Z2849 u56 56)⟩,Z3859⟩⟩,⟨⟨⟨Z159,(R Z4478 u107 107),Z159,Z159⟩,⟨(R u7 Z1135 7),Z5767,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2023 71),Z6880,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R Z3233 u64 64),Z7801,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4811 u76 76),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1387,Z6070,Z1387,Z1387⟩,⟨Z2313,Z7084,Z2313,Z2313⟩,Z3501⟩,⟨⟨(R (R u14 Z675 14) u30 30),Z5256,(R (R u14 Z675 14) u30 30),(R (R u14 Z675 14) u30 30)⟩,⟨Z1644,(R Z6534 u28 28),Z1644,Z1644⟩,⟨(R Z2612 u118 118),Z7300,(R Z2612 u118 118),(R Z2612 u118 118)⟩,Z3710⟩,⟨⟨(R u20 Z921 20),Z5590,(R u20 Z921 20),(R u20 Z921 20)⟩,⟨Z1825,Z6779,Z1825,Z1825⟩,⟨(R (R u120 (R (R Z2930 u104 104) u118 118) 120) u128 128),(R Z7547 u104 104),(R (R u120 (R (R Z2930 u104 104) u118 118) 120) u128 128),(R (R u120 (R (R Z2930 u104 104) u118 118) 120) u128 128)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4030 u76 76) u115 115),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R u20 Z992 20) u28 28),Z5631,(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨Z1854,Z6804,Z1854,Z1854⟩,⟨(R u121 Z2962 121),(R Z7613 u104 104),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u102 Z286 102),Z4574,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R u20 Z1183 20),(R (R Z5810 u107 107) u115 115),(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨Z2136,Z6919,Z2136,Z2136⟩,Z3333⟩,⟨⟨(R u26 Z460 26),(R Z4864 u76 76),(R u26 Z460 26),(R u26 Z460 26)⟩,⟨(R u93 Z1487 93),Z6190,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R Z2423 u48 48),(R Z7133 u28 28),(R Z2423 u48 48),(R Z2423 u48 48)⟩,Z3564⟩,⟨⟨(R u71 Z745 71),Z5301,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1701 65),Z6713,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u20 Z2686 20),Z7381,(R u20 Z2686 20),(R u20 Z2686 20)⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4239,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1076,(R (R Z5675 u107 107) u115 115),Z1076,Z1076⟩,⟨(R u102 Z1900 102),Z6837,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u57 Z3034 57),(R Z7733 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z324 71),Z4644,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z5868 u115 115),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨Z2198,Z6957,Z2198,Z2198⟩,Z3385⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R Z4893 u76 76),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R Z1579 u29 29),Z6342,(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨(R (R u112 (R (R Z2506 u104 104) u110 110) 112) u128 128),Z7175,(R (R u112 (R (R Z2506 u104 104) u110 110) 112) u128 128),(R (R u112 (R (R Z2506 u104 104) u110 110) 112) u128 128)⟩,Z3617⟩,⟨⟨(R u1 Z827 1),Z5452,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u102 Z1750 102),Z6740,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2761,(R (R Z7448 u28 28) u104 104),Z2761,Z2761⟩,Z3808⟩⟩,⟨⟨⟨Z87,Z4440,Z87,Z87⟩,⟨Z1110,Z5703,Z1110,Z1110⟩,⟨(R u7 Z1987 7),Z6859,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R (R Z7760 u28 28) u104 104),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4778 u76 76),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1368,(R Z6010 u104 104),Z1368,Z1368⟩,⟨Z2258,Z7051,Z2258,Z2258⟩,Z3446⟩,⟨⟨(R Z625 u29 29),Z5239,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1606,(R Z6431 u104 104),Z1606,Z1606⟩,⟨Z2579,(R Z7248 u28 28),Z2579,Z2579⟩,Z3661⟩,⟨⟨(R u26 (R u20 Z879 20) 26),Z5487,(R u26 (R u20 Z879 20) 26),(R u26 (R u20 Z879 20) 26)⟩,⟨Z1791,Z6760,Z1791,Z1791⟩,⟨(R u120 Z2854 120),(R Z7517 u104 104),(R u120 Z2854 120),(R u120 Z2854 120)⟩,Z3863⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4483,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u7 Z1143 7),Z5778,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z2055 u48 48) u56 56),Z6887,(R (R Z2055 u48 48) u56 56),(R (R Z2055 u48 48) u56 56)⟩,⟨Z3255,(R Z7823 u104 104),Z3255,Z3255⟩⟩,⟨⟨(R u65 Z415 65),(R Z4830 u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1391,Z6094,Z1391,Z1391⟩,⟨Z2320,Z7091,Z2320,Z2320⟩,Z3509⟩,⟨⟨Z705,Z5271,Z705,Z705⟩,⟨(R Z1655 u128 128),(R Z6554 u28 28),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨Z2629,(R Z7322 u28 28),Z2629,Z2629⟩,Z3716⟩,⟨⟨Z943,Z5596,Z943,Z943⟩,⟨Z1829,Z6785,Z1829,Z1829⟩,⟨(R u57 Z2941 57),(R Z7559 u104 104),(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z3990 u76 76),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z969 u115 115),Z5613,(R Z969 u115 115),(R Z969 u115 115)⟩,⟨Z1834,Z6791,Z1834,Z1834⟩,⟨(R u57 Z2946 57),Z7586,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z194,(R Z4496 u115 115),Z194,Z194⟩,⟨(R u71 Z1158 71),Z5785,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2093 57),Z6892,(R u57 Z2093 57),(R u57 Z2093 57)⟩,(R (R Z3260 u125 125) u128 128)⟩,⟨⟨(R u65 Z427 65),(R (R Z4840 u76 76) u107 107),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1442 u84 84) u90 90),Z6118,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2339,(R Z7102 u104 104),Z2339,Z2339⟩,Z3524⟩,⟨⟨(R u7 Z716 7),(R Z5277 u107 107),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u1 Z1666 1),Z6602,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2637,(R Z7333 u28 28),Z2637,Z2637⟩,Z3729⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4203,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1044 u29 29),Z5648,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R Z1865 u104 104),(R Z6813 u104 104),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7628,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 Z303 7),(R Z4599 u107 107),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨Z1222,Z5826,Z1222,Z1222⟩,⟨(R Z2161 u58 58),Z6929,(R Z2161 u58 58),(R Z2161 u58 58)⟩,Z3352⟩,⟨⟨(R (R (R Z492 u76 76) u78 78) u90 90),(R (R (R Z4871 u76 76) u107 107) u115 115),(R (R (R Z492 u76 76) u78 78) u90 90),(R (R (R Z492 u76 76) u78 78) u90 90)⟩,⟨(R (R u93 Z1498 93) u125 125),Z6222,(R (R u93 Z1498 93) u125 125),(R (R u93 Z1498 93) u125 125)⟩,⟨(R u112 Z2430 112),(R Z7147 u104 104),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3572⟩,⟨⟨Z758,Z5312,Z758,Z758⟩,⟨Z1720,(R Z6721 u28 28),Z1720,Z1720⟩,⟨(R u120 Z2709 120),Z7404,(R u120 Z2709 120),(R u120 Z2709 120)⟩,Z3782⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4331,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1089,(R Z5682 u115 115),Z1089,Z1089⟩,⟨Z1923,(R (R Z6843 u28 28) u104 104),Z1923,Z1923⟩,⟨(R (R Z3092 u58 58) u64 64),(R Z7741 u28 28),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z330 71),Z4687,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),Z5966,(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨Z2212,(R Z6982 u28 28),Z2212,Z2212⟩,Z3424⟩,⟨⟨Z551,Z5212,Z551,Z551⟩,⟨Z1586,Z6366,Z1586,Z1586⟩,⟨(R u57 Z2518 57),Z7202,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3633⟩,⟨⟨(R u65 Z849 65),Z5469,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u102 Z1757 102),Z6745,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R (R Z2770 u118 118) u125 125),Z7490,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,Z3830⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4455,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1124 u118 118),(R (R Z5756 u107 107) u115 115),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u7 Z1996 7),Z6867,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u62 Z3191 62),(R Z7771 u104 104),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4800 u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1375,Z6030,Z1375,Z1375⟩,⟨(R u112 Z2280 112),Z7069,(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3454⟩,⟨⟨(R u14 Z654 14),Z5246,(R u14 Z654 14),(R u14 Z654 14)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6471,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2586 u58 58),(R Z7256 u28 28),(R Z2586 u58 58),(R Z2586 u58 58)⟩,Z3689⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5499 u115 115),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1818,(R Z6769 u28 28),Z1818,Z1818⟩,⟨Z2866,(R Z7524 u28 28),Z2866,Z2866⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4003 u76 76),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u20 Z976 20),(R Z5619 u107 107),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1838,(R Z6796 u28 28),Z1838,Z1838⟩,⟨(R u121 Z2951 121),(R Z7591 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4512,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1167 71),(R Z5794 u107 107),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2105,(R Z6896 u104 104),Z2105,Z2105⟩,Z3319⟩,⟨⟨Z436,(R Z4845 u76 76),Z436,Z436⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z6134,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z7118 u28 28),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3530⟩,⟨⟨(R u7 Z723 7),(R Z5283 u107 107),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u1 Z1675 1),(R Z6634 u104 104),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u20 Z2670 20),Z7347,(R u20 Z2670 20),(R u20 Z2670 20)⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4208,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1053,Z5666,Z1053,Z1053⟩,⟨(R Z1870 u104 104),Z6823,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u57 Z3021 57),(R Z7690 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4615 u107 107),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1229 u84 84),Z5833,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2177,Z6939,Z2177,Z2177⟩,Z3372⟩,⟨⟨Z514,(R Z4877 u76 76),Z514,Z514⟩,⟨(R u126 Z1541 126),Z6294,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2443,Z7154,Z2443,Z2443⟩,Z3610⟩,⟨⟨(R u112 Z794 112),Z5439,(R u112 Z794 112),(R u112 Z794 112)⟩,⟨(R Z1735 u38 38),Z6731,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2740,Z7421,Z2740,Z2740⟩,Z3787⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4354,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1100 u30 30),(R Z5693 u115 115),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R (R (R (R u102 Z1974 102) u104 104) u110 110) u118 118),(R Z6847 u28 28),(R (R (R (R u102 Z1974 102) u104 104) u110 110) u118 118),(R (R (R (R u102 Z1974 102) u104 104) u110 110) u118 118)⟩,⟨Z3106,(R (R Z7749 u28 28) u104 104),Z3106,Z3106⟩⟩,⟨⟨Z334,(R Z4707 u115 115),Z334,Z334⟩,⟨Z1355,Z5978,Z1355,Z1355⟩,⟨Z2245,Z7038,Z2245,Z2245⟩,Z3430⟩,⟨⟨Z559,(R Z5217 u115 115),Z559,Z559⟩,⟨(R u93 Z1591 93),Z6386,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u121 Z2541 121),Z7216,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3642⟩,⟨⟨(R u65 Z856 65),(R Z5475 u107 107),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1767,Z6750,Z1767,Z1767⟩,⟨Z2825,Z7497,Z2825,Z2825⟩,Z3841⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4467,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1128 u118 118),Z5762,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u71 Z2019 71),(R Z6876 u104 104),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3211,(R Z7787 u104 104),Z3211,Z3211⟩⟩,⟨⟨(R Z386 u104 104),(R Z4805 u76 76),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨Z1384,Z6046,Z1384,Z1384⟩,⟨Z2295,Z7078,Z2295,Z2295⟩,Z3469⟩,⟨⟨(R u14 Z667 14),Z5252,(R u14 Z667 14),(R u14 Z667 14)⟩,⟨Z1638,(R Z6514 u104 104),Z1638,Z1638⟩,⟨(R Z2607 u118 118),Z7293,(R Z2607 u118 118),(R Z2607 u118 118)⟩,Z3703⟩,⟨⟨(R Z915 u90 90),Z5505,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1822,Z6775,Z1822,Z1822⟩,⟨(R (R u120 (R Z2926 u118 118) 120) u128 128),Z7539,(R (R u120 (R Z2926 u118 118) 120) u128 128),(R (R u120 (R Z2926 u118 118) 120) u128 128)⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4014 u76 76) u107 107),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u20 Z983 20),Z5626,(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z1848,Z6800,Z1848,Z1848⟩,⟨(R u121 Z2956 121),(R Z7595 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4567,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1174 71),(R Z5805 u107 107),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2126 121),Z6900,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3326⟩,⟨⟨(R u14 Z453 14),(R Z4860 u76 76),(R u14 Z453 14),(R u14 Z453 14)⟩,⟨(R u93 Z1478 93),Z6162,(R u93 Z1478 93),(R u93 Z1478 93)⟩,⟨(R u62 (R u14 Z2367 14) 62),(R Z7129 u28 28),(R u62 (R u14 Z2367 14) 62),(R u62 (R u14 Z2367 14) 62)⟩,Z3550⟩,⟨⟨(R u71 Z739 71),Z5291,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1695 65),Z6650,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2680,(R Z7356 u28 28),Z2680,Z2680⟩,Z3754⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4230,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u93 Z1064 93),Z5671,(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R Z1895 u38 38),Z6833,(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨(R u57 Z3031 57),(R Z7707 u104 104),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4631 u115 115),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u57 (R u26 Z1245 26) 57),(R Z5856 u115 115),(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨(R Z2188 u110 110),Z6950,(R Z2188 u110 110),(R Z2188 u110 110)⟩,Z3380⟩,⟨⟨(R Z540 u76 76),(R (R Z4889 u76 76) u115 115),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R Z1574 u29 29),Z6322,(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R (R u112 (R Z2503 u110 110) 112) u128 128),(R Z7163 u104 104),(R (R u112 (R Z2503 u110 110) 112) u128 128),(R (R u112 (R Z2503 u110 110) 112) u128 128)⟩,Z3614⟩,⟨⟨(R u1 Z817 1),Z5448,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u102 Z1744 102),Z6737,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2745,Z7442,Z2745,Z2745⟩,Z3803⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4432,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1104,(R Z5698 u115 115),Z1104,Z1104⟩,⟨(R u7 Z1981 7),Z6854,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R Z3119 u128 128),(R Z7753 u28 28),(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4774 u76 76),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1363 u28 28),Z5994,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2252,Z7046,Z2252,Z2252⟩,Z3441⟩,⟨⟨(R Z571 u28 28),Z5235,(R Z571 u28 28),(R Z571 u28 28)⟩,⟨Z1597,Z6415,Z1597,Z1597⟩,⟨(R Z2556 u115 115),Z7225,(R Z2556 u115 115),(R Z2556 u115 115)⟩,Z3649⟩,⟨⟨(R u26 Z873 26),Z5482,(R u26 Z873 26),(R u26 Z873 26)⟩,⟨Z1787,Z6756,Z1787,Z1787⟩,⟨(R Z2850 u56 56),(R Z7512 u28 28),(R Z2850 u56 56),(R Z2850 u56 56)⟩,Z3860⟩⟩,⟨⟨⟨(R u20 Z161 20),(R Z4480 u107 107),(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R u7 Z1137 7),(R Z5774 u115 115),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z2052 u38 38) u48 48),Z6884,(R (R Z2052 u38 38) u48 48),(R (R Z2052 u38 38) u48 48)⟩,⟨(R Z3234 u64 64),(R Z7808 u104 104),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4826 u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1388,Z6074,Z1388,Z1388⟩,⟨Z2316,(R Z7085 u28 28),Z2316,Z2316⟩,Z3503⟩,⟨⟨(R (R u14 Z676 14) u30 30),Z5257,(R (R u14 Z676 14) u30 30),(R (R u14 Z676 14) u30 30)⟩,⟨Z1646,(R Z6542 u28 28),Z1646,Z1646⟩,⟨Z2619,(R Z7310 u28 28),Z2619,Z2619⟩,Z3712⟩,⟨⟨(R u20 Z922 20),Z5592,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1826,Z6780,Z1826,Z1826⟩,⟨(R u57 Z2938 57),Z7548,(R u57 Z2938 57),(R u57 Z2938 57)⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4031 u76 76) u115 115),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R u20 Z994 20) u28 28),(R Z5638 u115 115),(R (R u20 Z994 20) u28 28),(R (R u20 Z994 20) u28 28)⟩,⟨Z1858,Z6806,Z1858,Z1858⟩,⟨(R u121 Z2963 121),Z7614,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u102 Z289 102),Z4575,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u20 Z1193 20),(R Z5812 u107 107),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2151,Z6920,Z2151,Z2151⟩,Z3337⟩,⟨⟨(R (R (R Z487 u76 76) u78 78) u90 90),(R Z4866 u76 76),(R (R (R Z487 u76 76) u78 78) u90 90),(R (R (R Z487 u76 76) u78 78) u90 90)⟩,⟨(R u93 Z1490 93),(R Z6194 u28 28),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R Z2425 u48 48),(R Z7134 u28 28),(R Z2425 u48 48),(R Z2425 u48 48)⟩,Z3566⟩,⟨⟨(R u71 Z746 71),Z5302,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1703 65),Z6715,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2687 u56 56),(R Z7390 u104 104),(R Z2687 u56 56),(R Z2687 u56 56)⟩,Z3775⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4247,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1077,(R Z5676 u107 107),Z1077,Z1077⟩,⟨(R u102 Z1902 102),(R Z6839 u28 28),(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R u121 Z3045 121),(R Z7734 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u71 Z325 71),Z4648,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u121 (R u93 Z1280 93) 121),Z5871,(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨Z2204,Z6958,Z2204,Z2204⟩,Z3386⟩,⟨⟨(R Z545 u107 107),(R (R Z4896 u76 76) u115 115),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u93 Z1580 93),Z6350,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2507,(R Z7192 u28 28),Z2507,Z2507⟩,Z3618⟩,⟨⟨(R u65 Z840 65),Z5453,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u102 Z1751 102),Z6741,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨Z2764,(R Z7449 u28 28),Z2764,Z2764⟩,Z3809⟩⟩,⟨⟨⟨Z88,Z4446,Z88,Z88⟩,⟨Z1113,Z5704,Z1113,Z1113⟩,⟨(R u7 Z1990 7),Z6861,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R (R Z7761 u28 28) u104 104),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4779 u76 76) u115 115),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1369,Z6014,Z1369,Z1369⟩,⟨Z2262,Z7054,Z2262,Z2262⟩,Z3447⟩,⟨⟨(R u93 Z641 93),Z5241,(R u93 Z641 93),(R u93 Z641 93)⟩,⟨Z1614,Z6438,Z1614,Z1614⟩,⟨(R Z2581 u58 58),(R Z7250 u28 28),(R Z2581 u58 58),(R Z2581 u58 58)⟩,Z3663⟩,⟨⟨(R u26 Z882 26),(R Z5494 u115 115),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R Z1813 u107 107),Z6762,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u120 Z2855 120),Z7518,(R u120 Z2855 120),(R u120 Z2855 120)⟩,Z3864⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4484,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u7 Z1145 7),(R Z5779 u115 115),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R (R Z2056 u38 38) u48 48) u56 56),Z6888,(R (R (R Z2056 u38 38) u48 48) u56 56),(R (R (R Z2056 u38 38) u48 48) u56 56)⟩,⟨Z3256,(R Z7825 u104 104),Z3256,Z3256⟩⟩,⟨⟨(R u65 Z418 65),(R Z4832 u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1392,Z6102,Z1392,Z1392⟩,⟨Z2321,Z7093,Z2321,Z2321⟩,Z3510⟩,⟨⟨(R u7 Z707 7),(R Z5272 u115 115),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1656 u128 128),(R Z6558 u28 28),(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨Z2632,Z7324,Z2632,Z2632⟩,Z3718⟩,⟨⟨(R Z964 u84 84),Z5597,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1830,Z6786,Z1830,Z1830⟩,⟨(R u57 Z2942 57),(R Z7568 u28 28),(R u57 Z2942 57),(R u57 Z2942 57)⟩,(R Z3895 u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31737 ok31737)
